"""Numerical controls for the prospective width experiment.

The balanced controls have one record per synthetic prompt. For a checkpoint
study keep entire prompts in the same split and use a separate calibration set.
"""
from fractions import Fraction
from itertools import combinations
from math import pi, sqrt

import numpy as np


def prompt_weights(prefix_counts):
    """Weights for calls grouped by prompt at a fixed checkpoint, layer and head."""
    counts = np.asarray(prefix_counts)
    if (counts.ndim != 1 or not counts.size or counts.dtype.kind not in "iu"
            or np.any(counts <= 0)):
        raise ValueError("Each source prompt needs a positive integer prefix count")
    return np.repeat((1. / len(counts)) / counts, counts.astype(np.intp))


def center_differences(rows, axis=-2):
    """Center binary64 differences from a common entry along the given axis.

    The first entry cancels algebraically. Constant slices give exact zeros
    independently of the reduction order used for the mean.
    """
    a = np.asarray(rows, dtype=np.float64)
    shifted = a - np.take(a, [0], axis=axis)
    return shifted - shifted.mean(axis=axis, keepdims=True)


def _length_parts(v):
    """Return m, e for lengths m * 2**e along the last axis, before rounding.

    Scaling the coordinates first avoids a stalled running norm at the
    subnormal spacing. A zero vector has mantissa zero and exponent zero.
    """
    scale = np.max(np.abs(v), axis=-1)
    with np.errstate(under="ignore"):
        normalized = v / np.where(scale == 0, 1., scale)[..., None]
        m, e = np.frexp(scale)
        part, shift = np.frexp(m * np.linalg.norm(normalized, axis=-1))
    return part, e + shift


def _restore(m, e):
    """Round once to binary64, and flag an unrepresentable positive result."""
    with np.errstate(over="raise", invalid="raise", under="ignore"):
        result = np.ldexp(m, e)
    if np.any((m > 0) & (result == 0)):
        raise FloatingPointError("Positive measurement underflowed in binary64")
    return result


def _largest(m, e):
    """Select the first maximum by exponent, then mantissa, with zero last."""
    max_exp = np.max(e, axis=-1, where=m > 0, initial=np.iinfo(e.dtype).min)
    candidates = np.where(e == max_exp[..., None], m, 0.)
    index = candidates.argmax(axis=-1)
    largest = candidates.max(axis=-1)
    return _restore(largest, np.where(largest > 0, max_exp, 0)), index


def _pair_energy_root(m, e, count):
    """Compute sqrt(sum of squared pair distances / count) at a common scale."""
    if not np.any(m):
        return 0.
    top = e[m > 0].max()
    with np.errstate(under="ignore"):
        lengths = np.ldexp(m, e - top)
        value = np.linalg.norm(lengths) / sqrt(count)
    return float(_restore(value, top))


def row_diagnostics(inputs, outputs):
    """Count exact row coincidences in one recorded call, layer and head.

    max_secant uses distinct inputs only, with zero for an empty set.
    all_pairs_bound is None if equal recorded inputs have different outputs.
    collision_norm squared is the additive energy term for these pairs.
    These are binary64 measurements on saved values. Record model precision
    separately. The computed ratios are estimates, without outward rounding.
    """
    u, a = np.asarray(inputs), np.asarray(outputs)
    if u.ndim != 2 or u.shape != a.shape or not u.size:
        raise ValueError("Expected two nonempty row matrices of the same shape")
    for rows in (u, a):
        if rows.dtype.kind != "f" or rows.itemsize > 8 or not np.isfinite(rows).all():
            raise ValueError("Expected finite binary16, binary32 or binary64 rows")
    i, j = np.triu_indices(len(u), k=1)
    report = {"pairs": len(i)}
    for key, rows in (("input", u), ("output", a)):
        unique = len(np.unique(rows, axis=0))
        report[key+"_format"] = rows.dtype.name
        report[key+"_distinct_rows"] = unique
        report[key+"_repeats"] = len(rows) - unique
    u, a = u.astype(float), a.astype(float)
    # Equality is a property of the stored coordinates, independent of norms.
    eligible = np.any(u[i] != u[j], axis=1)
    different = np.any(a[i] != a[j], axis=1)
    conflict = ~eligible & different
    with np.errstate(over="raise", invalid="raise", divide="raise"):
        um, ue = _length_parts(u[i] - u[j])
        am, ae = _length_parts(a[i] - a[j])
        if np.any((um > 0) != eligible) or np.any((am > 0) != different):
            raise FloatingPointError("A nonzero recorded difference was lost")
        # Do not round either length to a subnormal before taking the ratio.
        maximum = 0.
        if eligible.any():
            m, shift = np.frexp(am[eligible] / um[eligible])
            maximum = float(_largest(m, ae[eligible] - ue[eligible] + shift)[0])
        gaps = am[conflict], ae[conflict]
        report.update(input_equal_pairs=int((~eligible).sum()),
                      output_equal_pairs=int((~different).sum()),
                      zero_secants=int((eligible & ~different).sum()),
                      empty=not eligible.any(),
                      max_secant=maximum,
                      collision_pairs=int(conflict.sum()),
                      max_collision_gap=float(_largest(*gaps)[0]) if conflict.any() else 0.,
                      collision_norm=_pair_energy_root(*gaps, len(u)),
                      all_pairs_bound=None if conflict.any() else maximum,
                      centered_norm=_pair_energy_root(am, ae, len(u)))
    return report


def row_factor(rows):
    """Positive semidefinite square root of the centered row Gram.

    The last two axes are rows and features. A panel on the row axis is
    invariant to orthogonal changes of feature coordinates in exact arithmetic.
    """
    x = center_differences(rows)
    u, s, _ = np.linalg.svd(x, full_matrices=False)
    return (u * s[..., None, :]) @ u.swapaxes(-2, -1)


def projected_width(factor, directions):
    """Average the Gaussian range over the penultimate axis of directions."""
    projections = factor @ directions.swapaxes(-1, -2)
    return sqrt(pi/2) * np.ptp(projections, axis=-2).mean(axis=-1)


def _integer_rows(rows):
    """Represent all stored rows on a common dyadic grid."""
    fractions = [[float(x).as_integer_ratio() for x in row] for row in rows]
    # Denominators are powers of two. Scale before taking any differences.
    scale = max(den for row in fractions for _, den in row)
    coords = [[num * (scale // den) for num, den in row] for row in fractions]
    return coords, scale


def _squared(coords, i, j):
    return sum((x - y)**2 for x, y in zip(coords[i], coords[j]))


def labeled_distances(rows):
    """Exact upper triangle of squared distances in fixed row order.

    This diagnostic is for small shared-panel controls. Reducing each
    rational permits comparison across different record denominators.
    """
    rows = np.asarray(rows, dtype=np.float64)
    if rows.ndim != 2 or not rows.size or not np.all(np.isfinite(rows)):
        raise ValueError("Expected a finite, nonempty row matrix")
    coords, scale = _integer_rows(rows)
    return tuple(Fraction(_squared(coords, i, j), scale**2)
                 for i, j in combinations(range(len(rows)), 2))


def exact_energies(records):
    """Round the unordered pair sum once, after division by the row count.

    Use on small controls. Integer-grid squared distances are exact for
    the stored binary64 coordinates, including under feature permutations.
    """
    return np.array([float(sum(labeled_distances(a), Fraction(0)) / len(a))
                     for a in records])


def _diameter_indices(rows):
    """Rank squared distances exactly on one finite binary64 record."""
    coords, _ = _integer_rows(rows)

    def squared(pair):
        return _squared(coords, *pair)

    # max keeps the first maximizer in the lexicographic iterator.
    return max(combinations(range(len(rows)), 2), key=squared)


def diameter_pair(rows):
    """Return a binary64 length estimate and the first exact maximizing pair.

    The last two axes are rows and features. Binary16 and binary32 inputs
    convert to binary64 exactly. Choose the indices before drawing any panels,
    on the stored rows before centering. Reuse the result across panels.
    """
    a = np.asarray(rows, dtype=np.float64)
    if a.ndim < 2 or a.shape[-2] < 2 or not a.shape[-1] or not np.isfinite(a).all():
        raise ValueError("Need at least two finite nonempty rows for a pair")
    records = a.reshape((-1, *a.shape[-2:]))
    pairs = np.empty((len(records), 2), dtype=np.intp)
    for k, record in enumerate(records):
        pairs[k] = _diameter_indices(record)
    i, j = pairs.T
    index = np.arange(len(records))
    with np.errstate(over="raise", invalid="raise"):
        diff = records[index, i] - records[index, j]
        distance = _restore(*_length_parts(diff))
    shape = a.shape[:-2]
    return distance.reshape(shape)[()], i.reshape(shape)[()], j.reshape(shape)[()]


def paired_widths(factor, directions, endpoints):
    """Compute both width estimates using identical projected rows."""
    diameter, i, j = endpoints
    z = factor @ directions.swapaxes(-1, -2)
    ranges = np.ptp(z, axis=-2)

    def row(index):
        indices = np.broadcast_to(index, z.shape[:-2])[..., None, None]
        return np.take_along_axis(z, indices, axis=-2)[..., 0, :]

    gaps = np.abs(row(i) - row(j))
    scale = sqrt(pi/2)
    return scale*ranges.mean(axis=-1), diameter + scale*(ranges-gaps).mean(axis=-1)


def residual_diagnostics(residuals):
    """Panel variation and equal-record spread before and after noise correction.

    Each row is one independent refit on the same records. Centering across
    records within each refit allows dependence between records. Retain the
    sign of the corrected squared spread, including negative estimates.
    """
    r = np.asarray(residuals, dtype=float)
    if r.ndim != 2 or len(r) < 2 or not r.shape[1]:
        raise ValueError("Need at least two panel repeats on common records")
    v = r - r.mean(axis=1, keepdims=True)
    between_sq = np.mean(v.mean(axis=0)**2)
    variation = sqrt(r.var(axis=0, ddof=1).mean())
    noise = v.var(axis=0, ddof=1).mean()/len(r)
    return sqrt(between_sq), variation, between_sq-noise


def standardize(columns, fit, cutoff, *, multiplier=64., diagnostics=None,
                resolution=0.):
    """Center on fitting differences and test the spread in original units."""
    columns = np.asarray(columns, dtype=np.float64)
    if not all(np.all(np.isfinite(x)) and np.all(np.asarray(x) >= 0)
               for x in (cutoff, multiplier, resolution)):
        raise ValueError("Column tolerances must be finite and nonnegative")
    with np.errstate(over="raise", invalid="raise", divide="raise"):
        shifted = columns - columns[fit][0]
        centered = shifted - shifted[fit].mean(axis=0)
        scale = centered[fit].std(axis=0)
        magnitude = np.max(np.abs(shifted[fit]), axis=0)
        original = np.maximum(cutoff, multiplier * np.finfo(float).eps * magnitude)
        threshold = np.maximum(original, resolution)
        keep = scale > threshold
        if diagnostics is not None:
            diagnostics.update(spread=scale, threshold=threshold, omitted=~keep,
                               original_threshold=original, resolution=resolution,
                               resolution_changed=(scale > original) & ~keep)
        return centered[:, keep] / scale[keep]


def _scaled_norm_parts(rows, denominator):
    """Spectral norm of integer rows on a dyadic grid, as mantissa and exponent.

    The largest absolute scaled entry lies in [1/2, 1). Decline contrasts
    outside the normal range before casting them to binary64.
    """
    bits = max(abs(x).bit_length() for row in rows for x in row)
    if not bits:
        return 0., 0
    if any(x and bits - abs(x).bit_length() > 1021 for row in rows for x in row):
        raise FloatingPointError("Scaled contrast would be subnormal or zero")
    scale = 1 << bits
    array = np.array([[x / scale for x in row] for row in rows])
    value = np.linalg.norm(array, 2)
    if not np.isfinite(value) or value <= 0:
        raise FloatingPointError("Unresolved spectral norm")
    return value, bits - (denominator.bit_length() - 1)


def operator_controls(operator, cache, query, keys):
    """Compute u, v and uv for the explanatory local score comparison.

    Small binary64 problems only. Form exact contrasts of stored coordinates
    before taking scaled singular values. An unsupported dynamic range or
    an unrepresentable positive result raises FloatingPointError. These
    estimates do not include outward rounding.
    """
    G, c, q, K = (np.asarray(x, dtype=float) for x in (operator, cache, query, keys))
    d = q.size
    if (q.shape != (d,) or not d or K.ndim != 2 or not len(K) or K.shape[1] != d
            or G.shape != (d,d) or c.shape != G.shape
            or not all(np.isfinite(x).all() for x in (G,c,q,K))):
        raise ValueError("Expected finite square operators, a query and allowed key rows")
    k = len(K)
    both, scale = _integer_rows(np.vstack((G, c)))
    diff = [[x-y for x,y in zip(a,b)] for a,b in zip(both[:d], both[d:])]
    u, e = _scaled_norm_parts(diff, scale)
    coords, grid = _integer_rows(K)
    totals = list(map(sum, zip(*coords)))
    contrasts = [[k*x-y for x,y in zip(row, totals)] for row in coords]
    b, f = _scaled_norm_parts(contrasts, grid)
    a, g = _scaled_norm_parts(*_integer_rows(q[None, :]))
    # The key contrasts above still carry a factor k. Round the three
    # results separately, including uv when either operand is subnormal.
    v = a*b/(k*sqrt(d*k))
    result = _restore(np.array([u, v, u*v]), np.array([e, f+g, e+f+g]))
    if not np.isfinite(result).all():
        raise FloatingPointError("Nonfinite control")
    return result


def designs(base, diameter, width, fit, cutoff, *, multiplier=64.,
            width_source="supplied", diagnostics=None,
            base_computed=True, diameter_computed=True, base_cutoffs=None):
    """Fit the baseline and three extensions. Keep raw residuals even if omitted.

    The residual test measures the scale of both terms in the subtraction.
    The ordinary test on the residual column itself also applies. These are
    screening conventions, without a forward error guarantee.
    """
    if width_source not in ("supplied", "direct", "svd", "adjusted"):
        raise ValueError("Unknown width source")

    def transform(name, columns, floor, resolution=0.):
        stats = None if diagnostics is None else diagnostics.setdefault(name, {})
        return standardize(columns, fit, floor, multiplier=multiplier, diagnostics=stats,
                           resolution=resolution)

    # A derived column can contain roundoff before its reference is
    # subtracted. Screen each such column on its own unshifted scale.
    # Callers can identify externally resolved columns individually.
    base = np.asarray(base, dtype=np.float64)
    diameter = np.asarray(diameter, dtype=np.float64)
    if base.ndim != 2 or diameter.shape != (len(base),):
        raise ValueError("Expected a baseline matrix and one diameter per record")
    computed = np.broadcast_to(np.asarray(base_computed, dtype=bool), (base.shape[1],))
    def floor_for(x, derived):
        return np.where(derived, multiplier*np.finfo(float).eps*np.max(abs(x[fit]), axis=0), 0.)
    base_floor = floor_for(base, computed)
    duplicate_floor = floor_for(diameter, diameter_computed)
    # A change of measurement units can differ by baseline column.
    floors = cutoff if base_cutoffs is None else np.broadcast_to(base_cutoffs, (base.shape[1],))
    z = transform("base", base, floors, base_floor)
    if diagnostics is not None:
        diagnostics["base"]["computed"] = computed.copy()
        diagnostics["diameter_computed"] = bool(diameter_computed)
    controls = np.column_stack((np.ones(len(z)), z))
    h = controls[fit]
    width = np.asarray(width, dtype=np.float64)
    eps = np.finfo(float).eps
    # SVD reconstruction errors depend on the unshifted scale. Subtracting
    # a fitting width first can hide that scale, including in the residual.
    resolution = 0.
    if width_source in ("svd", "adjusted"):
        resolution = multiplier * eps * np.max(np.abs(width[fit]))
    v = width - width[fit][0]
    rcond = eps * max(h.shape)
    coef, _, rank, _ = np.linalg.lstsq(h, v[fit], rcond=rcond)
    residual = v - controls @ coef
    size = np.max(np.abs(v[fit])) + np.max(np.abs(h) @ np.abs(coef))
    residual_floor = max(cutoff, multiplier * eps * size)
    if diagnostics is not None:
        diagnostics.update(projection_rank=rank, rcond=rcond, residual_scale=size,
                           raw_residual=residual.copy(),
                           width_source=width_source, numerical_floor=resolution)
    matrices = {"base": z}
    for name, column in (("duplicate", diameter), ("width", width), ("residual", residual)):
        floor = residual_floor if name == "residual" else cutoff
        extra = transform(name, column[:, None], floor,
                          duplicate_floor if name == "duplicate" else resolution)
        matrices[name] = np.column_stack((z, extra))
    return matrices, residual


def ridge_loss(z, target, fit, test, penalty):
    """Mean squared error after ridge fitting with an unpenalized intercept."""
    # Translate the free intercept and the response together. Restoring
    # the absolute level before scoring could round away the prediction.
    target = np.asarray(target, dtype=np.float64)
    target = target - target[fit][0]
    if np.all(target[fit] == 0.):
        return np.mean(target[test]**2)
    mean = target[fit].mean()
    x = z[fit]
    if x.shape[1] == 0:
        return np.mean((mean - target[test])**2)
    # Recompute the fitting mean even for nominally standardized columns.
    z0 = x.mean(axis=0)
    x = x - z0
    gram = x.T @ x / len(x) + penalty * np.eye(x.shape[1])
    slopes = np.linalg.solve(gram, x.T @ (target[fit] - mean) / len(x))
    return np.mean((mean + (z[test] - z0) @ slopes - target[test])**2)


def compare(base, diameter, width, target, settings, *, relative=True,
            width_source="supplied", diagnostics=None,
            base_computed=True, diameter_computed=True):
    """Return assessment MSE reductions in percent or, with relative=False, MSE units.

    Each synthetic prompt contributes one record. Tune on validation, then
    refit on the union of fitting and validation records. An optional dict
    receives fit and refit diagnostics plus a "comparison" entry per design.
    This records both inclusion decisions, validation losses, tuned penalty,
    and assessment losses at the selected and common (baseline) penalty.
    The two gain components are always signed differences in MSE units.

    Use width_source="svd" for panels on row_factor and "adjusted" for the
    paired diameter adjustment. They add a floor in the original width units
    to both width tests. "direct" denotes panels on the centered rows.
    "supplied" keeps the contrast test for externally resolved widths.
    settings["base_cutoffs"] optionally supplies one absolute tolerance per
    baseline column. The scalar cutoff applies to width, residual and diameter.
    Pass base_computed as a Boolean or column mask. Set it to False for
    verified predictors. The duplicate uses diameter_computed separately.
    """
    n, v, t = settings["split_sizes"]
    if n + v + t != len(target):
        raise ValueError("The split sizes must cover all records")
    fit, valid = slice(n), slice(n, n+v)
    refit, assess = slice(n+v), slice(n+v, None)
    grid, cutoff = settings["penalties"], settings["cutoff"]

    import ridge_reference as exact

    encoding = [float(p).hex() for p in grid]
    if settings.get("penalty_hex", encoding) != encoding:
        raise ValueError("Penalty grid and encodings disagree")
    target = np.asarray(target, dtype=np.float64)
    base, diameter, width = [np.asarray(x, dtype=np.float64) for x in (base, diameter, width)]

    def make_designs(rows, name, end):
        stats = {} if diagnostics is None else diagnostics.setdefault(name, {})
        z, residual = designs(base[:end], diameter[:end], width[:end], rows, cutoff,
                              multiplier=settings.get("multiplier", 64.),
                              width_source=width_source, diagnostics=stats,
                              base_computed=base_computed, diameter_computed=diameter_computed,
                              base_cutoffs=settings.get("base_cutoffs"))
        # Retain the binary64 screen but form exact moments *before* scaling.
        ids = stats["base"]["kept_indices"] = np.flatnonzero(~stats["base"]["omitted"])
        main = np.column_stack((np.ones(len(residual)), base[:end, ids]))
        raw = {"base": main}
        for key, column in (("duplicate", diameter), ("width", width), ("residual", residual)):
            raw[key] = main if stats[key]["omitted"][0] else np.column_stack((main, column[:end]))
        return z, raw, residual

    training, inputs, _ = make_designs(fit, "fit", n+v)
    selections, chosen, curves = {}, {}, {}
    for name, X in inputs.items():
        if name == "base" or X is not inputs["base"]:
            selections[name] = exact.select(exact.moments(X[fit], target[fit]),
                                             exact.moments(X[valid], target[valid]), grid)
        else:
            selections[name] = selections["base"]
        chosen[name] = selections[name][0]
        if diagnostics is not None:
            curves[name] = [ridge_loss(training[name], target[:n+v], fit, valid, lam)
                            for lam in grid]

    # Recompute the transformations on the union. Freeze all fits before scoring.
    final, raw, residual = make_designs(refit, "refit", None)
    dropped = {k: x is raw["base"] for k, x in raw.items() if k != "base"}
    frozen = {}
    for name, X in raw.items():
        gram = exact.moments(X[refit], target[refit])
        frozen[name] = {i: exact.coefficients(gram, grid[i])
                        for i in {chosen[name], chosen["base"]}}
    errors, common = {}, {}
    for name, X in raw.items():
        gram = exact.moments(X[assess], target[assess])
        errors[name] = exact.risk(gram, frozen[name][chosen[name]])
        common[name] = exact.risk(gram, frozen[name][chosen["base"]])

    if diagnostics is not None:
        summary = diagnostics["comparison"] = {}
        for name in training:
            shared = common[name]
            if name != "base" and dropped[name]:
                np.testing.assert_array_equal(final[name], final["base"])
                assert shared == errors["base"]
            winner, losses, gaps = selections[name]
            rounded = curves[name]
            reversals = [(i, j) for (i, j), d in gaps.items() if i < j and
                         ((d > 0)-(d < 0)) != np.sign(rounded[i]-rounded[j])]
            summary[name] = dict(
                fit_kept=inputs[name] is not inputs["base"] if name != "base" else None,
                refit_kept=not dropped[name] if name != "base" else None,
                grid=list(grid), grid_hex=encoding, precision="exact rational on retained binary64",
                validation_mse=[float(q) for q in losses], exact_validation_mse=list(map(str, losses)),
                paired_gaps={(i, j): str(d) for (i, j), d in gaps.items() if i < j},
                binary64_mse=rounded, ranking_changes=reversals, penalty=grid[winner],
                baseline_penalty=grid[chosen["base"]], tuned_mse=float(errors[name]),
                shared_mse=float(shared), tuned_gain=float(errors["base"]-errors[name]),
                shared_gain=float(errors["base"]-shared), penalty_gain=float(shared-errors[name]))
    if relative and errors["base"] == 0:
        raise ValueError("A relative gain requires positive baseline loss")
    factor = 100/errors["base"] if relative else 1
    gains = {name: float(factor*(errors["base"]-errors[name])) for name in dropped}
    return gains, dropped, residual


def inclusion_gains(comparisons, weights=None):
    """Count all four transitions and split the weighted mean gain by case.

    Supply comparison entries for one extension across paired repeats. The
    denominator always uses the full panel, including both omission cases.
    Keys are (fit_kept, refit_kept). Contributions sum to the overall mean.
    """
    records = list(comparisons)
    n = len(records)
    if not n:
        raise ValueError("Expected at least one comparison")
    w = np.ones(n) if weights is None else np.asarray(weights, dtype=float)
    if w.shape != (n,) or not np.isfinite(w).all() or np.any(w < 0) or w.max() <= 0:
        raise ValueError("Expected one nonnegative finite weight per record and positive total mass")
    w = w/w.max()
    w /= w.sum()
    keys = ("tuned_gain", "shared_gain", "penalty_gain")
    gains = np.asarray([[row[k] for k in keys] for row in records], dtype=float)
    if not np.isfinite(gains).all():
        raise ValueError("A missing gain must be resolved before averaging")
    out = {(f, r): dict(count=0, mass=0., **dict.fromkeys(keys, 0.))
           for f in (False, True) for r in (False, True)}
    for row, weight, values in zip(records, w, gains):
        phase = row["fit_kept"], row["refit_kept"]
        if phase not in out:
            raise ValueError("Only paired extensions have two inclusion decisions")
        case = out[phase]
        case["count"] += 1
        case["mass"] += weight
        for key, value in zip(keys, values):
            case[key] += weight*value
    return out

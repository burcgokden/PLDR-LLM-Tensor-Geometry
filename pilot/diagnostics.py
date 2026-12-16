"""Offline diagnostics for the fixed validation and test panels. NumPy only."""
import numpy as np
from directions import unpack

METRICS = ('rms', 'mean_tv')
PATHS = ('mixed', 'mixed_native', 'matched', 'matched_native', 'extended')
COMPETITORS = ('quotient_rank_one', 'bilinear_rank_two', 'bilinear_rank_three')


def transfer_summary(c, d, matched, mixed):
    """Leading direction over 14 heads and joint substitution over 64 calls."""
    assert c.shape == d.shape == (14,) and np.all(d > 0)
    assert matched.shape == mixed.shape == (64, 15)
    return {
        "median leading-direction test fraction": np.median(c/d),
        "matched joint centered-logit RMS": np.sqrt(np.mean(matched[:, -1]**2)),
        "mixed joint centered-logit RMS": np.sqrt(np.mean(mixed[:, -1]**2)),
    }


def flags(mixed, mixed_native, matched, matched_native, extended):
    """Screen individual binary64 estimates, never subtract a replay.

    The screen is exploratory, with separate reasons per aggregate metric.
    A clear screen is not an accuracy certificate.
    """
    values = (mixed, mixed_native, matched, matched_native, extended)
    if not np.isfinite(values).all():
        return 'nonfinite'
    if min(values) < 0:
        raise ValueError('Negative intervention magnitude')
    reasons = []
    if min(mixed, matched, extended) == 0:
        reasons.append('zero')
    if min(mixed, matched) <= 10 * max(mixed_native, matched_native):
        reasons.append('near_replay')
    def disagree(x, y):
        return abs(x-y) > .1 * max(x, y)
    if disagree(mixed, matched):
        reasons.append('layout')
    if disagree(mixed, extended) or disagree(matched, extended):
        reasons.append('precision')
    return '|'.join(reasons) or 'clear'


def interventions(model):
    """Return all single-head records followed by the joint substitution."""
    with np.load(f'transfer{model}.npz') as raw, np.load(f'replay{model}.npz') as rep, \
            np.load(f'extended{model}.npz') as ext:
        paths = np.stack([np.stack([raw['change'], raw['tv']]), rep['mixed_native'],
                          rep['matched'], rep['matched_native'],
                          np.stack([ext['change'], ext['tv']])])
        spacing = float(ext['spacing'])
    assert paths.shape == (5, 2, 64, 15) and 0 < spacing < 2e-19
    rms = np.sqrt(np.mean(paths[:, 0]**2, axis=1))
    tv = paths[:, 1].mean(1)
    rows = []
    for i in range(15):
        row = dict(model=model, head=i+1 if i < 14 else 'all', extended_spacing=spacing)
        for key, data in zip(METRICS, (rms, tv)):
            row.update({name+'_'+key: val for name, val in zip(PATHS, data[:, i])})
            row[key+'_flag'] = flags(*data[:, i])
        row['matched_max_tv'] = paths[2, 1, :, i].max()
        rows.append(row)
    return rows


def responses(model):
    """Compute energy shares, leave-one-article sensitivity and competitor bounds."""
    with np.load(f'calls{model}.npz') as c:
        n, e, group = c['projected'], c['energy'], c['article']
        axis, lam, err = unpack(c['axis']), c['rayleigh'], c['residual']
        one, shared = c['rank_one'], c['shared']
    assert n.shape == e.shape == (14, 64) and group.shape == (64,)
    assert np.unique(group).size == 58 and np.all(e >= 0)
    assert np.all(n >= 0) and np.all(n <= (1+1e-12)*e)
    total = e.sum(1)
    if not np.all(total > 0):
        raise ValueError('A zero or unresolved panel requires separate treatment')
    frac = n.sum(1)/total
    positive = e > 0
    share = np.divide(n, e, out=np.full_like(n, np.nan), where=positive)
    deleted = []
    for g in np.unique(group):
        keep = group != g
        den = e[:, keep].sum(1)
        if not np.all(den > 0):
            raise ValueError('Undefined article deletion')
        deleted.append(n[:, keep].sum(1)/den)
    deleted = np.stack(deleted, axis=1)

    with np.load(f'test{model}.npz') as t:
        s = t['s']
    np.testing.assert_allclose((s*s).sum(1), total, rtol=1e-10, atol=0)
    p1, p2 = (s[:, :2]**2 / total[:, None]).T
    np.testing.assert_allclose(lam, p1, atol=5e-13, rtol=0)
    assert (p1 > p2).all() and (err < 1e-11).all()
    np.testing.assert_allclose(np.linalg.norm(axis, axis=(1, 2)), 1, atol=1e-12, rtol=0)
    np.testing.assert_allclose(axis.sum((1, 2)), 0, atol=1e-12)
    C = np.eye(64)-np.ones((64,64))/64
    a, b = np.sort(abs(np.linalg.eigvalsh(axis)))[:, -2:].T
    quotient = np.max(abs(np.linalg.eigvalsh(C @ axis @ C)), axis=1)**2
    overlap = np.stack((quotient, b**2, b**2+a**2/2))
    upper = p2+(p1-p2)*overlap
    with np.load(f'ranktwo{model}.npz') as r, np.load(f'transfer{model}.npz') as t:
        direct = r['energies'][1]/t['d']
    np.testing.assert_allclose(frac, direct, atol=5e-11, rtol=0)
    fields = dict(equal_call_fraction=np.nanmean(share, axis=1),
                  zero_calls=(~positive).sum(1), min_call_fraction=np.nanmin(share, axis=1),
                  calls_below_half=(share < .5).sum(1), energy_concentration=total**2/(e**2).sum(1),
                  largest_call_share=e.max(1)/total, min_deleted=deleted.min(1),
                  max_deletion_shift=abs(deleted-frac[:, None]).max(1),
                  rank_one_fraction=one.sum(1)/total, shared_fraction=shared.sum(1)/total,
                  test_p2=p2, test_axis_residual=err)
    for key, bound in zip(COMPETITORS, upper):
        fields[key+'_bound'] = bound
        fields[key+'_margin'] = direct-bound
    return fields


def report(fields):
    """Combine by head, including each head once irrespective of energy."""
    for key in fields[0]:
        a = np.concatenate([model[key] for model in fields])
        print(key, 'median/min/max', *('%.10g' % x for x in (np.median(a), a.min(), a.max())))
        if key in ('zero_calls', 'calls_below_half'):
            print('count', a.sum())
        if key in ('rank_one_fraction', 'shared_fraction'):
            print('above half', (a > .5).sum())
        if key.endswith('_margin'):
            print('minimum at model, head', 1+a.argmin()//14, 1+a.argmin()%14)

"""Evaluate the smaller-vocabulary witnesses. Start at the centered token
states, in orthonormal coordinates on their span. Floors are one.
The derivative includes both LayerNorm factors after attention.
"""
import numpy as np
from scipy.linalg import svdvals
from scipy.special import softmax, expit


def signed(d):
    if d == 2:
        return np.eye(2)
    t = d // 2
    V = np.ones((t + 1, d))
    V[:-1] = 0
    V[:-1, :2 * t] = np.tile(np.eye(t), (1, 2))
    V[-1, t:2 * t] = -1
    return V / np.linalg.norm(V, axis=1)[:, None]


def rotate(v, pos):
    d = len(v)
    y = v.copy()
    z = v[:2 * (d // 2)].reshape(-1, 2) @ np.array([1.0, 1j])
    z *= np.exp(1j * pos * 10000.0 ** (-2 * np.arange(d // 2) / d))
    y[:2 * (d // 2)] = np.column_stack([z.real, z.imag]).ravel()
    return y


def experiment(d, full, tied, h=0.1):
    """Return singular value ratios after the complete attention and suffix maps."""
    # Use all d features at odd width or leave column zero empty.
    q = d if full else d - 1
    D = 2 * d if full else d
    if full:
        P = signed(d)
        r = np.arange(d)
        mask = (r[:, None] - r - 1) % d < len(P)
    else:
        block = signed(q)
        P = np.zeros((len(block) + 1, d))
        P[0, 0] = 1
        P[1:, 1:] = block
        mask = np.zeros((d, d), bool)
        mask[0, 1:] = True
        r = np.arange(q)
        mask[1:, 1:] = (r[:, None] - r) % q < len(P) - 1
    k = len(P)
    target = d * (d + 1) // 2 - 1
    assert (k - 1) * q < target <= k * q
    start = 2 + d - q  # Two probe rows in the nullspace of the earlier queries.
    header = [0] * start + list(range(1, q + 1))
    probes = [(i + 1) % (q + 1) for i in range(k)]
    assert len(set(probes)) == k and len(header) == d + 2
    eye = np.eye(d)
    X = np.zeros((q + 1, q))
    X[1:] = np.eye(q)
    A = np.zeros((q + 1, d))
    K = np.zeros_like(A)
    # Invert the rotary map at the probe or the first occurrence of a key.
    for j, tok in enumerate(probes):
        A[tok] = rotate(h * P[j], -len(header) - (j if tied else 0))
    for tok in range(1, q + 1):
        K[tok] = rotate(eye[tok - 1 if full else tok], 1 - start - tok)
    # Orthonormal symmetric basis, including the direction lost to centering.
    i, j = np.triu_indices(d)
    u = np.arange(len(i))
    L = np.zeros((len(i), d, d))
    L[u, i, j] = L[u, j, i] = np.where(i == j, 1, 1 / np.sqrt(2))
    LC = L - L.mean(2, keepdims=True)
    Y = []
    for step, tok in enumerate(probes):
        ids = header + (probes[:step + 1] if tied else [tok])
        Q = np.array([rotate(A[s], p) for p, s in enumerate(ids)])
        keys = np.array([rotate(K[s], p) for p, s in enumerate(ids)])
        np.testing.assert_allclose(Q[-1], h * P[step], rtol=0, atol=1e-14)
        B = Q.T @ Q
        # Nine centered normalizations, then the power map and softmax.
        x = B - B.mean(1, keepdims=True)
        f = np.sqrt(1 + 9 * (x * x).mean(1, keepdims=True))
        y = x / f + (1 if tied else mask)
        dy = (LC - 9 * x * (x * LC).mean(2, keepdims=True) / f ** 2) / f
        s = expit(y)
        if tied:
            G = np.where(mask, y * y * s + 1e-9, 1)
        else:
            # Exponent one and additive bias cancelling G at zero Gram.
            G = y * y * s - mask * expit(mask.astype(float))
        grad = dy * y * s * (2 + y * (1 - s)) * (mask if tied else 1)
        p = softmax(Q[-1] @ G @ keys.T / np.sqrt(d))
        v = X[ids]
        dh = Q[-1] @ grad @ keys.T @ (p[:, None] * (v - p @ v)) / np.sqrt(d)
        # Work in the centered embedding span for both suffix normalizations.
        r = X[tok] + p @ v
        f = np.sqrt(1 + 2 * (r @ r) / D)
        out = dh / f - 2 * np.outer(dh @ r, r) / (D * f ** 3)
        Y.append((out @ (X - X.mean(0)).T).T)
    sv = svdvals(np.vstack(Y))
    rank = np.count_nonzero(sv > sv[0] * 1e-10)
    assert rank == target
    return d, D, q + 1, k, int(tied), rank, sv[rank - 1] / sv[0], sv[rank] / sv[0]


def main():
    print("d width vocab calls tied rank last_retained/first next/first")
    for d in (3, 4, 5, 6, 7, 8, 15, 16, 31, 32, 63, 64):
        for full in ((True, False) if d % 2 else (False,)):
            for tied in (False, True):
                print(*experiment(d, full, tied), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()

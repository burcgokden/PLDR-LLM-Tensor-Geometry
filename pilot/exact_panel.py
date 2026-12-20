"""Recompute products of bounded integers. Only full matrix checks require a compiler."""
import ctypes
from functools import cache
from pathlib import Path
import subprocess
import tempfile

import numpy as np


@cache
def kernel():
    with tempfile.TemporaryDirectory() as scratch:
        lib = Path(scratch) / "products.so"
        subprocess.run(["g++", "-std=c++17", "-fopenmp", "-O3", "-fPIC", "-shared",
                        Path(__file__).with_name("panel_products.cpp"), "-o", lib], check=True)
        fn = ctypes.CDLL(str(lib)).panel_products
        fn.argtypes = [ctypes.c_size_t]*3 + [ctypes.c_void_p]*3
        fn.restype = None
        return fn


def products(x, y):
    """Compute x @ y.T. Use Python integers after one bounded signed dot product."""
    if (x.ndim != 2 or y.ndim != 2 or x.shape[1] != y.shape[1] or
            not 0 < x.shape[1] <= 4096 or any(
                z.dtype != np.int64 or z.size == 0 or z.min() < -(1 << 56)
                or z.max() > 1 << 56 for z in (x, y))):
        raise ValueError("Unsafe product dimensions, type or entry size")
    x, y = (np.require(z, requirements=["C", "ALIGNED"]) for z in (x, y))
    words = np.empty((len(x), len(y), 2), dtype=np.uint64)
    kernel()(len(x), len(y), x.shape[1], x.ctypes.data, y.ctypes.data, words.ctypes.data)
    lo = words[:, :, 0].astype(object)
    hi = words[:, :, 1].view(np.int64).astype(object)
    return lo + (hi << 64)


def rounded(x, shift):
    value = np.rint(np.ldexp(x, shift))
    if not np.isfinite(value).all() or np.max(np.abs(value)) > 1 << 56:
        raise ValueError("Invalid rounded matrix")
    return value.astype(np.int64)

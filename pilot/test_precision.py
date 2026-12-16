"""Small exact examples for the archived rank and scale checks."""
from fractions import Fraction as Q
import unittest

import numpy as np

from check_gains import check_gain
from check_ranks import (ROW_PRIME, centered_core, determinant_mod, invertible_by_columns,
                         minor, plane_projection)
from exact_fit import fit_within, integerize


class PrecisionTests(unittest.TestCase):
    def test_dyadic_sign_and_boundary(self):
        x = np.array([0.5, 0.])
        u = np.array([1, 0], dtype=object)
        self.assertFalse(fit_within(x, u, Q(1, 2)))
        self.assertTrue(fit_within(x, -u, Q(3, 5)))
        y = np.array([np.nextafter(0., 1.), -1.])
        X, b = integerize(y)
        self.assertEqual((X[0], X[1], b), (1, -2**1074, 2**1074))

    def test_swap_and_singular(self):
        x = np.array([[0, 2], [1, 3]], dtype=object)
        self.assertEqual(determinant_mod(x, 2), -pow(2, -1, ROW_PRIME) % ROW_PRIME)
        self.assertTrue(invertible_by_columns(x))
        x[1] = x[0]
        self.assertEqual(determinant_mod(x, 1), 0)
        self.assertFalse(invertible_by_columns(x))

    def test_plane_with_zero_column_sums(self):
        X = np.array([[1, 0, -1], [0, 1, -1], [-1, -1, 2]], dtype=object)
        for pair, L in [centered_core(2*X), plane_projection(X, 2*X)]:
            self.assertEqual(L.sum(), 0)
            self.assertNotEqual(minor(L, *pair), 0)
            np.testing.assert_array_equal(L, X*L[0, 0])

    def test_scale_boundary_and_inconsistent_sign(self):
        self.assertEqual(check_gain(Q(3), Q(2), Q(1), Q(2), Q(2)), (0, 0))
        self.assertEqual(check_gain(Q(3), Q(2), Q(0), Q(0), Q(2)), (0, 0))
        with self.assertRaises(AssertionError):
            check_gain(Q(3), Q(2), Q(1), Q(3), Q(1))
        with self.assertRaises(AssertionError):
            check_gain(Q(0), Q(0), Q(0), Q(0), Q(0))

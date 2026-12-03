#!/usr/bin/env python3
"""Check the exact GF(3) border right-inverse certificate in the paired NPZ file.
Requires numpy; no Lean kernel verification is claimed.
"""
from pathlib import Path
import numpy as np
path=Path(__file__).with_name('border_7_28_f3.npz')
with np.load(path) as data:
    A=data['A'];B=data['B'];pivots=data['pivots']
assert A.shape==(812,829)
assert B.shape==(829,812)
assert pivots.shape==(812,)
assert np.array_equal((A @ B) % 3, np.eye(812,dtype=np.int16))
print('OK: 812 x 829 GF(3) BORDER matrix, exact A B = I_812')

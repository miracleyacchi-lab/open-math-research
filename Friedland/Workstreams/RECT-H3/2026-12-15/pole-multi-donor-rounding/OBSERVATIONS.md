# 2026-12-15 observations (pole-multi-donor-rounding)

Run replay.py with Python 3 and NumPy. Exact arithmetic over F_1000003; no numerical assumption in PROOF.md. Executed local replay.py SHA256 8618570a41a9fa4e9696d0ffbf151121b307b7c758a661c82964a3e0c27a8117; Git blob 622427a0c24749fcb40db42111f3cf07a6cb8f26, verified by readback at ae8225ebec24b10fe9cb94bbcaa0f0643ac88b41.

actual grid 4x9 p=2 E=13 K=6 remainder=1 donors=2 receivers=1: 2/2
actual grid 4x9 p=2 E=13 K=6 remainder=1 donors=1 receivers=1: 1/1
actual grid 5x13 p=3 E=19 K=6 remainder=1 donors=3 receivers=1: 3/3
actual grid 5x13 p=3 E=19 K=6 remainder=1 donors=2 receivers=1: 2/2
actual grid 5x14 p=3 E=20 K=6 remainder=2 donors=3 receivers=2: 6/6
actual grid 5x14 p=3 E=20 K=6 remainder=2 donors=2 receivers=2: 4/4
actual grid 6x21 p=4 E=29 K=7 remainder=1 donors=4 receivers=1: 4/4
actual grid 6x21 p=4 E=29 K=7 remainder=1 donors=3 receivers=1: 3/3
actual grid 6x22 p=4 E=30 K=7 remainder=2 donors=2 receivers=1: 4/4
actual grid 6x22 p=4 E=30 K=7 remainder=2 donors=1 receivers=1: 2/2
actual grid 6x23 p=4 E=31 K=7 remainder=3 donors=4 receivers=3: 12/12
actual grid 6x23 p=4 E=31 K=7 remainder=3 donors=3 receivers=3: 9/9
actual grid 7x31 p=5 E=41 K=8 remainder=1 donors=5 receivers=1: 5/5
actual grid 7x31 p=5 E=41 K=8 remainder=1 donors=4 receivers=1: 4/4
actual grid 7x32 p=5 E=42 K=8 remainder=2 donors=5 receivers=2: 10/10
actual grid 7x32 p=5 E=42 K=8 remainder=2 donors=4 receivers=2: 8/8
actual grid 7x33 p=5 E=43 K=8 remainder=3 donors=5 receivers=3: 15/15
actual grid 7x33 p=5 E=43 K=8 remainder=3 donors=4 receivers=3: 12/12
actual grid 7x34 p=5 E=44 K=8 remainder=4 donors=5 receivers=4: 20/20
actual grid 7x34 p=5 E=44 K=8 remainder=4 donors=4 receivers=4: 16/16
actual grid 8x44 p=6 E=56 K=9 remainder=2 donors=3 receivers=1: 6/6
actual grid 8x44 p=6 E=56 K=9 remainder=2 donors=2 receivers=1: 4/4
actual grid 8x45 p=6 E=57 K=9 remainder=3 donors=2 receivers=1: 6/6
actual grid 8x45 p=6 E=57 K=9 remainder=3 donors=1 receivers=1: 3/3
global exact quotient 4x12x23: n=30, p=4, donors=7, private=14, shared=2, rank=414/414
global exact quotient 5x14x42: n=50, p=3, donors=8, private=32, shared=2, rank=840/840
global exact quotient 5x15x43: n=53, p=4, donors=10, private=30, shared=3, rank=946/946
global exact quotient 5x23x67: n=83, p=6, donors=16, private=48, shared=3, rank=2144/2144
global exact quotient 5x33x99: n=121, p=8, donors=22, private=66, shared=11, rank=4356/4356

B=50: compared=386114, old=93084, new=93528, added=444, perfect=17, by_p={2: 35, 3: 104, 4: 105, 5: 62, 6: 76, 8: 34, 9: 14, 10: 6, 12: 5, 14: 3}
B=100: compared=6233010, old=1142789, new=1146620, added=3831, perfect=74, by_p={2: 89, 3: 501, 4: 584, 5: 530, 6: 586, 7: 320, 8: 346, 9: 173, 10: 255, 12: 241, 14: 40, 15: 56, 16: 41, 18: 39, 20: 8, 21: 7, 22: 8, 24: 3, 26: 2, 28: 2}

Comparison only to previous direct donor and p=2 correction, restricted to n/2<c<n, p>=2. Not global novelty or proof percentage. No official submission, Lean, independent referee. Full H3 still open.

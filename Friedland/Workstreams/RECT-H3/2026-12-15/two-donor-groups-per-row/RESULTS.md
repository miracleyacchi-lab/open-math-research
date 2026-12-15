# Verification, 2026-12-15

Prime 1000003; deterministic numpy seed 20261215. No numerical assumption enters the general proof. The corrected local replay (including arithmetic comparison) ran successfully. The GitHub replay is a compact transcription of that implementation; compare it with the locally executed replay if byte-for-byte provenance is required.

## Local actual missing-grid factors

Each pair of rows below is a full-period test and a smaller partial-period test.

    grid 4x23 p=3 E=28 K=9 delta=1 donors=3 rows=2 receivers=1: 3/3
    grid 4x23 p=3 E=28 K=9 delta=1 donors=2 rows=1 receivers=1: 2/2
    grid 4x21 p=3 E=26 K=8 delta=2 donors=3 rows=2 receivers=2: 6/6
    grid 4x21 p=3 E=26 K=8 delta=2 donors=2 rows=1 receivers=2: 4/4
    grid 4x15 p=4 E=21 K=5 delta=1 donors=4 rows=2 receivers=1: 4/4
    grid 4x15 p=4 E=21 K=5 delta=1 donors=3 rows=2 receivers=1: 3/3
    grid 4x21 p=4 E=27 K=6 delta=3 donors=4 rows=2 receivers=3: 12/12
    grid 4x21 p=4 E=27 K=6 delta=3 donors=3 rows=2 receivers=3: 9/9
    grid 4x38 p=6 E=46 K=7 delta=4 donors=3 rows=2 receivers=2: 12/12
    grid 4x38 p=6 E=46 K=7 delta=4 donors=2 rows=1 receivers=2: 8/8
    grid 4x50 p=3 E=55 K=18 delta=1 donors=3 rows=2 receivers=1: 3/3
    grid 4x50 p=3 E=55 K=18 delta=1 donors=2 rows=1 receivers=1: 2/2
    grid 4x52 p=8 E=62 K=7 delta=6 donors=4 rows=2 receivers=3: 24/24
    grid 4x52 p=8 E=62 K=7 delta=6 donors=3 rows=2 receivers=3: 18/18
    grid 5x26 p=4 E=33 K=8 delta=1 donors=4 rows=2 receivers=1: 4/4
    grid 5x26 p=4 E=33 K=8 delta=1 donors=3 rows=2 receivers=1: 3/3
    grid 5x28 p=4 E=35 K=8 delta=3 donors=4 rows=2 receivers=3: 12/12
    grid 5x28 p=4 E=35 K=8 delta=3 donors=3 rows=2 receivers=3: 9/9
    grid 5x38 p=4 E=45 K=11 delta=1 donors=4 rows=2 receivers=1: 4/4
    grid 5x38 p=4 E=45 K=11 delta=1 donors=3 rows=2 receivers=1: 3/3
    grid 5x54 p=12 E=69 K=5 delta=9 donors=4 rows=2 receivers=3: 36/36
    grid 5x54 p=12 E=69 K=5 delta=9 donors=3 rows=2 receivers=3: 27/27
    grid 6x42 p=5 E=51 K=10 delta=1 donors=5 rows=3 receivers=1: 5/5
    grid 6x42 p=5 E=51 K=10 delta=1 donors=4 rows=2 receivers=1: 4/4
    grid 6x23 p=5 E=32 K=6 delta=2 donors=5 rows=3 receivers=2: 10/10
    grid 6x23 p=5 E=32 K=6 delta=2 donors=4 rows=2 receivers=2: 8/8
    grid 6x24 p=5 E=33 K=6 delta=3 donors=5 rows=3 receivers=3: 15/15
    grid 6x24 p=5 E=33 K=6 delta=3 donors=4 rows=2 receivers=3: 12/12
    grid 6x55 p=7 E=66 K=9 delta=3 donors=7 rows=4 receivers=3: 21/21
    grid 6x55 p=7 E=66 K=9 delta=3 donors=6 rows=3 receivers=3: 18/18
    grid 6x62 p=10 E=76 K=7 delta=6 donors=5 rows=3 receivers=3: 30/30
    grid 6x62 p=10 E=76 K=7 delta=6 donors=4 rows=2 receivers=3: 24/24

## Global actual generic-pair quotient

    global exact quotient 4x23x57: n=64, p=3, donors=7, shared=1, rank=1596/1596
    global exact quotient 4x38x92: n=106, p=6, donors=14, shared=8, rank=4232/4232
    global exact quotient 5x26x85: n=97, p=4, donors=12, shared=1, rank=2805/2805
    global exact quotient 4x24x52: n=64, p=6, donors=12, shared=4, rank=1664/1664
    global exact quotient 4x41x107: n=117, p=4, donors=10, shared=7, rank=5029/5029

## Conservative arithmetic comparison

    axes <= 50: extra=52, perfect=3, noncongruent=45
    axes <= 100: extra=300, perfect=21, noncongruent=264
    p histogram (100): {3:4,4:12,5:18,6:28,7:22,8:44,9:18,10:23,12:42,14:8,15:22,16:18,18:15,20:13,21:5,24:8}

Old benchmark optimizes whole-receiver grouping with at most a-2 donors, granting the full floor(md/p) capacity even outside its proved geometric domain. It is not a comparison against all earlier H3 methods. Initial inadmissible (4,24,3) regression parameter stopped at the precondition assertion; corrected list and integrated replay passed. No official submission, H2 change or independent referee.

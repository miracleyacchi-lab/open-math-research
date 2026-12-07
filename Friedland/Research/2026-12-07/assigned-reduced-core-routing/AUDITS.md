# Execution and reproduction record

2026-12-07 JST. Run in this directory with Python 3 and NumPy:
```sh
python -u scan.py
python -u routing.py
OPENBLAS_NUM_THREADS=1 python -u verify.py
OPENBLAS_NUM_THREADS=1 python -u verify_route.py
```
All four repository script blobs exactly matched executed local files on readback.
Exact local ZIP (conversation attachment friedland_reduced_core_audits_20261207.zip) SHA256 9cb6faf40556851eeffd381c92baebe13918329cd9064e30150300aa5cd1734f, 7652 bytes, CRC and all eight manifest hashes checked. ZIP not separately committed; readable source and this record are committed.

## Arithmetic
```
d4..80 below prior sufficient continuous tail {'all': 344112, 'full': 41521, 'pure': 5475, 'nonpure': 36046, 'highK': 41521, 'nonpure_highK': 36046}
first nonpure examples beyond K_old>d [(16, 38, 6, 1, 2, 1, 9), (16, 39, 6, 1, 2, 1, 9), (16, 40, 6, 1, 2, 1, 9), (18, 43, 7, 3, 2, 1, 12), (18, 44, 7, 3, 2, 1, 12), (18, 46, 7, 2, 2, 1, 11), (18, 47, 7, 2, 2, 1, 11), (18, 48, 7, 2, 2, 1, 11), (18, 49, 7, 2, 2, 1, 11), (18, 51, 7, 1, 2, 1, 10), (18, 52, 7, 1, 2, 1, 10), (18, 53, 7, 1, 2, 1, 10), (18, 54, 7, 1, 2, 1, 10), (20, 57, 8, 3, 2, 1, 13)]
1000 infinite-family arithmetic checks PASS
d4..60 {'total': 145482, 'previous_new': 18107, 'routing': 24376, 'union': 27210, 'extra': 9103}
first additional [(16, 32, (6, 3, 26, 1, 7, 4, 2, 0)), (16, 34, (6, 2, 28, 1, 6, 4, 2, 0)), (16, 35, (6, 2, 29, 1, 6, 4, 2, 1)), (16, 36, (6, 2, 30, 1, 6, 4, 2, 2)), (16, 37, (6, 1, 31, 1, 4, 4, 2, 1)), (20, 60, (8, 2, 52, 1, 6, 6, 2, 0)), (20, 61, (8, 2, 53, 1, 6, 6, 2, 1)), (20, 65, (8, 1, 57, 1, 4, 6, 2, 1)), (20, 66, (8, 1, 58, 1, 4, 6, 2, 2)), (22, 67, (9, 4, 58, 1, 10, 6, 4, 0)), (22, 68, (9, 4, 59, 1, 10, 6, 4, 1)), (22, 69, (9, 3, 60, 1, 8, 6, 4, 0)), (22, 70, (9, 3, 61, 1, 8, 6, 4, 1)), (22, 71, (9, 3, 62, 1, 8, 6, 4, 2)), (22, 72, (9, 3, 63, 1, 8, 6, 4, 3)), (22, 73, (9, 3, 64, 1, 8, 6, 2, 10))]
lowest width ratio m/a among extra []
```
Counts concern only the explicitly compared sufficient tests below the old continuous tail, not prior-literature novelty or global completion.

## Exact modular audits
```
LOCAL_RECTANGULAR 1009 322 retries 1
ACTUAL 1009 a,m,r 16 38 257 h,K,e 6 1 1 pure_remaining 48 head_rows 64 rank 48 retries 0 trial 0
ACTUAL 1009 a,m,r 18 43 327 h,K,e 7 3 1 pure_remaining 180 head_rows 216 rank 180 retries 0 trial 0
ACTUAL 1009 a,m,r 18 46 353 h,K,e 7 2 1 pure_remaining 144 head_rows 156 rank 144 retries 1 trial 0
ACTUAL 1009 a,m,r 18 52 406 h,K,e 7 1 1 pure_remaining 54 head_rows 90 rank 54 retries 0 trial 0
ACTUAL 1009 a,m,r 20 57 493 h,K,e 8 3 1 pure_remaining 240 head_rows 294 rank 240 retries 0 trial 0
ACTUAL 1009 a,m,r 30 82 1051 h,K,e 12 1 2 pure_remaining 90 head_rows 140 rank 90 retries 2 trial 0
LOCAL_RECTANGULAR 1013 322 retries 0
ACTUAL 1013 a,m,r 16 38 257 h,K,e 6 1 1 pure_remaining 48 head_rows 64 rank 48 retries 1 trial 0
ACTUAL 1013 a,m,r 18 43 327 h,K,e 7 3 1 pure_remaining 180 head_rows 216 rank 180 retries 1 trial 0
ACTUAL 1013 a,m,r 18 46 353 h,K,e 7 2 1 pure_remaining 144 head_rows 156 rank 144 retries 0 trial 0
ACTUAL 1013 a,m,r 18 52 406 h,K,e 7 1 1 pure_remaining 54 head_rows 90 rank 54 retries 0 trial 0
ACTUAL 1013 a,m,r 20 57 493 h,K,e 8 3 1 pure_remaining 240 head_rows 294 rank 240 retries 0 trial 0
ACTUAL 1013 a,m,r 30 82 1051 h,K,e 12 1 2 pure_remaining 90 head_rows 140 rank 90 retries 1 trial 0
ALL_REDUCED_CORE_PASS
ROUTE_ACTUAL 1009 a,m,r 16 32 211 h,K 6 3 pure_remaining 112 head_rank 112 all_rank 112 core_gain 0 retries 0 trial 0
ROUTE_ACTUAL 1009 a,m,r 16 34 226 h,K 6 2 pure_remaining 96 head_rank 96 all_rank 96 core_gain 0 retries 0 trial 0
ROUTE_ACTUAL 1009 a,m,r 16 35 234 h,K 6 2 pure_remaining 80 head_rank 80 all_rank 80 core_gain 0 retries 1 trial 0
ROUTE_ACTUAL 1009 a,m,r 16 37 249 h,K 6 1 pure_remaining 64 head_rank 62 all_rank 64 core_gain 2 retries 0 trial 0
ROUTE_ACTUAL 1009 a,m,r 20 60 522 h,K 8 2 pure_remaining 200 head_rank 200 all_rank 200 core_gain 0 retries 1 trial 0
ROUTE_ACTUAL 1009 a,m,r 22 73 707 h,K 9 3 pure_remaining 308 head_rank 308 all_rank 308 core_gain 0 retries 0 trial 0
ROUTE_ACTUAL 1013 a,m,r 16 32 211 h,K 6 3 pure_remaining 112 head_rank 112 all_rank 112 core_gain 0 retries 0 trial 0
ROUTE_ACTUAL 1013 a,m,r 16 34 226 h,K 6 2 pure_remaining 96 head_rank 96 all_rank 96 core_gain 0 retries 1 trial 0
ROUTE_ACTUAL 1013 a,m,r 16 35 234 h,K 6 2 pure_remaining 80 head_rank 80 all_rank 80 core_gain 0 retries 0 trial 0
ROUTE_ACTUAL 1013 a,m,r 16 37 249 h,K 6 1 pure_remaining 64 head_rank 62 all_rank 64 core_gain 2 retries 0 trial 0
ROUTE_ACTUAL 1013 a,m,r 20 60 522 h,K 8 2 pure_remaining 200 head_rank 200 all_rank 200 core_gain 0 retries 0 trial 0
ROUTE_ACTUAL 1013 a,m,r 22 73 707 h,K 9 3 pure_remaining 308 head_rank 308 all_rank 308 core_gain 0 retries 1 trial 0
ALL_ROUTING_ACTUAL_PASS
```
644 local conditions include trivial Q=0 controls. Actual full compressed ranks 24/24. No full dense original Jacobian. First scan timed out on quadratic family check; optimized and reran. Initial empty keep array indexing error fixed before complete modular rerun. No mathematical inference from those errors. Lean/lake unavailable; no official checker.

## Local SHA256 manifest
```
f9e3acf181f3a8e901f6266138468d61128bfd175e9beb14863029483ed2ed62  scan.py
4146afed4763138d936ca09485de07c237b6c783c9c01b15eee869e6df157b2a  scan.log
596a3fc31b331c424b53007439bac8dfe94f38e2bf5b39327fe68f82f7c526d1  routing.py
19d672e3996b6ec28b5e5bd8c6371a0eeabd1a6c7fca249571847b6e2aa1f05f  routing.log
273f712c0cc41fc6fd0c4486164b1ae2c74943826e915ab892191e55c8b790da  verify.py
e1dc53a8a38583615101d619c8bba0779d5c1970252b2c5e30bfb083d5bdb4b5  verify.log
20015c6e7709b8fe0c82c25014e3197f7b4a01d5672b753dd3e565d20b5121b8  verify_route.py
408bf67f1c5075c3410f59f1ebf27a3d5fc524fa1c1987da3ab3ae5a485c6b53  route_verify.log
```

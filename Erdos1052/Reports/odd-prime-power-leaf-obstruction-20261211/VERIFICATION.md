# Executed verification

Local C++17 independent full prime scans through 100000000:
```
g++ -O3 -std=c++17 orders.cpp -o orders
./orders 100000000 > candidates.txt
N=100000000 primes_1mod6=2880517 pure_and_t3=239728 dyadic=59761 size=26
g++ -O3 -std=c++17 orders_ind.cpp -o orders_ind
./orders_ind 100000000 > candidates_ind.txt
N=100000000 primes_1mod6=2880517 pure_and_t3=239728 dyadic=59761 size=26 Wieferich_after_dyadic=0
cmp candidates.txt candidates_ind.txt
MATCH
python mixed_check.py candidates.txt > mixed.log
python mixed_check.py candidates_ind.txt > mixed_ind.log
cmp mixed.log mixed_ind.log
first_layer_candidates 26 mixed_w_tests 122 survivors 0
PASS
python verify_extra.py
rank_branch 487 core 9 extras 6 caps [(2, 1499992646185818, True), (3, 1499994146178464, True), (4, 1499995646172611, True), (5, 1499997146168257, True), (6, 1499998646165403, True), (7, 1500000146164049, False), (8, 1500001646164195, False)]
rank_branch 1951 core 19 extras 8 caps [(2, 1499993630301589, True), (3, 1499995130295220, True), (4, 1499996630290350, True), (5, 1499998130286980, True), (6, 1499999630285111, True), (7, 1500001130284741, False), (8, 1500002630285871, False)]
local_prime_power_controls 70 order_lift 70 size_window 70
PASS
```

Two runs of verify_extra.py matched. The finite controls test valuation and order-lifting arithmetic, not actual H2 solutions. Full previous forced-core and source-free certificates were not rebuilt here. No Lean/Lake executable, no official checker or submission. Analytic mass theorem is a paper deduction using the cited unconditional gcd theorem, not a computation or new kernel result.

SHA256 of actual executed local source and output:
```
3b69eaedfd9d6fcb9277cd30f6ecdc2a0706f1a4a8f441f169543fd562b4bf16  orders.cpp
29afd56add793aa5aace91d230bf678dd7ddeca901a07ad89f298adfd52d17a7  orders_ind.cpp
4672098199b540e3df5c1df6297dc5dacee83a1b32e754f6732af246c58a0901  mixed_check.py
b86f456631e78761da09e0282443550011d4c238bbf61a8f632dd8dec4b56b2f  verify_extra.py
f201c6cc2451aef131f60d18bb570d35a0ed0650d830cbe6b8d1e381359825c4  candidates.txt
abc544dabe073952e19315ed12a8c1b168c39a3198756a083f2921cd4d5e1962  mixed.log
ec81caec6683b0c874a09ffcf3095ad9ff787437c9230506a77c6135d0cd08a6  extra.log
```

# Reproduction record

Executed locally, 2026-12-11 JST. Two identical output runs for each command:

```sh
g++ -O3 -std=c++17 screen.cpp -lgmpxx -lgmp -o /tmp/erdos-screen
/tmp/erdos-screen 3000 100000
g++ -O3 -std=c++17 screen_ind.cpp -lgmpxx -lgmp -o /tmp/erdos-screen-ind
/tmp/erdos-screen-ind 3000 100000
python3 charge_check.py
```

Outputs:
```
W=3000 B=100000 small=1208 candidates=292 odd_order2_reject=285 order5_reject=7 survivors=0
W=3000 B=100000 small=1208 candidates=292 order5_reject=292 survivors=0
linear_rows 2380 product_controls 850 prime_packet_controls 170 unequal_valuations 5
fixed_multiplier_Taylor_controls 578
synthetic_prime_power_lift_controls 180
exact_constant_checks PASS
PASS
```

Local executed SHA256:
```
855339c282c7bec3824e0a9e5a189e421b65682da931f40d3ef7cf6c8671926e  screen.cpp
a8a96168ad5740c18210de8ecd01de6cfa3c1ac4da869a0be0ebb3d9ee86ff03  screen_ind.cpp
9988ecbe54ed421d92121f6d7e39e14b82cf7bffce263c8dfb9ad595849433bb  charge_check.py
6dfeedb03f7a131fc4733304310efc38aad33b20a34dc3b920a0851dc608b38a  screen.log
c68ccab093848b7ee49bf6737f15dab79f8b1560e0a98b33c586666290b20c31  screen_ind.log
4106febd12581e88174841a979b7d5a7275fc00eb23fd5b575190eedaa62d3aa  charge_check.log
```

Explicit commands use W=3000, not the exploratory default W=10000 in the primary source. The W=10000 attempt timed out; no result at that cutoff. The screen uses exact necessary congruences and proper divisor rejection, no probabilistic-primality acceptance. Regression controls are not actual solutions. No Lean kernel, official checker, or official submission. See PROOF.md for full scope.

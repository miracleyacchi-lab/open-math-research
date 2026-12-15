# Replay and scope

Run from this directory:
```sh
python3 check-B1-allocation.py
node check-B1-example.js
node check-negative.js
python3 check-endpoints.py # SymPy
sha256sum -c SHA256SUMS
```
The first checks exact integer routing and the fixed-rank cost recurrence. The second checks one original H3 format using genuine radial/arm equations; the pair of finite-field runs each gives a valid characteristic-zero rank certificate. The third compares the actual dual matrix for the negative-transfer map to the predicted dimensions, including unequal donor sizes. None of these finite checks asserts more than the paper proofs.

```text
G7 masks and ranks, d<=12: 90112
9x12x13 t=4 PASS
All strict B1: arithmetic b<=180; explicit assignments and gates b<=60.
{'arithmetic': 68788, 'assignment': 2615, 'bridged': 656, 'partial_bridge': 381, 'perfect': 132, 'rounded_partial': 345, 'special': 1}
Assignment t range: 4 23
{
  modulus: 1009,
  seed: 1,
  a: 9,
  b: 12,
  c: 13,
  r: 44,
  rank: 1404,
  quotientRank: 832
}
{
  modulus: 1013,
  seed: 1,
  a: 9,
  b: 12,
  c: 13,
  r: 44,
  rank: 1404,
  quotientRank: 832
}
{"a":5,"b":5,"c":7,"s":1,"donors":[2],"more":[],"E":13,"C":2,"de":1,"kS":5,"actual":2,"expected":2}
{"a":5,"b":5,"c":8,"s":1,"donors":[2],"more":[],"E":12,"C":2,"de":2,"kS":4,"actual":0,"expected":0}
{"a":5,"b":7,"c":10,"s":1,"donors":[2],"more":[2],"E":17,"C":4,"de":1,"kS":7,"actual":2,"expected":2}
{"a":7,"b":9,"c":12,"s":2,"donors":[3],"more":[],"E":33,"C":6,"de":3,"kS":7,"actual":0,"expected":0}
{"a":5,"b":9,"c":13,"s":1,"donors":[2,2],"more":[],"E":21,"C":4,"de":2,"kS":9,"actual":3,"expected":3}
{"a":5,"b":9,"c":13,"s":1,"donors":[2,3],"more":[],"E":21,"C":8,"de":10,"kS":9,"actual":0,"expected":0}
{"a":5,"b":7,"c":12,"s":1,"donors":[2,2],"more":[],"E":15,"C":4,"de":6,"kS":5,"actual":0,"expected":0}
18*y**2*z**2 + 186*y**2*z + 492*y**2 + 21*y*z**3 + 371*y*z**2 + 2160*y*z + 4204*y + 15*z**3 + 227*z**2 + 1134*z + 1912
36*y**3*z + 216*y**3 + 54*y**2*z**2 + 666*y**2*z + 2088*y**2 + 18*y*z**3 + 345*y*z**2 + 2175*y*z + 4602*y + 15*z**3 + 227*z**2 + 1134*z + 1912
(k**2 - 27*k - 16)/3
```

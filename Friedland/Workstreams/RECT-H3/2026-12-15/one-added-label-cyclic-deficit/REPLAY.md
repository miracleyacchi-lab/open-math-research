# Replay (Python 3, NumPy for modular ranks)
```sh
python check.py
python literal.py
python marker.py
sha256sum -c SHA256SUMS
```
check.py exhausts a bounded arithmetic regression box (a even 6..52, b<=500, delta=1,2), and tests the infinite-family formulas at 80 argument pairs. It is NOT the proof of arbitrary dimensions.
literal.py reads literal.json with all explicit factors, verifies radial rank and the exact full quotient tangent rank modulo the prime 1009. Therefore each of its four actual tangent matrices has full characteristic-zero rank as well.
marker.py checks the exact extraction identity and actual completed divided-difference row, ranks of full-recipient specialized quotient tests, and 111 specified subsets across two last-partial cases. These are quotient specialization tests, NOT full original tensor certificates. The general Vandermonde proof in PROOF.md §3 covers all subset sizes and dimensions.
No Lean or independent external verification is claimed.

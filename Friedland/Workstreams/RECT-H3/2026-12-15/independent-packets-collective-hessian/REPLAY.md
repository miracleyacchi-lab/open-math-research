# Executed verification and ledger

Run the two Python scripts in this directory (NumPy required for replay.py). The proofs are independent of these computations.

Arithmetic scan, 4<=a<=25, a<=b<=50, all strict c:
~~~text
Counter({'all': 295020, 'g>=2': 118279, 'new_vs_single_hessian': 4169, 'g=2': 2092, 'g=3': 927, 'g=4': 493, 'g=5': 290, 'g=6': 194, 'g=7': 98, 'g=8': 61, 'g=9': 12, 'g=10': 2})
examples []
higher_g []
Counter({'old_k': 1019751, 'base_k': 997177, 'mix_k': 990982, 'all': 295020, 'mixed_applies': 22481, 'mixed_excludes_k_forms': 1739, 'nonzero_Y_full_vs_single': 1450, 'hessian_needed': 1354, 'g1': 1245, 'g2': 161, 'direct_square': 96, 'g3': 27, 'g4': 12, 'g5': 5})
~~~
GF(1009) replay:
~~~text
(5, 6, 7) mixed g,Y 1 7 m,r 12 14 subset quotient rank 108 / 108 full-specialized quotient rank 112 / 112
(6, 6, 10) mixed g,Y 1 8 m,r 18 18 subset quotient rank 180 / 180 full-specialized quotient rank None / 180
(7, 19, 24) mixed g,Y 2 18 m,r 66 67 subset quotient rank 1584 / 1584 full-specialized quotient rank None / 1584
(8, 8, 9) base g,Y 2 10 m,r 18 26 subset quotient rank 252 / 252 full-specialized quotient rank 342 / 342
(10, 10, 11) base g,Y 3 8 m,r 33 38 subset quotient rank 594 / 594 full-specialized quotient rank 682 / 682
(13, 16, 17) mixed g,Y 4 19 m,r 76 81 subset quotient rank 2052 / 2052 full-specialized quotient rank None / 2159
~~~
Local SHA256 values (not asserted to be verified by reading back remote files):
- packet_bound.py e5c8419264c32ed4468dc148b501360eef7c9f4e24b8738135b311c3714a6c02
- packet_bound.log 27178e6ae128f2051dc2e5b37f3601114cbc5c27f4992612c28f3219cb3c1404
- replay.py 6dd6ba2b442fa461d0a01d896fd900d818ec1a14453e60785bb921a44fb882f4
- replay.log e4ed3754d249632a735c1d883223e8c84ef3bfad4e905012767f9fb5c6b0d999

Ledger: M: uniform independent packet subset of gc labels for every allowed format, mixed enlargement under explicit sufficient arithmetic gates, conditional H3 closure from a reduced-support Hessian bound, exact common-Hessian projection. C: six GF(1009) selected-quotient checks plus local group/recipient checks; integer scan 295020 formats. O: unrestricted H3, general splitting of outgoing crosses, collective bound exploitation, archive-wide novelty, independent third-party audit, Lean, official checker/submission. No edits to H2 or shared ledger.

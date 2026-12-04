# Small-prime capacities in the previous 2,700-pair grid

The ordinary primes are all primes except 2 and 5. For each such prime r, count the valuation c_r from the two primary sources and one shifted factor p+1 for each distinct ordinary vertex. A direct source is a single supplier even if its valuation exceeds one. Write s_r for the number of distinct suppliers, and i_r for the total extra copies within each supplier. Thus c_r=s_r+i_r and, if c_r>0, its excess c_r−1 is (s_r−1)+i_r. Throughout the sample, threshold Q=31 includes exactly 3,7,11,13,17,19,23,29,31. The distinguished prime 5 has a different budget.

## Every measured input was already excluded on the five side

Each of the 18 numerically admissible five exponents between 41 and 100 has five-source-only supply to 3 at least 8, and at most 30. Each already supplies two copies after at most three levels of ordinary expansion. Depth zero means the primary factor itself. Thus all 2,700 previous numerical pairs had an ordinary collision, before adjoining the binary source. The 32 rows with B5≥e contain no support on which a collision-free ratio maximum can be measured. The 30/89 maximum describes the preceding numerical filters. [Explicit depths and counts](SMALL_SUPPLY_LOG.txt) · [Previous grid and qualifications](../joint-budgets-20261204/JOINT_GRID.md)

The five-only conclusion persists for **every** odd multiple of each of the 18 exponents, irrespective of a. For odd u, 5^e+1 divides 5^(eu)+1, so every root and every distinct descendant which supplied 3 still supplies it. The valuation of 3 at the primary source can only increase. The witnesses require finitely many primality certificates and divisibility checks. For example, 9547 divides 5^43+1, 11 divides 9547+1, and 3 divides 11+1. Together with 3 dividing 5^43+1 this covers the e=43 cone. All remaining witness paths are listed in [five_source_witnesses.json](five_source_witnesses.json); each terminal supplier is counted once regardless of shared initial segments. The path list minimizes the largest necessary root label, then the total path length; it may use more than three levels when smaller labels suffice.

## Distinct suppliers and repeated powers

Every one of the nine test primes receives multiple copies **from multiple distinct parent blocks in each of the 32 rows**. Thus all nine singleton sets are independently sufficient hitting sets. The sum of excess copies over the nine primes ranges from 122 to 204. The table gives minima and maxima over the 32 rows, separately in each column.

| r | c_r | s_r |
|---:|:---:|:---:|
| 3 | 59–130 | 48–84 |
| 7 | 15–42 | 12–38 |
| 11 | 10–25 | 8–23 |
| 13 | 5–17 | 5–15 |
| 17 | 2–12 | 2–12 |
| 19 | 5–13 | 5–13 |
| 23 | 2–10 | 2–10 |
| 29 | 2–7 | 2–7 |
| 31 | 2–8 | 2–8 |

At (978,46), c₃=109 comes from 78 parent blocks; the excess at small primes is 191 out of 220 total. At (1122,43), c₃=103 comes from 68 parent blocks; the small excess is 195 out of 238. [Per-prime valuations, suppliers, and extra powers for all 32 rows](small_collisions.csv)

## A ratio bound from only the small-prime supplies

Here a,e are arbitrary numerical H2 candidates. Suppose B₅≥e+t, t≥0, and at least one ordinary collision is certified. Let S be the known set of ordinary labels at most Q. In the finite computation every ordinary prime up to Q is present, so there is no implicit absence assumption. More generally, include any possible small label whose absence is unverified among the eligible unknown primes below. Take E_r≥1 certified lower bounds for c_r at r in S and put

$$
 D_S=\prod_{r\in S}r^{E_r-1},\quad
 F_S=\prod_{r\in S}(1+1/r),\quad
 H_S=\sum_{r\in S}v_2(r+1),\quad c=(1+2^{-a})(1+5^{-e})/2.
$$

Let P_j be the product of 1+1/p on the first j ordinary primes above Q (or among all eligible unknown primes), with P₀=1. Write d₂=a+1−B₂. By the [positive collision inequality](../joint-budgets-20261204/WEIGHT_CONE.md) and B₅≥e, one can start with d=0≤d₂. Given any integer d≤d₂, the dyadic charge from ordinary labels is exactly a−d₂, because v₂(5^e+1)=1 and 2^a+1 is odd. Therefore U outside S contains at most a−d−H_S labels. Their abundance product is at most P_{a−d−H_S}. The exact supply identity then proves the iteration
$$
 d_2\ \ge\ \max\!\left(d, \left\lceil\log_2\frac{5^t D_S}{c F_S P_{a-d-H_S}}\right\rceil\right).
$$
It stabilizes as a nondecreasing integer sequence bounded by d₂. Thus the budget bound can be computed before knowing the full ordinary support once the small charges are certified. A positive lower bound uses the actual amounts of the collisions; a fixed cap such as 170/301 is not proved uniformly for unknown numerical pairs.

With t=0, the largest resulting certified upper bound for B₂/(a+1) over the 32 rows is **170/301** using Q=31, compared with 655/759 using only Q=3. With t equal to the exact surplus B₅−e, the Q=31 maximum becomes **631/1123**. The observed maximum is 30/89. At (978,46) the Q=31 bounds are 511/979 and 46/89; at (1122,43) they are 629/1123 and 597/1123. All ceilings and prime products in the implementation are computed as exact rational and integer comparisons.

Run `python verify_small_supply.py` here. The script replays the certificate-backed source factors, recomputes all 32 rows, independently verifies the full factorization identity for each, compares the CSV and path witnesses to their checked-in values, and verifies all five known unitary perfect numbers against the exact valuations at every small prime. At the odd-e exact controls with 5 present and every ordinary prime singleton (60,87360), the residue constraint is checked with the required exception p=3: its p+1=4 gives even h+w, while all other ordinary p give odd h+w. The 90 control has a repeated ordinary 3 and lies outside this FiveSupport assumption. [Verifier](verify_small_supply.py)

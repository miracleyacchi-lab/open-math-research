# Erdős 1052: recovered pinned replay and strengthened conditional tail bound

Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. This work concerns the conditional 68-prime prefix S in the odd-e branch, not the whole target. The original H2 is open.

## Recovered inputs and old proof certificates

From the earlier conversation's `prefix_tree_20261130.zip` (SHA256 666afb26297d2f26bd6d12063fd66b6ea5e11d0724a123e65fa82baf13416466), recovered exactly the three pinned inputs:

- owner_chain.py: faf7dece1d23986b8820ac7dc1e2d2a60d01a9cac9383468945c796e98909285
- prior_result.json: 2fe21772c2df064e05ea1cac76a21909d795602ee8a52f2cd9eb31f592d68fc1
- owner_result.json: 94660766f1aa70078b6a92929f3262214665880cc5820731b873620b843b6a2d

`python owner_chain.py prior_result.json > replay_owner_result.json` and `cmp owner_result.json replay_owner_result.json` succeeded: 77→72. `python pinned_deep_tree.py > replay_deep_result.json` and `cmp deep_result.json replay_deep_result.json` succeeded (SHA256 6632e23ebdb367989ffef7a439866d2befbfa259ba0002d84d5a70bcb2fb8257). `python audit_closed.py` accepted three closed subtrees, 54 nodes, 51 edges, 35 internal, 19 terminal. Thus 72→69 is now reproducible from the original inputs. This is not an independent formal proof of the earlier numerical majorant. The earlier public-repository hash mismatch is not silently patched; the correct original bytes are in this bundle.

## New calculation

The old upper bound permits many composite integers as possible large smooth leaves or parents. If n>10000 is prime, it has no small prime divisor and satisfies b^(n-1)=1 mod n for b in {2,3,5,7,11}. Failure of any test is a rigorous compositeness certificate. Passing all tests is not a primality certificate. All retained pseudoprimes only enlarge the candidate set.

For an increasing chain of ordinary primes beginning at p, consecutive vertices satisfy q>=2p-1. The inequality

    ((p+1)/p)*((q+1)/(q-1)) <= (p+1)/(p-1)

follows by cross-multiplication, whose nonnegative difference is (p+1)(q-2p+1). It bounds an arbitrary finite remaining chain by V0(p)=(p+1)/(p-1). Under the 68-prefix assumptions, every next multiplier c<C=2498 is 2,5-smooth and has odd u+v. If c>=C, then its remaining-chain bound is at most Cp/(Cp-2). Hence recursively

    Vd(p)=(p+1)/p * max(1, Cp/(Cp-2), max_{c<C, admissible(cp-1)} V(d-1)(cp-1)).

The omitted small multipliers are composite by exact tests, and branches skipped when their unconditional telescoping bound is at most the current maximum are safe. The base case bounds the whole remainder; d is not a cap on actual chain length. Use min(old_path,Vd) and drop composite smooth tail candidates. Reuse the old tail remainder and packing proof; this is a conditional strengthening of the previous majorant, not a newly formalized global proof.

Depth 4: 562 retained tail entries become 154; 12,413 trial-divisor rejections and 2,276 Fermat-witness rejections across cached candidate tests, 1,498 retained. All 69 branch bounds strictly improve; no new branch closes. The nearest one (r=2906790499) still has upper bound >2 by about 2.3233e-11. Depth 8 also leaves 69. The global conditional upper cutoff for the first additional prime decreases from 3900969649 to 3121399999; at the latter cutoff the exact upper bound is <2 (approx 1.999999999732476). No new branch is removed by this change because the already surviving 69 candidates are all <=3121399999. Expansion to 5e12 for the two largest survivors gives 588 retained rows vs 340, but no further exclusion. The deeper recursive trial exhausted 1800 nodes without closing a new first-prime subtree; the traversal processed candidates in ascending order and consumed the budget on the first. Its path-depth variable changes to 12 during the search, so it mixes cached depth-4 and newer depth-12 majorants, both valid; it is not a homogeneous depth-4 benchmark. No completion claim.

## Reproduction

Run from this directory: `python owner_chain.py prior_result.json > replay_owner_result.json`; compare to owner_result.json. `python pinned_deep_tree.py > replay_deep_result.json`; compare to deep_result.json. `python audit_closed.py`; `python fermat_path.py 4`; `python fermat_path.py 8`; `python cutoff_replay.py`; optional `python fermat_expand.py 4` and `python fermat_deep.py 4`. All proof comparisons use integers or Fraction; float fields are reporting only. The two rational-algebra Lean candidates in Erdos1052FermatPath.lean contain no sorry or new axioms but Lean/lake and the pinned Mathlib are unavailable in this environment, so neither kernel acceptance nor axiom audit was performed. They do not formalize the full search. The manual research's phase6 remains separate. No authenticated Left to Solve API operation was performed.

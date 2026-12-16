# Arbitrary density denominator with a real remainder

Lean 4.33.1. Build WideChain32, WidePencil32 and WideDual32, then
WideAllTail32, WideContactCost32 and WideAllContact32. External project
imports: SplitRaw26, MidSpareCritical, WidePureTail31 and WideContact31.
All six modules compiled, audited with standard axioms only. The successful
WideDual32 and WideAllTail32/WideContactCost32 logs are excerpts through
the checked markers in multi-module runs. Later modules were corrected
and independently recompiled. Kernel replay logs are separate.

The proof has no table. On 3 × q × d, 0≤d≤q, use q diagonal Z labels
(−j,−j,1)⊗e_j and q−1 edge labels (−j,−j−1,1)⊗(e_j+e_{j+1}).
Use d Y labels (−i,1−i,1)⊗e_i and one shared last label
(−d,1−d,1)⊗(sum e_i). An annihilator collapses to a chain, one
possible coordinate i in each column. Their sum is supported at d
and is therefore zero. The proof applies this to the actual augmented
tangent matrix, with exact relabeling. Padding A and splitting C gives
NatRealized a q c 0 0 y p whenever q>0, a≥3, p+q+1=qa and (q+1)c≤qy.

Write E=ab−R, n=E−b and σ=(a+b+c−2)R−abc (slack32).
RectangularH3.Wide29.arbitrary_remainder proves SpanAt for Strict,
b<E≤2b, (a−2) ∣ n and (b mod n)(a−2+c) ≤ floor(b/n) σ.
It includes nonzero width remainders. The theorem all_exact_rays
in particular proves every Strict instance with a positive integer q
satisfying q(a−2) ∣ b and qE=(q+1)b. There is no q bound or coprimality
assumption. The converse and the remaining deficit layers are not claimed.

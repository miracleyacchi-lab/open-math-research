# Centered two-way packets: the lower flank below aspect four

**M+C.** In strict H3 let \(L=a+b-2,\ t=c-L,\ R=\lceil abc/(L+c)\rceil,\ E=ab-R\). Then
\[
 25\le a\le47,\qquad a\le b<4a,\qquad 5\le t\le L-6
\]
imply the actual critical rank and the usual bounded integer-grid conclusion. The new computation treats just the complement \(t^2+(a+3)t>2(a-7)L\) of the companion quadratic result. This is an exact finite complement, not an asymptotic inference.

Dependencies: HALL_WINDOW and NARROW_WINDOW for smaller \(t\), 2026-12-15/all-canonical-positive-budgets/PROOF.md at e4a9da0519249347ba7059daf27d2121e06b2634 for the canonical test, and the companion Split ladders §§1–4 with its full-pivot inputs for the packet construction. No anchor stripping, repeated rank or mixed incidence theorem is needed in the **new** complement.

## 1. One packet at each donor

Use HALL_WINDOW §1 notation \(M,K,d,S,e,N,X\) on the cyclic indices, where \(S_i=M_id_i\), and \(\sigma=\sum_i S_i-\sum_g X_g\). Require \(\min d_i>0,\ \min M_i\ge\max K_i\), and positive counts \(M_i,K_i,e_i\). Send from \(i\) to primary \(i+2\) and secondary \(i+3\). Choose \(y_i\) derivatives for the secondary, the remaining \(S_i-y_i\) for the primary. Check
\[
          0\le y_i\le S_i,\qquad
          S_i-y_i+y_{i-1}\ge X_{i+2}.                         \tag{1}
\]
Our search uses \(s_g=\lfloor(g+1)\sigma/a\rfloor-\lfloor g\sigma/a\rfloor\), the cyclic primitive \(U_i-U_{i-1}=S_i-X_{i+2}-s_{i+2}\), and the midpoint
\[
 y_i=U_i+\left\lfloor\frac{\min_j(S_j-U_j)-\min_j U_j}{2}\right\rfloor .
\]

For a single donor abbreviate \(M=M_i,d=d_i\). Use all \(M\) labels in one split packet: \(q\) tails and \(k=M-q\) core positions, with \(0\le q\le d,\ k\ge d+1\). Store a binary mask \(b_j\) of length \(M\), indexed from zero. Bits \(j=d,\ldots,k-1\) are zero. A one denotes a secondary token; a zero denotes a primary token. At core position \(j<k\) and at tail position \(j<q\) respectively, the **secondary** derivative counts are
\[
 \sum_{l<\min(j,d)} b_l+\max(d-j,0)b_j,
 \qquad
 \sum_{l<j} b_{k+l}+(d-j)b_{k+j} .                              \tag{2}
\]
Indeed the core takes the first \(d\) core positions other than the evaluation, giving the earlier tokens once each and the current token on all remaining positions. A tail takes all earlier tails, then the indicated independent core combinations. These are exactly the genuine joint limits in Split ladders §2. Denote the combined length-\(M\) list by \(z\); require \(\sum z=y_i\).

Reserve every label of this packet at each destination. The two load lists \(A_i,B_i\) are \(d+1-z,\ 1+z\), respectively, including each ordinary row once. At target \(g\), take \(A_{g-2},B_{g-3}\), require both lengths at most \(e_g\), pad to \(e_g\) with zeros and order the first increasingly, the second decreasingly. Require all paired sums at most \(K_g\). These are honest distinct within-packet slot placements, and the number of derivatives is exactly the left side of (1). Reverse cyclic conditioning in Split ladders §4 applies by \(\min M_i\ge\max K_i\); in particular it permits the core combinations without an artificial support penalty. This proves simultaneous rank on the raw variables, not solely a transportation balance. Reversing the full-pivot limits yields a nonzero maximal minor of the actual tangent matrix, hence the bounded integer witness by interpolation on \(\{0,\ldots,2abc\}\) and generic rank \(R\) by the dimension lower bound.

## 2. Exact realization

Run python3 centered.py (Python 3.10 or later, assertions enabled, standard library), compare with centered.log. For each \(25\le a\le47,\ a\le b<4a\) determine the exact largest quadratic shift by integer square root, checking both adjacent inequalities. Enumerate the remaining shifts through \(L-6\). Use the canonical criterion as in NARROW_WINDOW where available.

For all other shifts, try \(q=\min(d,M-d-1)\), decreasing by one if \(q=d-1\) and \(y_i\) is odd. The token weights of (2) are \(k+d-1-2j\) for \(0\le j<d\) and \(d+q-1-2j\) for \(0\le j<q\). When one receiver has \(K\le d\), the search sends the first core and first tail tokens to the other receiver to avoid a slot of size \(d+1\) on the tight side. Sort the remaining tokens by ascending (weight, bit index) and find a subset by exact bit-set shifts, backtracking only when omitting a token would be impossible. The search is not assumed always feasible: each result is independently decoded by (2), including support-mask restrictions, total deliveries and every actual paired slot sum. The memoization key includes both receiver dimensions and the requested delivery; it changes no test. All operations are integer.

Of 131,423 shifts in this explicit complement, 103,088 pass the canonical test and 28,335 pass the paired packet test. The latter include 998 with \(\max d_i\ge\min K_i\), **not** an additional 998 cases. The SHA256 in the log hashes the ASCII lines of \(a,b,t\) followed by all \(q:\text{mask}\) pairs in cyclic order, comma separated, LF terminated, for the paired sublist only. These certificates attest to exact scalar hypotheses of the construction above; they do not stand in for a missing geometric implication.

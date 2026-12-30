# One-axis nonuniform macro split at the minimal perfect denominator

30 December 2026 JST. Exact conditional strengthening of AOP-NonuniformOneAxis-MacroFixedRank-MultipleS-Root.md. Same pure evaluation quotient and actual common-open argument; no arbitrary remainder inference.

Use parent's notation: base one axis A split into h blocks g_j≥2 with Σg_j=A, remaining factor product N_rest, their projective dimension sum B≥2, S=A+B−1,N=A N_rest. Put s_j=g_j+B−1, p_j=g_j N_rest−s_j, q=A+h(B−1)=Σs_j, p=N−q. Define

    gamma = gcd(q,S),    D0=S/gamma,    M0=q/gamma,
    L = gamma/gcd(gamma,h−1).

For h=1 use gcd(gamma,0)=gamma, so L=1. Assume block dimensions g_j are all multiples of L and

    0≤r_j=(S−(h−1)g_j)/gamma≤p_j.              (C)

These r_j are integers: gamma|S, and gamma|(h−1)g_j precisely iff L|g_j. Under this conditional literal gate, the actual fixed-rank p secant has expected dimension for EVERY last dimension d multiple D0 (not only multiples S). In particular every actual perfect rank d solving pS=qd in this q lattice is proved under (C). If no positive integer perfect d exists, this last assertion is vacuous.

## Local exact capacity

At last block width D0, designate M0 active owners among the p actual radials. In macro cell j place p_j radials (independent pure basis for local eval quotient s_j) and r_j internal active owners. The other M0−r_j active owners arrive as single split-direction fibers of width g_j. Parent's accepted local theorem gives reduced rank

    min(s_j D0,(B−1)r_j+g_j M0).

Since s_j≥g_j, no compressed external dimensions. Direct calculation gives

    (B−1)(S−(h−1)g_j)+g_j q
      = (B−1)S + g_j (q−(h−1)(B−1))
      = (B−1)S+g_j S
      = S s_j.

Dividing gamma proves exact local equality at D0. Also Σr_j=(hS−(h−1)A)/gamma=q/gamma=M0. All local ranks therefore square/full, using the actual common opens in the macro parameter product. This is a physical full quotient rank qD0 with precisely M0 actual active owners, each S directions. As ever, smaller active M≤M0 inherit column independence by removing active designations, larger M≥M0 (M≤p) inherit row fullness by adding tangent labels. The capacity inequalities imply p≥M0.

For d=ell D0 split the actual last axis into ell blocks of this width. Allocate p active labels ≤M0 per block in the column sign p≤ell M0, or ≥M0 per block in row sign p≥ell M0; use integer capacities, and actual label permutations. Each separate block witness exists on the unrestricted actual base-radial parameter product, so common rank opens meet; no need a common special macro assignment between witnesses. Thus true rank p*d+min(qd,pS)=min(Nd,p(S+d)).

If pS=qd, dividing gamma gives pD0=M0 d. Since gcd(M0,D0)=1, M0|p and D0|d. Hence every integer perfect d is among the proved multiples; both adjacent rank signs coincide, then all ranks by subset/span extension. For nonperfect d multiples D0 only the fixed p and its appropriate monotonic side are proved.

## Explicit block-divisibility feasibility

Always L|A. Proof: gamma|(q−S)=(h−1)(B−1) implies L|B−1 by gcd cancellation; L|gamma|S then L|(S−(B−1))=A. Therefore a partition into multiples of L with g_j≥2 exists iff

    A/L ≥ h ceil(2/L).

Indeed choose integer numbers k_j≥ceil(2/L) summing A/L; can choose balanced floor/ceil values, then g_j=L k_j differ by at most L. This solves only the divisibility/size gate, not automatically capacities (C). A useful literal sufficient check on balanced blocks is

    (h−1) max g_j ≤ S,
    min_j [g_j(N_rest−1)−(B−1)] ≥ D0.

Then r≥0 and r≤D0≤p_j. These are wholly explicit dimension inequalities. For example if B≥A and the balanced multiple partition exists, the first inequality is automatic: max g_j < A/h+L except exact division (then ≤A/h); (h−1)L≤A−L and A/h≥L, so (h−1)max g_j < 2A−2L ≤ A+B−1, with h=1 trivial. The second still must be checked, but is easy for large remaining product.

No implication for d not multiple D0, or for an arbitrary q outside this one-axis lattice. The original arbitrary D floor/ceil criterion remains exact, with the noted hard low remainder rounding when many blocks have capacities just below integers.

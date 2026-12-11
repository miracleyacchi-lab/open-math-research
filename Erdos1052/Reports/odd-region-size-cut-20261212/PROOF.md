# Odd-region cut: component-size and rank bounds (2026-12-12)

Paper proof, elementary, no new official node closed. General unitary perfect numbers; both parities of e and all original H2 restrictions retained in specialization. Exact R3 parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and R2 blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 reread; PR #169273 merged 2026-12-05 (reduction only). Root R1 blob 10c01c7ff558c9e08596993653aaa0a764ad4189. Prior cut-incidence theorem: ../external-dyadic-cut-20261212-bb0dd032/PROOF.md. Prior single-odd-source rank charge bound: ../constant-loss-charge-rank-20261211/PROOF.md. These are credited, not reproved here. New focus: arbitrary odd-component cut and all component sizes, rather than leaf incidence. Targeted novelty audit, not exhaustive.

## Theorem

Let n be UPN, n=prod p^f_p. Then prod(p^f_p+1)=2n. It is even: if odd, the binary valuation forces exactly one component, and x+1=2x is impossible for x>1. Choose any nonempty subset A of the odd prime bases of n, with sorted components z_1<=...<=z_k (z=p^f_p). Put c[t,s]=v_t(s^f_s+1), B=prod_{t in A}t^(sum_{s outside A}c[t,s]), U=prod_{t odd outside A}t^(sum_{s in A}c[t,s]), Y=sum_{s in A}c[2,s]. B,U are coprime odd positive integers. Exact cancellation of internal valuations gives T=prod_i(1+1/z_i)=2^Y U/B in (1,2), because 2 is outside A. In particular k<=Y and 2^(k-1) U < B. Thus B>=3.

Write h_i=v2(z_i+1), F_j=prod_{i<=j}(1+1/z_i), D_j=B prod_{i<=j}((z_i+1)/2^h_i), C=B(k+1). For j<k, the numerator of T/F_j-1 after denominator B prod_{i<=j}(z_i+1) is strictly positive and divisible by 2^(sum_{i<=j}h_i), since Y=sum_i h_i. Hence T/F_j-1>=1/D_j. Set m=k-j and z=z_{j+1}. Sortedness gives T/F_j<=(1+1/z)^m. If z>m, the binomial expansion is bounded by the geometric series 1/(1-m/z), so z<=m(D_j+1); if z<=m this bound is immediate. At m=1 the exact remaining ratio gives z_k<=D_{k-1}.

D_{j+1}<=D_j(z+1)/2<=(m+1)D_j^2; hence by induction D_j<=C^(2^j)/(k+1). In particular
  z_{k-r+1} <= 2 C^(2^(k-r))   (1<=r<=k),
  z_k <= C^(2^(k-1))/(k+1),
  U prod_i z_i = D_k <= C^(2^k)/(k+1).
The last identity follows from T=2^Y U/B. Since 2^(k-1)<B/U,
  log2 z_k < (B/U) log2 C,
  log2 z_{k-r+1} < 1+2^(1-r)(B/U) log2 C.
For b=floor(log2 B), k<=b+1 and all components are <=(B(b+2))^(2^b). Thus bounded incoming product implies explicit finite possibilities for every component in the cut, independent of internal supply cycles, count of bases, exponents, or forest depth. A bounded net ratio B/U instead gives bounded k and polynomial-in-B size bounds.

## Hub cuts and original H2

Ordinary prime (exponent one) supply is unique, and odd ordinary edges strictly decrease from parent to child; the unique forest ownership by repeated odd hubs and 2 follows. Take A to be the entire union of chosen odd hub groups (hub itself plus its ordinary forest). Then B,U are exactly the aggregated incoming and outgoing odd products of the earlier cut-incidence paper. For any r components >=Z>2 in A, 
  log2 Z-1 < 2^(1-r)(B/U) log2 C.
Equivalently log2(B/U)>r-1+log2(log2 Z-1)-log2(log2 C). This is a simultaneous lower bound on net cut weight for large components, whether leaf, internal or hub. Any cut containing a diverging component must have B->infinity. This conclusion does not assume abundant leaves or absence of internal cycles.

In single-five H2 take A=5 group. B=5^X,U=1, X=c[5,2-group] includes direct binary source supply; Y here includes the direct dyadic supply from 5^e+1. Hence k=1+|D5|<=1+floor(X log2 5), and all its labels and 5^e are bounded explicitly as above at fixed X. Fixed-X finiteness of the five-side was already known (in particular prior rank-charge bound e<=X*2^(number of self-supplying ordinary vertices) is sharper); do not count it again. The new theorem applies also to any odd subset and multi-hub regions. In a bounded-X divergent-a family the unbounded leaf or internal-exception complexity required by merged bounded_complexity must occur on the binary side. This argument cannot bound the binary group: the even source removes the crucial positive 2-adic cost per component and the rational denominator changes. No bound on X, a, L or K in general. Both original R2 children, original H2 and full problem remain open in this work.

## Verification
Independent Python Fraction and BigInt cross-multiplication/bit-length checks agreed: {"cuts":2069,"hub_cuts":2,"prefixes":17351,"relaxed":3819,"upn":5}. Five known UPNs only, other tuples are relaxed rational-product controls, not UPNs. Python first run exceeded time because an unnecessary giant power was expanded; corrected by exact bit-length short circuit and rerun successfully. BigInt twice identical. No Lean/kernel/axiom/official checker execution, no submission or lease change. Targeted PR search returned other IDs, not proof of absence of competing work; live full tree/lease/notes not verified. Normal Git DNS failed, API storage-policy equivalent checks used for publication.

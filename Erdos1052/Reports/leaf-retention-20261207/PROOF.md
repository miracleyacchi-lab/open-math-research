# Square-scale loss, leaf persistence and retained own charge (2026-12-07)

Elementary paper proof; original H2 remains OPEN. Exact target unchanged (completion-audit-20261207/TARGET_H2.txt, b9ea54b770ec502f2dc5884bfa3e4178546b9985); initial ledger fe2947c2d4da7211c0996ea131c481ded0d39495. Targeted review, not all historical material.

1. E: (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod(p), distinct ordinary primes p outside {2,5}. Unique ordinary supply gives complete forests. For either source Q=beta^n+1 (beta=2 or 5, gamma=7-beta), row p+1=beta^h gamma^w J with immediate ordinary child product J, H(D)<=n. H(D2)=a-Y, W(D2)<=X; H(D5)=e-X, W(D5)=Y. Let A be strict ancestor own-charge sum of p. At source root r put M=Q/r,N=0; on edge p_i+1=m_i p_(i+1), m_i>=2, replace (M,N) by (M*m_i,N+M). Induction: Q=M p-N, 0<=N<M, beta^A divides M. Since h+A<=n, positive M+N+1=M(p+1)-beta^n is a multiple of beta^(h+A), bounded by 2M. Also beta^n>=M(p-1). Hence
   beta^(h+A)(p-1)<=2 beta^n,
   beta^A(p^2-1)<=2 beta^n gamma^w J.
These are finite inequalities without depth/leaf/transfer caps. Affine method related to prior near-half ancestor bounds, not claimed new in itself.

2. Arbitrary same-colour pair D,D': U=D minus D', E=F(U)-1 (F(S)=prod(1+1/p)). Intrinsic descendants give upward closure of U. Every p in U has E>=1/p, so B(p)=gamma^w J/beta^A satisfies E^2(1+2 beta^n B(p))>=1. At each minimal lost vertex the actual J is entirely a retained-child product. Lost leaf of local w<=T implies E>=1/sqrt(1+2 beta^n gamma^T), independent of transfer elsewhere.

3. For sequence n_j->infty, L_j=limsup_k(F(D_j minus D_k)-1), eps_j=beta^(n_j/2)L_j, assume eps_j->0 (AI). Any label in D_j absent infinitely often satisfies
   B(p)>=(eps_j^(-2)-beta^(-n_j))/2
if eps_j>0; zero eps means no such labels. For every fixed B0, all labels of sufficiently late D_j satisfying B<=B0 are eventually jointly retained. All pure leaves and leaves of bounded local cross charge persist even with unbounded total charge. At bounded X for binary (or bounded Y for five) this holds for every leaf; thin to nested leaf sets, eventually identical if leaf count bounded. No general nesting of full forests follows. Descendant cancellation J F(Desc(p))=beta^H_d gamma^W_d shows B=beta^(H_d-A) gamma^(w+W_d)/F(Desc(p)). Bounded total cross charge K therefore forces H_d-A->infty uniformly among nonpermanent p. All vertices with H_d-A bounded above persist.

4. Diagonal thinning on prime membership stabilizes each finite loss set, and cannot increase L_j. At late j all lost labels exceed sqrt(Q_j), so the prior antichain product bound <=Q_j forces U_j, when nonempty, to be exactly one ancestor path from its bottom p to one true root (not necessarily unary rows). Every child of p is retained. At bounded cross charge J tends to infinity along nonempty losses by section 3. Since H(U_j)=A+h(p), p-1>=p/2 and (1) yield beta^H(U_j)<=4 eps_j beta^(n_j/2). Consequently
   H(D_j intersect D_k)>=H(D_j)-n_j/2-log_beta(4 eps_j)
for all sufficiently late k and nonempty stabilized U_j. Empty loss retains all charge. For bounded X in binary, or bounded Y in five, at least n_j/2-o(n_j) old own charge persists. This is not a lower bound on the proportion of the later forest.

5. If odd binary a diverges at bounded X and AI, and B(p) is uniformly bounded at all nonempty stabilized loss bottoms, section 3 eliminates late losses. Thin recursively to a genuine inclusion chain and invoke prior odd-a direct-root-charge exclusion. Sufficient: bounded H_d-A at those bottoms, not a cap on leaf counts or depths. The unresolved AI odd branch must have unbounded descendant-minus-ancestor charge and retained child product. AI itself not proved. General bounded-X, even a, and unrestricted X remain open; no absolute A, no completion percentage increase. No official submission, role or lease changes.

Sources (same repository): approximate-overlap-20261206/PROOF.md blob 0842e235abbfbf181174d7ccf72300515b3e108d (AI, antichain); direct-root-charge-20261207/PROOF.md blob 652d9ceabfa8fdd846d8c893754ab13c0fa8bf72 (odd nested exclusion); completion-audit-20261207/TARGET_H2.txt. Public problem https://www.erdosproblems.com/1052. No claim of literature priority.

Verification: see verification.json. Two finite implementations (SymPy affine recurrence vs trial division and independent whole-source substitutions 0,1). Replays byte-identical and common local cases match. Local complete manuscript and executed scripts retained in artifact; this is the condensed proof. Local Lean unavailable (exit127). Two new auxiliary arithmetic candidates only; full forest argument not formalized. Pinned verifier import commit 80aeed8ef99dcf4205772b907245398f0435dd1d.

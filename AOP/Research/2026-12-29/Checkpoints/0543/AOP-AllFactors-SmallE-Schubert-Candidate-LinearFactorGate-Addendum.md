# Schubert incidence improvement of arbitrary-axis small-e one-source upper gate

Status mathematical addendum for independent audit to AOP-AllFactors-ArbitraryAxis-SmallE-OneSource-JointHessian-Degeneration.md (actual proof accepted). Replaces requirement A0 dimension tΔ and direct sum of t Hessian row planes by smaller A0 and generic Grassmann incidence. Exact geometry, normalized cross labels, actual Q0 span-map unchanged. Useful when core pure tangent gap g−k much larger than selected core factor dimension d.

Notation same: chosen axis q, residue j, l=q−j lows, q0=l+1 active source+low groups, Δ=e+1, base factor A dimd, m=S−d, genuine base pure independence through g. One-source upper requires q0 e≤L. Set r=l(Δ+1). Choose integers s,t such that
 s>r+Δ−1,
 t(s−r−Δ+1)>r(s−r).
Require actual geometry gates
 d≥l+t+s,
 m≥(t−1)Δ,
 g−k>l+max(s,(t−1)Δ),
 Δ≤d−1,
 q0 e≤L.
Then full upper transfer by one actual source as prior. E.g. s=2r+2Δ,t=2r+1 satisfy Schubert inequalities, d gate O(lΔ) (linear) instead of O(lΔ²), gap still O(lΔ²). No improvement if gap itself proportional d; useful if gap huge.

## 1. Generic tuple of smaller row planes avoids every simultaneous r-plane

In vector space of dim s, fix any r-plane U. Schubert condition a Δ-plane W meet U nontrivially has codim at least s−r−Δ+1>0 in Gr(Δ,s): choose a meeting line in U (dimension r−1), then Δ-planes containing given line dimension (Δ−1)(s−Δ), so difference from Δ(s−Δ) is s−r−Δ+1. For t generic independent Grassmann planes W_i, incidence with an r-plane U meeting all has dimension at most
 t dim Gr(Δ,s) − t(s−r−Δ+1)+r(s−r) < t dim Gr(Δ,s).
Projective Grassmann incidence proper; thus nonempty open tuples have NO such U. A subspace of smaller dimension≤r can be enlarged, so also avoided. This is standard dimension count over actual vector spaces; independence of these W_i will be established by explicit Grassmann construction, not assumed of geometric systems.

## 2. Genuine Q0 construction with eval W_i jointly generic (not direct)

Repeat prior §§2–3 limiting active distinguished degeneration, fix group g varying its A direction among t independent candidate a_i, choose A0 now dimension s disjoint from candidates and other l distinguished A vectors (d gate). Etest=A0⊗(v−v_g)⊗fixed other pure factors has dim s. Fixed F_g cross rows dimension l independent of candidate. Exact stationary after each fixed true tangent, using dimension l+s below gap, gives Etest image E in V0 disjoint each U_i and dim s. Pair difference ≥δ=(t−1)Δ uses fixed subsystem plus F_g with l+δ below gap, m≥δ. All actual same generic ordinary own tangent opens. Q0 annihilator of own ordinary tangents +E1+F_g +other ordinary simple labels dimension m+Δ, ACTUAL Grassmann dominant exactly prior (true pure k count, F_g small stationary, actual simple rank fill N+d−Δ−1≥N). 

Each U_i^⊥→E* surjective. Choose Δ forms in each; generic product choices give a GENERIC tuple of evaluation Δ-planes W_i in E* (individual surjective linear maps, rankΔ opens and Grassmann dominant independently in this abstract choice space). By §1 such tuple has no r-plane meeting all. Also for each fixed i, all (t−1)Δ chosen forms of other families restrict independently to U_i generically because each available restriction image dim≥δ, choose successively; finite opens on same irreducible choice space intersect generic evaluation tuple. Let H_i be selected spans. Their total Z=sum H_i is direct of dimension tΔ even if evaluations not direct: any relation among actual forms, restrict to U_i, all OTHER forms independent, so their coefficients zero, then own H_i basis independent. Also Z∩U_i^⊥=H_i exactly by same. Extend Z to Q0 dim m+Δ by adding m−(t−1)Δ generic dimensions avoiding each (U_i^⊥+Z)/Z (codim that exact count), so Q0∩U_i^⊥=H_i for all. Thus actual Grassmann plane Q0 with desired generic evaluation tuple exists; property no common r-plane is open, so true span-map dominant implies holds for generic actual ordinary other marks. No independent generic marginals assumption: we choose simultaneous original forms and actual dominant common Q0.

## 3. Same correlated comparison and transfer

All other group systems before adding g's varying cross row have dimension Δ+1 each. Their fixed Hessian row restrictions in A0* span a common U dimension ≤l(Δ+1)=r. Suppose generic collective full Hessian row rank defect, select group g whose own row space meets combined others nontrivially (finite generic rank conditions). Vary t candidate a_i on same other distinguished/ordinary data, generic defect holds each. Each candidate own Hessian restriction rankΔ, injective onto W_i, so nonzero full-row intersection yields W_i∩U nontrivial. Contradiction to actual generic tuple §1 (even if U smaller, enlarge to r). Therefore full q0Δ limiting row rank. Actual distinguished cross radials normalized, finite ε central A-fiber joint dominant, original generic central one-owner transfer l e, and other high groups true projected fill exactly prior. No change to actual original proof count, no extra generic assumption, no lower claim. 

Independent audit requested of improvement only; previous stronger-size-gate proof remains accepted. No Lean/global AOP.
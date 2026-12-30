# Cyclic padded windows: stronger exact signed-room terminal

Status mathematical proof candidate; extends AOP-LoneBinary-CoarsePaddedTwoPencil-SignedRoom-Terminal.md using accepted actual two-pencil no-spare class geometry (dual typed source separately pending audit). No exact uniform full-class marginal needed. Same format (2,d,b,c), d→∞,d=o(b), b≤c,c/b→fixed finiteρ≥1, actual adjacent mixed p, e+κ=S,H∼ρe,L∼ρκ, signed room R=Le−Hκ. Primal target K=e, N0=κ, require K≫d² and K=O(N0); dual K=κ,N0=e, analogous. Choose T∼δ_T d and integer n∼δ_n d tiny fixed ratios (T much smaller than n). Prove expected rank whenever
  |R|≥ H e/(T n) primal,
  |R|≥ L κ/(T n) dual.
This is factor n improvement over one padded test, order e²/d² or κ²/d². Perfect still requires other theorem. 

## 1. Actual physical schedule with overlapping padded windows

Total TN0 cells arranged in a cyclic type sequence 1,...,T repeated N0 times (each type exactly N0). Partition into J=floor(TN0/K) contiguous FULL groups of length K and remainder w=TN0−J K, 0≤w<K. J≥1 eventually K=O(N0),T→∞. If w=0 exact previous. Else a=K−w∈[1,K−1].

Within each full group, view positions cyclic mod K. Choose n windows of length a starting at s_i=floor(i K/n), i=0,...,n−1. Every individual cell belongs to floor(n a/K) or ceil(n a/K) of these windows: cell contained iff start in cyclic consecutive interval of a integers, and periodic s_i (s_{i+n}=s_i+K) counted in [u,u+a−1] iff integer i in interval [u n/K,(u+a)n/K) of length n a/K. Exact discrepancy ≤1. Refine full group into atomic consecutive CLASSES cut at all start and endpoint positions s_i and s_i+a modulo K (at most2n nonempty intervals; cutting cyclic at0 already start). Every window union of whole these classes. Largest interval length≤ceil(K/n) because start gaps ≤ceil(K/n). Type sequence contiguous gives each type count in class ≤ceil(ceil(K/n)/T)≤K/(nT)+2. Same boundary pattern every group -> assign its atomic classes to fixed ≤2n physical source slots, one per class distinct. Across groups reuse physical slots, different class data/actual B cells; for each type per physical slot total rows≤J(K/(nT)+2)≤N0/n+2 T N0/K. Remainder separately split into ≤m_R=Θ(d) intervals nearly equal length and assign distinct source slots disjoint from all full-group slots; each type per slot ≤w/(m_R T)+2. Each test exactly K cells: one full group alone, OR whole remainder plus one cyclic window from a full group. Distinct physical slots per test, same class tag/pair formulas reused every time, actual class membership fixed.

Number actual two-variant tests 2J(1+n)=O(T n N0/K)=o(b) by K≫d². Max physical slot count≤2n+m_R small d fraction by choose ratios. Type B palette disjoint; within slot every type-cell gets unique B col, reuse across slots. Total C≤O(T N0/n+T² N0/K+T) small b fraction by T/n tiny, K≫d². Largest class per-type row nrow≤O(K/(T n)+1) (remainder too with m_R~n). Chosen source subset per type G∼ηρK/T, so G/nrow→∞ because n→∞,K/T→∞. Accepted linear-growth two-pencil rank lemma applies. Actual bank labels/extras and selected source owner count fit no-spare primal or typed dual source just as earlier; tested other side nodes o(b), selected source subset η fraction small, all true rank opens unchanged. No artificial extra labels or conormal directions despite many windows; each atomic class fixed tag data reused.

## 2. Exact rank and deficit averaging (no probabilistic hypothesis)

Fix integer r<K, rank threshold of every actual test. For a given variant v=1 or2, each class/type actual matrix rank nonnegative≤its row count. Define rank sums s_i for full group i, s_R for remainder, and s_P for any cyclic window. Combined physical eval ranks additive => s_i≤r, s_R≤min(w,r), s_R+s_P≤r for each padded window. All ranks are class-block sums, not assumed independent. The same constraints hold separately both variants.

First prove TOTAL rank sum≤(J+w/K)r+r/n. Set α=a/K−1/n. If α≤0, one padded bound s_total≤Jr+min(w,r), excess≤(a/K)r≤r/n (since min(w,r)−wr/K ≤r(1−w/K)). If α>0, cyclic window minimum coverage≥n α on every atomic class, so summing its rank contributions over all n windows gives n α s_i≤n(r−s_R), hence s_i≤(r−s_R)/α. Let t=(1−α)r=(w/K+1/n)r. If s_R≤t, sum≤Jr+t. If s_R>t, each s_i≤r−(s_R−t)/α; total ≤Jr+s_R−(J/α)(s_R−t)≤Jr+t since J≥1>α. Exact.

Second prove same total rank sum≤(J+w/K)r+(K−r)/n. Let z=K−r>0 and deficits d_i=K−s_i≥z, d_R=w−s_R≥0, d_P=a−s_P≥z−d_R. Deficits additive on atom classes (row counts minus ranks). Cyclic window max coverage≤n(a/K+1/n)=nβ, so nβ d_i≥sum d_P≥n(z−d_R), d_i≥(z−d_R)/β. Let t'=(w/K−1/n)z=(1−β)z. If d_R≥t', sum deficits≥Jz+t'. If d_R<t', then t'>0 implies β<1, and every d_i≥z+(t'−d_R)/β, sum≥Jz+d_R+(J/β)(t'−d_R)≥Jz+t'. Thus total rank≤(J K+w)−[(J+w/K)z−z/n]=(J+w/K)r+z/n. All integer discrepancy already included. Combined excess ≤min(r,K−r)/n.

Apply accepted two-pencil dimension bound to disjoint atom class/type variable blocks: each dim≤G avg(rank variant1,variant2). For fixed finite rank strata whole selected source cone dim≤G [(J+w/K)r+min(r,K−r)/n] = M' N0 r/K +(M'/T) min(r,K−r)/n, M'=TG exact selected source count. Projective semicontinuity on actual true rank charts and algebraic Shearer across source subsets gives FULL source image dim≤M_full N0 r/K+(M_full/(T n)) min(r,K−r), with actual M_full=H or L. 

## 3. Signed room absorption

Primal derivative lower u+Lr, upper Hκr/e plus error H/(T n) min(r,e−r). If R≥0 difference before error u+Rr/e, if R≤0 difference v+(-R)(1−r/e). Stated |R|≥H e/(T n) absorbs exact error, strict u/v>0. Dual derivative lower v+Hr, upper Le r/κ plus L/(T n) min(r,κ−r); R≤0 gives v+(-R)r/κ, R≥0 gives u+R(1−r/κ), stated condition absorbs. True rank maximal -> actual Schur original expected. No equality of uniform weights or arbitrary rank expansion needed. 

## 4. Exact tiny-low arithmetic corollaries in ultraslow regime

For any actual mixed, C0=2d(d−1), j=e+H=(2d−k)S−kc−C0; this follows from e+H=2db−k(S+c), b=S−d+1. Signed room R=ce−HS. Define integer ℓ=(2d−k)e−kH. Then literal
  ℓ S=e(e+H+C0)+kR.
Proof multiply ℓS=(2d−k)eS−kHS=e[(2d−k)S−kc]+kR=e(e+H+C0)+kR.

Tiny-low e=o(b), e≫d² and e²+ed²=o(b). Then F=e(e+H+C0)=o(S), H∼ρe. For R≥0, ℓ≥1 so R≥(S−F)/k≫H e/(T n). For R<0, ℓ cannot≥1 (F+kR<F<S), so ℓ≤0. If ℓ≤−1, |R|≥(S+F)/k≫threshold. If ℓ=0, |R|=F/k, ratio to threshold F T n/(k H e)≥T n/k→∞ (T,n∼δd,k~αd). Thus ALL literal adjacent mixed states in this scope closed, even arbitrary ultraslow d/log b. For e=O(d²) accepted previous no-spare tiny-low handles regardless b (e=o(d³)); combine subsequences to conclude tiny-low e=o(b), e²+ed²=o(b) all. This excludes need exact arithmetic when b≫e²+ed². No perfect states in this ultra gap (ℓS=F impossible 0<F<S).

Additional PERFECT result beyond F=o(b): if R=0 then ℓ=F/S positive integer, e|ℓS and hence e|ℓκ. If e≫d and ℓ≤δ_T d with tiny δ_T as exact primal two-pencil divisibility, choose T multiple of ℓ in [δ_T d/2,δ_T d+O(1)] (if ℓ>δ_T d/2 use ℓ), ensuring T~small d and e|Tκ. Actual no-spare exact-divisibility theorem applies with e=O(κ), true κ large, so perfect rank closed. This includes e² up to sufficiently small proportional d b (F≤δ_T d S), no matter ultraslow growth. If e=O(d²) previous proofs already. Near-perfect R nonzero small not implied; congruence e divides ℓκ−kR exact but oriented remainder may not help. 

All new conclusions conditional independent audit of actual cyclic rank bound and arithmetic; no global AOP or Lean.
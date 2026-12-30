# d=0 grouped literal: exact boundary-color Hall, replacing conservative greedy pair-separation cycles

30 December 2026. New arithmetic/geometry strengthening of accepted AOP-2-A2-ConstantD0-Literal-GroupedBaseAndDisjointResidualRepair.md §§2-4. Same true moment kernel, actual high scalar row constraints, disjoint residual supports, actual generic high rows and spare coefficients, no additional rank model. Reduces finite width gates of A=2 compact and absolute-positive half sectors; no numeric global B_a accepted.

## 1. Same exact base schedule and residual counts

Use source notation s=n+1, t>P ordinary full donors, one possible active donor, effective dimensions D_j,e', total D' with appropriate sign. h_used=ceil(D'/(sP)) (true floor row-full h_used=h). Choose G>=3 from EXACT source inequalities
 s(PG-P-3)/t -1-2s >=0,   s PG/t+1+2s<=sG.
Set h0=h_used-G base groups and a0=max(0,floor(e'/s)-2) active-containing base groups, h0-a0 ordinary-only. Ordinary-only groups select P consecutive ordinary donors rotating cyclically on t labels; active groups select active plus P-1 rotating ordinary donors. Remainder incidences same source (difference <=2). Thus each ordinary residual r_j=D_j-s b_j in [0,sG], active r_A=e'-s a0 <3s<=sG. Crucially TOTAL residual dim Rtot=D'-sP h0<=GsP from h_used definition; row-full equality. Choose disjoint coordinate supports S_j of those dims, exactly source; enough E>=Rtot.

## 2. Actual boundary-coordinate Hall for each base donor

For every physical base target H, actual high X_{H,p} annihilates all residual supports S_j for selected donors; J spans selected scalar donor outputs as source, no independently movable rows per donor. Fix ONE ordinary donor j for its local nonempty rank witness. Its boundary coordinate requests in W_j/S_j lie in disjoint residual supports S_k, k!=j, with at most sG requests per color k. It needs rows in assigned groups containing j and excluding k. There are ordinary-only complete cycles of t rotations. Within each cycle, exactly P groups contain j. Each such group excludes t-P OTHER ordinary donors and the active donor, i.e. at most C0=t-P+1 boundary colors. Every other ordinary k is excluded in at least one group containing j: the cyclic intervals of P starts containing j and k are distinct, because a proper nonempty consecutive interval on a cyclic t-set has a unique first element whose predecessor lies outside. The active color is excluded in every ordinary-only group.

For any subset X of boundary colors, each color appears as excluded in at least one j-containing group per full ordinary cycle, and any one such group can exclude at most C0 colors. Thus at least |X|/C0 DISTINCT groups contain j and exclude some member of X. Each group has s actual labels, all eligible for the matching. Use
       M = G*C0 = G*(t-P+1)
complete ordinary-only cycles. For any subset of boundary COORDINATE requests with color set X, its size <=sG|X|, and union of eligible actual rows across those cycles >= s M |X|/C0 = sG|X|. Hall exactly gives a distinct actual row to every boundary coordinate request. We do NOT require that a particular row be separately adjustable per donor: this is a witness for one donor's rank-open on the same common product of allowable row coordinate spaces. All remaining assigned rows fill unrestricted bulk coordinates exactly since s b_j=D_j-r_j. Intersect all these genuine local nonempty opens, like source. This replaces the old greedy requirement of Rbound+1 cycles.

For active donor A, complete active-containing cycles have all t groups containing A, each excludes exactly t-(P-1)=C0 ordinary colors, and excludes every particular ordinary k at least once. Identical Hall proof using M cycles handles its boundary coordinate requests (if a0>=tM). If a0<tM, choose actual active W_A base complement entirely outside ALL disjoint residual supports, which is possible as s a0<s tM and E>=Rtot+s tM. Then active needs no boundary matching. This choice does not restrict other donor local witnesses (their coordinates can include any actual S_A; ordinary-only cycles always exclude active).
The genuine residual Hall and generic actual X rank lift of source §4 unchanged, for both signs.

## 3. Exact sufficient finite gates

Let Creq_new=tM=tG(t-P+1). Impose
  E>=GsP + s*Creq_new,
  h_used-G >= Creq_new,
  (t-P)E/(sP)-G >= Creq_new.
If e'=0 then a0=0, ordinary-only count h_used-G>=Creq_new. If e'>0, ordinary effective dimensions are all E (source row/column sign allocation), h_used>=tE/(sP), a0<=E/s. Hence h_used-G-a0>=(t-P)E/(sP)-G>=Creq_new. Thus schedule possible with M entire ordinary-only cycles, and either enough active cycles or small-active bulk. E bound gives disjoint residual supports and small-active complement. These suffice for the exact prior source construction. In true floor compiler h_used=h. All comparisons can be safely strict rationals normalized by b in interval code. No inference for t<=P or different multiplicity branch.

Old conservative finite compiler used Rbound=(t+1)sG and Creq=t(Rbound+1)+t, plus E>=Rbound+sCreq, h-G>=Creq, E/(sP)-G>=Creq. New bound uses true residual total<=GsP, factor t-P in ordinary count, and boundary Hall rather than greedy global slot capacities. This materially reduces sufficient width at fixed t,P,s without assuming any random generic row matrices. No changes to raw moment relation, low chunks, actual polynomial/cyclic geometry or prior upper proof.

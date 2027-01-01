# Saturated physical packets with tight actual row dimension: target GRAPHS and literal output-rounding slack

Immutable new local construction consuming rational packet base SHA256 `579764b2e2352938197821f108107aabd94dc50b5d80dc0c5df0682cf1ff4d6e`, actual private-source batch and compressed test-coordinate philosophy, but NOT requiring a dummy padding row or disjoint target row reserve. This is a different graph realization: sharp a=2m+1 allowed for one donor, exact arithmetic output-rounding guards instead of dummy elimination. Independent review required. Global packets only via actual CP1546 Euclid/sign consumer with each used geometry check. No general AOP or Lean.

## 1. Exact new local sufficient guards (both signs separately)

Keep literal saturated root n, dimensions a<=b<=c, G=a+b−2,H=ab−n=mG+e,0<e<G,m>=2, B=n−mc,q=c−B, s=m+1,k_s=s(s−1),kappa=G−e>k_s,D=kappa−k_s. True high slot kernel dimension kappa and low cycle residual target e as actual previous construction. Choose r>=1 genuine distinct high groups and t>=1 low targets pairwise nonadjacent in actual low first cycle (thus t distinct low pred groups outside selected t low targets). Fix d>=1 with 2d<=s. Define actual source output columns as before: r*s source columns, shared ceil(D/d) columns with d_v labels (1<=d_v<=d, total D), C_out=r*s+ceil(D/d); per-col candidate output count g_v=m on source cols and g_v=r*d_v on shared cols. The sum is r*kappa. Unlike earlier rowgraph/dummy proof NO restriction r*d<=m; actual U_total dimension in true guard handles possibly larger g_v.

Require

```
a >= (s−d)+r*d + m,
b >= C_out + 2(m+t−1),
```

and one of the following true sign/rounding conditions, where h_v chosen as specified, h_sum=Σ h_v:

**Lower**: h_v=ceil(g_v/t); require (t−1)h_v<=m every col and h_sum<=e. Thus r*kappa<=t e; all r*kappa physical source directions will be independent. (One may use larger h_v<=g_v with same total/inequality, but not needed.)

**Upper**: choose integers 0<=h_v<=floor(g_v/t), (t−1)h_v<=m, Σ h_v=e. Equivalent for t>=2 to Σ min(floor(g_v/t),floor(m/(t−1)))>=e by integer allocation; t=1 equivalent Σg_v>=e. Thus t e<=r*kappa; all t e target directions filled.

In either case require exact remaining-label budget

```
N_nonout = n−2tm−C_out*(a−m)+h_sum >=0.
```

Then actual secondary physical packet rank min(r*kappa,t e) with correct sign. In particular for **t=1** no rounding losses or extra row width; one donor r=1 allowed a=2m+1 with true arbitrary e/κ min rank and literal b/N_nonout guards. For t>1 rounding slack is real, not full previous divisibility-free arbitrary packet theorem. These variants complementary.

## 2. Actual source fixed marks and common target graph rows

Use earlier actual eigendirection construction with L dim s−d, private distinct E_i dim d, U_i=L⊕E_i dim s, U_total=L⊕ΣE_i dim (s−d)+rd. Actual source row operator simple spectrum with all eigenvectors outside L and projection D_i W→E_i iso for common W⊂L dim d; actual owner eigendirs and distinct source columns. Shared D original radial labels in ceil(D/d) extra output cols grouped d_v lines in W, all actual. Raw source ordered overlaps k_s and shared relation D actual candidate basis, same physical owner rates into every selected target. On each output col fixed radial span F_v (dim f_v=1 or d_v), actual output representatives O_v independent modulo F_v, g_v=m or r*d_v. All reside in U_total, hence F_v⊕O_v dimension f_v+g_v<=dim U_total (for shared cols (r+1)d_v<=s−d+rd since 2d<=s; for raw cols f+g=s). No padding/dummy p.

Choose actual A0 of dimension m complementary to U_total (allow extra row complement if a larger), by a guard. Let ALL target row spaces be m-planes

```
A_j = { x+L_j x : x∈A0 },   L_j : A0 → U_total.
```

Variables L_j separately arbitrary actual linear maps; generic pair differences L_i−L_j injective (nonempty open since dim U_total>=s>m). Thus every target graph disjoint from U_total and all other target graphs. Choose predecessor common row graph P0={x+M0 x:x∈A0} with generic M0, all M0−L_j injective, so P0 disjoint all target row spaces. Every graph projects isomorphically to A0 along U_total; in particular injective modulo every source U_i. All graph choices made on one irreducible affine linear parameter product. No requirement that whole collection of graphs sum direct (may greatly overlap collectively). Generic relative ranks in §3 below impose additional finite nonempty opens on same product.

## 3. Common actual per-column pure row completion by graph restriction

On each output col v, choose for each target j a subset V_{j,v} of h_v actual output basis coordinates. Lower require union over targets is ALL g_v coords (possible t h_v>=g_v,h_v<=g_v; first distribute distinct all coords with each <=h_v, then fill remaining slots with unused-in-that-target duplicates). Upper choose disjoint h_v coordinate sets for all targets, possible t h_v<=g_v. For each target j, prescribe h_v forms ℓ_{j,v,l}^U on U_total as coordinate dual restrictions to its selected basis outputs, zero on all other O_v directions and F_v, and complement arbitrary zero. Independent h_v forms. Extend to full A0+U_total by

```
ℓ_{j,v,l}(x+u) = ℓ^U_{j,v,l}(u−L_j x)
```

and zero extra complement. These are actual linear forms annihilating actual A_j, F_v. On another target graph A_i their restriction is exactly ℓ_j^U ∘ (L_i−L_j). For each fixed i and output col, the OTHER (t−1)h_v forms restrict independently on A_i at generic actual graph maps: fix L_i, each map ℓ_j^U:U_total→C^{h_v} onto, hence by arbitrary variation of L_j choose any desired h_v rows on A0, independent across j≠i, so stacked rank (t−1)h_v attainable by hypothesis. This gives a nonempty open for this i,col condition in total common L variables. Finite intersections (also pair differences and M0 differences) nonempty on irreducible product. For h_v=0 vacuous. Then all t*h_v forms together independent on A: any relation restrict to A_i kills its own h_v and independence of other forms forces all other coefficients zero; own independent by their U restriction. For t=1 use own independence only.

Let U_v common kernel of all these forms on A. It contains F_v; dim a−t h_v, and intersection with A_i dimension m−(t−1)h_v by true restriction test. Since F_v⊂U_total disjoint A_i, 

```
 dim image(U_v in A/(A_i+F_v))
   = a−t h_v−(m−(t−1)h_v+f_v)
   = a−m−f_v−h_v.
```

Exactly kernel of target i's h_v independent test forms on that actual quotient. Choose that many actual row vectors in U_v with independent projected images for each target simultaneously: each condition a nonempty rank-open on common independent row variables (U_v linear). Use these rows times this fixed actual output column, as genuine remaining original pure radial labels. All true output-col quotients now have h_v dimensions, exactly evaluations of the prescribed selected output coords. Pred and target column tangent/rectangle absent on output cols. Total output labels N_out=C_out*(a−m)−rs−D−h_sum. Lower combined coordinate map has every one of r*kappa genuine output basis directions appearing as a coordinate test at least once, never mixed with another basis direction in an individual test row; duplicate occurrences harmless, rank full r*kappa. Upper selected coords disjoint so full row rank t e. No dummy labels or hidden cross-target orientation. Note lower leftover output capacity h_sum need not equal e, nonoutput fill follows.

## 4. Actual fixed target/pred original labels, compressed columns and source saturation

All fixed low columns in C0 and Q0 outside output, disjoint each other, each of dimension m+t−1, possible by b guard. Condition t−1<=m follows automatically from some h_v>=1 and (t−1)h_v<=m (there is at least one positive h_v because actual rank target positive). Choose generic target m-plane C_j⊂C0 and pred m-plane C'_j⊂Q0, with all subset sums maximal and all pair projections onto respective quotient by another (dim t−1), possible by finite nonempty Grassmann rank opens. Each group uses m actual independent generic owner row vectors in its graph and m independent owner cols in its assigned col space, product parameters common. Total fixed lows 2tm, unchanged. Target tangent and own pred rectangle disjoint row/col graph and space support ⇒ dimension m(a+b).

Fix actual recipient j. Other target i graph projects injectively dim m modulo A_j (difference injective); C_i→C0/C_j onto t−1. Thus allowable projected pure labels of any other group span m(t−1)-dimensional actual subspace, maybe distinct for different i. For any nonempty subset of label roles across these groups, its count <=(t−1)m, and sum allowed spans contains ONE such entire space of that dimension. Actual labelled Rado therefore allows all (t−1)m other target radials independent modulo T_j. Pred rectangle in separate Q0 so no further clipping. Similarly other pred groups actual common P0 injective mod A_j, C'_i→Q0/C'_j onto t−1, full common allowed span m(t−1) in true quotient by T_j and own pred rectangle, giving independent all other pred labels. Separate C0/Q0 blocks. Finite nonempty rank opens for every j, true owner-basis opens also intersect on SAME original label product (fixed graphs/col spaces).

For source saturation, project each graph row further onto shared A0 along U_total, this factors through every A/U_i and maps each target/pred graph isomorphically. Its core cols all outside source columns. For a nonempty label subset spanning I target groups, allowed further projected pure span A0⊗Σ_{i∈I}C_i of dimension m*min(m+t−1,|I|m)>=|I|m (since |I|<=t and m+t−1>=t). Hence actual Rado gives all tm target radial projections independent in this further quotient. Same pred with C'_i. Separate columns ⇒ actual fixed low labels independent in EACH source quotient, and from remaining fixed source radials projected in output cols. These rank opens intersect previous recipient opens and owner-bases on SAME fixed low label product. Exact T_i quotient dimension (a−s)(b−s)=n−D−s, includes own s and D shared labels, all (r−1)s+2tm fixed other radials independent projected. Generic remaining original pure labels complete basis in all sources simultaneously, as prior actual proof; true K_i basis k_s+D=kappa.

## 5. Actual nonoutput budgets and release

Before free output labels, actual receiver raw quotient dimension N_f+e, where N_f=n−rs−D−2tm, by full pair tangent/rectangle dimension and all other fixed low + fixed output radial independent just proved. Output raw portion independent separated cols because all low row graph tangent has same row subspace throughout and low col/rectangle entirely nonoutput; output after N_out pure labels dimension h_sum. Thus nonoutput raw quotient dimension N_nonout+e−h_sum>=N_nonout, true pure spanning A⊗B_nonout. Choose all remaining N_nonout actual pure labels jointly independent in each recipient quotient on actual common pure product. Total labels exactly n, actual recipient residual dim e. Chosen output coordinate map has correct rank as §3, actual source candidates persist with fixed source/S_L despite potential extra source kernel at special output witness. Release ALL free label masks to identical unrestricted product and intersect source saturation open as usual, then release fixed mark specializations and intersect actual ordinary common local/first cycle charts. Thus true physical packet rank min in the declared sign, no fabricated generic projections. Global assembly only under separate actual literal sign/geometry consumer. Main gains: no h_*+1 row overhead, min a=2m+1 for r1; independent source batch d can yield rd>m if actual row width; exact rounding slack required for t>1.

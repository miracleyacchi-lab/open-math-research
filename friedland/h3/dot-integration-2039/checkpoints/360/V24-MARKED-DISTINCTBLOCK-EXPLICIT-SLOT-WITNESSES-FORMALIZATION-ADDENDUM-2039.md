# Distinct1/9 explicit coordinate auxiliary witnesses (formalization addendum)
Source-only mathematical strengthening of candidate SHA66771c0e6534af4ae092dc8055cbe01c5d80cdf5f1717cca058f2df177c4d2e8. No rank calculation or Lean proof. Goal: avoid formalizing arbitrary subspace choices in each q_b witness; same exact original physical family and conormal conditions.

## 1. Explicit primal rows and direct slot equations
For a fixed receiver quotient Q_b=M'⊕T_b with M'=span(e2,e3,e4,e5), define β*=e2+e3+e4+e5. Put primal h_0=e2,h_1=e3,h_2=e4, then h_{3+j}=the j-th selected tail axis of T_b. The q_b-dimensional primal basis is β*,h_0,...,h_(q_b−2), since e5=β*−h0−h1−h2. The dual on ann β* is d0=e2*−e5*, d1=e3*−e5*, d2=e4*−e5*, then tail coordinate covectors. No generic subspace construction needed.

For each source group g of size m_g, prescribe a set S_g of r_g=q_b−m_g slot indices in {0,...,q_b−2}. Choose β_{g,i}=λ_g (i=2,3,4,5), where λ_g≠0, and β_{g,1}=1, β_{g,0}=0. There are exactly m_g−1 unselected slots. Choose the first m_g−1 actual x_l in this group to be the literal h_j for all j NOT in S_g (each used once; actual coordinate lifts e2/e3/e4/tail, other coords0). Last actual x_l = e1+λ_g β*−sum of these h_j. Hence actual source marked sums prescribed, all source tail components sum to zero, and group Q_b projections span λ_g β* plus h_j outside S_g. These literal actual rows satisfy the original affine family. For the auxiliary L_b witness set each θ_g equal a prescribed actual ordinary source B basis color, α_l arbitrary e.g.0 (γ full rank is a separate open witness, never required here).

For an unknown u_g∈Q_b* satisfying actual ordinary equations O, exact constraints are u_g(h_j)=0 for all unselected slots and u_g(β*)=0 (sum group O, λ_g≠0). Thus to kill u_g it suffices to kill selected slot values s_{g,j}=u_g(h_j). Marked owner private B equations PB for i=2,3,4 read ∑_{g of color c} λ_g s_{g,i−2}=0. PB for i=5 redundant and not needed. Tail private-A equations PT_b for selected t_j read ∑_{g color c} β_1g s_{g,3+j}=0, with β_1g=1. All coefficients are literal actual source group sums, not arbitrary abstract maps. No need to construct D_g explicitly in Lean. q7 PM after other components zero reads ∑_{g color c} s_{g,i−2}=0 for marked i=2,3,4. Thus direct coordinate elimination instead of arbitrary quotient-V_g basis.

## 2. Explicit q6 slot schedule for a25
Group indices0..13 with sizes (4,5,5,5,5,4,5,5,5,5,5,6,6,6); slots0..4. Set λ_g=1 all. Assign colors and selected slot sets as follows:
- color1: g0={0,1}, g1={2}, g2={3}, g3={4};
- color2: g5={0,1}, g6={2}, g7={3}, g8={4};
- color3: g4={0}, g9={1}, g10={2};
- g11,g12,g13 have empty S, any color (e.g. color3).

Every group has |S|=6−m_g. Each used (color,slot) pair unique, so actual PB (slots0,1,2) and PT_b (slots3,4) directly kill its value. O kills all other values and u(β*)=0, hence u=0. This is a literal actual auxiliary injection for each q6 column. The auxiliary color allocation need not equal the A0 full-rank auxiliary partition; both use exactly the same affine parameter family with freely variable θ_g, so their nonzero minors have a common point.

## 3. Explicit q6 slot schedule for a27
Groups indexed by three original families c=1,2,3, each local h=0..4 with sizes (5,5,5,5,6). Set θ=c, λ=1. For h=0..3 choose S={h}; h=4 empty. Used (color,slot) unique, direct PB/PT kill. Works for each actual q6 column.

## 4. Explicit q7 final block for a27 after q6 columns vanish
Each color family of five groups has sizes(5,5,5,5,6); q=7 with slots0..5, residue sizes2,2,2,2,1. Assign:
- h0 size5: S={3,4} (first two tail axes), λ=1;
- h1 size5: S={0,1}, λ=1;
- h2 size5: S={0,2}, λ=2;
- h3 size5: S={1,2}, λ=3;
- h4 size6: S={5} (third tail axis), λ=1.
All θ=c, β_1=1. Unique tail slots PT kill. For each marked slot0,1,2 exactly two groups use it, with unequal λ (1/2,1/3,2/3). Actual O kills other slot values; PB gives λ_i s_i+λ_j s_j=0, actual PM after q6 vanish gives s_i+s_j=0. Subtraction and λ_i−λ_j≠0 force both values0. Thus u=0 for all five groups; no arbitrary mixed graph proof needed.

## 5. Formalization use
These explicit actual auxiliary source X and θ samples (different per q_b allowed) establish injectivity of literal homogeneous L_b or L0' by coordinate equations only. Each yields nonzero full-column-rank minor on common affine source parameter space. Product with A0 rank and γ rank opens exactly as previous candidate; not requiring these auxiliary samples to be simultaneous or A0/γ already full. At common tuple actual conormal projection, γ removes e0, receiver physical W fixed, q6 L equations kill components and then q7 PM legal. This addendum does not modify actual source template or provide any formal Lean object. For quickest row125 only §2 (a25 q6 all) plus common opens needed; q7 extends pair9 later. Existing original certs preserved until independent audit and actual strict/type/K. No other pair or global offer closure.

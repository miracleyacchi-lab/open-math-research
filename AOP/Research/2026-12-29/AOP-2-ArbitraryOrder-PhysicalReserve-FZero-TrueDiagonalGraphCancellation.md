# f=0 physical reserve edge: true two-evaluation diagonal graph cancellation

30 December 2026 JST. PAPER addendum. Solves one omitted extreme in the nonintegral-base single-first-axis reserve theorem under an explicit finite C-width gate; no imaginary independent evaluation planes.

## 1. Exact gate

Use all hypotheses and notation of `AOP-2-ArbitraryOrder-PhysicalFirstAxisReserve-NonintegralBase-PivotAndActualQuotientRepair.md` (lower actual three-factor all-q at a0,k,c,p0>k fractional, A_base≥0, arbitrary extra factors P,H, increase physical A by u≥1). Consider the omitted edge

    t0>0, f=floor((t0+ue)/k)=0, t=t0+ue<k.

Assume additionally

    c≥P k t0+p0+2.                               (G0)

Then the exact same target conclusion holds: r=Pp0 genuine full tangent marks and ANY q true external B-full pure radial fibers have mixed rank min(P(a0+u)kc,rD+kq). Baseline count Q=Q_A+u(c−h), with h=ceil(p0/k), e=kh−p0 and exact signed remainder t as before.

## 2. Fixed actual base and common TWO C evaluations

Construct the base A′ components with p0 owners and Q_A external A′ radial labels in each word. Keep all nonempty local rank, common evaluation, owner B fullspark, and full-pivot opens from prior §2. Thus W′_v has dim t0 and actual common generic evaluation at A=x′, C=z0 injects it into U′_v⊂B*. Every t0-subset of the first-k actual B basis is a pivot by the permutation argument. Own C vectors and z0 independent in every word.

Fix a tuple in this open (later also intersect the weighted-word rank open as before). Consider the linear space of v∈C such that

    T(x′,b,v)=0  for all words, all T∈W′_word, all b∈B.

Each word imposes at most k t0 homogeneous equations, so dimension at least c−P k t0≥p0+2 by (G0). For every word, the span of its p0 actual owner C labels and z0 has dimension p0+1. The common kernel is not contained in any such subspace; over C their finite union cannot cover it. Choose v outside that union, and z1=z0+v. Then in every word the own C labels together with BOTH z0,z1 are independent, and crucially the two actual base evaluations at x′,z0 and x′,z1 are IDENTICAL on W′_word. No independent hypothetical matrix slots.

## 3. Special reserve axis with a genuine diagonal graph

Choose one of the u reserve physical A coordinate axes as special, e_1. For each word preselect any desired final index set S size t in its own true first-k B dual basis. Choose J⊂S, |J|=t0, a valid base pivot. Partition S\J into u disjoint sets E_i of size e (since t−t0=ue). Other reserve axes use the ordinary private quotient C→C^h with q_x=c−h B-full kernel fibers and projected own groups as prior §3, giving coordinate plane U_i at E_i. Also prescribe z1→last column (and z0→zero if desired) using the actual C independence just proved. Thus their evaluation at z1 identifies their e-dimensional normals with U_i.

For special axis e_1 use ONLY q_x−1=c−h−1 B-full kernel labels of an onto quotient F:C→C^(h+1). Use the same physical p0 owners and actual B labels. Choose the κ=k−e first-B-basis owner labels indexed by E_1^c, and assign the other k(h−1) owners into h−1 full B groups (actual fullspark). Their projected C vectors kill the first h−1 columns. For the chosen κ owners, prescribe projected C vector e_(h+1)−d_b e_h, where b labels their actual B basis direction and d_b scalar can be specified freely. Also prescribe F(z0)=e_h and F(z1)=e_(h+1). All these prescriptions are on independent actual physical vectors, define an onto map (first h−1 groups plus z0,z1 span), and its kernel basis gives the promised true external fibers.

Thus the actual conormal in this reserve axis is exactly the pair

    M0∈B*,  M1=D M0+w_1,   w_1∈U_1,

in the two remaining columns; M0 arbitrary, D actual diagonal in this word's B dual coordinate basis with entries d_b on E_1^c (set 0 on E_1), and w_1 supported E_1. This is the direct equation M1(b)=d_b M0(b) on the actual κ selected owners, not a free endomorphism substitution. Evaluation at z0 is M0 and at z1 is M1.

Extra one reserve column increased the conormal dimension by k, and we used one fewer external fiber. Restore the original baseline label count by ONE genuine external B-full fiber in each word with physical A=x′+e_1, C=z0. Its constraint on the above exact conormal is

    M0=−w_base,

where w_base∈U′_v is the base evaluation at x′,z0. This removes exactly k variables, because M0 was arbitrary. Other reserve axes do not enter this mixed row. The remaining true conormal of the word has dim t0+ue=t. All actual A′ neighbor simple constraints remain in A′ and were already used.

## 4. True final evaluation cancels graph and repairs across words

For each word set the allowed diagonal coefficients D_b=0 on J, D_b=1 outside J∪E_1, and D_b=0 on E_1. These choices can vary by word because they are prescribed in that word's private external kernel F, not in a shared external label. Use the prospective common physical eval pair

    A_*=x′+Σ_i e_i,  C_*=z1.

On the residual its value is exactly

    w_base + M1 + Σ_(i≠1) w_i
      = (I−D)w_base + w_1 + Σ_(i≠1) w_i.

Here w_base is the SAME actual base evaluation at z1 as at z0 by §2. Because D kills the outside-J∪E_1 graph after subtracting, this output is supported in S. Its J coordinates are exactly the independent pivot coordinates of w_base; if all zero then w_base=0, and the remaining reserve w_i have disjoint coordinate supports E_i so are all zero. Therefore the evaluation injects the t-dimensional conormal into B* with image precisely the prescribed coordinate t-plane S. This explicitly removes the base graph problem at f=0. No assumption that generic U′ is coordinate.

Use balanced desired sets S over P words. The rank-open on their spans in the actual first-k B dual bases and q′ genuine pure extra-factor weights is nonempty by the standard aligned-coordinate witness and pure subset-span argument in prior §5. Intersect this open with the base opens before choosing z1 and the private reserve F maps (all such maps work for the chosen tuple). The q′ actual further external B-full fibers use (A_*,C_*) common across words and the chosen independently variable pure extra factors, hence add rank min(kq′,Pt). Physical baseline count per word is Q_A+(u−1)q_x+(q_x−1)+1=Q_A+u q_x=Q; exact t residue. This proves the claimed maximal mixed rank at q=P Q+q′, and deletion proves all smaller-q independence.

Scope: (G0) is a sufficient finite large-width gate for finding a common z1 with equal base evaluation. Without it, no claim for this extreme. The opposite f=u,t0,t>0 edge is separate and not inferred. No Lean/H3 change, no arbitrary local p0 or global AOP.
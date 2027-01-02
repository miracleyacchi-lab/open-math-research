import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Ring

/- Friedland, arXiv:0805.3777, Conjecture 5.1. Strict rectangles.
   Reduction from our V24 argument and the RectangularH3 U2 formalization.
   We use a common choice of points for every target tensor. First reduce to
   the last admissible height at a fixed expected rank, respecting the subfamily
   removed by the parent. At such an endpoint it suffices to span modulo the
   radial products over any one field. The proof uses an integer determinant
   before returning to the bounded complex grid. The cyclic test is obtained
   by prescribing the number of transfers between adjacent groups.
   Minor selection follows the DuetU2 formalization. The last bounded
   specialization is CriticalReduction.bounded_of_witness from R1. -/
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1


open Matrix Module MvPolynomial
section
variable {K : Type*} [Field K]
theorem exists_cols_of_le_rank {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K)
    {k : ℕ} (hk : k ≤ A.rank) : ∃ c : Fin k → n, LinearIndependent K (fun i => A.col (c i)) := by
  rw [rank_eq_finrank_span_cols] at hk
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
  choose c hc using hf
  refine ⟨fun i => c (Fin.castLE hk i), ?_⟩
  have : (fun i : Fin k => A.col (c (Fin.castLE hk i))) = f ∘ Fin.castLE hk := by
    funext i; exact hc _
  rw [this]
  exact hli.comp _ (Fin.castLE_injective hk)

/- 階数が `k` 以上なら、非零の `k` 次正方小行列式がある。 -/
theorem exists_minor_of_le_rank {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K)
    {k : ℕ} (hk : k ≤ A.rank) : ∃ r : Fin k → m, ∃ c : Fin k → n, (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_cols_of_le_rank A hk
  set B := A.submatrix id c with hBdef
  have hB : B.rank = k := by
    rw [rank_eq_finrank_span_cols]
    have : B.col = fun i => A.col (c i) := by funext i j; rfl
    rw [this, finrank_span_eq_card hc, Fintype.card_fin]
  have hBt : k ≤ Bᵀ.rank := by rw [rank_transpose, hB]
  obtain ⟨r, hr⟩ := exists_cols_of_le_rank Bᵀ hBt
  refine ⟨r, c, ?_⟩
  have hD : IsUnit (Bᵀ.submatrix id r) := by
    rw [← linearIndependent_cols_iff_isUnit]
    have : (Bᵀ.submatrix id r).col = fun j => Bᵀ.col (r j) := by funext j i; rfl
    rw [this]; exact hr
  have : Bᵀ.submatrix id r = (A.submatrix r c)ᵀ := by
    refine Matrix.ext fun i j => ?_; rfl
  rw [this, isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero] at hD
  exact hD

end

/- An integer matrix polynomial attaining full row rank over any field has a
    complex specialization of full row rank. No embedding of fields is used. -/
set_option maxHeartbeats 1800000 in
lemma transfer {I J V K : Type} [Fintype I] [Fintype J] [Field K]
    (M : Matrix I J (MvPolynomial V ℤ)) (x : V → K)
    (sx : Function.Surjective (M.map (eval₂Hom (Int.castRingHom K) x)).mulVec) :
    ∃ y : V → ℂ, Function.Surjective (M.map (eval₂Hom (Int.castRingHom ℂ) y)).mulVec := by
  classical
  let A := M.map (eval₂Hom (Int.castRingHom K) x)
  have sr : Function.Surjective A.mulVecLin := sx
  have rk : Fintype.card I ≤ A.rank := by
    change _ ≤ finrank K ↥A.mulVecLin.range
    rw [LinearMap.range_eq_top.mpr sr,finrank_top,finrank_pi]
  obtain ⟨rows,cols,nz⟩ := exists_minor_of_le_rank A rk
  let D := (M.submatrix rows cols).det
  have dn : D ≠ 0 := by
    intro hz
    apply nz
    change ((eval₂Hom (Int.castRingHom K) x).mapMatrix (M.submatrix rows cols)).det = 0
    rw [←RingHom.map_det]
    exact (congrArg _ hz).trans (map_zero _)
  let P := MvPolynomial.map (Int.castRingHom ℂ) D
  obtain ⟨y,hy⟩ : ∃ y : V → ℂ, MvPolynomial.eval y P ≠ 0 := by
    by_contra! z
    apply dn
    apply (MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (σ:=V))
    rw [map_zero]
    exact MvPolynomial.funext (fun y => by rw [z y,map_zero])
  let B := M.map (eval₂Hom (Int.castRingHom ℂ) y)
  have h : (B.submatrix rows cols).det ≠ 0 := by
    change ((eval₂Hom (Int.castRingHom ℂ) y).mapMatrix (M.submatrix rows cols)).det ≠ 0
    rw [←RingHom.map_det]
    unfold P at hy
    rw [eval_map] at hy
    exact hy
  have top : Fintype.card I ≤ B.rank := by
    have hu : IsUnit (B.submatrix rows cols) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    have le := Matrix.rank_submatrix_le B rows cols
    rw [Matrix.rank_of_isUnit _ hu,Fintype.card_fin] at le
    exact le
  have sb : Function.Surjective B.mulVecLin :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
      (by rw [Module.finrank_pi];exact le_antisymm B.rank_le_card_height top))
  exact ⟨y,sb⟩

/- Lift the projected first and second factor derivatives through the span of
    the radial products. The remaining errors are paid by the third factor. -/
set_option maxHeartbeats 3200000 in
lemma fromQuotient {a b c r : ℕ} {K : Type} [Field K]
    (x : Fin r → Fin a → K) (y : Fin r → Fin b → K) (z : Fin r → Fin c → K)
    (hit : ∀ T : Fin a → Fin b → Fin c → K,
      ∃ u : Fin r → Fin a → K, ∃ v : Fin r → Fin b → K, ∀ k : Fin c,
        (fun i j => T i j k - ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k))) ∈
          Submodule.span K (Set.range (fun t i j => x t i*y t j))) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
        ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k)) := by
  classical
  let I := Fin a × Fin b × Fin c
  let J := Fin r × (Fin a ⊕ Fin b ⊕ Fin c)
  let M : Matrix I J (MvPolynomial J ℤ) := fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v=i then X (t,.inr (.inl j)) * X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then X (t,.inl i) * X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then X (t,.inl i) * X (t,.inr (.inl j)) else 0
  have action {F : Type} [Field F] (p q : J → F) (i : Fin a) (j : Fin b) (k : Fin c) :
      (M.map (eval₂Hom (Int.castRingHom F) p)).mulVec q (i,j,k) = ∑ t : Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
    change (∑ s : J, eval₂Hom (Int.castRingHom F) p (M (i,j,k) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Fintype.sum_sum_type,M,apply_ite (eval₂Hom (Int.castRingHom F) p),
      map_zero,map_mul,eval₂Hom_X',ite_mul]
    simp
    ring
  let p : J → K := fun s => Sum.elim (x s.1) (Sum.elim (y s.1) (z s.1)) s.2
  have hs : Function.Surjective (M.map (eval₂Hom (Int.castRingHom K) p)).mulVec := by
    intro T
    obtain ⟨u,v,h⟩ := hit fun i j k => T (i,j,k)
    choose w hw using fun k => (Submodule.mem_span_range_iff_exists_fun K).mp (h k)
    let q : J → K := fun s => Sum.elim (u s.1) (Sum.elim (v s.1) (fun k => w k s.1)) s.2
    refine ⟨q,?_⟩
    funext ⟨i,j,k⟩
    rw [action]
    have e := congrFun (congrFun (hw k) i) j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at e
    simp only [p,q,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
    rw [Finset.sum_add_distrib] at e
    have ee := eq_sub_iff_add_eq.mp e
    rw [add_comm,←ee]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring
  obtain ⟨g,hg⟩ := transfer M p hs
  refine ⟨fun t i => g (t,.inl i),fun t j => g (t,.inr (.inl j)),
    fun t k => g (t,.inr (.inr k)),fun T => ?_⟩
  obtain ⟨q,hq⟩ := hg (fun i => T i.1 i.2.1 i.2.2)
  refine ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),
    fun t k => q (t,.inr (.inr k)),fun i j k => ?_⟩
  exact (congrFun hq (i,j,k)).symm.trans (action _ _ i j k)

/-- An arbitrary section of a tensor on the last axis can be extended by
    zero. Extend the input tensor first and restrict all velocities afterwards. -/
lemma restrictAxis {a b c w r : ℕ} (le : c≤w) (P :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin w → ℂ,
      ∀ T : Fin a → Fin b → Fin w → ℂ, ∃ U : Fin r → Fin a → ℂ,
        ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin w → ℂ, ∀ i j k,
          T i j k = ∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
        ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k)) := by
  obtain ⟨x,y,z,p⟩ := P
  let e := Fin.castLE le
  refine ⟨x,y,fun t k => z t (e k),fun T => ?_⟩
  obtain ⟨u,v,h,eq⟩ := p (fun i j => Function.extend e (T i j) 0)
  refine ⟨u,v,fun t k => h t (e k),fun i j k => ?_⟩
  have ind : Function.Injective e := Fin.castLE_injective le
  simpa only [ind.extend_apply] using eq i j (e k)


/-- Two-group interpolation. The three alternatives are a uniform
    interval, a scalar capacity test, and a cyclic allocation test. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 4≤a → a≤b → b<c → c<(a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    (5≤a ∧ a≤8 ∧ 41≤b ∧ a+b-2+5≤c ∧ (
      (let t := c-(a+b-2)
       let m := r/a
       (6000≤b ∧ b≤20*t ∧ 6*t≤b) ∨
       (2001≤b ∧ b≤7*t ∧ 3*t+150≤b ∧
           (a ∣ r ∨ a*(2*m-b+1)≤r*(a+b-2+c)-a*b*c))) ∨
      (let t := c-(a+b-2)
       let m := r/a
       let D := 2*m-b
       ∃ F : ℕ, b+D=2*m ∧ 2*D≤t ∧ 1≤D ∧
         (7*(2*b+t+4)+32)/8 + F*(2*D+2)<m*D ∧ 3*(D+2)≤F ∧
         2*(m+1)+(D+2)+5≤c ∧ c≤2*m+F ∧ a+2*(D+2)+m+1≤b ∧
         F+a+2*(D+2)≤(F-3*(D+2))*(c-2*(m+1))) ∨
      (let nxt : Fin a → Fin a := fun i => ⟨if i.val+1<a then i.val+1 else 0,by split <;> omega⟩
       let prev : Fin a → Fin a := fun i => ⟨if i.val=0 then a-1 else i.val-1,by split <;> omega⟩
       let M : Fin a → ℕ := fun i => (i.val+1)*r/a-i.val*r/a
       let h : Fin a → ℕ := fun i => M i + M (nxt i) - b
       ∃ D F : ℕ, ∃ x : Fin a → ℕ, 2*D≤F ∧ ∀ i,
         let j := prev i
         let g := nxt (nxt i)
         let n := M g+M (prev g)
         let l := c-n
         b+h i=M i+M (nxt i) ∧ h i≤D ∧ F+1≤x i ∧ x i+F≤M i ∧
         a+2*D+M g≤b ∧ h i+5≤l ∧ h j+5≤l ∧ l+x i≤M i ∧ l+1≤x j ∧
         F+(a+2*D)≤(F-2*D)*l ∧ (b-M g)*l+n+x i*h i≤r+M i*h i+x j*h j))) →
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))


/-- The bounded upper-end table, in the quotient by the radial directions. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 4≤a → a≤b → b<c → c<(a-1)*(b-1) →
    (c=b+(a-3) → ∀ d y t : ℕ, 26≤d → d%4=2 → 4*y+5*d=4*d*d+2 →
      a=2*d+4 → b≠2*d+y+2*t) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    (∀ w : ℕ, c<w → w<(a-1)*(b-1) →
      (w=b+(a-3) → ∀ d y t : ℕ, 26≤d → d%4=2 → 4*y+5*d=4*d*d+2 →
      a=2*d+4 → b≠2*d+y+2*t) →
      a*b*w ⌈/⌉ (a+b+w-2) ≠ r) →
    a+b-2+5≤c →
    (let L := a+b-2
     let E := a*b-r
     let d := E-L
     5≤a ∧ a<18 ∧ b≤(if 12≤a then 56 else if a=6 then 70 else if a=7 then 182 else 97) ∧
     L≤E ∧ E≤3*b ∧ E<d*d ∧
     c=min ((a-1)*(b-1)-1) (r*L/E) ∧
     (a=7 → 96≤b → (E=2*b+9 ∧ b≤182) ∨ (E=2*b+10 ∧ b≤145) ∨ (E=2*b+11 ∧ b≤108)) ∧
     ¬(a≤8 ∧ 41≤b ∧ c+6≤2*L ∧ (L+b≤E ∨ (a=5 ∧ 4*b+8<5*(E-L))))) →
    ∃ K : Type, ∃ _ : Field K, ∃ x : Fin r → Fin a → K,
    ∃ y : Fin r → Fin b → K, ∃ z : Fin r → Fin c → K,
      ∀ T : Fin a → Fin b → Fin c → K,
      ∃ u : Fin r → Fin a → K, ∃ v : Fin r → Fin b → K, ∀ k : Fin c,
        (fun i j => T i j k - ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k))) ∈
          Submodule.span K (Set.range (fun t i j => x t i*y t j))

/-- Remaining upper endpoints with neither a bounded table entry nor an
  allocation certificate. The coefficient field can be chosen separately
  for every endpoint. -/
def H3 : Prop :=
  ∀ a b c:ℕ, 4≤a→a≤b→b<c→c<(a-1)*(b-1)→
  (c=b+(a-3)→∀ d y t:ℕ, 26≤d→d%4=2→4*y+5*d=4*d*d+2→
  a=2*d+4→b≠2*d+y+2*t)→
  let r:= a*b*c ⌈/⌉ (a+b+c-2)
  (∀ w:ℕ, c<w→w<(a-1)*(b-1)→
  (w=b+(a-3)→∀ d y t:ℕ, 26≤d→d%4=2→4*y+5*d=4*d*d+2→
  a=2*d+4→b≠2*d+y+2*t)→
  a*b*w ⌈/⌉ (a+b+w-2) ≠ r)→
  a+b-2+5≤c→
  ¬(let L:= a+b-2
  let E:= a*b-r
  let d:= E-L
  5≤a∧a<18∧b≤(if 12≤a then 56 else if a=6 then 70 else if a=7 then 182 else 97)∧
  L≤E∧E≤3*b∧E<d*d∧
  c=min ((a-1)*(b-1)-1) (r*L/E)∧
  (a=7→96≤b→(E=2*b+9∧b≤182) ∨ (E=2*b+10∧b≤145) ∨ (E=2*b+11∧b≤108))∧
  ¬(a≤8∧41≤b∧c+6≤2*L∧(L+b≤E ∨ (a=5∧4*b+8<5*(E-L)))))→
  ¬(5≤a∧a≤8∧41≤b∧a+b-2+5≤c∧(
  (let t:= c-(a+b-2)
  let m:= r/a
  (6000≤b∧b≤20*t∧6*t≤b) ∨
  (2001≤b∧b≤7*t∧3*t+150≤b∧
  (a ∣ r ∨ a*(2*m-b+1)≤r*(a+b-2+c)-a*b*c))) ∨
  (let t:= c-(a+b-2)
  let m:= r/a
  let D:= 2*m-b
  ∃ F:ℕ, b+D=2*m∧2*D≤t∧1≤D∧
  (7*(2*b+t+4)+32)/8 + F*(2*D+2)<m*D∧3*(D+2)≤F∧
  2*(m+1)+(D+2)+5≤c∧c≤2*m+F∧a+2*(D+2)+m+1≤b∧
  F+a+2*(D+2)≤(F-3*(D+2))*(c-2*(m+1))) ∨
  (let nxt:Fin a→Fin a:= fun i => ⟨if i.val+1<a then i.val+1 else 0,by split <;> omega⟩
  let prev:Fin a→Fin a:= fun i => ⟨if i.val=0 then a-1 else i.val-1,by split <;> omega⟩
  let M:Fin a→ℕ:= fun i => (i.val+1)*r/a-i.val*r/a
  let h:Fin a→ℕ:= fun i => M i + M (nxt i) - b
  ∃ D F:ℕ, ∃ x:Fin a→ℕ, 2*D≤F∧∀ i,
  let j:= prev i
  let g:= nxt (nxt i)
  let n:= M g+M (prev g)
  let l:= c-n
  b+h i=M i+M (nxt i)∧h i≤D∧F+1≤x i∧x i+F≤M i∧
  a+2*D+M g≤b∧h i+5≤l∧h j+5≤l∧l+x i≤M i∧l+1≤x j∧
  F+(a+2*D)≤(F-2*D)*l∧(b-M g)*l+n+x i*h i≤r+M i*h i+x j*h j)))→
  ∃ K:Type, ∃ _:Field K, ∃ x:Fin r→Fin a→K,
  ∃ y:Fin r→Fin b→K, ∃ z:Fin r→Fin c→K,
  ∀ T:Fin a→Fin b→Fin c→K,
  ∃ u:Fin r→Fin a→K, ∃ v:Fin r→Fin b→K, ∀ k:Fin c,
  (fun i j => T i j k - ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k))) ∈
  Submodule.span K (Set.range (fun t i j => x t i*y t j))

/-- Short rectangles. Only the last admissible width at each rank is needed. -/
def H4 : Prop :=
  ∀ a b c : ℕ, 4≤a → a≤b → b<c → c<(a-1)*(b-1) →
    (c=b+(a-3) → ∀ d y t : ℕ, 26≤d → d%4=2 → 4*y+5*d=4*d*d+2 →
      a=2*d+4 → b≠2*d+y+2*t) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    (∀ w : ℕ, c<w → w<(a-1)*(b-1) →
      (w=b+(a-3) → ∀ d y t : ℕ, 26≤d → d%4=2 → 4*y+5*d=4*d*d+2 →
      a=2*d+4 → b≠2*d+y+2*t) →
      a*b*w ⌈/⌉ (a+b+w-2) ≠ r) →
    c<a+b-2+5 →
    ∃ K : Type, ∃ _ : Field K, ∃ x : Fin r → Fin a → K,
    ∃ y : Fin r → Fin b → K, ∃ z : Fin r → Fin c → K,
      ∀ T : Fin a → Fin b → Fin c → K,
      ∃ u : Fin r → Fin a → K, ∃ v : Fin r → Fin b → K, ∀ k : Fin c,
        (fun i j => T i j k - ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k))) ∈
          Submodule.span K (Set.range (fun t i j => x t i*y t j))

section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3.H2 := by
  classical
  intro cyc tab tall short a b c ha ab bc top ok r D
  let valid := fun c : ℕ => (c=b+(a-3) → ∀ d y t : ℕ, 26≤d → d%4=2 → 4*y+5*d=4*d*d+2 →
      a=2*d+4 → b≠2*d+y+2*t)
  let R := fun w : ℕ => a*b*w ⌈/⌉ (a+b+w-2)
  let S := (Finset.range ((a-1)*(b-1))).filter (fun w => valid w ∧ R w=r)
  have base : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr top,ok,rfl⟩
  let w := S.max' ⟨c,base⟩
  have cw : c≤w := Finset.le_max' _ _ base
  have bw := bc.trans_le cw
  have mem : w∈S := Finset.max'_mem _ _
  obtain ⟨hw,adm,rk⟩ := Finset.mem_filter.mp mem
  have wt := Finset.mem_range.mp hw
  have last : ∀ n, w<n → n<(a-1)*(b-1) → valid n → R n ≠ R w := by
    intro n wn nt vn same
    have hn : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr nt,vn,same.trans rk⟩
    exact wn.not_ge (Finset.le_max' S n hn)
  apply CriticalReduction.bounded_of_witness
  apply restrictAxis cw
  rw [←show R w=r from rk]
  by_cases high : a+b-2+5≤w
  · by_cases ar : (let c := w
                   let r := R w
                   (let L := a+b-2
                        let E := a*b-r
                        let d := E-L
                        5≤a ∧ a<18 ∧ b≤(if 12≤a then 56 else if a=6 then 70 else if a=7 then 182 else 97) ∧
                        L≤E ∧ E≤3*b ∧ E<d*d ∧
                        c=min ((a-1)*(b-1)-1) (r*L/E) ∧
                        (a=7 → 96≤b → (E=2*b+9 ∧ b≤182) ∨ (E=2*b+10 ∧ b≤145) ∨ (E=2*b+11 ∧ b≤108)) ∧
                        ¬(a≤8 ∧ 41≤b ∧ c+6≤2*L ∧ (L+b≤E ∨ (a=5 ∧ 4*b+8<5*(E-L))))))
    · obtain ⟨K,ins,x,y,z,q⟩ := tab a b w ha ab bw wt adm last high ar
      exact fromQuotient x y z q
    by_cases good : (let c := w
                     let r := R w
                     (5≤a ∧ a≤8 ∧ 41≤b ∧ a+b-2+5≤c ∧ (
                           (let t := c-(a+b-2)
                            let m := r/a
                            (6000≤b ∧ b≤20*t ∧ 6*t≤b) ∨
                            (2001≤b ∧ b≤7*t ∧ 3*t+150≤b ∧
                                (a ∣ r ∨ a*(2*m-b+1)≤r*(a+b-2+c)-a*b*c))) ∨
                           (let t := c-(a+b-2)
                            let m := r/a
                            let D := 2*m-b
                            ∃ F : ℕ, b+D=2*m ∧ 2*D≤t ∧ 1≤D ∧
                              (7*(2*b+t+4)+32)/8 + F*(2*D+2)<m*D ∧ 3*(D+2)≤F ∧
                              2*(m+1)+(D+2)+5≤c ∧ c≤2*m+F ∧ a+2*(D+2)+m+1≤b ∧
                              F+a+2*(D+2)≤(F-3*(D+2))*(c-2*(m+1))) ∨
                           (let nxt : Fin a → Fin a := fun i => ⟨if i.val+1<a then i.val+1 else 0,by split <;> omega⟩
                            let prev : Fin a → Fin a := fun i => ⟨if i.val=0 then a-1 else i.val-1,by split <;> omega⟩
                            let M : Fin a → ℕ := fun i => (i.val+1)*r/a-i.val*r/a
                            let h : Fin a → ℕ := fun i => M i + M (nxt i) - b
                            ∃ D F : ℕ, ∃ x : Fin a → ℕ, 2*D≤F ∧ ∀ i,
                              let j := prev i
                              let g := nxt (nxt i)
                              let n := M g+M (prev g)
                              let l := c-n
                              b+h i=M i+M (nxt i) ∧ h i≤D ∧ F+1≤x i ∧ x i+F≤M i ∧
                              a+2*D+M g≤b ∧ h i+5≤l ∧ h j+5≤l ∧ l+x i≤M i ∧ l+1≤x j ∧
                              F+(a+2*D)≤(F-2*D)*l ∧ (b-M g)*l+n+x i*h i≤r+M i*h i+x j*h j))))
    · obtain ⟨x,y,z,h⟩ := cyc a b w ha ab bw wt good
      exact ⟨fun t i => ((x t i).val : ℂ),fun t j => ((y t j).val : ℂ),
        fun t k => ((z t k).val : ℂ),h⟩
    obtain ⟨K,ins,x,y,z,q⟩ := tall a b w ha ab bw wt adm last high ar good
    exact fromQuotient x y z q
  obtain ⟨K,ins,x,y,z,q⟩ := short a b w ha ab bw wt adm last (by omega)
  exact fromQuotient x y z q

end
end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1

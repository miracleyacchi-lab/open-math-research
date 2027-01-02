import U2Verified
import U2Uniform
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Funext

namespace RectangularH3.U2Jan.Endpoint
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 20000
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

def Radial (a b c r : ℕ) : Prop :=
    ∃ K : Type, ∃ _ : Field K, ∃ x : Fin r → Fin a → K,
    ∃ y : Fin r → Fin b → K, ∃ z : Fin r → Fin c → K,
      ∀ T : Fin a → Fin b → Fin c → K,
      ∃ u : Fin r → Fin a → K, ∃ v : Fin r → Fin b → K, ∀ k : Fin c,
        (fun i j => T i j k - ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k))) ∈
          Submodule.span K (Set.range (fun t i j => x t i*y t j))

theorem equivalence {a b c r : ℕ} :
    Radial a b c r ↔ GridSpan a b c r := by
  constructor
  · rintro ⟨K,ins,x,y,z,q⟩
    exact grid_of_complex (fromQuotient x y z q)
  rintro ⟨x,y,z,q⟩
  refine ⟨ℂ,inferInstance,fun t i => ((x t i).val : ℂ),fun t j => ((y t j).val : ℂ),
    fun t k => ((z t k).val : ℂ),fun T => ?_⟩
  obtain ⟨u,v,w,e⟩ := q T
  refine ⟨u,v,fun k => (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun t => w t k,?_⟩⟩
  funext i j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [eq_sub_iff_add_eq, e i j k,add_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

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

open CertificateScope
variable {a b c w r : ℕ}
theorem max_at_end (lo : 5≤a) (pos : r<a*b)
    (ep : c=last a b r) (hw : c<w) (top : w<(a-1)*(b-1)) : expected a b w ≠ r := by
  intro eq
  have slack := Room.slack lo ((Room.rank_eq (b:=b) (c:=w) lo).trans eq).symm
  rw [show a+b+w=a+b-2+w+2 by omega, Nat.mul_add r (a+b-2+w) 2,
    Nat.mul_comm r 2] at slack
  have u : a*b*w ≤ r*(a+b-2+w) := by omega
  rw [Nat.mul_add] at u
  have m : w≤r*(a+b-2)/(a*b-r) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<a*b-r)).mpr
    rw [Nat.mul_comm,Nat.sub_mul]
    omega
  unfold last at ep
  omega

theorem as_table : H2 ↔ (∀ a b c, finite a b c → GridSpan a b c (expected a b c)) := by
  constructor
  · intro tab a b c input
    obtain ⟨d,lo,up,ab,lim,_,cap,sq,ct,edge,bc,top,rk,sev,nmid⟩ := input
    let E := a+b-2+d
    let r := expected a b c
    have er : r=a*b-E := (Room.rank_eq lo).symm.trans rk
    have ba := Nat.mul_le_mul_right b lo
    have bound : E≤3*b := cap
    have back : a*b-r=E := by unfold E at *; omega
    have endp : c=last a b r := by rw [er]; exact ct
    have pos : r<a*b := by unfold E at *; omega
    apply equivalence.mp
    refine tab a b c (by omega) ab bc top (fun eq => by omega)
      (fun w cw wt _ => max_at_end lo pos endp cw wt) edge ?_
    change 5≤a ∧ a<18 ∧ b≤limit a ∧ a+b-2≤a*b-r ∧ a*b-r≤3*b ∧
      a*b-r<(a*b-r-(a+b-2))*(a*b-r-(a+b-2)) ∧ c=last a b r ∧
      edgeSeven a b (a*b-r) ∧ _
    rw [back,show E-(a+b-2)=d by unfold E;omega]
    refine ⟨lo,up,lim,by unfold E;omega,cap,sq,endp,sev,?_⟩
    rintro ⟨ua,bb,mm,orh⟩
    change a+b-2+b ≤ a*b-r ∨ (a=5 ∧ 4*b+8<5*(a*b-r-(a+b-2))) at orh
    rw [back] at orh
    exact nmid ⟨lo,ua,bb,edge,mm,cap,orh⟩
  intro g a b c ha ab bc top adm r maximal edge area
  obtain ⟨lo,up,lim,low,cap,sq,ct,sev,nmid⟩ := area
  apply equivalence.mpr
  apply g a b c
  have eq : rank a b c = r := Room.rank_eq lo
  refine finiteOf (E:=a*b-r) (d:=a*b-r-(a+b-2)) lo up ab bc top edge lim cap
    (by omega) sq (by omega) ?_ sev ?_
  · rw [eq]
    exact ct
  rintro ⟨_,ua,bb,_,mm,_,orh⟩
  exact nmid ⟨ua,bb,mm,orh⟩

theorem residual :
    H2 ↔ (∀ a b c, (a,b,c) ∈ RankTable.unlisted → Narrow.Left a b c →
              Radial a b c (expected a b c)) := by
  rw [as_table, RankTable.finite_remainder]
  exact ⟨fun h a b c u l => equivalence.mpr (h a b c u l),
         fun h a b c u l => equivalence.mp (h a b c u l)⟩
#print axioms equivalence
#print axioms as_table
#print axioms residual
end RectangularH3.U2Jan.Endpoint

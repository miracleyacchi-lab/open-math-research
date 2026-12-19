import ProjectiveProductLift
import ProjectiveDescendedWitness142
import ProjectiveRankOpenTests141
import ProjectiveDescendedContact142
import Mathlib.LinearAlgebra.Matrix.Kronecker
namespace RectangularH3.Projective
open Matrix
open scoped Kronecker
noncomputable section
variable {K I A B C : Type*} [Field K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def armChange143 (P : Matrix A A K) (Q : Matrix B B K)
    (u : I × Arms139 A B C → K) (p : I × Arms139 A B C) : K :=
  match p.2 with
  | .inl a => (P *ᵥ fun i => u (p.1,.inl i)) a
  | .inr (.inl b) => (Q *ᵥ fun j => u (p.1,.inr (.inl j))) b
  | .inr (.inr c) => u (p.1,.inr (.inr c))

theorem actual_jacobian_pair_change143
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (P : Matrix A A K) (Q : Matrix B B K) (u : I × Arms139 A B C → K) :
    (actualJacobian139 (fun i => P *ᵥ x i) (fun i => Q *ᵥ y i) z).transpose *ᵥ
      armChange143 P Q u =
    ((P ⊗ₖ Q) ⊗ₖ (1 : Matrix C C K)) *ᵥ ((actualJacobian139 x y z).transpose *ᵥ u) := by
  classical
  funext p
  obtain ⟨⟨a,b⟩,c⟩ := p
  rw [actualJacobianOut139]
  conv_rhs => rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply,Matrix.one_apply]
  have h (i : A) (j : B) :
      (∑ k : C, (P a i * Q b j * (if c=k then 1 else 0)) *
          ((actualJacobian139 x y z).transpose *ᵥ u) ((i,j),k)) =
      (P a i * Q b j) * ((actualJacobian139 x y z).transpose *ᵥ u) ((i,j),c) := by
    simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,]
    rw [Finset.sum_eq_single c]
    · rw [if_pos rfl]
    · intro j _ hj
      rw [if_neg (Ne.symm hj)]
    · simp
  simp_rw [h,actualJacobianOut139,Finset.mul_sum]
  simp only [armChange143,Matrix.mulVec,dotProduct]
  trans ∑ l : I, ∑ i : A, ∑ j : B, (P a i * Q b j) *
    ((u (l,.inl i) * y l j + x l i * u (l,.inr (.inl j))) *
      z l c + x l i * y l j * u (l,.inr (.inr c)))
  · apply Finset.sum_congr rfl
    intro l _
    simp only [Finset.sum_mul,Finset.mul_sum,add_mul,mul_add,Finset.sum_add_distrib]
    congr 1 <;> congr 1 <;>
      conv_lhs => rw [Finset.sum_comm]
    all_goals
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]

omit [Fintype I] [Fintype C] [DecidableEq C] in
theorem arm_change_onto143 (P : Matrix A A K) (Q : Matrix B B K)
    (hp : IsUnit P.det) (hq : IsUnit Q.det) :
    Function.Surjective (armChange143 (I:=I) (C:=C) P Q) := by
  intro v
  refine ⟨armChange143 P⁻¹ Q⁻¹ v,?_⟩
  funext p
  rcases p with ⟨i,a|b|c⟩
  · change (P *ᵥ (P⁻¹ *ᵥ fun j => v (i,.inl j))) a = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hp, Matrix.one_mulVec]
  · change (Q *ᵥ (Q⁻¹ *ᵥ fun j => v (i,.inr (.inl j)))) b = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hq, Matrix.one_mulVec]
  · rfl

theorem actual_jacobian_pair_rank143
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (P : Matrix A A K) (Q : Matrix B B K) (hp : P.det≠0) (hq : Q.det≠0) :
    (actualJacobian139 (fun i => P *ᵥ x i) (fun i => Q *ᵥ y i) z).rank =
      (actualJacobian139 x y z).rank := by
  classical
  let A₁ := (actualJacobian139 x y z).transpose
  let A₂ := (actualJacobian139 (fun i => P *ᵥ x i) (fun i => Q *ᵥ y i) z).transpose
  let M := (P ⊗ₖ Q) ⊗ₖ (1 : Matrix C C K)
  have hd : M.det ≠ 0 := by
    dsimp [M]
    rw [Matrix.det_kronecker, Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hq))
  have hRange : LinearMap.range A₂.mulVecLin = LinearMap.range (M*A₁).mulVecLin := by
    ext v
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨w,hw⟩ := arm_change_onto143 (I:=I) (C:=C) P Q
        (isUnit_iff_ne_zero.mpr hp) (isUnit_iff_ne_zero.mpr hq) u
      refine ⟨w,?_⟩
      rw [Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec,← hw]
      exact (actual_jacobian_pair_change143 x y z P Q w).symm
    · rintro ⟨u,rfl⟩
      refine ⟨armChange143 P Q u,?_⟩
      simp only [Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec]
      exact actual_jacobian_pair_change143 x y z P Q u
  have hRank : A₂.rank = (M*A₁).rank := by rw [Matrix.rank, Matrix.rank, hRange]
  rw [Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hd] at hRank
  simpa only [A₁,A₂,Matrix.rank_transpose] using hRank

omit [Fintype I] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] in
theorem normalize_selected_column143
    (F Ref : Matrix A A K) (hF : IsUnit F.det) (j : A) :
    (Ref*F⁻¹) *ᵥ F.col j = Ref.col j := by
  have hEq : (Ref*F⁻¹)*F=Ref := by
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hF,Matrix.mul_one]
  rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec,hEq, Matrix.mulVec_single_one]

theorem fixed_anchor_max_of_frames143
    (s : MarkedState141 K I A B C) (d : ℕ) (hs : s.jac.rank=d)
    (F Ref : Matrix A A K) (G Ref' : Matrix B B K)
    (hF : F.det≠0) (hRef : Ref.det≠0) (hG : G.det≠0) (hRef' : Ref'.det≠0)
    {H : Type*} (label : H → I) (a : H → A) (b : H → B)
    (hx : ∀ h, s.x (label h)=F.col (a h)) (hy : ∀ h, s.y (label h)=G.col (b h)) :
    ∃ s' : MarkedState141 K I A B C, s'.good d ∧ s'.z=s.z ∧
      (∀ h, s'.x (label h)=Ref.col (a h)) ∧ (∀ h, s'.y (label h)=Ref'.col (b h)) := by
  let P := Ref * F⁻¹
  let Q := Ref' * G⁻¹
  have hP : P.det ≠ 0 := by
    dsimp only [P]
    rw [Matrix.det_mul]
    apply mul_ne_zero hRef
    have e : (F*F⁻¹).det=1 := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF),Matrix.det_one]
    rw [Matrix.det_mul] at e
    intro he
    rw [he,mul_zero] at e
    exact zero_ne_one e
  have hQ : Q.det ≠ 0 := by
    dsimp only [Q]
    rw [Matrix.det_mul]
    apply mul_ne_zero hRef'
    have e : (G*G⁻¹).det=1 := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG),Matrix.det_one]
    rw [Matrix.det_mul] at e
    intro he
    rw [he,mul_zero] at e
    exact zero_ne_one e
  let s' : MarkedState141 K I A B C := ⟨fun i => P *ᵥ s.x i,fun i => Q *ᵥ s.y i,s.z,0⟩
  refine ⟨s',⟨?_, Matrix.mul_zero _⟩,rfl,?_,?_⟩
  · exact (actual_jacobian_pair_rank143 s.x s.y s.z P Q hP hQ).trans hs
  · intro h
    change P *ᵥ s.x (label h)=_
    rw [hx]
    exact normalize_selected_column143 F Ref (isUnit_iff_ne_zero.mpr hF) (a h)
  · intro h
    change Q *ᵥ s.y (label h)=_
    rw [hy]
    exact normalize_selected_column143 G Ref' (isUnit_iff_ne_zero.mpr hG) (b h)

theorem fixed_anchor_join_mark_open143 [Infinite K] {H : Type*}
    (label : H → I) (X : H → A → K) (Y : H → B → K)
    (d : ℕ) (upper : ∀ s : MarkedState141 K I A B C, s.jac.rank ≤ d)
    (P : MarkedState141 K I A B C → Prop) (hP : PolyOpenTest141 P)
    (a b : MarkedState141 K I A B C)
    (ha : a.jac.rank = d) (pa : P b) (hbF : b.f=0)
    (haX : ∀ h, a.x (label h)=X h) (hbX : ∀ h, b.x (label h)=X h)
    (haY : ∀ h, a.y (label h)=Y h) (hbY : ∀ h, b.y (label h)=Y h) :
    ∃ s : MarkedState141 K I A B C, s.good d ∧ P s ∧
      (∀ h, s.x (label h)=X h) ∧ (∀ h, s.y (label h)=Y h) := by
  classical
  let S := baseStateLine141 a b 0
  let J := baseJacobianLine141 a b
  have hJac (t : K) : atParam J t=(S.at t).jac := by
    rw [show J=actualPolynomialJacobian140 a.x (b.x-a.x) a.y (b.y-a.y)
      a.z (b.z-a.z) from rfl,actualPolynomialJacobian_at140,MarkedState141.jac]
    simp [S,MarkedState141.at,baseStateLine141,affineCoordinate140]
    rfl
  have hZero : atParam J 0=a.jac := by
    unfold J baseJacobianLine141 MarkedState141.jac
    rw [actualPolynomialJacobian_at140]
    simp
  have hOne : S.at 1=b := by
    cases b
    simp_all [S,baseStateLine141,MarkedState141.at,affineCoordinate140,atParam,Pi.sub_apply]
  obtain ⟨p,hpn,hp⟩ := hP S 1 (by rwa [hOne])
  obtain ⟨q,hqn,hq⟩ := polynomial_arc_rank_at_least J
  have hn : p*q ≠ 0 := mul_ne_zero
    (fun hz => hpn (by rw [hz,Polynomial.eval_zero])) (fun hz => hqn (by rw [hz,Polynomial.eval_zero]))
  have ht : ∃ t : K, (p*q).eval t ≠ 0 := by
    by_contra! h
    exact hn (Polynomial.funext fun t => by rw [h,Polynomial.eval_zero])
  obtain ⟨t,ht⟩ := ht
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
  refine ⟨S.at t,⟨(upper _).antisymm ?_,?_⟩,hp t ht.1,?_,?_⟩
  · rw [← hJac,← ha,← hZero]
    exact hq t ht.2
  · simp [S,baseStateLine141,MarkedState141.at,atParam]
  · intro h
    funext i
    simp [S,baseStateLine141,MarkedState141.at,affineCoordinate140,Pi.sub_apply,haX,hbX]
  · intro h
    funext i
    simp [S,baseStateLine141,MarkedState141.at,affineCoordinate140,Pi.sub_apply,haY,hbY]

#print axioms fixed_anchor_join_mark_open143
#print axioms fixed_anchor_max_of_frames143
#print axioms actual_jacobian_pair_change143
#print axioms actual_jacobian_pair_rank143
end
end RectangularH3.Projective
namespace RectangularH3.Projective
open Matrix Polynomial Module
noncomputable section
variable {I A B C W T V R : Type*}
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype T] [Fintype V]

/-- An actual source for the 108 record, with variable rank-one products in the owner slots.
    The conventional auxiliary frame/gauge directions remain constant. -/
def physicalRecordDirections143 {K : Type*} [CommRing K]
    (sel : R ↪ A × B) (label : R → I)
    (base : Matrix (A × B) (A × B) K)
    (S : Matrix W (A × B) K) (E : Matrix (A × B) T K)
    (frame : V → Matrix W W K) (gauge : V → Matrix (A × B) (A × B) K)
    (dx : V → R → A → K) (dy : V → R → B → K)
    (s : MarkedState141 K I A B C) : ChartDirections K (A × B) W T V :=
  open Classical in
  ⟨Matrix.of fun i j => if h : j ∈ Set.range sel then
      s.x (label (Classical.choose h)) i.1 * s.y (label (Classical.choose h)) i.2 else base i j,
    S,E,frame,
    fun v => Matrix.of fun i j => if h : j ∈ Set.range sel then
      dx v (Classical.choose h) i.1 * s.y (label (Classical.choose h)) i.2 +
        s.x (label (Classical.choose h)) i.1 * dy v (Classical.choose h) i.2 else 0,
    gauge⟩

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype W] [Fintype T] [Fintype V] in
theorem physical_record_directions_eval143 {K : Type*} [Field K]
    (sel : R ↪ A × B) (label : R → I)
    (base : Matrix (A × B) (A × B) K)
    (S : Matrix W (A × B) K) (E : Matrix (A × B) T K)
    (frame : V → Matrix W W K) (gauge : V → Matrix (A × B) (A × B) K)
    (dx : V → R → A → K) (dy : V → R → B → K)
    (s : MarkedState141 K[X] I A B C) (t : K) :
    (physicalRecordDirections143 sel label (base.map Polynomial.C) (S.map Polynomial.C)
      (E.map Polynomial.C) (fun v => (frame v).map Polynomial.C)
      (fun v => (gauge v).map Polynomial.C)
      (fun v r i => Polynomial.C (dx v r i)) (fun v r j => Polynomial.C (dy v r j)) s).map
        (Polynomial.evalRingHom t) =
    physicalRecordDirections143 sel label base S E frame gauge dx dy (s.at t) := by
  classical
  unfold ChartDirections.map physicalRecordDirections143
  congr 1
  · ext i j
    by_cases h : j ∈ Set.range sel
    · simp only [Matrix.map_apply, Matrix.of_apply,dif_pos h,MarkedState141.at,
        (show ⇑(Polynomial.evalRingHom t) = Polynomial.eval t from rfl),Polynomial.eval_mul]
    · simp only [Matrix.map_apply, Matrix.of_apply,dif_neg h,(show ⇑(Polynomial.evalRingHom t) = Polynomial.eval t from rfl),
        Polynomial.eval_C]
  · ext i j
    simp []
  · ext i j
    simp []
  · funext v
    ext i j
    simp []
  · funext v
    ext i j
    by_cases h : j ∈ Set.range sel
    · simp only [Matrix.map_apply, Matrix.of_apply,dif_pos h,MarkedState141.at,
        (show ⇑(Polynomial.evalRingHom t) = Polynomial.eval t from rfl),Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    · simp only [Matrix.map_apply, Matrix.of_apply,dif_neg h,(show ⇑(Polynomial.evalRingHom t) = Polynomial.eval t from rfl),
        Polynomial.eval_zero]
  · funext v
    ext i j
    simp []

theorem physical_record_open143 {K : Type*} [Field K]
    (sel : R ↪ A × B) (label : R → I)
    (base : Matrix (A × B) (A × B) K)
    (S : Matrix W (A × B) K) (E : Matrix (A × B) T K)
    (frame : V → Matrix W W K) (gauge : V → Matrix (A × B) (A × B) K)
    (dx : V → R → A → K) (dy : V → R → B → K) :
    let D := physicalRecordDirections143 (C:=C) sel label base S E frame gauge dx dy
    PolyOpenTest141 (fun s => (D s).basis.det ≠ 0 ∧
      Fintype.card (W×T) ≤ (clearedMatrix (D s)).rank) := by
  classical
  let D := physicalRecordDirections143 (C:=C) sel label base S E frame gauge dx dy
  let DP := physicalRecordDirections143 (C:=C) sel label
    (base.map Polynomial.C) (S.map Polynomial.C) (E.map Polynomial.C)
    (fun v => (frame v).map Polynomial.C) (fun v => (gauge v).map Polynomial.C)
    (fun v r i => Polynomial.C (dx v r i)) (fun v r j => Polynomial.C (dy v r j))
  have hd (s : MarkedState141 K[X] I A B C) (t : K) :
      (DP s).map (Polynomial.evalRingHom t) = D (s.at t) :=
    physical_record_directions_eval143 sel label base S E frame gauge dx dy s t
  dsimp only
  apply polyOpen_and141
  · intro s t h
    refine ⟨(DP s).basis.det,?_,fun t' h' => ?_⟩
    · change (D (s.at t)).basis.det ≠ 0 at h
      rw [←hd s t] at h
      rwa [eval_det]
    · change (D (s.at t')).basis.det ≠ 0
      rw [←hd s t']
      rwa [eval_det] at h'
  · apply polynomial_matrix_rank_predicate141 (fun s => clearedMatrix (D s))
      (fun s => clearedMatrix (DP s))
    intro s t
    rw [← hd s t,← cleared_matrix_map]
    rfl

omit [DecidableEq A] [DecidableEq B] in
theorem physical_record_cleared_equiv143 {K : Type*} [Field K]
    [DecidableEq (A × B)] (D : ChartDirections K (A×B) W T V)
    (hD : D.basis.det ≠ 0) :
    Fintype.card (W×T) ≤ (clearedMatrix D).rank ↔
      Function.Surjective (actualMatrix D D.basis⁻¹).mulVec := by
  classical
  have hm := cleared_matrix D D.basis⁻¹
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD))
  have hs : (clearedMatrix D).rank=(actualMatrix D D.basis⁻¹).rank := by
    rw [hm, show D.basis.det ^ 2 • actualMatrix D D.basis⁻¹ =
      (D.basis.det ^ 2 • (1 : Matrix (W×T) (W×T) K))*actualMatrix D D.basis⁻¹ by
        rw [Matrix.smul_mul,Matrix.one_mul]]
    refine Matrix.rank_mul_eq_right_of_det_ne_zero _ _ ?_
    rw [Matrix.det_smul,Matrix.det_one,mul_one]
    exact pow_ne_zero _ (pow_ne_zero _ hD)
  rw [hs, Matrix.rank]
  change Fintype.card (W×T) ≤ Module.finrank K (LinearMap.range
    (actualMatrix D D.basis⁻¹).mulVecLin) ↔
    Function.Surjective (actualMatrix D D.basis⁻¹).mulVecLin
  let A := (actualMatrix D D.basis⁻¹).mulVecLin
  change Fintype.card (W×T) ≤ Module.finrank K (LinearMap.range A) ↔ Function.Surjective A
  rw [← LinearMap.range_eq_top]
  have hh : Module.finrank K (W×T→K)=Fintype.card (W×T) := by simp
  rw [← hh]
  exact ⟨fun h => Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm h),
    fun h => by rw [h,finrank_top]⟩

section Raw
variable {K H L B J : Type*} [Field K] [Fintype H] [Fintype L] [Fintype B]
  [DecidableEq H] [DecidableEq L] [DecidableEq B]
  {O D : B → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [∀ j, Fintype (O j)]

theorem physical_record_raw_witness143 (es : H ↪ B) (eb : ∀ j, O j⊕D j ≃ Axis H L)
    (p : ChartInputs H L B K D) :
    ∃ dx dy,
      physicalRecordDirections143 (ownerSel eb) Sum.inr (rawChart es eb p).basis
        (rawChart es eb p).selector (rawChart es eb p).domain (rawChart es eb p).frame
        (rawChart es eb p).gauge dx dy
        (normalizedWitnessMarks142 (J:=J) es p.2.1 (ownerFirst eb p) (ownerSecond K)) =
        rawChart es eb p := by
  classical
  let raw := rawChart es eb p
  choose dx dy hvel using fun (i : Outputs (Direction es O D L)) (o : Outputs O) =>
    raw_velocity_at_owner es eb p o i
  refine ⟨dx,dy,?_⟩
  have ho (v : Outputs (Direction es O D L)) (i j : Axis H L × B)
      (h : j ∉ Set.range (ownerSel eb)) : raw.owner v i j=0 := by
    rcases v with ⟨k,r⟩
    rcases r with f|⟨o,l⟩|o|g
    · rfl
    · have hh : j ≠ (eb k (.inl o),k) := fun he => h ⟨⟨k,o⟩,he.symm⟩
      change oneSlot (eb k (.inl o),k) (axisProduct (Pi.single l (1:K)) k) i j=0
      simp [oneSlot,hh]
    · have hh : j ≠ ownerSel eb o := fun he => h ⟨o,he.symm⟩
      change oneSlot (ownerSel eb o) (axisProduct (ownerFirst eb p o) k) i j=0
      simp [oneSlot,hh]
    · rfl
  change ChartDirections.mk _ raw.selector raw.domain raw.frame _ raw.gauge=raw
  change ChartDirections.mk _ raw.selector raw.domain raw.frame _ raw.gauge =
    ChartDirections.mk raw.basis raw.selector raw.domain raw.frame raw.owner raw.gauge
  congr 1
  · ext i j
    by_cases h : j ∈ Set.range (ownerSel eb)
    · simp only [Matrix.of_apply,dif_pos h,normalizedWitnessMarks142,Sum.elim_inr]
      have hh := congrFun (raw_base_owner es eb p (Classical.choose h)) i
      rw [Matrix.col_apply,Classical.choose_spec h] at hh
      exact hh.symm
    · rw [Matrix.of_apply,dif_neg h]
  · funext v
    ext i j
    by_cases h : j ∈ Set.range (ownerSel eb)
    · simp only [Matrix.of_apply,dif_pos h,normalizedWitnessMarks142,Sum.elim_inr]
      have hh := congrFun (hvel v (Classical.choose h)) i
      rw [Matrix.col_apply,Classical.choose_spec h] at hh
      exact hh.symm
    · rw [Matrix.of_apply,dif_neg h]
      exact (ho v i j h).symm

#print axioms physical_record_raw_witness143

theorem actual_record_rank_on_fixed_anchor143 [Infinite K] [Fintype J] [DecidableEq J]
    (es : H ↪ B) (eb : ∀ j, O j⊕D j ≃ Axis H L)
    (p : ChartInputs H L B K D)
    (M : Matrix (Rim H L B) (Rim H L B) K)
    (hM : (rawChart es eb p).basis * M=1)
    (hp : Function.Surjective (actualMatrix (rawChart es eb p) M).mulVec)
    (d : ℕ) (upper : ∀ s : MarkedState141 K (H⊕Outputs O) (Axis H L) B J, s.jac.rank ≤ d)
    (a : MarkedState141 K (H⊕Outputs O) (Axis H L) B J) (ha : a.jac.rank=d)
    (haX : ∀ h : H, a.x (.inl h)=Pi.single (.inl h) 1)
    (haY : ∀ h : H, a.y (.inl h)=p.2.1.col (es h)) :
    ∃ dx dy, ∃ s : MarkedState141 K (H⊕Outputs O) (Axis H L) B J, s.good d ∧
      (∀ h : H, s.x (.inl h)=Pi.single (.inl h) 1) ∧
      (∀ h : H, s.y (.inl h)=p.2.1.col (es h)) ∧
      let raw := rawChart es eb p
      let D := physicalRecordDirections143 (ownerSel eb) Sum.inr raw.basis raw.selector
        raw.domain raw.frame raw.gauge dx dy s
      D.basis.det ≠ 0 ∧ Function.Surjective (actualMatrix D D.basis⁻¹).mulVec := by
  classical
  let raw := rawChart es eb p
  let b := normalizedWitnessMarks142 (J:=J) es p.2.1 (ownerFirst eb p) (ownerSecond K)
  obtain ⟨dx,dy,hRaw⟩ := physical_record_raw_witness143 (J:=J) es eb p
  let P := physicalRecordDirections143 (I:=H⊕Outputs O) (C:=J) (ownerSel eb) Sum.inr raw.basis raw.selector
    raw.domain raw.frame raw.gauge dx dy
  have he : P b=raw := hRaw
  let test := fun s => (P s).basis.det ≠ 0 ∧
    Fintype.card (Outputs D × RecordDomain H L B) ≤ (clearedMatrix (P s)).rank
  have hTest : PolyOpenTest141 test :=
    physical_record_open143 (C:=J) (ownerSel eb) Sum.inr raw.basis raw.selector
      raw.domain raw.frame raw.gauge dx dy
  have hB : raw.basis.det ≠ 0 := isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse hM)
  have hM' : raw.basis⁻¹=M := by
    calc
      raw.basis⁻¹=raw.basis⁻¹*(raw.basis*M) := by rw [hM,Matrix.mul_one]
      _=M := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),
        Matrix.one_mul]
  have hb : test b := by
    change (P b).basis.det ≠ 0 ∧ _
    rw [he]
    exact ⟨hB,(physical_record_cleared_equiv143 raw hB).mpr (by simpa only [hM'] using hp)⟩
  obtain ⟨s,hs,ht,hx,hy⟩ := fixed_anchor_join_mark_open143
    (fun h : H => (Sum.inl h : H⊕Outputs O)) (fun h => Pi.single (.inl h) (1:K))
    (fun h => p.2.1.col (es h)) d upper test hTest a b ha hb rfl haX (fun _ => rfl)
    haY (fun _ => rfl)
  exact ⟨dx,dy,s,hs,hx,hy,ht.1,(physical_record_cleared_equiv143 (P s) ht.1).mp ht.2⟩

#print axioms actual_record_rank_on_fixed_anchor143

end Raw
#print axioms physical_record_open143
#print axioms physical_record_cleared_equiv143
#print axioms physical_record_directions_eval143
end
end RectangularH3.Projective

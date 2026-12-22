import X2MixedOwnerSourcePoly0338
import X2CotypeRawOpen1352
namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.Contact
variable {K G J₀ Ω : Type*} [Field K] [Fintype G]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G → Type*}
variable [∀g,Fintype (W g)] [∀g,Fintype (WP g)] [∀g,Fintype (WC g)]
local notation "Slots" =>
  (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g)
    (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σ g, Slots g))
local notation "R" => MvPolynomial Raw K

/-- Original wp and wc coefficients, on the very same chart, generically
form a basis of the W-coordinate space. The two matrices are not selected
independently after applying the receiver quotients. -/
theorem x2_mixed_marked_complement_open0450
    (hCard : ∀u,Fintype.card (W u)=Fintype.card (WP u)+Fintype.card (WC u)) :
    Generic (fun t : Raw→K=>∀u, Function.Bijective
      (Matrix.fromCols
        (fun a d=>t (.inr ⟨u,.wp a d⟩) : Matrix (W u) (WP u) K)
        (fun a c=>t (.inr ⟨u,.wc a c⟩) : Matrix (W u) (WC u) K)).mulVecLin) := by
  classical
  apply generic_forall
  intro u
  let e : W u≃WP u⊕WC u := Fintype.equivOfCardEq (by rw [Fintype.card_sum];exact hCard u)
  let m : Matrix (W u) (WP u⊕WC u) R :=
    Matrix.fromCols (fun a d=>X (.inr ⟨u,.wp a d⟩)) (fun a c=>X (.inr ⟨u,.wc a c⟩))
  let P : Matrix (WP u⊕WC u) (WP u⊕WC u) R := m.submatrix e.symm _root_.id
  let v : Slots u→K := fun
    | .wp a d => if e a=.inl d then 1 else 0
    | .wc a c => if e a=.inr c then 1 else 0
    | _ => 0
  let t₀ : Raw→K := Sum.elim 0 (fun q=>if h:q.1=u then v (h ▸ q.2) else 0)
  have hP : P.map (eval t₀)=1 := by
    ext i j
    cases j with
    | inl j =>
      change eval t₀ (X (.inr ⟨u,.wp (e.symm i) j⟩)) = _
      simp [t₀,v,Matrix.one_apply]
    | inr j =>
      change eval t₀ (X (.inr ⟨u,.wc (e.symm i) j⟩)) = _
      simp [t₀,v,Matrix.one_apply]
  have hd : eval t₀ P.det ≠ 0 := by
    rw [(eval t₀).map_det]
    change (P.map (eval t₀)).det≠0
    rw [hP,Matrix.det_one]
    exact one_ne_zero
  refine ⟨P.det,fun h=>hd (by rw [h,map_zero]),fun t ht=>?_⟩
  let M : Matrix (W u) (WP u⊕WC u) K :=
    Matrix.fromCols (fun a d=>t (.inr ⟨u,.wp a d⟩)) (fun a c=>t (.inr ⟨u,.wc a c⟩))
  have hEval : P.map (eval t)=M.submatrix e.symm _root_.id := by
    ext i j
    cases j
    · exact eval_X _
    · exact eval_X _
  rw [(eval t).map_det] at ht
  change (P.map (eval t)).det≠0 at ht
  rw [hEval] at ht
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)
  have hI := Matrix.mulVec_injective_iff_isUnit.mpr hu
  have hS := Matrix.mulVec_surjective_iff_isUnit.mpr hu
  change Function.Bijective M.mulVec
  have hr (x : WP u⊕WC u→K) :
      (M.submatrix e.symm _root_.id).mulVec x = (M.mulVec x) ∘ e.symm := rfl
  refine ⟨fun x y h=>hI (by rw [hr,hr,h]),fun y=>?_⟩
  obtain ⟨x,hx⟩ := hS (y ∘ e.symm)
  refine ⟨x,?_⟩
  rw [hr] at hx
  funext a
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun hx (e a)
#print axioms x2_mixed_marked_complement_open0450
end RectangularH3.X2

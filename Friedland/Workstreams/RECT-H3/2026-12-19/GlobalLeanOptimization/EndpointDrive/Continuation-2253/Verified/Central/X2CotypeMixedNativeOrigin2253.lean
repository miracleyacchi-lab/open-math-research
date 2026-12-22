import X2CotypeActualNativeChart1444
import X2CotypeFullPolynomialRead1444
import Mathlib.Algebra.MvPolynomial.Rename

namespace RectangularH3.X2
open Matrix MvPolynomial
open scoped BigOperators

variable {K G I₀ J₀ I J Ω : Type*} [Field K]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)] [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]

local notation "F" => Site0203 B Q T
local notation "Slots" =>
  (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g)
    (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σ g, Slots g))



/-- Literal common raw chart. None uses the existing anchor in place
of the absent star, with no extra label and no new coordinate. For a
starless owner WP must be empty, so this scalar changes no column. -/
def x2CotypeMixedNativeChart2253 (star : ∀g,Option (Q g ⊕ T g))
    (e : ∀g,F g ≃ W g ⊕ (WP g ⊕ OC g) ⊕ EC g)
    (Next : (Ω → K) → ∀g, Matrix I₀ (V₁ g) K)
    (Out : (Ω → K) → ∀g, Matrix I₀ (V₂ g) K)
    (Own : (Ω → K) → ∀g, Matrix I₀ (V₃ g) K)
    (t : Raw → K) : NativeCoord0203 G I₀ J₀ B Q T W WP WC → K :=
  let x := t ∘ Sum.inl
  let z (g : G) (i : Slots g) := t (.inr ⟨g,i⟩)
  x2CotypeNativeCoordinates1419
    (fun g i => z g (.slope i)) (fun g i => z g (.speed i))
    (fun g =>
      let S := (cotypeFullOutSource1444 (cotypeBasicLift1444 (fun b j => z g (.w b j)))
        (fun i j => z g (.wp i j))
        (cotypeBasicCleared1419 (fun b => z g (.slope (.inl b)))
          ((star g).elim (z g .anchor) (fun j => z g (.slope (.inr j)))))
        (fun i j => z g (.outRest i j)) (fun i j => z g (.rest i j))).submatrix id (e g)
      (cotypeTarget1419 (Next x g) (Out x g) (Own x g) (fun i j => z g (.nxtCoef i j))
        (fun i j => z g (.outCoef i j)) (fun i j => z g (.ownCoef i j))).submatrix id (e g) *
        S.adjugate)
    (fun g i j => z g (.third i j))
    (fun g i j => z g (.w i j))
    (fun g i j => ∑ k : W g, z g (.w i k) * z g (.wp k j))
    (fun g i j => ∑ k : W g, z g (.w i k) * z g (.wc k j))
    (fun g => z g .anchor)

/-- One polynomial origin on the actual raw variables, including the
full Out complement. No native y-coordinate is an independent variable. -/
noncomputable def x2CotypeMixedNativeOrigin2253 (star : ∀g,Option (Q g ⊕ T g))
    (e : ∀g,F g ≃ W g ⊕ (WP g ⊕ OC g) ⊕ EC g)
    (Next : ∀g, Matrix I₀ (V₁ g) (MvPolynomial Ω K))
    (Out : ∀g, Matrix I₀ (V₂ g) (MvPolynomial Ω K))
    (Own : ∀g, Matrix I₀ (V₃ g) (MvPolynomial Ω K)) :
    NativeCoord0203 G I₀ J₀ B Q T W WP WC → MvPolynomial Raw K :=
  let v (g : G) (i : Slots g) : MvPolynomial Raw K := X (.inr ⟨g,i⟩)
  x2CotypeNativeCoordinates1419
    (fun g i => v g (.slope i)) (fun g i => v g (.speed i))
    (fun g => x2CotypeFullPolynomialFrame1444 (fun i => v g (.slope (.inl i)))
      ((star g).elim (v g .anchor) (fun j => v g (.slope (.inr j))))
      (fun i j => Sum.elim (fun b => v g (.w b j)) (fun _ => 0) i)
      (fun i j => v g (.wp i j)) (fun i j => v g (.outRest i j)) (fun i j => v g (.rest i j)) (e g)
      ((Next g).map (rename Sum.inl)) ((Out g).map (rename Sum.inl)) ((Own g).map (rename Sum.inl))
      (fun i j => v g (.nxtCoef i j)) (fun i j => v g (.outCoef i j)) (fun i j => v g (.ownCoef i j)))
    (fun g i j => v g (.third i j))
    (fun g i j => v g (.w i j))
    (fun g i j => ∑ k : W g, v g (.w i k) * v g (.wp k j))
    (fun g i j => ∑ k : W g, v g (.w i k) * v g (.wc k j))
    (fun g => v g .anchor)

private theorem cotype_mixed_ambient_slot_read2253 {L X Y : Type*}
    (M : Matrix X Y (MvPolynomial Ω K)) (t : (Ω ⊕ L) → K) :
    (M.map (rename Sum.inl)).map (eval t) = M.map (eval (t ∘ Sum.inl)) := by
  ext i j
  exact MvPolynomial.eval_rename Sum.inl t (M i j)

/-- Concrete polynomial evaluation gives the literal physical native
coordinate record, so continuation can consume its existing hInv interface. -/
theorem x2_cotype_mixed_native_origin_read2253 (star : ∀g,Option (Q g ⊕ T g))
    (e : ∀g,F g ≃ W g ⊕ (WP g ⊕ OC g) ⊕ EC g)
    (Next : ∀g, Matrix I₀ (V₁ g) (MvPolynomial Ω K))
    (Out : ∀g, Matrix I₀ (V₂ g) (MvPolynomial Ω K))
    (Own : ∀g, Matrix I₀ (V₃ g) (MvPolynomial Ω K))
    (t : Raw → K) :
    (fun i => eval t (x2CotypeMixedNativeOrigin2253 star e Next Out Own i)) =
      x2CotypeMixedNativeChart2253 star e (fun x g => (Next g).map (eval x))
        (fun x g => (Out g).map (eval x)) (fun x g => (Own g).map (eval x)) t := by
  let v (g : G) (i : Slots g) : MvPolynomial Raw K := X (.inr ⟨g,i⟩)
  have ev (g : G) (i : Slots g) : eval t (v g i) = t (.inr ⟨g,i⟩) := eval_X _
  have lift_eval (g : G) :
      (fun (i : F g) (j : W g) => eval t (Sum.elim
        (fun b => v g (.w b j)) (fun _ => 0) i)) =
      cotypeBasicLift1444 (fun b j => t (.inr ⟨g,.w b j⟩)) := by
    funext i j
    cases i with
    | inl b => exact ev g (.w b j)
    | inr _ => exact map_zero (eval t)
  funext i
  cases i with
  | y g j k =>
    have he := x2_cotype_full_polynomial_frame_read1444
      (fun i => v g (.slope (.inl i))) ((star g).elim (v g .anchor) (fun j => v g (.slope (.inr j))))
      (fun i j => Sum.elim (fun b => v g (.w b j)) (fun _ => 0) i)
      (fun i j => v g (.wp i j)) (fun i j => v g (.outRest i j)) (fun i j => v g (.rest i j)) (e g)
      ((Next g).map (rename Sum.inl)) ((Out g).map (rename Sum.inl)) ((Own g).map (rename Sum.inl))
      (fun i j => v g (.nxtCoef i j)) (fun i j => v g (.outCoef i j)) (fun i j => v g (.ownCoef i j)) t
    have hSlope : (eval t ∘ fun i : B g => v g (.slope (.inl i))) =
        (fun i => t (.inr ⟨g,.slope (.inl i)⟩)) :=
      funext (fun i => ev g (.slope (.inl i)))
    rw [cotype_mixed_ambient_slot_read2253,cotype_mixed_ambient_slot_read2253,
      cotype_mixed_ambient_slot_read2253,hSlope] at he
    have hStar : eval t ((star g).elim (v g .anchor) (fun j => v g (.slope (.inr j)))) =
        (star g).elim (t (.inr ⟨g,.anchor⟩)) (fun j => t (.inr ⟨g,.slope (.inr j)⟩)) := by
      cases h : star g with
      | none => exact ev g .anchor
      | some j => exact ev g (.slope (.inr j))
    simp only [Matrix.map,hStar,ev,lift_eval] at he
    exact congrFun (congrFun he k) j
  | wp g j k =>
    change eval t (∑ l : W g, v g (.w k l) * v g (.wp l j)) =
      ∑ l : W g, t (.inr ⟨g,.w k l⟩) * t (.inr ⟨g,.wp l j⟩)
    simp only [map_sum,map_mul,ev]
  | wc g j k =>
    change eval t (∑ l : W g, v g (.w k l) * v g (.wc l j)) =
      ∑ l : W g, t (.inr ⟨g,.w k l⟩) * t (.inr ⟨g,.wc l j⟩)
    simp only [map_sum,map_mul,ev]
  | slope g j => exact ev g (.slope j)
  | speed g j => exact ev g (.speed j)
  | z g j k => exact ev g (.third j k)
  | w g j k => exact ev g (.w k j)
  | anchor g => exact ev g .anchor

#print axioms x2_cotype_mixed_native_origin_read2253
end RectangularH3.X2

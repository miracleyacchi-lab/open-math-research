import X2CotypeFullPolynomialRead1444
import X2CotypeOwnerAssignment1444

namespace RectangularH3.X2
open Matrix MvPolynomial

variable {K σ B T Z A D U E H V₁ V₂ V₃ : Type*} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]

local notation "F" => (B ⊕ T)
local notation "Slot" => CotypeOwnerSlot1444 B T Z A D U E H V₁ V₂ V₃
local notation "R" => MvPolynomial σ K

/-- Literal determinant bank of the same owner source under a slot
substitution from the shared raw ring. -/
noncomputable def cotypeOwnerSourcePoly1858 (v : Slot → R) (star : T)
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E) : Matrix F F R :=
  (cotypeFullOutSource1444 (fun i j => Sum.elim (fun b => v (.w b j)) (fun _ => 0) i)
    (fun i j => v (.wp i j))
    (cotypeBasicCleared1419 (fun b => v (.slope (.inl b))) (v (.slope (.inr star))))
    (fun i j => v (.outRest i j)) (fun i j => v (.rest i j))).submatrix id e

theorem x2_cotype_owner_source_poly_read1858 (v : Slot → R) (star : T)
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E) (t : σ → K) :
    (cotypeOwnerSourcePoly1858 v star e).map (eval t) =
      cotypeOwnerSource1444 (eval t ∘ v) star e := by
  let f := eval t
  have hL : (show Matrix F A R from fun i j =>
      Sum.elim (fun b => v (.w b j)) (fun _ => 0) i).map f =
      cotypeBasicLift1444 (fun i j => f (v (.w i j))) := by
    ext i j
    cases i with
    | inl i => rfl
    | inr i => exact map_zero f
  have hD : (Matrix.diagonal (cotypeBasicCleared1419 (T:=T)
      (fun b => v (.slope (.inl b))) (v (.slope (.inr star))))).map f =
      Matrix.diagonal (cotypeBasicCleared1419 (T:=T)
        (fun b => f (v (.slope (.inl b)))) (f (v (.slope (.inr star))))) := by
    rw [Matrix.diagonal_map (map_zero f)]
    exact congrArg Matrix.diagonal (funext
      (x2_cotype_basic_cleared_eval1444
        (fun b => v (.slope (.inl b))) (v (.slope (.inr star))) t))
  let W : Matrix F A R := fun i j => Sum.elim (fun b => v (.w b j)) (fun _ => 0) i
  let WP : Matrix A D R := fun i j => v (.wp i j)
  let o : Matrix F U R := fun i j => v (.outRest i j)
  let e₀ : Matrix F E R := fun i j => v (.rest i j)
  let d := cotypeBasicCleared1419 (T:=T)
             (fun b => v (.slope (.inl b))) (v (.slope (.inr star)))
  have hW : W.map f = cotypeBasicLift1444 (fun i j => f (v (.w i j))) := hL
  have hd : (Matrix.diagonal d).map f =
      Matrix.diagonal (cotypeBasicCleared1419 (T:=T)
        (fun b => f (v (.slope (.inl b)))) (f (v (.slope (.inr star))))) := hD
  have hp : (cotypeFullOutSource1444 W WP d o e₀).map f =
      cotypeFullOutSource1444 (cotypeBasicLift1444 (fun i j => f (v (.w i j))))
        (WP.map f) (cotypeBasicCleared1419
          (fun b => f (v (.slope (.inl b)))) (f (v (.slope (.inr star)))))
        (o.map f) (e₀.map f) := by
    unfold cotypeFullOutSource1444
    rw [Matrix.fromCols_map,Matrix.fromCols_map,Matrix.fromCols_map]
    simp only [Matrix.map_mul (f := f),hd,hW]
  exact congrArg (fun M : Matrix F (A ⊕ (D ⊕ U) ⊕ E) K => M.submatrix id e) hp

#print axioms x2_cotype_owner_source_poly_read1858
end RectangularH3.X2

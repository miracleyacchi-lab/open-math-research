import X2CotypePhysicalTargetPoint1419
import X2CotypeNeighborQuot1702

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap
variable {G : Type} {b : ℕ} {m : G → ℕ}
local notation "Ω" => CotypeCoord1352 G b m

/-- Exact full owner and pair intersections at one common evaluated
cotype point. The actual quotient kernel is kept with the two banks. -/
theorem x2_cotype_actual_banks1949 (x : Ω → ℂ) (u n o : G) :
    let own := fun j => cotypeOwnerRaw1352 (K:=ℂ) (m:=m) (b:=b) j
    let U := fun j => (cotypeOwnerEval1352 x j).mulVecLin.range
    let C := fun j => (own j).map (eval x)
    let V := fun j => (cotypeUniversalIntersection1352 (own u) (own j)).map (eval x)
    (∀j,Function.Injective (cotypeOwnerEval1352 x j).mulVec) →
    U u ⊔ U n = ⊤ → U u ⊔ U o = ⊤ →
    (∀j,(C j).mulVecLin.range = U j) ∧
    (∀j,finrank ℂ (U j) = m j) ∧
    (V n).mulVecLin.range = U u ⊓ U n ∧
    (V o).mulVecLin.range = U u ⊓ U o ∧
    (cotypeNeighborQuot1702 x n).ker = U n := by
  intro own U C V hi hn ho
  have hc (j : G) : (C j).mulVecLin.range = U j :=
    congrArg (fun M : Matrix (Fin b) (Fin (m j)) ℂ => M.mulVecLin.range) (cotype_owner_eval1352 x j)
  have hd (j : G) : finrank ℂ (U j) = m j :=
    (LinearMap.finrank_range_of_inj (f:=(cotypeOwnerEval1352 x j).mulVecLin) (hi j)).trans
      (Module.finrank_fin_fun ℂ)
  have hV (j : G) (h : U u ⊔ U j = ⊤) : (V j).mulVecLin.range = U u ⊓ U j := by
    rw [← hc u,← hc j]
    exact cotype_physical_target_point1419 (own u) (own j) x (by rw [hc,hc]; exact h)
  exact ⟨hc,hd,hV n hn,hV o ho,(cotype_neighbor_quot1702 x n (hd n)).1⟩

#print axioms x2_cotype_actual_banks1949
end RectangularH3.X2

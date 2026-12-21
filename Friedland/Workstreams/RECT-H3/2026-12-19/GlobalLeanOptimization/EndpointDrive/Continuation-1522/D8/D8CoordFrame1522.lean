import D8CoordRoster1522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def colEq : Fin 57 ⊕ Fin 57 ≃ Fin 114 := finSumFinEquiv
def nn (w : Fin 114) (f : Fin 57) : Nat :=
  (colEq.symm w).elim (fun i => topN i f) (fun g => if g=f then 1 else 0)
def reducedN (w : Fin 114) (f : Fin 57) : ZMod 1009 := (nn w f : ZMod 1009)
def fullN : Matrix (Fin 38 × Fin 13) (Fin 57) (ZMod 1009) :=
  fun c f => (e.symm c).elim (fun _ => 0) (fun w => reducedN w f)
def pick (f : Fin 57) : Fin 38 × Fin 13 := e (.inr (colEq (.inr f)))
theorem free_pick1522 (f g : Fin 57) : fullN (pick f) g = if f=g then 1 else 0 := by
  simp only [fullN,pick,Equiv.symm_apply_apply,Sum.elim_inr,reducedN,nn]
  split <;> rfl
theorem pivot_read1522 (i j : Fin 57) : reducedN (colEq (.inl i)) j = (topN i j : ZMod 1009) := by
  simp only [reducedN, nn, Equiv.symm_apply_apply, Sum.elim_inl]
theorem free_read1522 :
    Matrix.submatrix reducedN (fun f => colEq (.inr f)) id = 1 := by
  ext f g
  change reducedN (colEq (.inr f)) g = _
  simp only [reducedN, nn, Equiv.symm_apply_apply, Sum.elim_inr, Matrix.one_apply]
  split <;> rfl
#print axioms free_pick1522
#print axioms free_read1522

end RectangularH3.D8Coordinate1522

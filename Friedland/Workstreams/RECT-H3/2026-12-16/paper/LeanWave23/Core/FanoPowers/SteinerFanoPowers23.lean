import SteinerProduct23
import SteinerCatalog23

namespace RectangularH3.ShortPencil.Steiner

noncomputable section

def fanoOp (i j : Fin 7) : Fin 7 :=
  ![![0,2,1,4,3,6,5],
    ![2,1,0,5,6,3,4],
    ![1,0,2,6,5,4,3],
    ![4,5,6,3,0,1,2],
    ![3,6,5,0,4,2,1],
    ![6,3,4,1,2,5,0],
    ![5,4,3,2,1,0,6]] i j

theorem fanoOp_idem : ∀ i, fanoOp i i=i := by decide +kernel

theorem fanoOp_comm : ∀ i j, fanoOp i j=fanoOp j i := by decide +kernel

theorem fanoOp_inv : ∀ i j, fanoOp i (fanoOp i j)=j := by decide +kernel

def fanoLaw : SteinerLaw (Fin 7) := ⟨fanoOp,fanoOp_idem,fanoOp_comm,fanoOp_inv⟩

def fanoOrderEquiv (j : ℕ) : (Fin j → Fin 7) ≃ Fin (7^j) :=
  Fintype.equivFinOfCardEq (by simp)

def fanoPowerLaw (j : ℕ) : SteinerLaw (Fin (7^j)) :=
  (fanoLaw.power j).reindex (fanoOrderEquiv j)

def sevenS : ℕ → ℕ
  | 0 => 2
  | k+1 => 7*sevenS k+2

theorem sevenS_pos (k : ℕ) : 0<sevenS k := by cases k <;> simp [sevenS]

theorem seven_order (k : ℕ) : 7^(k+1)=3*sevenS k+1 := by
  induction k with
  | zero => decide
  | succ k hk =>
    rw [show 7^(k+1+1)=7^(k+1)*7 by rw [pow_succ],hk,sevenS]
    ring

/-- An unbounded, non-binary source of checked Steiner head orders. The
finite Fano law is checked once; arbitrary powers preserve the law. -/
theorem seven_design (k : ℕ) :
    ∃ m, Nonempty (Design (3*sevenS k+1) m) := by
  rw [←seven_order]
  exact ⟨_,⟨designOfLaw _ (fanoPowerLaw (k+1))⟩⟩

theorem seven_catalog_sound (K : List ℕ) : CatalogSound (K.map sevenS) := by
  intro s h
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  exact ⟨sevenS_pos k,seven_design k⟩

theorem seven_gate_grid {k a b c r : ℕ} (H : CatalogGate (sevenS k) a b c r) : GridSpan a b c r := by
  obtain ⟨m,⟨D⟩⟩ := seven_design k
  exact catalog_gate_grid (sevenS_pos k) D H

#print axioms seven_design
#print axioms seven_catalog_sound
#print axioms seven_gate_grid
end
end RectangularH3.ShortPencil.Steiner

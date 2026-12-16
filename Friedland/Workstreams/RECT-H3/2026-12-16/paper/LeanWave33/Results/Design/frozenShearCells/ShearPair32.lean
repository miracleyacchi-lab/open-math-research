import ShearBlock32

/-! Each double row is paired with one singleton on each free column.
The common anchor is filled first, whether it lies in a pair or in an
old triple. The second column direction then separates all other pairs. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

def Linked (S : Lab s d f) (j : Col s d f) (p : Fin d) (i : Fin s) :=
  (∀ w, cell (.inr p) j w ∈ S) ∧ (∀ w, cell (.inl i) j w ∈ S)

set_option maxHeartbeats 180000 in
theorem paired (a i : Fin s) (p : Fin d) (j : Col s d f) :
    Pack 1 (fun S : Lab s d f => Owned a S →
      (i=a ∨ ∀ w, cell (.inl a) j w ∈ S) → Linked S j p i) := by
  let X : Row s d → ℂ := e (.inr p)+(2:ℂ) • e (.inl i)
  refine Pack.one X (e j) ?_
  intro S prod H back
  have link (w) : cell (.inr p) j w + (2:ℂ) • cell (.inl i) j w ∈ S := by
    convert prod w using 1
    funext z
    simp only [X,cell,ten,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have plain (w) (m : cell (.inr p) j w ∈ S) : cell (.inl i) j w ∈ S := by
    have z := (S.add_mem_iff_right m).mp (link w)
    have nz : (2:ℂ)≠0 := by norm_num
    have M := S.smul_mem (2:ℂ)⁻¹ z
    rw [inv_smul_smul₀ nz] at M
    exact M
  have fir := plain _ (H.first p j)
  have sec : cell (.inl i) j (dir (s:=s) (.inr (p,true))) ∈ S := by
    rcases back with rfl|back
    · have M := S.sub_mem (link (dir (s:=s) (.inr (p,true)))) (H.second p j)
      rw [add_sub_add_left_eq_sub,two_smul,add_sub_cancel_right] at M
      exact M
    · exact plain _ ((S.add_mem_iff_left (back _)).mp (H.second p j))
  have old := triple S (show (Sum.inl i : Owner s d)≠.inr (p,false) by simp)
    (show (Sum.inl i : Owner s d)≠.inr (p,true) by simp) (by simp)
    (H.oldRow i j) fir sec
  exact ⟨fun w => (S.add_mem_iff_left (S.smul_mem (2:ℂ) (old w))).mp (link w),old⟩

#print axioms paired
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear

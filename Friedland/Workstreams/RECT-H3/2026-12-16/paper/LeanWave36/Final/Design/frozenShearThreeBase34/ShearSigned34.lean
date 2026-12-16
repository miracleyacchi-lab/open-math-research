import ShearStrip33

/-! Even when the reserve includes the anchor, the *difference* between a
doubled row and its mate is a known vector.  This is the missing invariant
when the ordinary palette of three distinct non-anchor colours is empty. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

def Tie (S : Lab s d f) (j : Col s d f) (p : Fin d) (i : Fin s) :=
  ∀ w, cell (.inr p) j w - cell (.inl i) j w ∈ S

theorem tie (p : Fin d) (i : Fin s) (j : Col s d f) :
    Pack 1 (fun S => Tie S j p i) := by
  refine Pack.one (e (.inr p)-e (.inl i)) (e j) ?_
  intro S prod w
  convert prod w using 1
  funext x
  simp only [ten,cell,Pi.sub_apply]
  ring

theorem Tie.resolve {p : Fin d} {a i : Fin s} {j : Col s d f} {S : Lab s d f}
    (V : Tie S j p i) (H : Owned a S) (back : i=a ∨ ∀ w, cell (.inl a) j w ∈ S) :
    Linked S j p i := by
  have useD (w) (d : cell (.inr p) j w ∈ S) : cell (.inl i) j w ∈ S := by
    have X := S.sub_mem d (V w)
    rwa [sub_sub_cancel] at X
  have one := useD _ (H.first p j)
  have sec : cell (.inl i) j (dir (s:=s) (.inr (p,true))) ∈ S := by
    rcases back with rfl|B
    · have h := S.sub_mem (H.second p j) (V (dir (s:=s) (.inr (p,true))))
      have h2 : (2:ℂ) • cell (.inl i) j (dir (s:=s) (.inr (p,true))) ∈ S := by
        rw [two_smul]
        convert h using 1
        abel
      have M := S.smul_mem (2:ℂ)⁻¹ h2
      rwa [inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)] at M
    · exact useD _ ((S.add_mem_iff_left (B _)).mp (H.second p j))
  have old := triple S (show (Sum.inl i : Owner s d)≠.inr (p,false) by simp)
    (show (Sum.inl i : Owner s d)≠.inr (p,true) by simp) (by simp)
    (H.oldRow i j) one sec
  exact ⟨fun w => by simpa only [sub_add_cancel] using S.add_mem (V w) (old w),old⟩

#print axioms tie
#print axioms Tie.resolve
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear

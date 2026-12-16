import OldArmsG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {a b c r : ℕ}
def supportLin (i : Fin a) : (CornerRow b c → ℂ) →ₗ[ℂ] Small a b c where
  toFun := support i
  map_add' _ _ := by funext j; by_cases h : j=i <;> simp [support,h]
  map_smul' _ _ := by funext j; by_cases h : j=i <;> simp [support,h]

theorem supportRow (e : Fin r → Bool → Fin a) (h : ∀ t, e t false ≠ e t true)
    (p : Par a b c r → ℂ) (i : Fin a) :
    rowSpace e i p ≤ (qSpace e p).comap (supportLin i) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  change support i (rowCol e i p t) ∈ qSpace e p
  rcases t with ⟨s,f⟩ | ((j | l) | (j | f))
  · cases f
    · convert oldYQ e h p i s using 2
      funext q
      rcases q with ⟨f,g⟩ | ⟨j,f⟩ | ⟨f,l⟩ <;> cases f <;> simp [strip,rowCol,rowM]
    · convert oldZQ e h p i s using 2
      funext q
      rcases q with ⟨f,g⟩ | ⟨j,f⟩ | ⟨f,l⟩ <;> cases f <;> simp [strip,rowCol,rowM]
  · convert ownQ e p i (fun k => if j=k then 1 else 0) 0 using 2
    funext q
    rcases q with ⟨f,g⟩ | ⟨j,f⟩ | ⟨f,l⟩ <;> cases f <;> simp [ownStrip,rowCol,rowM]
  · convert ownQ e p i 0 (fun k => if l=k then 1 else 0) using 2
    funext q
    rcases q with ⟨f,g⟩ | ⟨j,f⟩ | ⟨f,l⟩ <;> cases f <;> simp [ownStrip,rowCol,rowM]
  · convert radialQ e p i j using 2
    funext q
    rcases q with ⟨f,g⟩ | ⟨l,g⟩ | ⟨f,l⟩ <;> simp [radial,rowCol,rowM,gap]
  · cases f
    · convert pivYQ e p i using 2
      funext q
      rcases q with ⟨f,g⟩ | ⟨l,f⟩ | ⟨f,l⟩ <;> cases f <;> simp [pivotY,rowCol,rowM]
    · convert pivZQ e p i using 2
      funext q
      rcases q with ⟨f,g⟩ | ⟨l,g⟩ | ⟨g,l⟩ <;> cases g <;> simp [pivotZ,rowCol,rowM]

theorem quotient_open (e : Fin r → Bool → Fin a) (ha : 2 ≤ a)
    (h : ∀ t, e t false ≠ e t true)
    (hd : ∀ i : Fin a, b-Fintype.card (Inc r e i)+(c-Fintype.card (Inc r e i)) ≤ a-2) :
    Contact.Generic (fun p : Par a b c r → ℂ => qSpace e p = ⊤) := by
  apply Contact.Generic.mono (row_generic e ha h hd)
  intro p hp
  apply top_unique
  intro f _
  apply Q_rows_mem
  intro i
  apply supportRow e h p i
  rw [hp i]
  trivial
#print axioms quotient_open
end
end RectangularH3.G59

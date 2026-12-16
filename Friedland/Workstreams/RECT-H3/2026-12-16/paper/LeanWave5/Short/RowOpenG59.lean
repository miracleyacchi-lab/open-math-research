import RowMatrixG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {a b c r : ℕ}
variable (e : Fin r → Bool → Fin a) (i : Fin a) (p : Par a b c r → ℂ)
abbrev yOld (t : Fin r) (j : Fin b) := p (.inl t,.inl j)
abbrev zOld (t : Fin r) (l : Fin c) := p (.inl t,.inr l)
abbrev yNew (t : Fin a) (j : Fin b) := p (.inr t,.inl j)
abbrev zNew (t : Fin a) (l : Fin c) := p (.inr t,.inr l)

theorem oldY_mem (s : Inc r e i) : strip (yOld p s.val.1) 0 ∈ rowSpace e i p := by
  convert anyCol e i p (.inl (s,false)) using 1
  funext w
  rcases w with ⟨f,g⟩ | ⟨j,f⟩ | ⟨f,l⟩
  · simp [strip,rowCol,rowM]
  · cases f <;> simp [strip,rowCol,rowM]
  · cases f <;> simp [strip,rowCol,rowM]
theorem oldZ_mem (s : Inc r e i) : strip 0 (zOld p s.val.1) ∈ rowSpace e i p := by
  convert anyCol e i p (.inl (s,true)) using 1
  funext w
  rcases w with ⟨f,g⟩ | ⟨j,f⟩ | ⟨f,l⟩
  · simp [strip,rowCol,rowM]
  · cases f <;> simp [strip,rowCol,rowM]
  · cases f <;> simp [strip,rowCol,rowM]
theorem own_mem (Y : Fin b → ℂ) (Z : Fin c → ℂ) :
    ownStrip Y Z ∈ rowSpace e i p := by
  classical
  have h₁ := (rowSpace e i p).sum_mem (t := Finset.univ)
    (fun j _ => (rowSpace e i p).smul_mem (Y j) (anyCol e i p (.inr (.inl (.inl j)))))
  have h₂ := (rowSpace e i p).sum_mem (t := Finset.univ)
    (fun l _ => (rowSpace e i p).smul_mem (Z l) (anyCol e i p (.inr (.inl (.inr l)))))
  convert (rowSpace e i p).add_mem h₁ h₂ using 1
  funext w
  rcases w with ⟨f,g⟩ | ⟨j,f⟩ | ⟨f,l⟩
  · simp [ownStrip,rowCol,rowM]
  · cases f <;> simp [ownStrip,rowCol,rowM,mul_ite]
  · cases f <;> simp [ownStrip,rowCol,rowM,mul_ite]

theorem rad_mem (j : Fin a) :
    radial 1 (slope j-slope i) (slope j-slope i) (yNew p j) (zNew p j) ∈ rowSpace e i p := by
  convert anyCol e i p (.inr (.inr (.inl j))) using 1
  funext w
  rcases w with ⟨f,g⟩ | ⟨l,g⟩ | ⟨f,l⟩ <;> simp [rowCol,rowM,radial,gap]

theorem pivY_mem : pivotY 1 (zNew p i) ∈ rowSpace e i p := by
  convert anyCol e i p (.inr (.inr (.inr false))) using 1
  funext w
  rcases w with ⟨f,g⟩ | ⟨l,f⟩ | ⟨f,l⟩ <;> cases f <;> simp [rowCol,rowM,pivotY]
theorem pivZ_mem : pivotZ 1 (yNew p i) ∈ rowSpace e i p := by
  convert anyCol e i p (.inr (.inr (.inr true))) using 1
  funext w
  rcases w with ⟨f,g⟩ | ⟨l,g⟩ | ⟨g,l⟩ <;> cases g <;> simp [rowCol,rowM,pivotZ]

theorem incident_injective (h : ∀ t, e t false ≠ e t true) :
    Function.Injective (fun (s : Inc r e i) => s.val.1) := by
  rintro ⟨⟨s,f⟩,hs⟩ ⟨⟨t,g⟩,ht⟩ hh
  change s=t at hh
  subst t
  apply Subtype.ext
  cases f <;> cases g
  · rfl
  · exact False.elim (h s (hs.trans ht.symm))
  · exact False.elim (h s (ht.trans hs.symm))
  · rfl

theorem row_test (ha : 2 ≤ a) (h : ∀ t, e t false ≠ e t true)
    (hd : b-Fintype.card (Inc r e i)+(c-Fintype.card (Inc r e i)) ≤ a-2) :
    ∃ p : Par a b c r → ℂ, rowSpace e i p = ⊤ := by
  classical
  let d := Fintype.card (Inc r e i)
  let J := Fintype.equivFin (Inc r e i)
  let : Nontrivial (Fin a) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by intro hh; have := congrArg Fin.val hh; contradiction⟩⟩
  obtain ⟨j₀,hj₀⟩ := exists_ne i
  obtain ⟨y,z,u,v,hrows⟩ := easy_row hd i j₀ hj₀ (diffLabel i j₀ hj₀) 1 one_ne_zero
  let proj (s : Inc r e i) := s.val.1
  have hi : Function.Injective proj := incident_injective e i h
  let Y := Function.extend proj (y ∘ J) (fun _ _ => 0)
  let Z := Function.extend proj (z ∘ J) (fun _ _ => 0)
  let p : Par a b c r → ℂ := fun (t,l) =>
    t.elim (fun s => l.elim (Y s) (Z s)) (fun j => l.elim (u j) (v j))
  refine ⟨p,hrows _ ?_ ?_ (own_mem e i p) ?_ ?_ ?_ ?_⟩
  · intro s
    have hh := oldY_mem e i p (J.symm s)
    change strip (Y (proj (J.symm s))) 0 ∈ _ at hh
    simpa [Y,Function.Injective.extend_apply hi] using hh
  · intro s
    have hh := oldZ_mem e i p (J.symm s)
    change strip 0 (Z (proj (J.symm s))) ∈ _ at hh
    simpa [Z,Function.Injective.extend_apply hi] using hh
  · have hh := rad_mem e i p i
    rw [sub_self] at hh
    exact hh
  · exact pivY_mem e i p
  · exact pivZ_mem e i p
  · intro j _
    exact rad_mem e i p j

theorem row_generic (ha : 2 ≤ a) (h : ∀ t, e t false ≠ e t true)
    (hd : ∀ i : Fin a, b-Fintype.card (Inc r e i)+(c-Fintype.card (Inc r e i)) ≤ a-2) :
    Contact.Generic (fun p : Par a b c r → ℂ => ∀ i, rowSpace e i p = ⊤) := by
  apply Contact.generic_forall
  intro i
  apply Contact.Generic.mono (Contact.generic_surjective (rowM e i) ?_)
  · intro p hp
    exact (row_rank e i p).2 hp
  · obtain ⟨p,hp⟩ := row_test e i ha h (hd i)
    exact ⟨p,(row_rank e i p).1 hp⟩

#print axioms row_generic
end
end RectangularH3.G59

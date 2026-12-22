import ActiveWidthModel0411

namespace RectangularH3.Backwards107
open scoped BigOperators

def widthPrefixSum0411 (d0 d1 d2 d3 d4 d5 : Fin 5) : ℕ :=
  d0.val+d1.val+d2.val+d3.val+d4.val+d5.val

def widthVector0411 (d0 d1 d2 d3 d4 d5 : Fin 5) : Fin 7→ℕ :=
  fun i => (#[d0.val,d1.val,d2.val,d3.val,d4.val,d5.val,
    13-widthPrefixSum0411 d0 d1 d2 d3 d4 d5] : Array ℕ)[i.val]!

def hallMaskSet0411 (mask : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter (fun i => mask.testBit i.val=true)

/-- The lower seven bits encode receiving owners S and the next seven
encode a donor superset T. A strictly smaller donor set containing every
legal incoming neighbor of S is a deterministic Hall obstruction.
No matching search is trusted. -/
def HallCertificate0411 (d : Fin 7→ℕ) (code : ℕ) : Prop :=
  (hallMaskSet0411 (code/128)).card<(hallMaskSet0411 code).card ∧
    ∀ i g : Fin 7, code.testBit g.val=true → widthEdge0411 d i g=true →
      (code/128).testBit i.val=true

theorem hall_certificate_no_match0411 {d : Fin 7→ℕ} {code : ℕ}
    (hc : HallCertificate0411 d code)
    (ρ : Fin 7≃Fin 7) (hρ : ∀ g,widthEdge0411 d (ρ.symm g) g=true) : False := by
  classical
  have hs : (hallMaskSet0411 code).image ρ.symm ⊆ hallMaskSet0411 (code/128) := by
    intro i hi
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hi
    have ht : code.testBit g.val=true := (Finset.mem_filter.mp hg).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.2 (ρ.symm g) g ht (hρ g)⟩
  have hl := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ ρ.symm.injective] at hl
  exact (not_lt_of_ge hl) hc.1

/-- Recover the exact width vector from its first six entries using the
sum constraint. No seventh width is independently enumerated. -/
theorem width_vector_complete0411 {d : Fin 7→ℕ}
    (hD : ∀ i,d i≤4) (hs : (∑ i,d i)=13) :
    ∃ d0 d1 d2 d3 d4 d5 : Fin 5,
      9≤widthPrefixSum0411 d0 d1 d2 d3 d4 d5 ∧
      widthPrefixSum0411 d0 d1 d2 d3 d4 d5≤13 ∧
      d=widthVector0411 d0 d1 d2 d3 d4 d5 := by
  let d0 : Fin 5 := ⟨d 0,by have:=hD 0;omega⟩
  let d1 : Fin 5 := ⟨d 1,by have:=hD 1;omega⟩
  let d2 : Fin 5 := ⟨d 2,by have:=hD 2;omega⟩
  let d3 : Fin 5 := ⟨d 3,by have:=hD 3;omega⟩
  let d4 : Fin 5 := ⟨d 4,by have:=hD 4;omega⟩
  let d5 : Fin 5 := ⟨d 5,by have:=hD 5;omega⟩
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at hs
  change d 0+(d 1+(d 2+(d 3+(d 4+(d 5+d 6)))))=13 at hs
  have hl := hD 6
  refine ⟨d0,d1,d2,d3,d4,d5,?_,?_,?_⟩
  · change 9≤d 0+d 1+d 2+d 3+d 4+d 5
    omega
  · change d 0+d 1+d 2+d 3+d 4+d 5≤13
    omega
  · funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change d 6=13-(d 0+d 1+d 2+d 3+d 4+d 5)
      omega

#print axioms hall_certificate_no_match0411
#print axioms width_vector_complete0411
end RectangularH3.Backwards107

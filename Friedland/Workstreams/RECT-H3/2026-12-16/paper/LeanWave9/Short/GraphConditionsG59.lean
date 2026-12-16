import GraphMarksG59
namespace RectangularH3.G59
noncomputable section
variable {a r : ℕ}
theorem edge_has (e : Fin r → Bool → Fin a) {t : Fin r} {i : Fin a} :
    t ∈ labels e i ↔ ∃ b : Bool, e t b = i := by
  constructor
  · intro ht
    obtain ⟨s,_,hs⟩ := Finset.mem_image.mp ht
    exact ⟨s.val.2,hs ▸ s.property⟩
  · rintro ⟨b,hb⟩
    exact Finset.mem_image.mpr ⟨⟨(t,b),hb⟩,Finset.mem_univ _,rfl⟩

/-- Read the one matched pair from literal endpoint and no-prohibited-edge
data. In particular a part capacity argument alone cannot satisfy this
interface. -/
def pair_of_edge (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (h : ∀ t, e t false ≠ e t true) (high : Fin a → Bool)
    (l i j : Fin a) (t : Fin r)
    (hd : high i=true) (hI : e t false=i) (hJ : e t true=j)
    (hl : high l=false) (hjl : j≠l)
    (hR : R t=some l)
    (hrest : ∀ s, s≠t → (∃ b, e s b=i) → R s=none)
    (havoid : ∀ s, s≠t → (∃ b, e s b=i) → ¬ ∃ b, e s b=l) :
    GraphPair e R high l := by
  classical
  let S : Inc r e i := ⟨(t,false),hI⟩
  refine ⟨i,j,S,hd,hJ,hjl,hR,?_,?_,?_⟩
  · intro s hs
    apply hrest _ _ ⟨s.val.2,s.property⟩
    intro he
    apply hs
    exact incident_injective e i h he
  · rintro hh
    obtain ⟨b,hb⟩ := (edge_has e).1 hh
    cases b
    · have he : i=l := hI.symm.trans hb
      rw [he,hl] at hd
      contradiction
    · exact hjl (hJ.symm.trans hb)
  · rw [Finset.disjoint_left]
    intro s hs hl'
    exact havoid s (Finset.ne_of_mem_erase hs) ((edge_has e).1 (Finset.mem_of_mem_erase hs))
      ((edge_has e).1 hl')

#print axioms pair_of_edge
end
end RectangularH3.G59

import AllSteinerGate26
import SkolemExact26

namespace RectangularH3.ShortPencil.Steiner

/-- No appeal to an external design classification: use the incidence
bound, congruence of the edge budget, and the two checked constructions. -/
theorem head_design_iff {t : ℕ} (ht : 3≤t) :
    (∃ m, Nonempty (Design t m)) ↔ AdmissibleHead t := by
  constructor
  · rintro ⟨m,⟨D⟩⟩
    have hodd := Skolem.head_odd (by omega : 0<t) D.line D.cover D.budget
    have hmod : t*(t-1)%3=0 := by rw [←D.budget,Nat.mul_mod]; simp
    have hclass : t%3≠2 := by
      intro h
      have h' : (t-1)%3=1 := by omega
      rw [Nat.mul_mod,h,h'] at hmod
      contradiction
    exact ⟨ht,by omega⟩
  · intro h
    rcases (admissible_head_iff t).mp h with ⟨n,hn,rfl⟩|⟨n,rfl⟩
    · simpa only [show 3*(2*n)+1=6*n+1 by omega] using Skolem.design hn
    · simpa only [show 3*(2*n+1)=6*n+3 by omega] using Bose.design n

theorem all_steiner_gate_complete {a b c r : ℕ} :
    AllSteinerGate a b c r ↔ ∃ t m, 3≤t ∧ Nonempty (Design t m) ∧
      t≤a ∧ t≤b ∧ catalogSlices c*t≤r ∧ 3*(a*b)≤3*r+t*L a b := by
  rw [all_steiner_gate_iff]
  constructor
  · rintro ⟨t,hg,ha,hb,hm,hcost⟩
    obtain ⟨m,hD⟩ := (head_design_iff hg.1).mpr hg
    exact ⟨t,m,hg.1,hD,ha,hb,hm,hcost⟩
  · rintro ⟨t,m,ht,hD,ha,hb,hm,hcost⟩
    exact ⟨t,(head_design_iff ht).mp ⟨m,hD⟩,ha,hb,hm,hcost⟩

theorem all_steiner_of_catalog {K : List ℕ} (sound : CatalogSound K)
    {a b c : ℕ} (h : CatalogCertified K a b c) : AllSteinerCertified a b c := by
  rcases h with h|h|h
  · exact .inl (all_steiner_of_skolem (skolem_of_catalog sound h))
  · exact .inr (.inl (all_steiner_of_skolem (skolem_of_catalog sound h)))
  · exact .inr (.inr (all_steiner_of_skolem (skolem_of_catalog sound h)))

theorem all_steiner_of_resolved {K : List ℕ} (sound : CatalogSound K)
    {a b c : ℕ} (h : ResolvedCertified K a b c) : AllSteinerCertified a b c := by
  rcases h with h|h|h
  · exact .inl (all_steiner_of_skolem (skolem_of_resolved sound h))
  · exact .inr (.inl (all_steiner_of_skolem (skolem_of_resolved sound h)))
  · exact .inr (.inr (all_steiner_of_skolem (skolem_of_resolved sound h)))

#print axioms head_design_iff
#print axioms all_steiner_gate_complete
#print axioms all_steiner_of_catalog
#print axioms all_steiner_of_resolved
end RectangularH3.ShortPencil.Steiner

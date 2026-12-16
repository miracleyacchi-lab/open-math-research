import ShearThreeGate34
import FoldEndpoint34

namespace RectangularH3.ShortPencil.Steiner.Directed

theorem compact_gate34 {a b c : ℕ} (h : Strict a b c) :
    CertifiedAll34 a b c ↔ Certified33 a b c ∨ L a b<c ∧ TripleTest34 a b c := by
  constructor
  · rintro (((p|q)|q)|q)
    · exact .inl p
    · obtain ⟨a₀,b₀,c₀,q,hq,hN,hM,_⟩ := (wide34_iff rfl).mp q
      have t := (allquota34_iff rfl).mpr ⟨a₀,b₀,c₀,within_cap h,q,hq,hN,hM⟩
      exact .inr ⟨c₀,t.2.2.2.2⟩
    · exact .inr ⟨q.2.2.1,q.2.2.2.2⟩
    exact .inr ⟨q.2.2.1,q.2.2.2.2⟩
  rintro (p|⟨hc,t⟩)
  · exact .inl (.inl (.inl p))
  exact .inr ⟨h.first,h.ordered₁,hc,within_cap h,t⟩

/-- The strict official proposition itself has exactly the same proof
obligation after deleting all quota-solvable long cases. -/
theorem official_long_endpoint34 : H3Exact ↔ Remains34 4 :=
  remainder_iff34 (fun _ _ _ h ha hc t => allquota34_grid ⟨ha,h.ordered₁,hc,within_cap h,t⟩)

#print axioms compact_gate34
#print axioms official_long_endpoint34
end RectangularH3.ShortPencil.Steiner.Directed

import NodalDual
import NodalWitness

/-! Pack c singleton owners into r−c independent donor groups. The same
point list serves every group; the donor has third factor minus the sum
of the coordinate vectors of its group. -/
namespace RectangularH3.Nodal
noncomputable section

variable {n m c r d w : ℕ}

theorem nodal_span (h : w ≤ m) (ha : w ≤ n+3) (hm : 3 ≤ m) (hr : r = (n+2)*m)
    (hd : c+d = r) (hcost : c ≤ d * (w+m-1)) :
    ComplexSpan (n+3) (m+1) c r := by
  classical
  obtain ⟨slot⟩ : Nonempty (Fin c ↪ (Fin d × Fin (w+m-1))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcost)
  let g := fun k : Fin c => (slot k).1
  let B (t : Fin d) := {k : Fin c // g k = t}
  let lab : (Fin c ⊕ Fin d) ≃ Fin r := Fintype.equivOfCardEq (by simp [hd])
  let s (t : Fin d) : Option (B t) ↪ Fin r :=
    ⟨fun q => lab (q.elim (.inr t) (fun k => .inl k.val)), by
      intro q p hh
      have he := lab.injective hh
      cases q <;> cases p <;> simp_all only [Option.elim,Sum.inl.injEq,
        reduceCtorEq,Subtype.val_inj]⟩
  have hc (t : Fin d) : Fintype.card (Option (B t)) ≤ w+m := by
    let e : B t ↪ Fin (w+m-1) := ⟨fun k => (slot k.val).2, by
      intro i j hij
      exact Subtype.ext (slot.injective (Prod.ext (i.property.trans j.property.symm) hij))⟩
    have hle := Fintype.card_le_of_embedding e
    rw [Fintype.card_fin] at hle
    rw [Fintype.card_option]
    omega
  have hh (t : Fin d) := generic_direct (s t)
    (direct_list h ha hm (by rw [Fintype.card_fin,hr]) (s t) (hc t))
  obtain ⟨z₀,hz₀⟩ := (Contact.generic_forall hh).nonempty
  let x : Fin r → Fin (n+3) → ℂ := fun p i => z₀ (p,.inl i)
  let y : Fin r → Fin (m+1) → ℂ := fun p j => z₀ (p,.inr j)
  let z : Fin r → Fin c → ℂ := fun p k => (lab.symm p).elim
    (fun l => if k = l then 1 else 0) (fun t => if g k = t then -1 else 0)
  apply span_of_dual x y z
  intro F hF
  have hlocal (t : Fin d) (k : B t) : F k.val = 0 := by
    let G (q : Option (B t)) := mix (z (s t q)) F
    have hg (q : Option (B t)) : Ann x y (s t q) (G q) := hF _
    have ho (l : B t) : G (some l) = F l.val := by
      funext j i
      change mix (z (lab (.inl l.val))) F j i = _
      simp [mix,z,ite_mul]
    have hsum (j : Fin (m+1)) (i : Fin (n+3)) : ∑ q, G q j i = 0 := by
      rw [Fintype.sum_option]
      simp only [ho]
      have he : (∑ k : B t, F k.val j i) =
          ∑ k : Fin c, if g k = t then F k j i else 0 := by
        rw [← Finset.sum_filter]
        exact (Finset.sum_subtype (p := fun k => g k = t)
          (Finset.univ.filter (fun k => g k = t)) (by simp) (fun k => F k j i)).symm
      rw [he]
      change mix (z (lab (.inr t))) F j i + _ = 0
      simp only [mix,z,lab.symm_apply_apply,Sum.elim_inr,← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro q _
      by_cases hq : g q = t <;> simp [hq]
    exact (ho k).symm.trans (hz₀ t G hg hsum (some k))
  funext k
  exact hlocal (g k) ⟨k,rfl⟩

end
#print axioms nodal_span
end RectangularH3.Nodal

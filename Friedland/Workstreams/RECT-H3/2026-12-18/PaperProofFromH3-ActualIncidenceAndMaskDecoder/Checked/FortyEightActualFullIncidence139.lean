import FortyEightFullLimit
import FortyEightOwnerElim
import ActualOutsideCost134

/-! Match the genuine contact-preimage incidence with the catalogue
input. Extra third-axis coordinates are frozen on a single principal
open, not re-chosen for each projection or rank test. -/
namespace RectangularH3.FortyEight
open Module Matrix Set Mixed
noncomputable section
variable {r a b c N ρ : ℕ}

theorem actual_to_full_incidence139
    (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (out : Fin N ↪ Fin r) (A : Matrix (Fin N) (Fin ρ) ℂ)
    (hρ : 0 < ρ) (hN : ρ ≤ N)
    (hrad : LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l)))
    (hspark : FullSpark134 A) {H : ℕ}
    (hH : finrank ℂ (jointProjectedContact133 z T) = H)
    (budget : ℝ) (hcost : (finrank ℂ (outsideIncidence134 z T out A) : ℝ) ≤ budget) :
    FullIncidence (r+H) ρ budget
      (fun i j k => yAt z i j * xAt z i k) (fun u k => xAt z (out u) k) := by
  let S := actualContactPreimage133 z T
  have hradS (i : Fin r) : radial (xAt z i) (yAt z i) ∈ S :=
    all_radials_le_contact_preimage133 z T (Submodule.subset_span (Set.mem_range_self i))
  have hdim := (actual_contact_preimage_dimension133 z T hrad).trans (congrArg (r+·) hH)
  have hinc : incidence S (fun u k => xAt z (out u) k) A = outsideIncidence134 z T out A := by
    unfold incidence outsideIncidence134
    apply congrArg (Submodule.span ℂ)
    apply Set.ext
    intro w
    constructor
    · rintro ⟨⟨j,i⟩,rfl⟩
      exact ⟨(i,j),rfl⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨(j,i),rfl⟩
  exact ⟨hρ,hN,S,A,hdim,hradS,hspark,by rwa [hinc]⟩

theorem actual_generic_full_incidence139 {I : Type*}
    (H N ρ : I → ℕ) (budget : I → ℝ)
    (out : ∀ i, Fin (N i) ↪ Fin r)
    (hActual : Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l)) ∧
        ∃ i, 0 < ρ i ∧ ρ i ≤ N i ∧
          ∃ (T : TensorIndex a b c → ℂ) (A : Matrix (Fin (N i)) (Fin (ρ i)) ℂ),
            FullSpark134 A ∧ finrank ℂ (jointProjectedContact133 z T) = H i ∧
            (finrank ℂ (outsideIncidence134 z T (out i) A) : ℝ) ≤ budget i)) :
    Contact.Generic (fun z : Fin r × (Fin a ⊕ Fin b) → ℂ =>
      ∃ i, FullIncidence (r + H i) (ρ i) (budget i)
        (fun t j k => z (t,Sum.inr j) * z (t,Sum.inl k))
        (fun u k => z (out i u,Sum.inl k))) := by
  obtain ⟨y,hy⟩ := freeze_aux hActual
  refine hy.mono ?_
  rintro z ⟨hrad,i,hi,hn,T,A,hs,hH,hc⟩
  exact ⟨i,actual_to_full_incidence139 (Sum.elim z y) T (out i) A hi hn hrad hs hH (budget i) hc⟩

#print axioms actual_generic_full_incidence139
end
end RectangularH3.FortyEight

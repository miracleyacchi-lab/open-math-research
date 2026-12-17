import NearPairedMarks134
import NearFiniteSeats134

/-! The paired literal geometry endpoint: the scalar signed cycle and
margin become one shared raw configuration and one GridSpan. -/
namespace RectangularH3.SmallWide.Near134
open RectangularH3.SmallWide.Near131 RectangularH3.SmallWide.Near132
open RectangularH3.SmallWide.Near133 RectangularH3.EarlyTransport46 RectangularH3.Packet
open scoped BigOperators
noncomputable section

variable {a b c r : ℕ} {M d w y : Fin a → ℕ}
variable (D : ∀ i, DonorPacketPlan (d i) (w i) (M i) (y i))
variable (next dest : Equiv.Perm (Fin a)) (roster : (Σ i, Fin (M i)) ≃ Fin r)

abbrev e (g : Fin a) := SlotCount (c:=c) (M:=M) next g

abbrev k (g : Fin a) := b-M g

abbrev N (g : Fin a) := r-(M g+M (next.symm g))

abbrev height (g : Fin a) := max (d (firstSource dest g)) (d (secondSource next dest g))+1

def paired_design (g : Fin a)
    (noFix : ∀ i, next i ≠ i)
    (outside : ∀ i, i ≠ dest i ∧ next i ≠ dest i ∧ i ≠ dest (next i) ∧ next i ≠ dest (next i))
    (bal : ∀ i, b-M (next i)+d i=M i)
    (L : Layout (Receiving D next dest g) (fun p => rPred D next dest g p+1) r (e (c:=c) (M:=M) next g))
    (hlabel : L.label = labels D next dest roster noFix g)
    (hmiddle : L.middle = fun p v => middle D next dest p v) :
    ReceiverDesign (b:=b) roster next (Receiving D next dest g) (rPred D next dest g)
      g L (commonCenter (raw D roster)) (commonOrder (raw D roster))
      (commonInk (raw D roster) (paint D next dest)) := by
  let pview := view D next dest (g:=g)
  have he (p : Receiving D next dest g) (v : Fin (rPred D next dest g p+1)) :
      L.label ⟨p,v⟩ = raw D roster ⟨pview p,v⟩ := by
    rw [hlabel]
    rfl
  refine {
    donor := fun p => (pview p).1
    depth := fun p => d (pview p).1
    packet := fun p => ((Function.Embedding.sigmaMk (pview p).2).trans (D _).label.toEmbedding)
    outside := ?_
    match_label := fun p v => (he p v).trans (raw_apply D roster (pview p) v)
    width := fun p => (D _).depth_le (pview p).2
    balance := fun p => bal (pview p).1
    sameCenter := ?_
    distinctCenters := ?_
    increasing := ?_
    actual := ?_
    color := ?_ }
  · intro p
    cases p with
    | inl p =>
      have h := outside (firstSource dest g)
      rw [dest.apply_symm_apply] at h
      exact ⟨h.1,h.2.1⟩
    | inr p =>
      have h := outside (secondSource next dest g)
      rw [next.apply_symm_apply,dest.apply_symm_apply] at h
      refine ⟨h.2.2.1,?_⟩
      change next (secondSource next dest g) ≠ g
      rw [next.apply_symm_apply]
      exact h.2.2.2
  · intro p v w
    rw [he,he,commonCenter_on,commonCenter_on]
  · intro p l v h
    rw [he] at h
    obtain ⟨u,hu⟩ := sameCenter_member (raw D roster) (pview p) v _ h
    rw [raw_apply] at hu
    exact ⟨u,(cyclicPivotLabel97 roster (pview p).1).injective hu⟩
  · intro p u v h
    change commonOrder (raw D roster) (L.label ⟨p,u⟩) < commonOrder (raw D roster) (L.label ⟨p,v⟩)
    rw [he,he]
    exact commonOrder_packet (raw D roster) (pview p) h
  · intro p v j hj hn
    rw [hmiddle] at hj
    exact (physical_choice_and_color _ _ _ _ hj hn).1
  · intro p v j hj hn t ht
    rw [hmiddle] at hj
    have hs := (physical_choice_and_color _ _ _ _ hj hn).2 t ht
    rw [he,commonInk_on]
    exact paint_of_mask D next dest p t hs

include D roster in
/-- The pure-split numerical gate now implies genuine simultaneous
integer-grid span. No geometry promises, individual sampling, random
mask or additional intersection assumption is in the statement. -/
theorem grid_of_paired_donors
    (noFix : ∀ i, next i ≠ i)
    (outside : ∀ i, i ≠ dest i ∧ next i ≠ dest i ∧ i ≠ dest (next i) ∧ next i ≠ dest (next i))
    (bm : ∀ g, M g ≤ b) (ct : ∀ g, M g+M (next.symm g) ≤ c)
    (full : ∀ g, b ≤ M g+M (next.symm g))
    (bal : ∀ i, b-M (next i)+d i=M i)
    (room : ∀ i, w i ≤ e (c:=c) (M:=M) next (dest i) ∧
      w i ≤ e (c:=c) (M:=M) next (dest (next i)))
    (s : Fin a → ℕ)
    (upper : ∀ i, y i ≤ M i*d i)
    (cycle : ∀ i, (y i:ℤ)-y (next.symm i) =
      (M i*d i : ℕ) -
        (((e (c:=c) (M:=M) next (dest i)*k (b:=b) (M:=M) (dest i) : ℕ):ℤ) -
          N (r:=r) (M:=M) next (dest i)) - s (dest i))
    (margin : ∀ g, M (firstSource dest g)+M (secondSource next dest g)+s g+
      e (c:=c) (M:=M) next g*height (d:=d) next dest g ≤ N (r:=r) (M:=M) next g) :
    GridSpan a b c r := by
  classical
  let Q := Receiving D next dest
  let len := rPred D next dest
  have budgets (g : Fin a) :
      let deriv := M (firstSource dest g)*d (firstSource dest g)-y (firstSource dest g) +
        y (secondSource next dest g)
      e (c:=c) (M:=M) next g * k (b:=b) (M:=M) g ≤ N (r:=r) (M:=M) next g+deriv ∧
      M (firstSource dest g)+M (secondSource next dest g)+deriv+
        e (c:=c) (M:=M) next g*height (d:=d) next dest g ≤
          e (c:=c) (M:=M) next g * k (b:=b) (M:=M) g := by
    apply receiver_budget (upper (firstSource dest g)) _ (margin g)
    have hh := cycle (firstSource dest g)
    rw [dest.apply_symm_apply] at hh
    exact hh
  have layouts (g : Fin a) : ∃ L : Layout (Q g) (fun p => len g p+1) r (e (c:=c) (M:=M) next g),
      L.label = labels D next dest roster noFix g ∧ L.middle = (fun p v => middle D next dest p v) ∧
        ∀ h, L.load h ≤ k (b:=b) (M:=M) g := by
    apply build_finite_receiver_seats (fun p => len g p+1) _ _ (H:=height (d:=d) next dest g)
    · intro p
      cases p with
      | inl p =>
        have h := (room (firstSource dest g)).1
        rw [dest.apply_symm_apply] at h
        exact ((D _).fits p).trans h
      | inr p =>
        have h := (room (secondSource next dest g)).2
        rw [next.apply_symm_apply,dest.apply_symm_apply] at h
        exact ((D _).fits p).trans h
    · intro p v
      refine (physical_middle_bound _ _ v).trans ?_
      cases p
      · exact Nat.succ_le_succ (le_max_left _ _)
      · exact Nat.succ_le_succ (le_max_right _ _)
    · rw [middle_sum]
      exact (budgets g).2
  choose L hl hm hc using layouts
  refine grid_of_receiver_design roster next noFix bm ct full Q len L hc ?_
    (commonCenter (raw D roster)) (commonOrder (raw D roster)) (commonOrder_injective _) (commonInk (raw D roster) (paint D next dest)) ?_
  · intro g
    refine layout_mass_of_derivative_counts (L g) (N (r:=r) (M:=M) next g) (k (b:=b) (M:=M) g)
      (fun p v => degrees D next dest p v) ?_ ?_
    · intro p v
      rw [hm]
      exact physical_middle_count _ _ _
    · rw [derivative_sum]
      exact (budgets g).1
  · intro g
    exact paired_design D next dest roster g noFix outside bal (L g) (hl g) (hm g)

#print axioms paired_design
#print axioms grid_of_paired_donors
end
end RectangularH3.SmallWide.Near134

import G29OneTargetRosterUse

namespace RectangularH3.G29OneTarget

def increasing : List Nat → Bool
  | x::y::ys => decide (x<y) && increasing (y::ys)
  | _ => true

theorem increasing_pairwise (xs : List Nat) (h : increasing xs = true) :
    xs.Pairwise (·<·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => exact .cons (by simp) .nil
    | cons y ys =>
      have hh := Bool.and_eq_true_iff.mp h
      have hxy : x<y := of_decide_eq_true hh.1
      have ht := ih hh.2
      apply List.Pairwise.cons _ ht
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact Nat.lt_trans hxy ((List.pairwise_cons.mp ht).1 z hz)

def literalFillOK (g : Nat) (f : List (Nat × Nat × Nat)) : Bool :=
  let res := reserved g
  let banned := nativeCodes (excluded g)
  decide (f.map Prod.fst = missing g) &&
  increasing (nativeCodes (f.map Prod.snd)) &&
  f.all (fun (_,i,j) =>
    decide (i<25 ∧ i≠g ∧ next i≠g ∧ j<M i) && !(banned.contains (offset i+j))) &&
  res.all (fun x => decide
    (x.donor<25 ∧ x.donor≠g ∧ next x.donor≠g ∧ x.localLabel<M x.donor ∧
      x.coordinate<ell g))

theorem literal_fill_checked (g : Nat) (f : List (Nat × Nat × Nat)) (h : literalFillOK g f = true) :
    f.map Prod.fst = missing g ∧ (nativeCodes (f.map Prod.snd)).Nodup ∧
      ∀ v i j, (v,i,j) ∈ f → i<25 ∧ i≠g ∧ next i≠g ∧ j<M i ∧ (i,j)∉excluded g := by
  have ha := Bool.and_eq_true_iff.mp h
  have hb := Bool.and_eq_true_iff.mp ha.1
  have hc := Bool.and_eq_true_iff.mp hb.1
  refine ⟨of_decide_eq_true hc.1, (increasing_pairwise _ hc.2).imp Nat.ne_of_lt, ?_⟩
  intro v i j hi
  have he := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hb.2 (v,i,j) hi)
  obtain ⟨h₁,h₂,h₃,h₄⟩ : i<25 ∧ i≠g ∧ next i≠g ∧ j<M i := of_decide_eq_true he.1
  refine ⟨h₁,h₂,h₃,h₄,fun hz => ?_⟩
  have hn : offset i+j ∉ nativeCodes (excluded g) := by simpa using he.2
  apply hn
  exact List.mem_map_of_mem hz

#print axioms literal_fill_checked
end RectangularH3.G29OneTarget

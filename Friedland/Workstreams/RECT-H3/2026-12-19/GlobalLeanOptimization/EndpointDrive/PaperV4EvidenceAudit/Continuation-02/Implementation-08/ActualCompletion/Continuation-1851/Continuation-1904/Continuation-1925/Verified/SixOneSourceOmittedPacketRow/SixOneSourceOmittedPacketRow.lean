import SixOneActualD1SourceOnlyRawMatrix
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators
noncomputable section

theorem sourceOnly_omitted_packet_row
    {I L P F N : Type*} [Fintype P] [Fintype F] [Fintype L] [Fintype N]
    (partition : P ⊕ F ≃ L) (d : P) (e : Option N ≃ L)
    (hskip : e none = partition (Sum.inl d)) (Y : I → L → ℂ)
    (node speed : L → ℂ) (W : P → ℂ) (i : I) :
    (∑ j : N, Y i (e (some j)) *
      ((partition.symm (e (some j))).elim (fun _ =>
        (speed (e (some j)) - speed (partition (Sum.inl d))) /
          (node (e (some j)) - node (partition (Sum.inl d)))) (fun _ => 0)) *
      ((partition.symm (e (some j))).elim W (fun _ => 0))) =
      ∑ h : P, (W h / (node (partition (Sum.inl h))-node (partition (Sum.inl d)))) *
        (speed (partition (Sum.inl h))-speed (partition (Sum.inl d))) *
        Y i (partition (Sum.inl h)) := by
  classical
  let ev := partition ∘ Sum.inl
  let term (l : L) := Y i l *
    ((partition.symm l).elim (fun _ => (speed l-speed (ev d))/(node l-node (ev d))) (fun _ => 0)) *
    ((partition.symm l).elim W (fun _ => 0))
  have h0 : term (e none) = 0 := by
    simp [term,hskip,ev]
  change (∑ j : N, term (e (some j))) = _
  calc
    _ = ∑ j : Option N, term (e j) := by rw [Fintype.sum_option,h0,zero_add]
    _ = ∑ l : L, term l := e.sum_comp term
    _ = ∑ l : P ⊕ F, term (partition l) := (partition.sum_comp term).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp only [term,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,mul_zero,
        Finset.sum_const_zero,add_zero]
      apply Finset.sum_congr rfl
      intro h _
      change Y i (ev h) * ((speed (ev h)-speed (ev d))/(node (ev h)-node (ev d))) * W h = _
      dsimp [ev]
      ring
end
end RectangularH3.FirstAxes.SixOne

import TwoTicketKernelOrigin188

namespace RectangularH3.SmallWide.Split186
open Matrix RectangularH3.SmallWide.RepChart153
open RectangularH3.Packet RectangularH3.SmallWide.Split153
open RectangularH3.SmallWide.Split158
noncomputable section

/-- Exact literal-column origin, separate from proving the geometric port
conditions and from proving a seat's rank. The full shared raw matrix
is used for both independent applications (one for each actual donor). -/
theorem TicketChart.literal_core_row {a b c r k : ℕ} {M : Fin a → ℕ}
    (roster : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (D : SplitAddress a r) (y : ListOf r b) (z : ListOf r c)
    (C : TicketChart r b k) (i : Fin a) (v : Fin (M i)) (h : ℕ)
    (ho : ∀ l, rawX roster (C.owner l) = rawX roster (lab roster i v))
    (hf : ∀ l, rawFull roster next (C.owner l) = rawFull roster next (lab roster i v))
    (hu : ∀ l, rawX roster (C.succ l) = rawFull roster next (lab roster i v))
    (hdim : b - C.s = C.l)
    (hQ : QuotientSplit (labels y C.succ)
      ((rawKernelFrame (labels y C.succ) C.es).submatrix id (finCongr hdim)))
    (hi : D.tail (lab roster i v) = some h)
    (cover : ∀ l n V, D.atTail (lab roster i v) (C.owner l) = .tail n V →
      n < h → ∃ p, C.earlier p = l)
    (core : Fin C.t ≃ {l : Fin C.n // isCore (D.atTail (lab roster i v) (C.owner l)) = true})
    (hc : ∀ l, (core l).val = C.core l)
    (u : Fin k) :
    box (D.ink (lab roster i v)) (C.eval (Matrix.of y) u) (z (lab roster i v)) ∈
      sameRaw roster next D y z := by
  let p := lab roster i v
  let Y : Matrix (Fin r) (Fin b) ℂ := Matrix.of y
  let H := rawKernelFrame (labels y C.succ) C.es
  let w : Fin C.n → ℂ := fun i => C.coeff Y i u
  let role : Fin C.n → TailRole a := fun l => D.atTail p (C.owner l)
  have hx : vecMul w (labels y C.owner * H) = 0 := by
    funext j
    have h := congrFun (congrFun (C.coeff_killed Y) j) u
    change (∑ l, ((labels y C.owner) * H) l j * w l) = 0 at h
    change (∑ l, w l * ((labels y C.owner) * H) l j) = 0
    simpa only [mul_comm] using h
  have hxs : vecMul w (labels y C.owner * H.submatrix id (finCongr hdim)) = 0 := by
    funext j
    exact congrFun hx (finCongr hdim j)
  have hw := from_kernel (rawX roster) y z (rawFull roster next) p C.owner C.succ hu
    (H.submatrix id (finCongr hdim)) hQ w hxs
  obtain ⟨hh0, hh⟩ := D.tail_bounds p h hi
  have hr := genuine_core_combination (rawX roster) y z (rawFull roster next)
    D.center D.slope D.velocity (lt_of_le_of_lt (Nat.zero_le _) (D.power_gt (D.packet p))) hh0 hh
    p C.owner (D.ink p) role ho hf w hw (D.tail_eval p h hi)
    (fun l => D.tail_fit p (C.owner l) h hi) (by
      intro l n V hrole hn
      obtain ⟨j, rfl⟩ := cover l n V hrole hn
      exact C.coeff_early_zero Y j u)
  have he : rawCoreMiddle y C.owner role w = C.eval Y u := by
    funext j
    rw [C.eval_row Y u j]
    unfold rawCoreMiddle
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm (l : Fin C.n) : coreWeight (role l) (w l) * y (C.owner l) j =
        if isCore (role l) = true then w l * y (C.owner l) j else 0 := by
      cases hr : role l <;> simp [hr, isCore, coreWeight]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    rw [← core.sum_comp]
    apply Finset.sum_congr rfl
    intro l _
    rw [hc]
    rfl
  rw [he] at hr
  exact hr

#print axioms TicketChart.literal_core_row
end
end RectangularH3.SmallWide.Split186

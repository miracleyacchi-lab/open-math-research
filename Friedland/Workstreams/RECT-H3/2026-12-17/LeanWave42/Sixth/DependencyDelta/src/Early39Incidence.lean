import AxisSplitWidth

/-! A rectangular row-major deal. Each row contains distinct active
colours; each active colour can pick a distinct detecting row per pivot.
Only a weak budget inequality is needed, so the tail block is covered. -/
namespace RectangularH3.AxisGraph.Many

theorem deal {d s h u : ℕ} (hs : 0<s) (hd : s≤d) (hu : d*u≤h*s) :
    ∃ e : Fin h → Fin s ↪ Fin d, ∃ a : Fin d → Fin u ↪ Fin h,
      ∀ g t, ∃ j, e (a g t) j=g := by
  have hd' := hs.trans_le hd
  let e (i : Fin h) : Fin s ↪ Fin d := ⟨fun j => hue hd' (i.val*s+j.val),by
    intro j k he
    have hmod : (i.val*s+j.val)%d = (i.val*s+k.val)%d := congrArg Fin.val he
    have hw := Nat.mod_add_div (i.val*s+j.val) d
    have hz := Nat.mod_add_div (i.val*s+k.val) d
    have heq : (i.val*s+j.val)/d = (i.val*s+k.val)/d := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt|hgt
      · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at this
        omega
      · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hgt)
        rw [Nat.mul_succ] at this
        omega
    rw [hmod,heq] at hw
    exact Fin.ext (by omega)⟩
  let n (g : Fin d) (t : Fin u) := g.val+d*t.val
  have inRange (g : Fin d) (t : Fin u) : n g t/s<h := by
    rw [Nat.div_lt_iff_lt_mul hs]
    have hw := Nat.mul_le_mul_left d (Nat.succ_le_of_lt t.isLt)
    rw [Nat.mul_succ] at hw
    unfold n
    omega
  let a (g : Fin d) : Fin u ↪ Fin h := ⟨fun t => ⟨n g t/s,inRange g t⟩,by
    intro j k he
    have hdiv : n g j/s=n g k/s := congrArg Fin.val he
    have hw := Nat.mod_add_div (n g j) s
    have hz := Nat.mod_add_div (n g k) s
    have hj := Nat.mod_lt (n g j) hs
    have hk := Nat.mod_lt (n g k) hs
    rw [hdiv] at hw
    unfold n at hw hz hj hk
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at this
      omega
    · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at this
      omega⟩
  refine ⟨e,a,?_⟩
  intro g t
  refine ⟨⟨n g t%s,Nat.mod_lt _ hs⟩,Fin.ext ?_⟩
  change (n g t/s*s+n g t%s)%d=g.val
  rw [Nat.mul_comm (n g t/s),Nat.add_comm,Nat.mod_add_div,show n g t=g.val+d*t.val from rfl,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g.isLt]

#print axioms deal
end RectangularH3.AxisGraph.Many

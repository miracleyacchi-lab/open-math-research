import EchoForestFrame39
import EchoForestChain39

/-! A common reduction at old and new observations. The old fields
are unrestricted, but no new free variables may be created. -/
namespace RectangularH3.Wide29.Forest39
open Echo37
noncomputable section
variable {R E K Y F : Type} {q Q T : ℕ} [NeZero q] [NeZero Q] [NeZero T] [Cyclic T]
    [Fintype E] [Fintype K] [Fintype F]

def Frame.heat (B : Frame R E K q) (g : E → K → ℂ) (r : R) :=
  path B.C (depth B.p B.U r) (B.grain g r)

variable {B : Frame R E K q} {A : Frame R E (Expanded K F T) Q}
    {holes : Y → E × K} {c : K} {touch : F → K} {index : R → ZMod T}
    {g : E → Expanded K F T → ℂ}
    (I : Insert B A holes c touch index) (M : Blocked holes g)
include I M

omit [NeZero q] [NeZero Q] [Fintype E] in
theorem Insert.integral (r : R) (e : E) :
    ∑ k, A.grain g r e k=∑ k, B.grain (restrict g) r e k := by
  rw [Fintype.sum_sum_type]
  simp only [I.grain_old M,grain_new A M,Finset.sum_const_zero,add_zero]

theorem Insert.observe (r : R) {h : ZMod q} {H : ZMod Q}
    (W : Watch B A holes h H) :
    A.heat g r H=B.heat (restrict g) r h := by
  unfold Frame.heat path
  apply Finset.sum_congr rfl
  intro e _
  exact transported_arc (ZMod.val_lt _).le (ZMod.val_lt _).le (free holes e)
    (I.grain_old M r e) (grain_new A M r e)
    (fun _ ne => by simp only [Frame.grain,M.at_old ne,zero_mul]) (W r e)

#print axioms Insert.integral
#print axioms Insert.observe
end
end RectangularH3.Wide29.Forest39

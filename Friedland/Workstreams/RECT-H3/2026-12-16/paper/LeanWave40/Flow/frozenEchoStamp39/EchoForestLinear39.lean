import EchoForestBank39
import EchoForestHeat39

/-! The exact rows on the small free-coordinate space. Only the
number of free addresses is relevant to the rank test, not the
ambient tensor size. -/
namespace RectangularH3.Wide29.Forest39
noncomputable section
open scoped Classical
variable {R E K W : Type} {q : ℕ} (B : Frame R E K q) (σ : W → E × K)

def pick (g : E → K → ℂ) (u : W) := g (σ u).1 (σ u).2
def weight (r : R) (u : W) := B.value r (.inr (σ u).1) (σ u).2*B.x r (σ u).1

def mask (r : R) (P : E → K → Prop) (u : W) :=
  if P (σ u).1 (σ u).2 then weight B σ r u else 0

def across (r : R) (e : E) := mask B σ r (fun e' _ => e'=e)
def foot (r : R) (k : K) := mask B σ r (fun _ k' => k'=k)
def window (r : R) (h : ZMod q) :=
  mask B σ r (fun e k => (h-B.C k).val<depth B.p B.U r e)

variable [Fintype E] [Fintype K] [Fintype W]
def dot (x y : W → ℂ) := ∑ u, x u*y u

variable {σ} {g : E → K → ℂ} (hi : Function.Injective σ)
    (off : ∀ y, g (arm σ y).1 (arm σ y).2=0)
include hi off

theorem masked (r : R) (P : E → K → Prop) :
    ∑ e, ∑ k, (if P e k then B.grain g r e k else 0)=
      dot (mask B σ r P) (pick σ g) := by
  have e := bank_sum hi (fun e k => if P e k then B.grain g r e k else 0)
    (by intro y; simp only [Frame.grain,off,zero_mul,ite_self])
  refine e.trans ?_
  unfold dot
  apply Finset.sum_congr rfl
  intro u _
  unfold mask pick weight Frame.grain
  split
  · ring
  rw [zero_mul]

theorem across_eq (r : R) (e : E) :
    ∑ k, B.grain g r e k=dot (across B σ r e) (pick σ g) := by
  have t := masked B hi off r (fun e' _ => e'=e)
  simpa only [across,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] using t

theorem foot_eq (r : R) (k : K) :
    ∑ e, B.grain g r e k=dot (foot B σ r k) (pick σ g) := by
  have t := masked B hi off r (fun _ k' => k'=k)
  simpa only [foot,Finset.sum_ite_eq',Finset.mem_univ,if_true] using t

theorem window_eq [NeZero q] (r : R) (h : ZMod q) :
    B.heat g r h=dot (window B σ r h) (pick σ g) := by
  unfold Frame.heat path
  have len (e : E) : depth B.p B.U r e≤q := (ZMod.val_lt _).le
  simp only [hits B.C _ (len _)]
  unfold window
  rw [←masked B hi off r]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro k _
  by_cases a : (h-B.C k).val<depth B.p B.U r x
  · simp only [if_pos a]
  simp only [if_neg a]

#print axioms masked
#print axioms across_eq
#print axioms foot_eq
#print axioms window_eq
end
end RectangularH3.Wide29.Forest39

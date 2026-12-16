import EchoForestData39
import EchoForestRows39

/-! Decode the actual weighted row, interval, and corner equations.
Their only negative sign is uniform across an entire shifted pair. -/
namespace RectangularH3.Wide29.Forest39.Raster.Sheet
noncomputable section
open scoped Classical
variable {j t k q n : ℕ} [NeZero q] [NeZero t] [NeZero k]
    (B : Sheet j t k q n)

def polarity (z : Bool) : ℂ := if z then -1 else 1

omit [NeZero t] [NeZero k] in
theorem score_eq (m : Fin j) (a : Row (Fin j) (Fin t)) (h : Fin k) :
    (B.score m.val (label B.frame.p B.frame.U a).val h.val : ℂ)=B.frame.value m a h := by
  rw [Frame.value,score,Nat.cast_mul,←c_eq,←ZMod.val_add]
  rfl

omit [NeZero t] [NeZero k] in
theorem test_eq (r m : Fin j) (z : Bool) (h : Fin k) :
    (B.test r.val m.val z h.val : ℂ)=B.frame.value m (.inl (r,z)) h := by
  rw [test,←pair_eq,score_eq]

omit [NeZero q] [NeZero t] [NeZero k] in
theorem score_ne (m : Fin j) (a : Row (Fin j) (Fin t)) (h : Fin k) :
    B.frame.value m a h≠0 := mul_ne_zero (B.v_ne _ _) (B.w_ne _ _)

theorem amp_eq (r : Fin j) (i : Fin n) :
    (B.amp r.val i.val : ℂ)=weight B.frame B.address r i := by
  rw [weight,amp,Nat.cast_mul,←score_eq,show
    label B.frame.p B.frame.U (.inr (B.address i).1)=B.frame.U (B.address i).1 from rfl,
    u_eq,addr₁,addr₂]
  rfl

theorem line_eq (r : Fin j) (e : Fin t) (i : Fin n) :
    (B.line r.val e.val i.val : ℂ)=across B.frame B.address r e i := by
  unfold line across mask
  by_cases a : (B.address i).1=e
  · have h : B.idx i.val=e.val := congrArg Fin.val a
    rw [if_pos h,if_pos a,amp_eq]
  have h : B.idx i.val≠e.val := fun h => a (Fin.ext h)
  rw [if_neg h,if_neg a,Nat.cast_zero]

theorem wind_eq (r : Fin j) (h : ZMod q) (i : Fin n) :
    (B.wind r.val h.val i.val : ℂ)=window B.frame B.address r h i := by
  simp only [wind,window,mask,difference,gap_eq,c_eq,addr₂]
  by_cases a : B.addr r.val h.val i.val
  · rw [if_pos a]
    unfold addr at a
    rw [if_pos a,amp_eq]
  rw [if_neg a]
  unfold addr at a
  rw [if_neg a,Nat.cast_zero]

variable {B} (a : B.basic)
include a

theorem star_eq (r : Fin j) (z : Bool) (h : Fin k) (i : Fin n) :
    (B.star r.val z h.val i.val : ℂ)=polarity z*num B.frame B.address r z h i := by
  cases z
  · simp only [star,polarity,num,Bool.false_eq_true,if_false,one_mul]
    by_cases b : (B.address i).2=h
    · have ne : 0<B.gap r.val i.val := read (read a.2.2.2 r) i
      have eq : B.pos i.val=h.val := congrArg Fin.val b
      rw [←gap_eq B r i] at ne
      rw [if_pos eq,Nat.cast_zero,window,foot,mask,mask,if_pos b]
      rw [b,sub_self,ZMod.val_zero,if_pos ne,sub_self]
    have e : B.pos i.val≠h.val := fun e => b (Fin.ext e)
    rw [if_neg e,←c_eq,wind_eq,foot,mask,if_neg b,sub_zero]
  simp only [star,polarity,num,if_true,neg_mul,one_mul,neg_neg]
  rw [←c_eq,wind_eq]

#print axioms line_eq
#print axioms wind_eq
#print axioms star_eq
end
end RectangularH3.Wide29.Forest39.Raster.Sheet

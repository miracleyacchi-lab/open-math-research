import Offer654
namespace RectangularH3.Upper.Move
open Paper89 V24U2 Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 130000

structure Record655 where
  a : ℕ
  b : ℕ
  c : ℕ
  j : ℕ

def full655 (a b c r k w : ℕ) : Bool :=
  let l:=L a b
  let E:=a*b-r
  if (k-1)+(a-1)≤w then decide (Paper89.cut a l E c r k w)
  else decide (twoTests E c r w (k*(l-w-(k-1-cycleCount (k-1) a w))))

def tested655 (a b c r k : ℕ) : Bool :=
  let l:=L a b
  let E:=a*b-r
  decide (6≤k ∧ 0<l ∧ k≤a ∧ 2*(k-1)≤b ∧ l<c ∧ l≤E ∧ E+(k+1)≤r ∧ E≤k*(l-k+1))
    && (List.range l).all (full655 a b c r k)

theorem cycle655 {a b c r k : ℕ} (h : tested655 a b c r k=true) : cycleTest49 a b c r k := by
  unfold tested655 at h
  dsimp only at h
  obtain ⟨h,test⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨v,q,x,y,u,o,f,d⟩:=of_decide_eq_true h
  refine ⟨v,q,x,y,u,o,f,d,?_⟩
  intro i
  have t:=List.all_eq_true.mp test i.val (List.mem_range.mpr i.isLt)
  unfold full655 at t
  dsimp only at t ⊢
  split at t <;> rename_i z
  · rw [if_pos z]; exact of_decide_eq_true t
  rw [if_neg z]; exact of_decide_eq_true t

def Record655.valid (x : Record655) : Bool :=
  let r:=expected x.a x.b x.c
  let e:=x.a*x.b-r
  let l:=L x.a x.b
  decide (48≤x.a ∧ x.a≤x.b ∧ l<x.c ∧ 6*l<e ∧ e<8*l ∧ ¬fuel x.a x.b e x.j ∧ ticket654 x.a x.b e x.j)
    && tested655 x.a x.b x.c r (x.j+1)

def paid655 (a b c : ℕ) := ∃ j,ticket654 a b (deficit a b c) j ∧ cycleTest49 a b c (expected a b c) (j+1)

theorem swapGrid (pay : usable654) {a b c : ℕ} (ha : 48≤a) (ab : a≤b) (lo : L a b<c)
    (h : paid655 a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨j,v,t⟩:=h
  have ll : L a b+2=a+b:=by unfold L;omega
  have el : L a b≤deficit a b c:=t.2.2.2.2.2.1
  have eq : expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have z:=congrArg (fun n=>c*n) eq
  have price : c*deficit a b c≤expected a b c*L a b:=by
    nlinarith only [z,(rawVolume (by omega) ab lo.le).1]
  have cr : c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right (c:=L a b) _ (by omega)
    exact (Nat.mul_le_mul_left c el).trans price
  exact pay ab (by omega) (by omega) cr price v t

theorem solved655 (pay : usable654) (x : Record655) (h : x.valid=true) :
    ¬fuel x.a x.b (deficit x.a x.b x.c) x.j ∧ GridSpan x.a x.b x.c (expected x.a x.b x.c) := by
  unfold Record655.valid at h
  dsimp only at h
  obtain ⟨h,t⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨ha,ab,lo,_,_,no,v⟩:=of_decide_eq_true h
  exact ⟨no,swapGrid pay ha ab lo ⟨x.j,v,cycle655 t⟩⟩
#print axioms solved655
end RectangularH3.Upper.Move

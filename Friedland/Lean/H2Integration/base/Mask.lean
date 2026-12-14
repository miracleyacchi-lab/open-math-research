import Geo

namespace Friedland.Binary

def mark (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | d+1,s,t =>
    let e := 1 <<< (t % 4096)
    (if f s == e then e else 0) ||| mark f d (s+1) (t >>> 12)

theorem mark_sound {w : ℕ} (v : Fin w → F) (f : ℕ → ℕ) (d s t : ℕ)
    (hv : ∀ j, s ≤ j → j < s+d → value v (f j)=0) (k : Fin w)
    (h : (mark f d s t).testBit k.val=true) : v k=0 := by
  induction d generalizing s t with
  | zero => simp [mark] at h
  | succ d ih =>
    simp only [mark,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next he =>
        have hs := hv s le_rfl (by omega)
        rw [eq_of_beq he] at hs
        simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
        simp only [Nat.shiftLeft_eq,one_mul,h,value,coeff,Nat.testBit_two_pow,
          decide_eq_true_eq,Fin.val_inj] at hs
        simpa using hs
      next => simp at h
    · exact ih (s+1) _ (fun j l u => hv j (by omega) (by omega)) h

def keep (w q : ℕ) := (((1 <<< w)-1) ^^^ q) % (1 <<< w)

theorem keep_bit {w : ℕ} (q : ℕ) (k : Fin w) :
    (keep w q).testBit k.val = !(q.testBit k.val) := by
  simp [keep,Nat.shiftLeft_eq,Nat.testBit_mod_two_pow,k.isLt,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one]

theorem kept {w : ℕ} (v : Fin w → F) (q x : ℕ)
    (hv : ∀ k : Fin w, q.testBit k.val=true → v k=0)
    (hx : value v x=0) : Ok v q (x &&& keep w q) := by
  constructor
  · refine Eq.trans ?_ hx
    apply Finset.sum_congr rfl
    intro i _
    cases h : q.testBit i.val with
    | true => simp [hv i h]
    | false => simp [coeff,Nat.testBit_and,keep_bit,h]
  · intro i hi
    simp [Nat.testBit_and,keep_bit,hi]

def trimmed (a b c r : ℕ) (P : Array Point) (s t m op : ℕ) : Bool :=
  let d := a+(b+c)
  let w := a*(b*c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  let mask := geometric w (s*d)
  decide (s ≤ r ∧ m ≤ s*d) && sweep w mask m
    (groupRows w d f s 0 &&& (mask * keep w q)) op q

theorem trim_kernel (a b c r : ℕ) (P : Array Point) (s t m op : ℕ)
    (hw : 0<a*(b*c)) (hc : trimmed a b c r P s t m op=true)
    (v : Fin (a*(b*c)) → F) (hv : ((jac a b c r P).map (Int.castRingHom F)).mulVec v=0) :
    v=0 := by
  let w := a*(b*c)
  let d := a+(b+c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  have he (i : ℕ) (hi : i<r*d) : value v (f i)=0 := by
    refine Eq.trans ?_ (congrFun hv ⟨i,hi⟩)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeff,Matrix.map_apply,jac,f,apply_ite,map_one,map_zero]
  simp only [trimmed,geo_eq _ _ hw,Bool.and_eq_true,decide_eq_true_eq,grouped] at hc
  obtain ⟨⟨hs,hm⟩,hc⟩ := hc
  have hl := Nat.mul_le_mul_right d hs
  have hq : ∀ k : Fin w,q.testBit k.val=true → v k=0 :=
    mark_sound v f _ _ _ (fun j _ u => he j (by omega))
  have hm' (i : ℕ) (hi : i<s*d) : word w (line w (s*d)) i * keep w q < base w := by
    rw [w_line _ _ _ hw hi,one_mul]
    simp only [keep,Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  funext k
  change v k=0
  cases hk : q.testBit k.val with
  | true => exact hq k hk
  | false =>
    refine sweep_sound v hw (s*d) m _ op q hm ?_ hc k hk
    intro i hi
    have hi' : i<s*d := lt_of_lt_of_le hi hm
    rw [w_and,w_mul _ _ _ _ hm' i hi',w_line _ _ _ hw hi',one_mul,
        row_at _ _ (row_lt a b c P) _ _ _ hi',zero_add]
    exact kept v q _ hq (he i (lt_of_lt_of_le hi' hl))
end Friedland.Binary

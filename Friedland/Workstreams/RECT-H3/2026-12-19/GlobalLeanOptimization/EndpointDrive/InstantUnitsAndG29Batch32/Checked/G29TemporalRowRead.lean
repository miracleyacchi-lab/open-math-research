import G29SparsePeeling

namespace RectangularH3.Krylov
open scoped BigOperators

def pack22 (es : List (Nat × Nat)) : Nat :=
  es.foldr (fun e a => e.1 + 4096*e.2 + 4194304*a) 0

def rowMass22 (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, w => if w=0 then 0 else
      let d := w % 4194304
      (d / 4096) * f (d % 4096) + rowMass22 f fuel (w >>> 22)

theorem rowMass22_pack22 (f : Nat → Nat) (es : List (Nat × Nat)) (n : Nat)
    (hlen : es.length ≤ n) (h : ∀ e ∈ es, e.1 < 4096 ∧ 0 < e.2 ∧ e.2 < 1024) :
    rowMass22 f n (pack22 es) = (es.map fun e => e.2 * f e.1).sum := by
  induction es generalizing n with
  | nil => cases n <;> simp [pack22,rowMass22]
  | cons a es ih =>
    cases n with
    | zero => simp at hlen
    | succ n =>
      have ha := h a (by simp)
      have hb : ∀ e ∈ es, e.1 < 4096 ∧ 0 < e.2 ∧ e.2 < 1024 :=
        fun e he => h e (by simp [he])
      have hle : es.length ≤ n := by simpa using hlen
      have hnon : a.1+4096*a.2+4194304*pack22 es ≠ 0 := by omega
      have hbound : a.1+4096*a.2<4194304 := by omega
      have hdiv : (a.1+4096*a.2+4194304*pack22 es) >>> 22 = pack22 es := by
        rw [Nat.shiftRight_eq_div_pow]
        norm_num
        omega
      change rowMass22 f (n+1) (a.1+4096*a.2+4194304*pack22 es) = _
      rw [rowMass22,if_neg hnon,hdiv,ih n hle hb]
      have hm : (a.1+4096*a.2+4194304*pack22 es)%4194304 = a.1+4096*a.2 := by omega
      have hdiv' : (a.1+4096*a.2)/4096=a.2 := by omega
      have hmod' : (a.1+4096*a.2)%4096=a.1 := by omega
      simp [hm,hdiv',hmod']

#print axioms rowMass22_pack22
end RectangularH3.Krylov

import U2G147
namespace RectangularH3.U2Jan.Binary
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
variable {a b c r k n w m h t i j x y z q : Nat}
def pack (w:Nat) (f:Nat→Nat):Nat→Nat
  | 0=>0
  | l+1=>pack w f l ||| ((f l &&& (2^w-1)) <<< (l*w))
def xx (f:Nat→Nat):Nat→Nat
  | 0=>0
  | l+1=>xx f l ^^^ f l

theorem pack_read (f:Nat→Nat) (hj:j<w):
    rc w (pack w f m) i j=(if i<m then (f i).testBit j else false):=by
  induction m with
  | zero=>simp [rc,pack]
  | succ m ih=>
    unfold rc at *
    rw [pack,Nat.testBit_or,ih,Nat.testBit_shiftLeft,Nat.testBit_and,
      Nat.testBit_two_pow_sub_one]
    rcases Nat.lt_trichotomy i m with h|h|h
    · have hp:=Nat.mul_le_mul_right w (show i+1≤m by omega)
      rw [Nat.succ_mul] at hp
      simp [h,show i<m+1 by omega,show ¬m*w≤i*w+j by omega]
    · subst i
      simp [hj]
    have hp:=Nat.mul_le_mul_right w (show m+1≤i by omega)
    rw [Nat.succ_mul] at hp
    simp [show ¬i<m by omega,show ¬i<m+1 by omega,show ¬i*w+j-m*w<w by omega]

theorem pack_in (f:Nat→Nat) (hi:i<m) (hj:j<w):
    rc w (pack w f m) i j=(f i).testBit j:=by rw [pack_read f hj,if_pos hi]

theorem id_row (hi:i<w) (hj:j<w):
    rc w (sheet w (w+1)) i j=decide (i=j):=by
  have get (n t:Nat): (sheet n (w+1)).testBit t=true ↔
      ∃s,s<n ∧ t=s*(w+1):=by
    induction n generalizing t with
    | zero=>simp [sheet]
    | succ n ih=>
      rw [sheet_succ n (by omega),Nat.testBit_two_pow_mul_add _
          (Nat.one_lt_two_pow (n:=w+1) (by omega))]
      by_cases lt:t<w+1
      · rw [if_pos lt]
        constructor
        · intro h
          have z:t=0:=by
            by_cases e:t=0
            · exact e
            rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow e)] at h
            contradiction
          exact ⟨0,by omega,by simp [z]⟩
        rintro ⟨s,_,rfl⟩
        by_cases z:s=0
        · simp [z]
        have le:=Nat.mul_le_mul_right (w+1) (show 1≤s by omega)
        rw [Nat.one_mul] at le
        omega
      rw [if_neg lt,ih]
      constructor
      · rintro ⟨s,h,e⟩
        exact ⟨s+1,by omega,by rw [Nat.succ_mul];omega⟩
      rintro ⟨s,h,e⟩
      cases s with
      | zero=>simp at e;omega
      | succ s=>
        rw [Nat.succ_mul] at e
        exact ⟨s,by omega,by omega⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold rc
  rw [get]
  constructor
  · rintro ⟨s,hs,e⟩
    rw [Nat.mul_add,Nat.mul_one] at e
    have eq:i=s:=by
      rcases Nat.lt_trichotomy i s with lt|eq|gt
      · have hp:=Nat.mul_le_mul_right w (show i+1≤s by omega)
        rw [Nat.succ_mul] at hp
        omega
      · exact eq
      have hp:=Nat.mul_le_mul_right w (show s+1≤i by omega)
      rw [Nat.succ_mul] at hp
      omega
    subst s
    omega
  rintro rfl
  exact ⟨i,hi,by rw [Nat.mul_add,Nat.mul_one]⟩

def aug (h w z:Nat):Nat:=(z &&& (2^(h*w)-1)) ||| (sheet w (w+1) <<< (h*w))
theorem aug_low (hi:i<h) (hj:j<w):
    rc w (aug h w z) i j=rc w z i j:=by
  have hp:=Nat.mul_le_mul_right w (show i+1≤h by omega)
  rw [Nat.succ_mul] at hp
  simp [rc,aug,Nat.testBit_shiftLeft,show i*w+j<h*w by omega,show ¬h*w≤i*w+j by omega]

theorem aug_high (hi:i<w) (hj:j<w):
    rc w (aug h w z) (h+i) j=decide (i=j):=by
  unfold rc aug
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.add_mul h i w]
  have lt:¬h*w+i*w+j<h*w:=by omega
  have le:h*w≤h*w+i*w+j:=by omega
  rw [decide_eq_false lt,decide_eq_true le,show h*w+i*w+j-h*w=i*w+j by omega]
  simp only [Bool.and_false,Bool.false_or,Bool.true_and]
  exact id_row hi hj

def run (h w seed:Nat):Nat→Nat→Nat
 | 0,z=>z
 | l+1,z=>let e:=row 32 l seed
          run h w seed l (step (h+w) w z (e%w) (e/w%h))
def solve (h w z seed n:Nat):Nat:=run h w seed n (aug h w z) >>> (h*w)
#print axioms aug_high
end RectangularH3.U2Jan.Binary

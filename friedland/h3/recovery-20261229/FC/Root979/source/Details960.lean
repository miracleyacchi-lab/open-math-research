import Upper957
import FC959
namespace RectangularH3.Upper.Ridge.FC
open Move Link Backwards107 Backwards107.YearEnd CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 165000
set_option exponentiation.threshold 32000000
variable {a b c r l x y e j d u z : ℕ}
open FCCheck
theorem dpReject (h:Need a b c) {i v:ℕ} (eq:c=a+b-2+i)
    (ok:single a b i v=true) : False := by
  subst c
  let c:=a+b-2+i
  let k:=v%64
  let w:=(v >>> 6)%2^517
  simp only [single,Bool.and_eq_true,Nat.ble_eq] at ok
  have hit:V24Central.DP29.dx38 a b c k w=true:=by
    have ne {x y : ℕ} (z : (!Nat.beq x y)=true) : x≠y := by
      intro eq
      have e:Nat.beq x y=true:=Nat.beq_eq.mpr eq
      rw [e] at z
      contradiction
    obtain ⟨hf,⟨⟨⟨⟨⟨hk,ab⟩,one⟩,two⟩,three⟩,pay⟩⟩:=ok
    simp only [V24Central.DP29.dx38,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨hf,hk⟩,ab⟩,ne one⟩,ne two⟩,ne three⟩,pay⟩
  exact h.shared (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨k,w,hit⟩))))))))

theorem maskSound {mask code n:ℕ} (h:Need a b c) (on:mask.testBit (c-(a+b-2))=true)
    (ok:checkDP a b n mask code=true) : False := by
  have low:=h.low
  unfold L at low
  induction n generalizing mask code with
  | zero =>
    simp only [checkDP,Nat.beq_eq] at ok
    simp [ok] at on
  | succ n ih =>
    rw [checkDP,Bool.and_eq_true] at ok
    by_cases he:code%512=c-(a+b-2)
    · exact dpReject h (by omega) ok.1
    apply ih _ ok.2
    rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,on,decide_eq_false he]
    rfl

theorem twoReject (h:Need a b c) (ok:TwoLite40.accept a b (c-L a b)) : False :=
  h.shared (.inl (.inr (.inr (.inl ok))))

theorem nineReject (h:Need a b c) (ok:feas a b (deficit a b c) 9=true)
    (room:deficit a b c+11≤expected a b c)
    (mass:deficit a b c≤10*(L a b-10+1))
    (s:Fine.Mini.Exact.small (L a b) (deficit a b c) c (expected a b c) 9 9=true)
    (g:Fine.Mini.Exact.large (L a b) (deficit a b c) c (expected a b c) 9=true) : False := by
  have ha:=h.minA
  have hb:=h.wide
  have ll:L a b+2=a+b:=by unfold L;omega
  have edge:=h.low
  obtain ⟨eq,big,cost,_⟩:=facts h
  let mark:=Fin.castLEEmb (show 9+1≤expected a b c by omega)
  have z:=monotoneFeas (by omega:0<b) le_rfl le_rfl rfl ok
  have bank:=Bank29.real89 (j:=9) (by decide) (by omega) (by omega:a≤b)
     (by omega:expected a b c≤a*b) z mark (Fin (expected a b c-c))
  exact h.bad (Fine.geometry869 (j:=9) (u:=9) (by omega) (by omega) (by omega) cost
    (by omega) big (by decide) (by omega) (by omega) room mark bank (by decide) le_rfl mass mass s (.inr g))
#print axioms maskSound
#print axioms nineReject
end RectangularH3.Upper.Ridge.FC

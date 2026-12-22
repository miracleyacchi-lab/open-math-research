import ThirdG9NormalizedSingletonPaid1300
set_option linter.unnecessarySeqFocus false

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
variable {I J C : Type*} [Fintype I] [Fintype J] [Fintype C] {s : ℕ}

/-- Supply exactly the original occupied chart projector's hPay for an
ordinary singleton recipient. The original selector is directed, so
its one-way mass is doubled *once* before the one original bridge
direction is added by the single joined chart. The hypotheses retain
the real labelled donor partition and the actual retained roster. -/
theorem g9_normalized_singleton_pay1328
    (r : ℕ) (part : ℕ → C) (sel : ℕ → Prop) (a b L t R : ℕ)
    (hL : L+2=a+b) (hFour : 4*t≤L) (hA : 2*t+1≤a) (hAB : a≤b)
    (ht : 2≤t) (hR : 2≤r) (hra : r≤Fintype.card I) (hrb : r≤Fintype.card J) (hRCount : 4≤R)
    (hGap : R+t*(L-t+1)=a*b)
    (hSize : (Fintype.card I=a-1 ∧ Fintype.card J=b-1) ∨
      (Fintype.card I=b-1 ∧ Fintype.card J=a-1))
    (hCount : s=R-4)
    (hWidth : ∀ c, (g8ActualFibreSelections0134 (s:=s) part sel c).length≤t)
    (hMass : 2*(∑ c, g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=s) part sel c))=
      (t-1)*(L-t)-1) :
    G9NormPay1034 (I:=I) (J:=J) (s:=s) part sel r := by
  let A := a-1
  let B := b-1
  let N := R-1
  let D := (t-1)*(L-t)
  have hSum : A+B=Fintype.card I+Fintype.card J := by
    rcases hSize with ⟨hI,hJ⟩|⟨hI,hJ⟩ <;> rw [hI,hJ] <;> dsimp [A,B] <;> omega
  have hProd : A*B=Fintype.card I*Fintype.card J := by
    rcases hSize with ⟨hI,hJ⟩|⟨hI,hJ⟩ <;> rw [hI,hJ] <;> dsimp [A,B]
    exact Nat.mul_comm _ _
  have hD0 : 1≤D := by
    dsimp only [D]
    exact Nat.mul_pos (by omega) (by omega)
  have hDemand : (D:ℤ)=(t-1:ℤ)*((A:ℤ)+B-t) := by
    have hAB' : (A:ℤ)+B=L := by dsimp [A,B]; omega
    dsimp only [D]
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤t),Nat.cast_one,
      Nat.cast_sub (by omega : t≤L),hAB']
  have hR' : (N:ℤ)=(R:ℤ)-1 := by
    dsimp only [N]
    rw [Nat.cast_sub (by omega : 1≤R),Nat.cast_one]
  have hAi : (A:ℤ)=(a:ℤ)-1 := by
    dsimp only [A]
    rw [Nat.cast_sub (by omega : 1≤a),Nat.cast_one]
  have hBi : (B:ℤ)=(b:ℤ)-1 := by
    dsimp only [B]
    rw [Nat.cast_sub (by omega : 1≤b),Nat.cast_one]
  have he := g9_literal_singleton_budget0203 (a:ℤ) (b:ℤ) (L:ℤ) (t:ℤ) (R:ℤ)
    (by omega) (by
      have hh := congrArg (fun n : ℕ => (n:ℤ)) hGap
      push_cast [Nat.cast_sub (by omega : t≤L)] at hh
      exact hh)
  rw [←hR',←hAi,←hBi,show (L:ℤ)=(A:ℤ)+B by dsimp [A,B]; omega,←hDemand] at he
  have hArea : N+D=A*B := by exact_mod_cast he
  have hI : 2*t≤Fintype.card I := by
    rcases hSize with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> omega
  have hJ : 2*t≤Fintype.card J := by
    rcases hSize with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> omega
  have hArea' : N+D=Fintype.card I*Fintype.card J := hArea.trans hProd
  have hDemand' : (D:ℤ)=(t-1:ℤ)*((Fintype.card I:ℤ)+Fintype.card J-t) := by
    have hh : (A:ℤ)+B=(Fintype.card I:ℤ)+Fintype.card J := by exact_mod_cast hSum
    rwa [←hh]
  exact g9_normalized_singleton_paid1300 part sel t N D r ht hR hra hrb hI hJ
    (by dsimp [N]; omega) (by dsimp [N]; omega) hD0 hArea' hDemand' hWidth hMass

#print axioms g9_normalized_singleton_pay1328
end RectangularH3.ThirdG9

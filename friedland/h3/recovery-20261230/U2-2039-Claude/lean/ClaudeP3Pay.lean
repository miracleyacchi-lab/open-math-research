import TriAAP3
import PivotAAList
import Rim42
import CanonicalS1TrueFourAxisPositiveTailAndFullPaper679Dec26Part3
import ActualHardThreePhysical
open RectangularH3 RectangularH3.Gale RectangularH3.Backwards107
namespace RectangularH3.SmallW.Raw.ClaudeP3
open Layout ApplyZ MediumAA U2Sector40 StarP3
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 150000
variable {b c d:ℕ}

/-! Corrected version of work/run/TriAAP3Pay.lean (V24 P.3, §§6.108–6.110, Thm 6.79).
Changes, and nothing else:
* the pencil test uses `Gate 5 c b r`, whose slot count is `slots 5 b r = min 5 (r/(b/2))`;
  the possible values 3, 4, 5 are listed separately (the draft asked for the impossible value 7);
* `CurrentP71.reduce` receives the equation `expected 5 b c = expected 5 b c` (`rfl`);
* the remaining list is filtered from `afterPrior` (the draft filtered `pending`, which
  still contains the `divCase`/`prior` pairs). -/

/-- V24 §§6.108–6.110. One common ratio for a partition of the indices,
priced at the top of the third-side interval. -/
def ratioHit (b d E r u:ℕ) : Bool :=
  decide (E≤2*b ∧ E%d≤2*(E/d)) &&
    (List.range (b+1)).any (fun p =>
      let q:=(d*p+E-1)/E
      decide (0<q ∧ d*p≤q*E ∧ q*r≤p*(r-u)))

/-- Divisibility and pencil guards of `CurrentP71.hard`, Theorem 6.79 for a single
positive remainder, and the common-ratio test. `u` bounds the third side. -/
def paid (b d:ℕ) : Bool :=
  let E:=b+3+d
  let r:=5*b-E
  let u:=r*(b+3)/E
  decide (E%5=0 ∨ E%b=0 ∨
    (b%2=0 ∧ ((ShortPencil.Wide.slots 5 b r=5 ∧ 2*(5*u)≤2*r+5*(u+3)) ∨
              (ShortPencil.Wide.slots 5 b r=4 ∧ 2*(5*u)≤2*r+4*(u+3)) ∨
              (ShortPencil.Wide.slots 5 b r=3 ∧ 2*(5*u)≤2*r+3*(u+3)))) ∨
    (E%d=1 ∧ d+2≤b ∧ E/d-1+d+1≤b ∧ E+d-1≤r)) ||
  ratioHit b d E r u

def restP3 := afterPrior.filter (fun z=> !(paid z.1 z.2))

theorem restCount : restP3.length=305 ∧ pending.length=499 ∧ afterPrior.length=330 := by
  decide +kernel

theorem usePaid (st:Strict 5 b c) (eq:deficit 5 b c=L 5 b+d)
    (hd:15≤d) (pay:paid b d=true):GridSpan 5 b c (expected 5 b c):=by
  refine CurrentP71.reduce st rfl ?_
  intro hard
  have line:L 5 b=b+3:=by unfold L;omega
  have lineC:L 5 c=c+3:=by unfold L;omega
  obtain ⟨sum,cost⟩:=volume st eq
  have hb:=st.ordered₁
  have hc:=st.ordered₂
  obtain ⟨E,hE⟩:∃ E, deficit 5 b c=E:=⟨_,rfl⟩
  obtain ⟨r,hr⟩:∃ r, expected 5 b c=r:=⟨_,rfl⟩
  rw [hE,hr] at sum
  rw [hE,hr,line] at cost
  have e:b+3+d=E:=by rw [←hE];omega
  have vol:5*b-E=r:=by omega
  have Epos:0<E:=by omega
  have upper:c≤r*(b+3)/E:=(Nat.le_div_iff_mul_le Epos).mpr cost
  unfold paid at pay
  dsimp only at pay
  rw [e,vol] at pay
  generalize hu:r*(b+3)/E=u at pay upper
  simp only [Bool.or_eq_true,decide_eq_true_eq] at pay
  rcases pay with a|a
  · rcases a with i|i|⟨i,⟨s,m⟩|⟨s,m⟩|⟨s,m⟩⟩|⟨i,fit,width,price⟩
    · exact (hard (.inl (hE ▸ i))).elim
    · exact (hard (.inr (.inl (hE ▸ i)))).elim
    · exfalso
      apply hard
      refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ?_))))
      show 5≤c ∧ 2≤b ∧ b%2=0 ∧ 3≤ShortPencil.Wide.slots 5 b (expected 5 b c) ∧
        2*(5*c)≤2*(expected 5 b c)+ShortPencil.Wide.slots 5 b (expected 5 b c)*L 5 c
      rw [hr,s,lineC]
      omega
    · exfalso
      apply hard
      refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ?_))))
      show 5≤c ∧ 2≤b ∧ b%2=0 ∧ 3≤ShortPencil.Wide.slots 5 b (expected 5 b c) ∧
        2*(5*c)≤2*(expected 5 b c)+ShortPencil.Wide.slots 5 b (expected 5 b c)*L 5 c
      rw [hr,s,lineC]
      omega
    · exfalso
      apply hard
      refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ?_))))
      show 5≤c ∧ 2≤b ∧ b%2=0 ∧ 3≤ShortPencil.Wide.slots 5 b (expected 5 b c) ∧
        2*(5*c)≤2*(expected 5 b c)+ShortPencil.Wide.slots 5 b (expected 5 b c)*L 5 c
      rw [hr,s,lineC]
      omega
    exact u2_paper_679_with_a_single_true_residue_in_all_its_original_dimensions_gives_the_unconditional_critical_grid
      st (by omega) fit eq (by rw [hE];exact i) (by rw [hE];exact width) (by rw [hE,hr];exact price)
  simp only [ratioHit,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at a
  obtain ⟨⟨band,cover⟩,p,hp,ok⟩:=a
  have bill:0<(d*p+E-1)/E ∧ d*p≤(d*p+E-1)/E*E ∧ (d*p+E-1)/E*r≤p*(r-u):=ok
  exact ratio42 st (by decide) eq (by omega) (by rw [hE];exact band) bill.1
    (show p≤b by have:=List.mem_range.mp hp;omega) (by rw [hE];exact bill.2.1) (by rw [hE];omega)
    (by rw [hr];exact bill.2.2.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left upper _)))

/-- The 16 pairs left by the (8,18) pivot of PivotAAList, after the tests above. -/
def left8 := Pivot.left16.filter (fun z=> !(paid z.1 z.2))

theorem left8_eq : left8=[(18,16),(19,15),(20,16),(21,17),(22,17),(23,18),(25,19),(38,15)]:=by
  decide +kernel

#print axioms restCount
#print axioms usePaid
#print axioms left8_eq
end RectangularH3.SmallW.Raw.ClaudeP3

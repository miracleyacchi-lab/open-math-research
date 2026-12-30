import Flow38
import Packet34Arith2039

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace FAHall2039
set_option Elab.async false
set_option maxHeartbeats 3000000

/--
Exact native h=2,s=2 subgate of V24 §7.84 / Lemma7.38.
Keep the already proved native cell and seat conditions, the original
balancedOwner100 and thirdDegree100, and the actual Two38.send value.
The only weakening relative to Two38.accept is replacing owner mass
3*d+2≤M by the original paper's n=floor((M-1)/(d+1))≥1 arithmetic.
This is an integer condition, NOT a GridSpan theorem.
-/
def HallTwoNative (a b t : ℕ) : Prop :=
  let c:=L a b+t
  let r:=expected a b c
  let m:=r/a
  let M:=balancedOwner100 a r
  let d:=thirdDegree100 a b r
  let P:=(finRotate a).symm
  let sig:=r*(L a b+c)-a*b*c
  let S:=nativeSupplyU6 a b r
  let Z:=nativeZtoTwoU6 a b c r sig
  let Y:=Two38.send S Z
  4≤a ∧ 1≤b ∧ b≤2*m ∧ m+1≤b ∧
  u5OriginalRealTwoPacketSeatsDec26 a b t ∧
  (∀ i,Y i+Z i=Y (P i)+S i ∧ Y i≤S i) ∧
  (∀ i, 0<d i ∧ (1≤(M i-1)/(d i+1)) ∧
    ∀ g, ((M i-1)/(d i+1))*(c-b-d (P g))≥M i) ∧
  ∀g, let e:=c-b-d (P g)
      let cells:=r-b-d (P g)
      1≤e ∧ cells≤(b-M g)*e ∧
      M (P (P g))+M (P (P (P g)))+(e-1)*(Two38.cap38 a b t g)+
        balancedOwner100 a sig g≤cells

instance (a b t : ℕ) : Decidable (HallTwoNative a b t) := by
  unfold HallTwoNative u5OriginalRealTwoPacketSeatsDec26
  dsimp only
  infer_instance

/-- Joint native integer flow is obtained using the same physical donor
index and exactly the actual two-receiver balance, no new recipient map. -/
theorem hallTwo_flow {a b t : ℕ} (ok : HallTwoNative a b t) :
    let c:=L a b+t
    let r:=expected a b c
    let sig:=r*(L a b+c)-a*b*c
    ∃ A B : Fin a → ℕ,
      (∀ i,A i+B i=nativeSupplyU6 a b r i) ∧
      ∀ i,A i+B ((finRotate a).symm i)=nativeZtoTwoU6 a b c r sig i := by
  dsimp only
  obtain ⟨_,_,_,_,_,bal,_,_⟩ := ok
  let N:=finRotate a
  exact two_receivers_from_single_residual738 N N.symm N.apply_symm_apply
    N.symm_apply_apply _ _ (Two38.send _ _) (fun i=>(bal i).1) (fun i=>(bal i).2)

/-- The true overlap with the existing Flow38 proof.  This does not use
the new variable packet conjectural/unfinished physical extension. -/
theorem hallTwo_oldGate {a b t : ℕ} (ok : HallTwoNative a b t)
    (large : ∀ i:Fin a,
      3*thirdDegree100 a b (expected a b (L a b+t)) i+2 ≤
        balancedOwner100 a (expected a b (L a b+t)) i) :
    Two38.accept a b t := by
  obtain ⟨ha,hb,lo,hi,fit,bal,owners,cash⟩ := ok
  refine ⟨ha,hb,lo,hi,fit,bal,?_⟩
  intro g
  have pay:=cash g
  exact ⟨⟨(owners g).1,large g⟩,pay⟩

/-- Existing source theorem is enough on the old owner-size portion. -/
theorem hallTwo_oldGrid {a b t : ℕ} (ok : HallTwoNative a b t)
    (large : ∀ i:Fin a,
      3*thirdDegree100 a b (expected a b (L a b+t)) i+2 ≤
        balancedOwner100 a (expected a b (L a b+t)) i) :
    GridSpan a b (L a b+t) (expected a b (L a b+t)) :=
  Two38.pairGrid (hallTwo_oldGate ok large)

#print axioms hallTwo_flow
#print axioms hallTwo_oldGate
#print axioms hallTwo_oldGrid
end FAHall2039

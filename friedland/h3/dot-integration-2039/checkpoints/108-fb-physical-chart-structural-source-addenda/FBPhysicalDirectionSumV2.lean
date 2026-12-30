import FBPhysicalDirectionValueV2
import Mathlib.Tactic.Abel

/- Exact coefficient sum for the five actual correction families. Private
   arm coefficients are positive in this augmented sum; the actual row
   motion is minus this private derivative in the quotient chart. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K A B O E P F : Type*} [CommRing K]
variable [Fintype A] [Fintype B] [Fintype O] [Fintype E] [Fintype P] [Fintype F]
variable [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq E]

theorem physical_direction_value
    (X:O→A→K) (Y:O→B→K) (F0:Matrix E (A×B) K)
    (freeCell:F→A×B) (privateCell:P→A×B) (ownerA:P→A) (ownerB:P→B)
    (l:PhysDirection F E O B A P→K) (o:O) (e:E) :
    let Rf : Matrix F O K:=fun f j=>X j (freeCell f).1*Y j (freeCell f).2
    let Rp : Matrix P O K:=fun p j=>X j (privateCell p).1*Y j (privateCell p).2
    (∑ d:PhysDirection F E O B A P,l d*physSource X Y freeCell privateCell d o*
      physTarget (F:=F) X Y F0 ownerA ownerB d e) =
      (physFree l*Rf) e o+(F0*physOrdinaryDerivative X Y l) e o+
      ((F0*physPrivateDerivative ownerA ownerB l)*Rp) e o := by
  classical
  dsimp only
  let Rf : Matrix F O K:=fun f j=>X j (freeCell f).1*Y j (freeCell f).2
  let Rp : Matrix P O K:=fun p j=>X j (privateCell p).1*Y j (privateCell p).2
  let Bv (j:O) (b:B):K:=∑ a:A,F0 e (a,b)*X j a
  let Av (j:O) (a:A):K:=∑ b:B,F0 e (a,b)*Y j b
  let Pb (p:P):K:=∑ b:B,l (.inr (.inr (.inr (.inl (p,b)))))*F0 e (ownerA p,b)
  let Pa (p:P):K:=∑ a:A,l (.inr (.inr (.inr (.inr (p,a)))))*F0 e (a,ownerB p)
  have hfree : (∑ fe:F×E,l (.inl fe)*Rf fe.1 o*(if e=fe.2 then 1 else 0))=(physFree l*Rf) e o := by
    rw [Fintype.sum_prod_type,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_eq_single e]
    · simp [physFree]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hB : (∑ ob:O×B,l (.inr (.inl ob))*(if o=ob.1 then 1 else 0)*Bv ob.1 ob.2)=
      ∑ b:B,l (.inr (.inl (o,b)))*Bv o b := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single o]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hA : (∑ oa:O×A,l (.inr (.inr (.inl oa)))*(if o=oa.1 then 1 else 0)*Av oa.1 oa.2)=
      ∑ a:A,l (.inr (.inr (.inl (o,a))))*Av o a := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single o]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hPB : (∑ pb:P×B,l (.inr (.inr (.inr (.inl pb))))*Rp pb.1 o*F0 e (ownerA pb.1,pb.2))=
      ∑ p:P,Pb p*Rp p o := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [Pb,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ac_rfl
  have hPA : (∑ pa:P×A,l (.inr (.inr (.inr (.inr pa))))*Rp pa.1 o*F0 e (pa.2,ownerB pa.1))=
      ∑ p:P,Pa p*Rp p o := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [Pa,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ac_rfl
  have hOrd : (F0*physOrdinaryDerivative X Y l) e o =
      (∑ b:B,l (.inr (.inl (o,b)))*Bv o b)+(∑ a:A,l (.inr (.inr (.inl (o,a))))*Av o a) :=
    physOrdinaryDerivative_eval X Y F0 l o e
  have hPriv : ((F0*physPrivateDerivative ownerA ownerB l)*Rp) e o=
      (∑ p:P,Pb p*Rp p o)+(∑ p:P,Pa p*Rp p o) := by
    rw [Matrix.mul_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [physPrivateDerivative_eval]
    change (Pb p+Pa p)*Rp p o = _
    rw [add_mul]
  change _=(physFree l*Rf) e o+(F0*physOrdinaryDerivative X Y l) e o+
      ((F0*physPrivateDerivative ownerA ownerB l)*Rp) e o
  have unfoldSum : (∑ d:PhysDirection F E O B A P,l d*physSource X Y freeCell privateCell d o*
      physTarget (F:=F) X Y F0 ownerA ownerB d e) =
      (∑ fe:F×E,l (.inl fe)*Rf fe.1 o*(if e=fe.2 then 1 else 0))+
      ((∑ ob:O×B,l (.inr (.inl ob))*(if o=ob.1 then 1 else 0)*Bv ob.1 ob.2)+
      ((∑ oa:O×A,l (.inr (.inr (.inl oa)))*(if o=oa.1 then 1 else 0)*Av oa.1 oa.2)+
      ((∑ pb:P×B,l (.inr (.inr (.inr (.inl pb))))*Rp pb.1 o*F0 e (ownerA pb.1,pb.2))+
       (∑ pa:P×A,l (.inr (.inr (.inr (.inr pa))))*Rp pa.1 o*F0 e (pa.2,ownerB pa.1))))) := by
    simp only [PhysDirection,Fintype.sum_sum_type,physSource,physTarget,Rf,Rp,Bv,Av]
  rw [unfoldSum,hfree,hB,hA,hPB,hPA,hOrd,hPriv]
  abel

#print axioms physical_direction_value
end RectangularH3.FBOriginalV24

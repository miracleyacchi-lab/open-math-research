import FBGlobalAmbientPhysicalV5
import Mathlib.Tactic.Abel

/- Literal correction sum on the actual ambient coordinates.  The private
   direction term is exactly a product of original ordinary coefficients
   of the private cells with their true arm derivatives. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K A B O P : Type*} [CommRing K]
variable [Fintype A] [Fintype B] [Fintype O] [Fintype P]
variable [DecidableEq A] [DecidableEq B] [DecidableEq O]

def ambientOrdDX (l:AmbientDirection O A B P→K):O→A→K:=fun o a=>l (.inr (.inl (o,a)))
def ambientOrdDY (l:AmbientDirection O A B P→K):O→B→K:=fun o b=>l (.inl (o,b))
def ambientPrivDX (l:AmbientDirection O A B P→K):P→A→K:=fun p a=>l (.inr (.inr (.inr (p,a))))
def ambientPrivDY (l:AmbientDirection O A B P→K):P→B→K:=fun p b=>l (.inr (.inr (.inl (p,b))))

def ambientOrdDerivative (X:O→A→K) (Y:O→B→K) (l:AmbientDirection O A B P→K):Matrix O (A×B) K :=
  fun o ab=>X o ab.1*ambientOrdDY l o ab.2+ambientOrdDX l o ab.1*Y o ab.2

def ambientPrivateProduct (X:O→A→K) (Y:O→B→K) (privateCell:P→A×B):Matrix O P K:=
  fun o p=>X o (privateCell p).1*Y o (privateCell p).2

def ambientPrivateDerivative (ownerA:P→A) (ownerB:P→B) (l:AmbientDirection O A B P→K):Matrix P (A×B) K :=
  fun p ab=>(if ab.1=ownerA p then ambientPrivDY l p ab.2 else 0)+
    (if ab.2=ownerB p then ambientPrivDX l p ab.1 else 0)

/-- The actual ordinary B/A and private B/A coefficients in the global
    augmentation are precisely these real matrix derivatives.  Sign of
    the private motion is chosen negative in the final quotient chart. -/
theorem ambient_correction_sum_exact
    (X:O→A→K) (Y:O→B→K) (privateCell:P→A×B) (ownerA:P→A) (ownerB:P→B)
    (l:AmbientDirection O A B P→K) :
    (∑ h,l h•ambientCorrection X Y privateCell ownerA ownerB h)=
      ambientOrdDerivative X Y l+ambientPrivateProduct X Y privateCell*ambientPrivateDerivative ownerA ownerB l := by
  classical
  ext o ab
  rcases ab with ⟨a,b⟩
  let rp:=ambientPrivateProduct X Y privateCell
  have hB : (∑ ob:O×B,l (.inl ob)*(if o=ob.1 then X ob.1 a*(if b=ob.2 then 1 else 0) else 0))=
      X o a*ambientOrdDY l o b := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single o]
    · rw [Finset.sum_eq_single b]
      · simp [ambientOrdDY,mul_comm]
      · intro q _ hq; simp [Ne.symm hq]
      · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hA : (∑ oa:O×A,l (.inr (.inl oa))*(if o=oa.1 then (if a=oa.2 then 1 else 0)*Y oa.1 b else 0))=
      ambientOrdDX l o a*Y o b := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single o]
    · rw [Finset.sum_eq_single a]
      · simp [ambientOrdDX]
      · intro q _ hq; simp [Ne.symm hq]
      · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hPB : (∑ pb:P×B,l (.inr (.inr (.inl pb)))*
       (rp o pb.1*(if a=ownerA pb.1 ∧ b=pb.2 then 1 else 0)))=
      ∑ p:P,rp o p*(if a=ownerA p then ambientPrivDY l p b else 0) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_eq_single b]
    · by_cases h:a=ownerA p <;> simp [ambientPrivDY,h,mul_comm]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hPA : (∑ pa:P×A,l (.inr (.inr (.inr pa)))*
       (rp o pa.1*(if a=pa.2 ∧ b=ownerB pa.1 then 1 else 0)))=
      ∑ p:P,rp o p*(if b=ownerB p then ambientPrivDX l p a else 0) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_eq_single a]
    · by_cases h:b=ownerB p <;> simp [ambientPrivDX,h,mul_comm]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  simp only [AmbientDirection,Matrix.sum_apply,Fintype.sum_sum_type,Matrix.smul_apply,smul_eq_mul,
    ambientCorrection,Matrix.add_apply,ambientOrdDerivative,Matrix.mul_apply,ambientPrivateDerivative,mul_add,
    Finset.sum_add_distrib]
  change (∑ ob:O×B,l (.inl ob)*(if o=ob.1 then X ob.1 a*(if b=ob.2 then 1 else 0) else 0))+
    ((∑ oa:O×A,l (.inr (.inl oa))*(if o=oa.1 then (if a=oa.2 then 1 else 0)*Y oa.1 b else 0))+
    ((∑ pb:P×B,l (.inr (.inr (.inl pb)))*(rp o pb.1*(if a=ownerA pb.1 ∧ b=pb.2 then 1 else 0)))+
     (∑ pa:P×A,l (.inr (.inr (.inr pa)))*(rp o pa.1*(if a=pa.2 ∧ b=ownerB pa.1 then 1 else 0))))) =
    (X o a*ambientOrdDY l o b+ambientOrdDX l o a*Y o b)+
      ((∑ p:P,rp o p*(if a=ownerA p then ambientPrivDY l p b else 0))+
       (∑ p:P,rp o p*(if b=ownerB p then ambientPrivDX l p a else 0)))
  rw [hB,hA,hPB,hPA]
  abel

#print axioms ambient_correction_sum_exact
end RectangularH3.FBOriginalV24

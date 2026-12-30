import FBPhysicalDirectionSupport

/- Exact value of the honest direction family. Every coefficient is an
   actual free quotient entry, actual ordinary X/Y velocity, or actual
   private arm velocity. The latter is used with NEGATIVE sign in the
   quotient reconstruction, as in the original augmented formula. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K A B O E P F : Type*} [CommRing K]
variable [Fintype A] [Fintype B] [Fintype O] [Fintype E] [Fintype P] [Fintype F]
variable [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq E]

abbrev PD := PhysDirection F E O B A P

def physFree (l:PhysDirection F E O B A P→K):Matrix E F K:=fun e f=>l (.inl (f,e))
def physOrdinaryDerivative (X:O→A→K) (Y:O→B→K) (l:PhysDirection F E O B A P→K) : Matrix (A×B) O K :=
  fun t o=>X o t.1*l (.inr (.inl (o,t.2)))+l (.inr (.inr (.inl (o,t.1))))*Y o t.2

def physPrivateDerivative (ownerA:P→A) (ownerB:P→B) (l:PhysDirection F E O B A P→K) : Matrix (A×B) P K:=
  fun t p=>(if t.1=ownerA p then l (.inr (.inr (.inr (.inl (p,t.2))))) else 0)+
    (if t.2=ownerB p then l (.inr (.inr (.inr (.inr (p,t.1))))) else 0)

/-- Coefficient expansion of the two true ordinary factor arms. -/
omit [Fintype O] [Fintype E] [Fintype P] [Fintype F]
    [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq E] in
theorem physOrdinaryDerivative_eval
    (X:O→A→K) (Y:O→B→K) (F0:Matrix E (A×B) K) (l:PhysDirection F E O B A P→K) (o:O) (e:E) :
    (F0*physOrdinaryDerivative X Y l) e o =
     (∑ b:B,l (.inr (.inl (o,b)))*(∑ a:A,F0 e (a,b)*X o a))+
     (∑ a:A,l (.inr (.inr (.inl (o,a))))*(∑ b:B,F0 e (a,b)*Y o b)) := by
  classical
  simp only [Matrix.mul_apply,physOrdinaryDerivative,Fintype.sum_prod_type,mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ac_rfl
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ac_rfl

/-- The two literal private arms: private dY has only the owner's marked
    A coordinate; private dX only the owner's marked B coordinate. -/
omit [Fintype O] [Fintype E] [Fintype P] [Fintype F]
    [DecidableEq O] [DecidableEq E] in
theorem physPrivateDerivative_eval
    (F0:Matrix E (A×B) K) (ownerA:P→A) (ownerB:P→B) (l:PhysDirection F E O B A P→K) (p:P) (e:E) :
    (F0*physPrivateDerivative ownerA ownerB l) e p =
     (∑ b:B,l (.inr (.inr (.inr (.inl (p,b)))))*F0 e (ownerA p,b))+
     (∑ a:A,l (.inr (.inr (.inr (.inr (p,a)))))*F0 e (a,ownerB p)) := by
  classical
  simp only [Matrix.mul_apply,physPrivateDerivative,Fintype.sum_prod_type,mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single (ownerA p)]
    · simp [mul_comm]
    · intro a _ h; simp [h]
    · simp
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (ownerB p)]
    · simp [mul_comm]
    · intro b _ h; simp [h]
    · simp

#print axioms physOrdinaryDerivative_eval
#print axioms physPrivateDerivative_eval
end RectangularH3.FBOriginalV24

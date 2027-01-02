import U2Final81
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
open RectangularH3.DuetU2 Global78 Assembly Glue78 Glue78.Relax
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3000000
namespace Tangent82
variable {a b c t n z : ℕ} {T : Table} {i : Fin a}

def pack (T:Table) (a z:ℕ) : Out T a z →ₗ[ℂ] ((i:Fin a) → Global78.Piece T z i) where
  toFun f i k l := f ⟨i,k,l⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pack_onto : Function.Surjective (pack T a z) :=
  fun f => ⟨fun p=>f p.1 p.2.1 p.2.2,rfl⟩

variable (Y:Matrix (Fin n) (Fin b) ℂ) (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets T a b c n z)

def projY (i:Fin a) := LinearMap.toMatrix' (Pic E Y i)
def projZ (i:Fin a) := LinearMap.toMatrix' ((E i).pair.right.projection Z)

abbrev project := PiQ (K:=fun i=>(site T z i.val).K) (ℓ:=fun i=>(site T z i.val).l)
  (projY Y E) (projZ Z E)

theorem pack_tensor (i:Fin a) (y:C b) (w:C c) :
    pack T a z (includeAt T z i (tensor (Pic E Y i y) ((E i).pair.right.projection Z w))) =
      project Y Z E (t3 i y w) := by
  funext g k l
  by_cases e:g=i
  · subst g
    have e₁:(projY Y E i).mulVec y=Pic E Y i y:=LinearMap.toMatrix'_mulVec _ _
    have e₂:(projZ Z E i).mulVec w=(E i).pair.right.projection Z w:=LinearMap.toMatrix'_mulVec _ _
    rw [←e₁,←e₂]
    simp [pack,includeAt,tensor,project,PiQ,t3,ev,Matrix.mulVec,dotProduct,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro m _
    ring
  · simp [pack,includeAt,project,PiQ,t3,ev,e,Pi.single_eq_of_ne]

theorem pack_receiver (i:Fin a) (p:Fin n) (y:C b) :
    pack T a z (toReceiver Y Z E i p y) = project Y Z E (t3 i y (Z p)) :=
  pack_tensor Y Z E i y (Z p)

#print axioms pack_receiver

end Tangent82
end
end RectangularH3.U2Jan.High77

import PairFamilyKernel39
import SplitFin26
import ContactColumns
import Mathlib.Data.Fintype.BigOperators


/-! First forms are literal sparse coordinates in the first axis.
The extra first basis directions coincide with the color labels.
There are no implicit choices of general parameters. -/
namespace RectangularH3.Split26.Pair39.Discount.All
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false
variable {I D : Type} [DecidableEq D]

def mainPart (s t : ℂ) (k : Axis D) : ℂ :=
  (if k=.inl (.inl false) then s*t else 0) +
  (if k=.inl (.inl true) then -(s+t) else 0) +
  (if k=.inr () then 1 else 0)

def extraPart (d : Color D) (k : Axis D) : ℂ :=
  match d with
  | .inl _ => 0
  | .inr e => (if k=.inl (.inr e) then 1 else 0)+
      (if k=.inl (.inl false) then -1 else 0)

def Data.ray (S : Data I D) (i : I) (d : Color D) (k : Axis D) :=
  mainPart (S.base.t i) (S.base.t (S.goal d i)) k+extraPart d k

theorem Data.dot [Fintype D] (S : Data I D) (i : I) (d : Color D) (v : Full D) :
    (∑ k, S.ray i d k*v k) = S.read i d v := by
  cases d <;> simp [ray,mainPart,extraPart,read,correction,observe,face,
    add_mul,Finset.sum_add_distrib,ite_mul,sub_eq_add_neg]

theorem Data.with_anchor [Fintype D] (S : Data I D) (i : I) (d : Color D)
    (v w : Full D) :
    (∑ k, S.ray i d k*v k) + (∑ k, S.ray i d k*S.slope i d*w k) =
      S.read i d v + S.slope i d * S.read i d w := by
  rw [← S.dot,← S.dot,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

def signs (t : Axis D) : Rows I D → ℂ
  | .inl (d,_) => if (.inl d : Axis D)=t then -1 else 0
  | .inr _ => 1

variable [DecidableEq I]

def pars (S : Data I D) :
    Par (Axis D) (Rows I D) (Slots I) (Owners I D) (Fin 0) (Fin 0) (Axis D) → ℂ
  | .inl (.inl (d,i),v) => S.ray i d v
  | .inl (.inr (.inl t),_) => Fin.elim0 t
  | .inl (.inr (.inr t),v) => if v=t then 1 else 0
  | .inr (.inl (.inl t,j)) => if j=.inl t then 1 else 0
  | .inr (.inl (.inr (.inl t),_)) => Fin.elim0 t
  | .inr (.inl (.inr (.inr t),j)) => signs t j
  | .inr (.inr (.inl (d,i),l)) =>
      (if l=.inl i then 1 else 0)+(if l=.inr () then S.slope i d else 0)
  | .inr (.inr (.inr (.inl t),_)) => Fin.elim0 t
  | .inr (.inr (.inr (.inr t),_)) => Fin.elim0 t

#print axioms Data.dot
#print axioms Data.with_anchor
end
end RectangularH3.Split26.Pair39.Discount.All


/-! Read every velocity directly from the transpose of the Split26 matrix,
annihilate the full dual vector, and relabel finite dimensions. -/
namespace RectangularH3.Split26.Pair39.Discount.All
noncomputable section
open Matrix
set_option maxHeartbeats 2700000
set_option linter.unusedSimpArgs false
variable {I D : Type} [DecidableEq I] [DecidableEq D] [Fintype I] [Fintype D]

theorem plane (S : Data I D) (u : Row (Axis D) (Rows I D) (Slots I) → ℂ)
    (h : (matrix (pars S))ᵀ.mulVec u=0) : u=0 := by
  let F : Rows I D → Slots I → Full D := fun i l v => u (v,i,l)
  have bands (y' : Rows I D) : Band S (F y') := by
    intro i d
    rw [← S.with_anchor]
    simpa [F,matrix,x,z,pars,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      add_mul,mul_add,Finset.sum_add_distrib,ite_mul,mul_ite,Finset.sum_ite_irrel] using
      congrFun h (.inl ((d,i),.inr (.inl y')))
  have first (d : Color D) (i : I) (k : Axis D) :
      F (.inl (d,i)) (.inl i) k+S.slope i d*F (.inl (d,i)) (.inr ()) k=0 := by
    simpa [F,matrix,y,z,pars,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      add_mul,mul_add,Finset.sum_add_distrib,ite_mul,mul_ite,Finset.sum_ite_irrel] using
      congrFun h (.inl ((d,i),.inl k))
  have third (d : Color D) (i : I) (l : Slots I) :
      S.read i d (F (.inl (d,i)) l)=0 := by
    rw [← S.dot]
    simpa [F,matrix,x,y,pars,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      ite_mul,mul_ite,Finset.sum_ite_irrel] using congrFun h (.inl ((d,i),.inr (.inr l)))
  have aux (t : Axis D) (l : Slots I) : (∑ y', signs t y' * F y' l t)=0 := by
    simpa [F,matrix,x,y,pars,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      ite_mul,mul_ite,Finset.sum_ite_irrel] using congrFun h (.inr (.inr (.inr (t,l))))
  have color (d : Color D) (l : Slots I) :
      F (.inr ()) l (.inl d)=∑ i, F (.inl (d,i)) l (.inl d) := by
    have q := aux (.inl d) l
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at q
    have g : -(∑ i, F (.inl (d,i)) l (.inl d))+F (.inr ()) l (.inl d)=0 := by
      simpa [signs,ite_mul,Finset.sum_ite_irrel,Finset.sum_neg_distrib] using q
    linear_combination g
  have star (l : Slots I) : F (.inr ()) l (.inr ())=0 := by
    have q := aux (.inr ()) l
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at q
    simpa [signs] using q
  funext row
  obtain ⟨v,y',l⟩ := row
  exact congrFun (kernel S F bands first third color star y' l) v

theorem realized (S : Data I D) :
    Realized (Axis D) (Rows I D) (Slots I) (Owners I D) (Fin 0) (Fin 0) (Axis D) := by
  refine ⟨pars S,?_⟩
  have hinj : Function.Injective (matrix (pars S))ᵀ.mulVec := by
    intro u v eq
    apply sub_eq_zero.mp
    apply plane S
    rw [Matrix.mulVec_sub,eq,sub_self]
  unfold At
  simpa only [transpose_transpose] using
    (Contact.mulVec_injective_iff_transpose_surjective (matrix (pars S))ᵀ).mp hinj

theorem seed {j q : ℕ} (hj : 2≤j) (hq : 6≤q) :
    NatRealized (j+1) (j*(q-1)+1) q (j*(q-1)) 0 0 (j+1) := by
  have hn : 5≤q-1 := by omega
  let E := Fin (j-2)
  let N := Fin (q-1)
  have hC : Fintype.card (Color E)=j := by
    simp [Color,E]; omega
  have hA : Fintype.card (Axis E)=j+1 := by
    simp [Axis,hC]
  have hR : Fintype.card (Owners N E)=j*(q-1) := by
    simp [Owners,hC,N]
  have hB : Fintype.card (Rows N E)=j*(q-1)+1 := by
    simp [Rows,hR]
  have hK : Fintype.card (Slots N)=q := by
    simp [Slots,N]; omega
  exact realized_relabel (Fintype.equivFinOfCardEq hA).symm
    (Fintype.equivFinOfCardEq hB).symm (Fintype.equivFinOfCardEq hK).symm
    (Fintype.equivFinOfCardEq hR).symm (.refl _) (.refl _)
    (Fintype.equivFinOfCardEq hA).symm (realized (natural hn (j-2)))

#print axioms plane
#print axioms realized
#print axioms seed
end
end RectangularH3.Split26.Pair39.Discount.All

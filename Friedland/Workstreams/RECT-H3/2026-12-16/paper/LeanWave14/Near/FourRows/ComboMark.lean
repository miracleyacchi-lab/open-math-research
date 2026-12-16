import MarkRows
import Mathlib.Tactic.FinCases

namespace RectangularH3.OneSided
open MvPolynomial
open scoped Matrix BigOperators
noncomputable section
variable {P D : Type*} [Fintype P] [Fintype D]

def markAt (m : Option P → D → ℂ) (j : Option P) (f : D × P → ℂ) (p : P) : ℂ :=
  ∑ k, m j k * f (k,p)

def ComboKills (m : Option P → D → ℂ) (s : Option P → ℂ) (lam : P → ℂ)
    (v : SharedVar P → ℂ) : Prop :=
  ∀ f : D × P → ℂ,
    (∀ j, markFirst v j (markAt m j f)=0) →
    (∀ j, markSecond v lam j (markAt m j f)=0) →
    (∀ j, markThird v s j (markAt m j f)=0) → f=0

def comboMatrix (m : Option P → D → ℂ) (s : Option P → ℂ) (lam : P → ℂ) :
    Matrix (Fin 3 × Option P) (D × P) (MvPolynomial (SharedVar P) ℂ) :=
  Matrix.of fun (d,j) (k,p) => C (m j k) * allMarkMatrix id s lam (d,j) p

theorem combo_rows (m : Option P → D → ℂ) (s : Option P → ℂ) (lam : P → ℂ)
    (v : SharedVar P → ℂ) (f : D × P → ℂ) (d : Fin 3) (j : Option P) :
    ((comboMatrix m s lam).map (eval v)).mulVec f (d,j) =
      ((allMarkMatrix id s lam).map (eval v)).mulVec (markAt m j f) (d,j) := by
  simp only [comboMatrix,Matrix.map_apply,Matrix.of_apply,map_mul,eval_C,
    Matrix.mulVec,dotProduct,Fintype.sum_prod_type,markAt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem combo_open (m : Option P → D → ℂ) (s : Option P → ℂ) (lam : P → ℂ)
    (h : ∃ v, ComboKills m s lam v) : Contact.Generic (ComboKills m s lam) := by
  suffices equiv : ∀ v, ComboKills m s lam v ↔
      Function.Injective (((comboMatrix m s lam).map (eval v)).mulVec) by
    obtain ⟨v,hv⟩ := h
    exact (Contact.generic_injective _ ⟨v,(equiv v).mp hv⟩).mono (fun x hx => (equiv x).mpr hx)
  intro v
  constructor
  · intro hh f g hfg
    have hz : ((comboMatrix m s lam).map (eval v)).mulVec (f-g)=0 := by
      rw [Matrix.mulVec_sub,hfg,sub_self]
    apply sub_eq_zero.mp
    exact hh (f-g)
      (fun j => (all_mark_matrix_rows id s lam v (markAt m j (f-g)) j).1.symm.trans
        ((combo_rows m s lam v _ 0 j).symm.trans (congrFun hz (0,j))))
      (fun j => (all_mark_matrix_rows id s lam v (markAt m j (f-g)) j).2.1.symm.trans
        ((combo_rows m s lam v _ 1 j).symm.trans (congrFun hz (1,j))))
      (fun j => (all_mark_matrix_rows id s lam v (markAt m j (f-g)) j).2.2.symm.trans
        ((combo_rows m s lam v _ 2 j).symm.trans (congrFun hz (2,j))))
  · intro hh f h0 h1 h2
    apply hh
    rw [Matrix.mulVec_zero]
    funext ⟨d,j⟩
    rw [combo_rows]
    obtain ⟨a,b,c⟩ := all_mark_matrix_rows id s lam v (markAt m j f) j
    fin_cases d
    · exact a.trans (h0 j)
    · exact b.trans (h1 j)
    · exact c.trans (h2 j)

#print axioms combo_open
end
end RectangularH3.OneSided

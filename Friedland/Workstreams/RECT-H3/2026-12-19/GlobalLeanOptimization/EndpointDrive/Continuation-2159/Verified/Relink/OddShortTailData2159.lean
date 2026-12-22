import OddShortTailIndex2159
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.EarlyTransport46.OddShortTail2159
open scoped BigOperators
def Z (h n : ℕ) : Prop := n<h*4 ∧ n%4=0
instance (h n : ℕ) : Decidable (Z h n) := inferInstanceAs (Decidable (n<h*4 ∧ n%4=0))
def One (h n : ℕ) : Prop := n<h*4 ∧ n%4=1
instance (h n : ℕ) : Decidable (One h n) := inferInstanceAs (Decidable (n<h*4 ∧ n%4=1))
def Active (h n : ℕ) : Prop := n<h*4 ∧ n%4=2
instance (h n : ℕ) : Decidable (Active h n) := inferInstanceAs (Decidable (n<h*4 ∧ n%4=2))
def U {h e : ℕ} (i : Ix h e) : ℕ := if Z h i.val then 0 else 1
theorem U_le {h e : ℕ} (i : Ix h e) : U i≤1 := by unfold U; split_ifs <;> omega
theorem nextval {h e : ℕ} (hh : 2≤h) (he : 1≤e) (i : Ix h e) :
    (finRotate (h*4+e) i).val=if i.val+1<h*4+e then i.val+1 else 0 := by
  rw [allocRotateValue_next (by omega : 3≤h*4+e)]
  have hi := i.isLt
  split_ifs with hv
  · exact Nat.mod_eq_of_lt hv
  · rw [show i.val+1=h*4+e by omega,Nat.mod_self]
theorem prevval {h e : ℕ} (hh : 2≤h) (he : 1≤e) (g : Ix h e) :
    ((finRotate (h*4+e)).symm g).val=if g.val=0 then h*4+e-1 else g.val-1 := by
  let i := (finRotate (h*4+e)).symm g
  have hi := i.isLt
  have hv : (finRotate (h*4+e) i).val=g.val := congrArg Fin.val (Equiv.apply_symm_apply _ _)
  rw [nextval hh he] at hv
  change i.val=_
  split_ifs at hv <;> split_ifs <;> omega
theorem prevzero {h e : ℕ} (hh : 2≤h) (he : 1≤e) (g : Ix h e) :
    Z h ((finRotate (h*4+e)).symm g).val ↔ One h g.val := by
  rw [prevval hh he]
  unfold Z One
  have hg := g.isLt
  split_ifs <;> omega
theorem pairmed {h e : ℕ} (hh : 2≤h) (he : 1≤e) (g : Ix h e) :
    1≤U g+U ((finRotate (h*4+e)).symm g) := by
  have hn : Z h g.val → ¬One h g.val := by unfold Z One; omega
  unfold U
  rw [if_congr (prevzero hh he g) rfl rfl]
  by_cases hz : Z h g.val
  · simp [hz,hn hz]
  · simp [hz]
def D {h e : ℕ} (i : Ix h e) : Fin 2 :=
  ⟨U i+U (finRotate (h*4+e) i)-1,by have h1:=U_le i; have h2:=U_le (finRotate (h*4+e) i); omega⟩
def M {h e : ℕ} (m : ℕ) (i : Ix h e) := m+U i
theorem U_active {h e : ℕ} {i : Ix h e} (ha : Active h i.val) : U i=1 := by
  have hn : ¬Z h i.val := by unfold Z Active at *; omega
  simp [U,hn]
theorem D_active {h e : ℕ} (hh : 2≤h) (he : 1≤e) {i : Ix h e} (ha : Active h i.val) : D i=1 := by
  apply Fin.ext
  change U i+U (finRotate (h*4+e) i)-1=1
  have hn : ¬Z h i.val := by unfold Z Active at *; omega
  have hn' : ¬Z h (finRotate (h*4+e) i).val := by
    rw [nextval hh he]
    unfold Z Active at *
    split_ifs <;> omega
  rw [show U i=1 from if_neg hn,show U (finRotate (h*4+e) i)=1 from if_neg hn']
def sep (h i : ℕ) : ℕ :=
  if i<h*4 then (if i%4<2 then i+2 else i-2) else i
private theorem sep_lt {h e i : ℕ} (hi : i<h*4+e) : sep h i<h*4+e := by
  unfold sep
  split_ifs <;> omega
private theorem sep_inv (h i : ℕ) : sep h (sep h i)=i := by
  unfold sep
  split_ifs <;> omega
def secondary (h e : ℕ) : Ix h e ≃ Ix h e where
  toFun i := ⟨sep h i.val,sep_lt i.isLt⟩
  invFun i := ⟨sep h i.val,sep_lt i.isLt⟩
  left_inv i := Fin.ext (sep_inv h i.val)
  right_inv i := Fin.ext (sep_inv h i.val)
theorem secondary_active {h e : ℕ} (g : Ix h e) :
    Active h ((secondary h e).symm g).val ↔ Z h g.val := by
  change Active h (sep h g.val) ↔ Z h g.val
  unfold Active Z sep
  split_ifs <;> omega
theorem secondary_legal {h e : ℕ} (hh : 2≤h) (he : 1≤e) {i : Ix h e}
    (ha : Active h i.val) : i≠secondary h e i ∧ finRotate (h*4+e) i≠secondary h e i := by
  have hi:=i.isLt
  unfold Active at ha
  constructor
  · intro heq
    have hv : i.val=sep h i.val := congrArg Fin.val heq
    unfold sep at hv
    split_ifs at hv <;> omega
  · intro heq
    have hv : (finRotate (h*4+e) i).val=sep h i.val := congrArg Fin.val heq
    rw [nextval hh he] at hv
    unfold sep at hv
    split_ifs at hv <;> omega
theorem totalU {h e : ℕ} : (∑ i : Ix h e,U i)=3*h+e := by
  let f (n : ℕ) := if Z h n then 1 else 0
  have hF : (∑ i : Ix h e, f i.val)=h := by
    rw [Fin.sum_univ_eq_sum_range f (h*4+e),Finset.sum_range_add]
    have hbase : (∑ i ∈ Finset.range (h*4), f i)=h := by
      have hf : ∀ i ∈ Finset.range (h*4), f i=(i+1+3)/4-(i+3)/4 := by
        intro i hi
        have hn := Finset.mem_range.mp hi
        unfold f
        by_cases hz : Z h i
        · rw [if_pos hz]
          unfold Z at hz
          omega
        · rw [if_neg hz]
          unfold Z at hz
          omega
      rw [Finset.sum_congr rfl hf]
      rw [Finset.sum_range_tsub (f:=fun i : ℕ=>(i+3)/4) (fun _ _ hij => Nat.div_le_div_right (by omega)) (h*4)]
      omega
    rw [hbase]
    have ht : (∑ i ∈ Finset.range e, f (h*4+i))=0 := by
      apply Finset.sum_eq_zero
      intro i _
      unfold f
      have hz : ¬Z h (h*4+i) := by unfold Z; omega
      rw [if_neg hz]
    rw [ht,Nat.add_zero]
  have heq (i : Ix h e) : U i+f i.val=1 := by unfold U f; split_ifs <;> omega
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>heq i)
  rw [Finset.sum_add_distrib,hF] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_one] at hs
  change (∑ i : Ix h e,U i)+h=h*4+e at hs
  omega
#print axioms totalU
#print axioms pairmed
#print axioms secondary_legal
end RectangularH3.EarlyTransport46.OddShortTail2159

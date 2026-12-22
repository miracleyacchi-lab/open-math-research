import BelowQResidues2159
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
abbrev BelowDonor2159 (h : ℕ) := {i : BelowIx2159 h // belowPair2159 h i.val=1}
private def belowDonorMap2159 (h : ℕ) (x : Fin h × Fin 2) : BelowDonor2159 h :=
  ⟨⟨4*(x.1.val+1)-1+x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩,
    (below_pair_eq_one_2159 (by have := x.1.isLt; have := x.2.isLt; omega)).2 (by
      change (0<4*(x.1.val+1)-1+x.2.val ∧ (4*(x.1.val+1)-1+x.2.val)%4=0) ∨ (4*(x.1.val+1)-1+x.2.val)%4=3
      have hx := x.2.isLt
      omega)⟩
noncomputable def belowDonorEquiv2159 (h : ℕ) : Fin h × Fin 2 ≃ BelowDonor2159 h :=
  Equiv.ofBijective (belowDonorMap2159 h) ⟨by
    intro x y he
    have hv := congrArg (fun i : BelowDonor2159 h => i.val.val) he
    change 4*(x.1.val+1)-1+x.2.val=4*(y.1.val+1)-1+y.2.val at hv
    have hx := x.2.isLt
    have hy := y.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)),by
    rintro ⟨⟨n,hn⟩,hb⟩
    change belowPair2159 h n=1 at hb
    rcases (below_pair_eq_one_2159 hn).1 hb with hz|hz
    · let j : Fin h := ⟨n/4-1,by omega⟩
      refine ⟨(j,1),Subtype.ext (Fin.ext ?_)⟩
      change 4*(n/4-1+1)-1+1=n
      omega
    · let j : Fin h := ⟨n/4,by omega⟩
      refine ⟨(j,0),Subtype.ext (Fin.ext ?_)⟩
      change 4*(n/4+1)-1+0=n
      omega⟩

theorem below_donor_bit_2159 (h : ℕ) (x : Fin h × Fin 2) :
    belowBit2159 ((belowDonorEquiv2159 h x).val.val)=x.2.val := by
  change belowBit2159 (4*(x.1.val+1)-1+x.2.val)=x.2.val
  have hx := x.2.isLt
  unfold belowBit2159
  split_ifs <;> omega

theorem below_remnant_sum_2159 (h : ℕ) :
    (∑ i : BelowDonor2159 h, (h+belowBit2159 i.val.val))=h*(2*h+1) := by
  classical
  rw [← Fintype.sum_equiv (belowDonorEquiv2159 h) (fun x => h+belowBit2159 ((belowDonorEquiv2159 h x).val.val)) (fun i : BelowDonor2159 h => h+belowBit2159 i.val.val) (fun _=>rfl)]
  simp only [below_donor_bit_2159,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,
    Nat.add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  congr 1; omega

theorem below_bit_total_2159 (h : ℕ) : (∑ i : BelowIx2159 h,belowBit2159 i.val)=h := by
  let z : BelowIx2159 h := ⟨0,by omega⟩
  have hi (i : BelowIx2159 h) : belowBit2159 i.val+(if i=z then 1 else 0)=
      (i.val+1+3)/4-(i.val+3)/4 := by
    have hz : i=z ↔ i.val=0 := ⟨fun e=>congrArg Fin.val e,fun e=>Fin.ext e⟩
    rw [if_congr hz rfl rfl]
    unfold belowBit2159
    split_ifs <;> omega
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>hi i)
  rw [Finset.sum_add_distrib] at hs
  have htel : (∑ i : BelowIx2159 h, ((i.val+1+3)/4-(i.val+3)/4))=h+1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i+1+3)/4-(i+3)/4) (4*h+1)]
    rw [Finset.sum_range_tsub (f:=fun i : ℕ=>(i+3)/4)
      (fun _ _ hij => Nat.div_le_div_right (by omega)) (4*h+1)]
    omega
  have hz : (∑ i : BelowIx2159 h, if i=z then (1:ℕ) else 0)=1 := by simp
  rw [hz,htel] at hs
  omega
#print axioms below_bit_total_2159
#print axioms below_remnant_sum_2159
end RectangularH3.EarlyTransport46

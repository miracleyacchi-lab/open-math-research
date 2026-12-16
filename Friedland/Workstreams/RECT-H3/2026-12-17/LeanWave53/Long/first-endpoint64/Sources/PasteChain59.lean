import KernelChain58
import SwingChain59

/-! The derivative cost on every exterior radial is exhibited inside
its own tangent. The last cells glue the different group operators,
so the early-position support is essential here. -/
namespace RectangularH3.FortyEight.Chain58
open Module ChainIndex58
noncomputable section
variable {a b r d n h : ℕ} (D : Chain58 a b r d n h)

include D in
theorem count : r+finrank ℂ (Q58 b d)=a*b := by
  have h₁ := Fintype.card_congr D.A
  have h₂ := Fintype.card_congr D.B
  have h₃ := Fintype.card_congr D.R
  simp only [Rows,Fintype.card_option,Fintype.card_sum,Fintype.card_fin] at h₁
  simp only [Cols,Scalar,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at h₂
  rw [Fintype.card_fin] at h₃
  have he := card_labels h d D.m D.s D.base
  rw [h₃,show n*h+d*(h+2)+D.s=b by simpa [Nat.add_assoc] using h₂] at he
  have hm := congrArg (fun t => t*b) h₁
  rw [finrank_prod,finrank_pi,finrank_pi]
  simp only [Fintype.card_fin]
  linarith only [hm,he]

theorem radial_eq : D.Z=LinearMap.ker D.F := by
  have h₀ : finrank ℂ (Pair31 a b)=a*b := by
    rw [finrank_pi_fintype]
    simp [Nat.mul_comm b a]
  have hr : finrank ℂ D.Z≤r :=
    le_trans (finrank_range_le_card (R:=ℂ) _) (Fintype.card_fin _).le
  have hs : finrank ℂ (LinearMap.range D.F)+finrank ℂ (LinearMap.ker D.F) = finrank ℂ (Pair31 a b) :=
    D.F.finrank_range_add_finrank_ker
  have hh : finrank ℂ (LinearMap.range D.F) ≤ finrank ℂ (Q58 b d) := (LinearMap.range D.F).finrank_le
  have hn := D.count
  have hc : finrank ℂ D.Z ≤ finrank ℂ (LinearMap.ker D.F) := by omega
  exact (Submodule.eq_of_le_of_finrank_le D.kernel_F hc).symm

theorem Frow_rad (v : Labels n h d D.m D.s D.base) :
    D.Frow (D.rowsAt v) (D.colsAt v)=0 := by
  have he := D.radial_cell v
  rw [D.radial_eq] at he
  exact LinearMap.mem_ker.mp he

theorem swing_pay (v : Labels n h d D.m D.s D.base) (S : EndY59 b) :
    D.swing S (D.rowsAt v) (D.colsAt v) ∈ (D.T (D.R v)).map D.F := by
  rw [D.swing_val,D.Frow_rad,show (0 : Q58 b d).1 = 0 from rfl,map_zero,map_zero,zero_sub]
  exact Submodule.neg_mem _ (Submodule.mem_map_of_mem (D.tangent_right v _))

abbrev glueLabel (g : {g : Fin n // g ≠ D.base}) (l : Fin d) :
    Labels n h d D.m D.s D.base := .inr (.inr (.inl (g,l)))
abbrev glueImage (g : {g : Fin n // g ≠ D.base}) (l : Fin d) :=
  (D.T (D.R (D.glueLabel g l))).map D.F

theorem glue_early (g : {g : Fin n // g ≠ D.base}) (l m : Fin d) (j : Fin (h+1)) :
    D.cy m j.castSucc ∈ D.glueImage g l := by
  have hh : D.Frow (D.glueX g.val) (D.basisCell m j.castSucc) ∈ D.glueImage g l :=
    Submodule.mem_map_of_mem (D.tangent_right (D.glueLabel g l) _)
  rw [glueX,D.Frow_sub,show D.Frow (atom52 (D.p g.val)) (D.basisCell m j.castSucc)=_
    from D.F_p _ _ _,show D.Frow (atom52 (D.p D.base)) (D.basisCell m j.castSucc)=_
    from D.F_p _ _ _,D.B_next,D.B_next,add_sub_add_right_eq_sub,← sub_smul] at hh
  exact (Submodule.smul_mem_iff _ (sub_ne_zero.mpr (fun he => g.property (theta_inj58 he)))).mp hh

theorem glue_support (g : {g : Fin n // g ≠ D.base}) (l : Fin d)
    (t : Fin n) {v : Vec59 b} (hv : v ∈ D.early) :
    D.Frow (atom52 (D.p t)) v ∈ D.glueImage g l := by
  have hh : D.early ≤ (D.glueImage g l).comap (D.Frow (atom52 (D.p t))) := by
    apply D.stage_property
    intro m j
    change D.F (dot58 (D.p t) (D.cell m j.castSucc.castSucc)) ∈ D.glueImage g l
    rw [D.F_p,D.B_next]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (D.glue_early g l m j.castSucc))
      (D.glue_early g l m j.succ)
  exact hh hv

theorem swing_pay_glue (g : {g : Fin n // g ≠ D.base}) (l : Fin d) (S : EndY59 b)
    (hs : ∀ v, S v ∈ D.early) (t : Fin n) :
    D.swing S (atom52 (D.p t)) (D.basisCell l (Fin.last (h+1))) ∈ D.glueImage g l := by
  rw [D.swing_val,show D.Frow (atom52 (D.p t)) (D.basisCell l (Fin.last (h+1)))=_
    from D.F_p _ _ _,D.B_last,show (end58 b l).1=0 from rfl,map_zero,map_zero,zero_sub]
  exact Submodule.neg_mem _ (D.glue_support g l t (hs _))

#print axioms radial_eq
#print axioms swing_pay
#print axioms swing_pay_glue
end
end RectangularH3.FortyEight.Chain58

/-! Put both sets of prescriptions in the *same* cell table. Its
restriction to the non-scalar columns agrees, on each grouped row
plane, with the commutator chosen for that group. -/
namespace RectangularH3.FortyEight.Chain58
open Module ChainIndex58
noncomputable section
variable {a b r d n h : ℕ} (D : Chain58 a b r d n h)

def Off (v : Fin b) := ∀ i, v≠D.scalar i
theorem off_cell (l : Fin d) (j : Fin (h+2)) : D.Off (D.cell l j) := by
  intro i he
  cases D.B.injective he
theorem off_spare (s : Fin D.s) : D.Off (D.spare s) := by
  intro i he
  cases D.B.injective he

structure Sheet (A : Plan59 n h a d) (X : Plan59 n h b d) where
  V : Scalar n h → Fin a → Q58 b d
  S : Fin n → EndY59 b
  scalar_ok : ∀ j, D.ScalarOK j (A j) (fun i => X i (D.scalar j)) (V j)
  batch_ok : ∀ g, D.BatchOK g X (S g)

theorem sheets (A : Plan59 n h a d) (X : Plan59 n h b d) : Nonempty (D.Sheet A X) := by
  choose V hv using fun j => D.scalar_control j (A j) (fun i => X i (D.scalar j))
  choose S hs using fun g => D.batch_control g X
  exact ⟨⟨V,S,hv,hs⟩⟩

namespace Sheet
variable {D} {A : Plan59 n h a d} {X : Plan59 n h b d} (W : D.Sheet A X)

def outside (i : Fin a) (t : Fin b) : Q58 b d :=
  (D.A.symm i).elim 0 (Sum.elim
    (Sum.elim (fun g => D.swing (W.S g) (atom52 (D.p g)) (atom52 t))
      (fun g => D.swing (W.S g) (atom52 (D.q g)) (atom52 t))) (fun _ => 0))

def op : Pair31 a b →ₗ[ℂ] Q58 b d :=
  table58 (fun i t => Sum.elim (fun j => W.V j i) (fun _ => W.outside i t) (D.B.symm t))

theorem scalar_value (i : Fin a) (j : Scalar n h) :
    W.op (dot58 i (D.scalar j))=W.V j i := by
  simp [op,table_dot58,scalar]

theorem outer_value (i : Fin a) (t : Fin b) (ht : D.Off t) :
    W.op (dot58 i t)=W.outside i t := by
  obtain ⟨v,rfl⟩ := D.B.surjective t
  rcases v with j|v
  · exact (ht j rfl).elim
  · simp [op,table_dot58]

theorem outer_zero (t : Fin b) (ht : D.Off t) : W.op (dot58 D.zero t)=0 := by
  simp [W.outer_value _ t ht,outside,zero]
theorem outer_aux (l : Fin D.m) (t : Fin b) (ht : D.Off t) :
    W.op (dot58 (D.aux l) t)=0 := by
  rw [W.outer_value _ t ht]
  simp [outside,aux,row]
theorem outer_p (g : Fin n) (t : Fin b) (ht : D.Off t) :
    W.op (dot58 (D.p g) t)=D.swing (W.S g) (atom52 (D.p g)) (atom52 t) := by
  rw [W.outer_value _ t ht]
  simp [outside,p,row]
theorem outer_q (g : Fin n) (t : Fin b) (ht : D.Off t) :
    W.op (dot58 (D.q g) t)=D.swing (W.S g) (atom52 (D.q g)) (atom52 t) := by
  rw [W.outer_value _ t ht]
  simp [outside,q,row]

def Agree (g : Fin n) (x : Vec59 a) :=
  ∀ t : Fin b, D.Off t → W.op (outer52 x (atom52 t))=D.swing (W.S g) x (atom52 t)

theorem agree_shift (g : Fin n) : W.Agree g (D.shifted g) := by
  intro t ht
  rw [shifted,outer_sub58,outer_scale58,map_sub,map_smul,
    D.swing_sub,D.swing_smul,D.swing_base]
  exact congrArg₂ (fun x y : Q58 b d => x - theta58 g • y)
    (W.outer_p g t ht) (W.outer_zero t ht)

theorem agree_row (g : Fin n) (u v : ℂ) :
    W.Agree g (atom52 (D.q g)-u • atom52 D.zero-v • D.shifted g) := by
  intro t ht
  rw [outer_sub58,outer_sub58,outer_scale58,outer_scale58,map_sub,map_sub,
    map_smul,map_smul,D.swing_sub,D.swing_sub,D.swing_smul,D.swing_smul,
    D.swing_base,W.agree_shift g t ht]
  exact congrArg (fun x => x - v • D.swing (W.S g) (D.shifted g) (atom52 t))
    (congrArg₂ (fun x y : Q58 b d => x-u • y) (W.outer_q g t ht) (W.outer_zero t ht))

theorem first_sample (i : Scalar n h) (t : Fin a) (ht : t≠D.p i.1) :
    D.K i (W.op (dot58 t (D.scalar i)))=A i t := by
  rw [W.scalar_value]
  exact (W.scalar_ok i).2.1 t ht

theorem other_sample (i : Scalar n h) (t : Fin b) (ht : t≠D.scalar i) :
    D.K i (W.op (outer52 (D.selectX i) (atom52 t)))=X i t := by
  rw [selectX,outer_sub58,outer_scale58,map_sub,map_smul]
  change D.K i (W.op (dot58 (D.p i.1) t)-lam58 i • W.op (dot58 D.zero t))=_
  obtain ⟨v,rfl⟩ := D.B.surjective t
  rcases v with j|⟨l,u⟩|s
  · rw [show D.B (.inl j)=D.scalar j from rfl,W.scalar_value,W.scalar_value]
    exact (W.scalar_ok j).2.2.1 i (fun h => ht (congrArg D.scalar h.symm))
  · rw [show D.B (.inr (.inl (l,u)))=D.cell l u from rfl,
      W.outer_p _ _ (D.off_cell l u),W.outer_zero _ (D.off_cell l u),smul_zero,sub_zero]
    exact (W.batch_ok i.1).cell i.2 l u
  · rw [show D.B (.inr (.inr s))=D.spare s from rfl,
      W.outer_p _ _ (D.off_spare s),W.outer_zero _ (D.off_spare s),smul_zero,sub_zero]
    exact (W.batch_ok i.1).spare i.2 s

#print axioms agree_row
#print axioms first_sample
#print axioms other_sample
end Sheet
end
end RectangularH3.FortyEight.Chain58

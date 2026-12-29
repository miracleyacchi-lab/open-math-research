import Root865
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 84000
local instance (a b r : ℕ) : Fintype (MarkPairArm a b r) := by
  unfold MarkPairArm
  infer_instance
variable {a b r h k:ℕ} {O:Type}
variable (u:PaperRawPairVars1716 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ)

def targets875 (i:Fin r) (s:Fin h↪Fin r) : (Fin h⊕Fin h)→Fin r×Fin r :=
  Sum.elim (fun j=>(s j,i)) (fun j=>(i,s j))
def rank875 (i:Fin r) (s:Fin h↪Fin r) :=
  ((high_mixed_cell_probe2227 (targets875 i s)).map (eval (Sum.elim u F))).rank
def flags875 (k:ℕ) : Prop :=
  ∀ (h:ℕ),h≤k → ∀ (i:Fin r) (s t:Fin h↪Fin r),
    (∀j,s j≠i) → (∀j,t j≠i) → rank875 u F i s=rank875 u F i t

theorem guard875 {mu:ℕ} [Fintype O]
    (cap:∀u:PaperRawPairVars1716 a b r O→ℂ,((paperRawKernelPoly1716 a b r O).map (eval u)).rank≤mu)
    (seed:∃u:PaperRawPairVars1716 a b r O→ℂ,((paperRawKernelPoly1716 a b r O).map (eval u)).rank=mu)
    (k:ℕ) : ∃q, paperKernelHit1550 (paperRawKernelPoly1716 a b r O) mu q ∧
      ∀ u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=O) mu u F →
         eval (Sum.elim u F) q≠0 → flags875 u F k := by
  induction k with
  | zero =>
    obtain ⟨q,hit,v⟩:=paper724_every_flag_point_on_one_mutual_guard_preserves_all_the_original_arm_orbits1727
      (h:=0) cap seed
    refine ⟨q,hit,?_⟩
    intro u F layer nz h le
    obtain rfl: h=0:=by omega
    exact fun i s t=> (v u F layer nz).2 i i s t
  | succ k ih =>
    obtain ⟨p,old,yes⟩:=ih
    obtain ⟨q,hit,v⟩:=paper724_every_flag_point_on_one_mutual_guard_preserves_all_the_original_arm_orbits1727
      (h:=k+1) cap seed
    change MvPolynomial (PaperRawPairVars1716 a b r O ⊕ PaperRawFVars1716 a b r) ℂ at p
    refine ⟨p*q,paper_actual_kernel_test_product1550 _ mu cap p q old hit,?_⟩
    intro u F layer nz h le
    erw [map_mul,mul_ne_zero_iff] at nz
    rcases le_or_gt h k with hk|hk
    · exact yes u F layer nz.1 h hk
    rw [show h=k+1 by omega]
    exact fun i s t=>(v u F layer nz.2).2 i i s t

def rows875 (i:Fin r) (S:Finset (Fin r)) : Set (Fin r→ℂ) :=
  {x | ∃ j∈S, x=cell710 u F j i ∨ x=cell710 u F i j}

def sub875 (i:Fin r) (S:Finset (Fin r)) := span ℂ (rows875 u F i S)

theorem read875 (i:Fin r) (s:Fin h↪Fin r) :
    rank875 u F i s=finrank ℂ (sub875 u F i (Finset.univ.map s)) := by
  classical
  unfold rank875
  rw [Matrix.rank_eq_finrank_span_row,high_mixed_cell_read2227 (targets875 i s) u F]
  unfold sub875
  apply congrArg (fun U:Set (Fin r→ℂ)=>finrank ℂ (span ℂ U))
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    rcases t with j|j
    · exact ⟨s j,Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩,.inl rfl⟩
    exact ⟨s j,Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩,.inr rfl⟩
  rintro ⟨t,ht,eq⟩
  obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp ht
  rcases eq with rfl|rfl
  · exact ⟨.inl j,rfl⟩
  exact ⟨.inr j,rfl⟩

theorem listing875 {α:Type} (S:Finset α) (hh:S.card=h) :
    ∃s:Fin h↪α,Finset.univ.map s=S := by
  classical
  let e:S≃Fin h:=Fintype.equivFinOfCardEq (by simp [hh])
  let s:Fin h↪α:=e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨s,?_⟩
  ext j
  constructor
  · intro hj
    obtain ⟨t,_,rfl⟩:=Finset.mem_map.mp hj
    exact (e.symm t).property
  intro hj
  exact Finset.mem_map.mpr ⟨e ⟨j,hj⟩,Finset.mem_univ _,by simp [s]⟩
#print axioms guard875
#print axioms read875
end
end RectangularH3.PaperPencil

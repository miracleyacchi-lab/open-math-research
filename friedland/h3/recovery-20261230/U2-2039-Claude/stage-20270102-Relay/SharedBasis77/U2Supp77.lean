import U2Rebase77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
variable {a b c t n z : ℕ} {T:Table} {U : Fin a → Submodule ℂ (C b)}

theorem full_rows {Y:Matrix (Fin n) (Fin b) ℂ} (reg:Regular Y)
    (f:Fin b ↪ Fin n) (W:Submodule ℂ (C b)) (h:∀ i,Y (f i)∈W) : W=⊤ := by
  have d : (Y.submatrix f id).det≠0 :=
    reg ⟨b,by omega⟩ f (Function.Embedding.refl _)
  have sur := Matrix.vecMul_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr d))
  apply top_unique
  intro x _
  obtain ⟨w,rfl⟩:=sur x
  have e : Matrix.vecMul w (Y.submatrix f id)=∑ i,w i • Y (f i) := by
    funext j
    simp [Matrix.vecMul,dotProduct,Finset.sum_apply]
  change Matrix.vecMul w (Y.submatrix f id) ∈ W
  rw [e]
  exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (h i)

namespace Assembly
variable (D:Assembly T a b z U)
def cutSpace (i:Fin a) (j:Fin (T.M i.val)) :=
  (LinearMap.ker (LinearMap.proj j : C (T.M i.val) →ₗ[ℂ] ℂ)).map (D.f i).φ ⊔ U (next59 i)

theorem cut_ne (i:Fin a) (j:Fin (T.M i.val)) (late:(D.S i).p≤j.val) :
    D.cutSpace i j≠⊤ := by
  let e : C (T.M i.val) := Pi.single j (1:ℂ)
  obtain ⟨_,_,_,_,inj,rng,im,_⟩:=D.sizes i
  intro h
  have m : (D.f i).φ e ∈ D.cutSpace i j := by rw [h];exact Submodule.mem_top
  obtain ⟨x,⟨w,hw,rfl⟩,y,hy,eq⟩:=Submodule.mem_sup.mp m
  have hz : w j=0 := LinearMap.mem_ker.mp hw
  have r : (D.f i).φ (e-w)=y := by rw [map_sub,←eq,add_sub_cancel_left]
  have v : (D.f i).φ (e-w) ∈ (D.f i).W.map (D.f i).φ := by
    rw [im]
    exact ⟨rng.le (LinearMap.mem_range_self _ _),r.symm ▸ hy⟩
  obtain ⟨w',hw',ee⟩:=v
  have hw0 := (D.f i).support w' hw' j late
  rw [inj ee] at hw0
  simp [e,hz] at hw0

/-- The support condition is incompatible with a totally nonsingular
    ambient matrix in the very same coordinates once a point is omitted. -/
theorem changed_basis_required (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (ha:3≤a) (i:Fin a) (more:b<T.M i.val+T.M (next59 i).val)
    (short:p T z i.val<T.M i.val) : ¬Regular (D.rebase u Y) := by
  classical
  intro reg
  let j : Fin (T.M i.val) := ⟨p T z i.val,short⟩
  let R := Finset.univ.erase j
  let J := (↥R) ⊕ Fin (T.M (next59 i).val)
  have len : Fintype.card (Fin b)≤Fintype.card J := by
    unfold J R
    rw [Fintype.card_sum,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨g⟩:=Function.Embedding.nonempty_of_card_le len
  let F : J → Idx T a := Sum.elim (fun k=>⟨i,k.val⟩) (fun k=>⟨next59 i,k⟩)
  have hf : Function.Injective F := by
    have hn := (cycle59 ha i).2.2.2.1
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (Subtype.ext (eq_of_heq (Sigma.mk.inj e).2))
    · exact (hn (Sigma.mk.inj e).1.symm).elim
    · exact (hn (Sigma.mk.inj e).1).elim
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj e).2)
  have mem (v:J) : D.rebase u Y (u (F v)) ∈ D.cutSpace i j := by
    rcases v with k|k
    · change D.rebase u Y (u ⟨i,k.val⟩) ∈ _
      rw [D.readAxis u Y i k.val]
      apply Submodule.mem_sup_left
      refine ⟨Pi.single k.val (1:ℂ),LinearMap.mem_ker.mpr ?_,rfl⟩
      have ne:= (Finset.mem_erase.mp k.property).1
      change (Pi.single k.val (1:ℂ):C _) j=0
      simp [ne.symm]
    change D.rebase u Y (u ⟨next59 i,k⟩) ∈ _
    rw [D.readAxis u Y (next59 i) k]
    apply Submodule.mem_sup_right
    exact (D.sizes (next59 i)).2.2.2.2.2.1.le (LinearMap.mem_range_self _ _)
  exact D.cut_ne i j (D.sites i).1.le
    (full_rows reg (g.trans ((⟨F,hf⟩:J ↪ Idx T a).trans u)) _ (fun k=>mem (g k)))
end Assembly

#print axioms full_rows
#print axioms Assembly.cut_ne
#print axioms Assembly.changed_basis_required
end
end RectangularH3.U2Jan.High77

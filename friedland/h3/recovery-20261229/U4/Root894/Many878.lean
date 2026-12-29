import Grow876
import Drop877
import Plane715
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8200000
set_option maxRecDepth 99000
local instance (a b r : ℕ) : Fintype (MarkPairArm a b r) := by
  unfold MarkPairArm
  infer_instance
variable {a b r h k w:ℕ} {O:Type}
variable (u:PaperRawPairVars1716 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ)

def cross878 (i:Fin r) (p:Fin h↪Fin r) : Matrix (Fin h⊕Fin h) (Fin a×Fin b) ℂ :=
  Matrix.of fun x t=>paperRawX1716 u (targets875 i p x).1 t.1*paperRawY1716 u (targets875 i p x).2 t.2

theorem rank878 (i:Fin r) (p:Fin h↪Fin r) :
    (cross878 u i p * paperLiteralSupport1550 F).rank=rank875 u F i p := by
  unfold rank875
  rw [high_mixed_cell_read2227 (targets875 i p) u F]
  rfl

theorem loss878 {e n : ℕ} (s:Fin (k+1)↪Fin r) (S:Finset (Fin (k+1))) (i:Fin (k+1)) (notin:i∉S)
    (N:Matrix (Fin a×Fin b) (Fin e) ℂ) (M:Matrix (Fin e) (Fin r) ℂ) (Z:Matrix (Fin e) (Fin n) ℂ)
    (inc:range M.mulVecLin≤range Z.mulVecLin) (lift:N*M=paperLiteralSupport1550 F)
    (flag:flags875 u F k) (weight:finrank ℂ (total710 u F (s i))=w)
    (diag:cell710 u F (s i) (s i)=0) :
    let A (j:Fin r):=rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) j
    let C (j:Fin (k+1)):=ker (A (s j) * (N*Z)).mulVecLin
    finrank ℂ ((⨅t∈S,C t)⊔C i : Submodule ℂ (Fin n→ℂ))+min w S.card≤n := by
  classical
  intro A C
  obtain ⟨p,hp⟩:=listing875 S rfl
  let q:=p.trans s
  have mem (t:Fin S.card):p t∈S:=by
    have h:p t∈Finset.univ.map p:=Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩
    rwa [hp] at h
  have neq (t:Fin S.card):q t≠s i:=by
    intro eq
    have g:p t=i:=s.injective eq
    exact notin (g ▸ mem t)
  have le:S.card≤k:=by
    have z:=Finset.card_le_univ (insert i S)
    rw [Fintype.card_fin,Finset.card_insert_of_notMem notin] at z
    omega
  let B:=cross878 u (s i) q
  have sz:min w S.card≤(B*(N*Z)).rank:=by
    rw [←Matrix.mul_assoc]
    refine le_trans ?_ (lower713 (B*N) M Z inc)
    rw [Matrix.mul_assoc,lift,rank878,read875]
    have card:(Finset.univ.map q).card=S.card:=by simp
    have miss:s i∉Finset.univ.map q:=by
      intro h
      obtain ⟨t,_,eq⟩:=Finset.mem_map.mp h
      exact neq t eq
    have y:=grow876 u F flag (s i) weight diag (Finset.univ.map q) miss (card.trans_le le)
    rwa [card] at y
  have low : (⨅t∈S,C t)⊔C i≤ker (B*(N*Z)).mulVecLin:=by
    apply sup_le
    · intro v hv
      change (B*(N*Z))*ᵥv=0
      rw [← Matrix.mulVec_mulVec]
      have h (t:Fin S.card): A (q t) *ᵥ ((N*Z)*ᵥv)=0:=by
        rw [Matrix.mulVec_mulVec]
        exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv (p t)) (mem t)
      funext x
      rcases x with t|t
      · exact (ann714 u (q t) (s i) _ (h t)).1
      exact (ann714 u (q t) (s i) _ (h t)).2
    intro v hv
    change (A (s i)*(N*Z))*ᵥv=0 at hv
    change (B*(N*Z))*ᵥv=0
    rw [← Matrix.mulVec_mulVec] at hv ⊢
    funext x
    rcases x with t|t
    · exact (ann714 u (s i) (q t) _ hv).2
    exact (ann714 u (s i) (q t) _ hv).1
  have rk:=(B*(N*Z)).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at rk
  unfold Matrix.rank at sz
  have :=Submodule.finrank_mono low
  omega
#print axioms loss878
end
end RectangularH3.PaperPencil

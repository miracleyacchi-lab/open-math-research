import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.CardEmbedding
namespace RectangularH3.PaperPencil.V24TwoInternalDec27
open Module
open scoped BigOperators
noncomputable section

/-- Literal internal marked owner labels: every group keeps every mark,
rather than assuming a group count only. -/
abbrev Marks (g:ℕ)(sz:Fin g→ℕ) := Σ j:Fin g,Fin (sz j)
abbrev AAxis (g:ℕ)(sz:Fin g→ℕ)(m:ℕ) := Marks g sz ⊕ Fin m
abbrev Tensor (K:Type)(g:ℕ)(sz:Fin g→ℕ)(m n:ℕ) :=
 Fin 2→AAxis g sz m→AAxis g sz n→K

/-- The original first-direction diagonal read and both original
two-dimensional owner arms, in the actual chosen Y and Z coordinate
basis. The group direction is precisely (1,group label). -/
def OwnerConditions {K:Type}[Field K]{g:ℕ}{sz:Fin g→ℕ}{m n:ℕ}
    (F:Tensor K g sz m n):Prop :=
 (∀ p:Marks g sz,∀ i:Fin 2,F i (.inl p) (.inl p)=0) ∧
 (∀ p:Marks g sz,∀ j:AAxis g sz n,
   F 0 (.inl p) j + (p.1.val:K)*F 1 (.inl p) j=0) ∧
 (∀ p:Marks g sz,∀ i:AAxis g sz m,
   F 0 i (.inl p) + (p.1.val:K)*F 1 i (.inl p)=0)

def OwnerSpace (K:Type)[Field K](g:ℕ)(sz:Fin g→ℕ)(m n:ℕ):
    Submodule K (Tensor K g sz m n) where
  carrier := {F | OwnerConditions F}
  zero_mem' := by
    change OwnerConditions (0 : Tensor K g sz m n)
    simp [OwnerConditions]
  add_mem' := by
    intro F G hF hG
    change OwnerConditions F at hF
    change OwnerConditions G at hG
    change OwnerConditions (F+G)
    refine ⟨?_,?_,?_⟩
    · intro p i
      change F i (.inl p) (.inl p)+G i (.inl p) (.inl p)=0
      rw [hF.1 p i,hG.1 p i,add_zero]
    · intro p j
      have h1:=hF.2.1 p j
      have h2:=hG.2.1 p j
      change F 0 (.inl p) j+G 0 (.inl p) j+(p.1.val:K)*(F 1 (.inl p) j+G 1 (.inl p) j)=0
      calc _=(F 0 (.inl p) j+(p.1.val:K)*F 1 (.inl p) j)+(G 0 (.inl p) j+(p.1.val:K)*G 1 (.inl p) j):=by ring
           _=0:=by rw [h1,h2,add_zero]
    · intro p i
      have h1:=hF.2.2 p i
      have h2:=hG.2.2 p i
      change F 0 i (.inl p)+G 0 i (.inl p)+(p.1.val:K)*(F 1 i (.inl p)+G 1 i (.inl p))=0
      calc _=(F 0 i (.inl p)+(p.1.val:K)*F 1 i (.inl p))+(G 0 i (.inl p)+(p.1.val:K)*G 1 i (.inl p)):=by ring
           _=0:=by rw [h1,h2,add_zero]
  smul_mem' := by
    intro c F hF
    change OwnerConditions F at hF
    change OwnerConditions (c • F)
    refine ⟨?_,?_,?_⟩
    · intro p i
      change c*F i (.inl p) (.inl p)=0
      rw [hF.1 p i,mul_zero]
    · intro p j
      have z:=hF.2.1 p j
      change c*F 0 (.inl p) j+(p.1.val:K)*(c*F 1 (.inl p) j)=0
      calc _=c*(F 0 (.inl p) j+(p.1.val:K)*F 1 (.inl p) j):=by ring
           _=0:=by rw [z,mul_zero]
    · intro p i
      have z:=hF.2.2 p i
      change c*F 0 i (.inl p)+(p.1.val:K)*(c*F 1 i (.inl p))=0
      calc _=c*(F 0 i (.inl p)+(p.1.val:K)*F 1 i (.inl p)):=by ring
           _=0:=by rw [z,mul_zero]

/-- Exactly one coordinate per single-owner cell, two outside both
owner axes, one per two different marks in the same group, nothing
on diagonals or two different group directions. -/
abbrev Free (g:ℕ)(sz:Fin g→ℕ)(m n:ℕ) :=
 (Fin 2×Fin m×Fin n) ⊕
 ((Marks g sz×Fin n) ⊕ ((Fin m×Marks g sz) ⊕
  (Σ j:Fin g,{p:Fin (sz j)×Fin (sz j) // p.1≠p.2})))

def readFree {K:Type}[Field K]{g:ℕ}{sz:Fin g→ℕ}{m n:ℕ}
 (F:Tensor K g sz m n):Free g sz m n→K :=
 fun p=>match p with
 | .inl (i,j,k)=>F i (.inr j) (.inr k)
 | .inr (.inl (i,j))=>F 1 (.inl i) (.inr j)
 | .inr (.inr (.inl (i,j)))=>F 1 (.inr i) (.inl j)
 | .inr (.inr (.inr ⟨j,p⟩))=>F 1 (.inl ⟨j,p.1.1⟩) (.inl ⟨j,p.1.2⟩)

theorem true_owner_cell_read_injective_dec27
    {K:Type}[Field K][CharZero K]{g:ℕ}{sz:Fin g→ℕ}{m n:ℕ}
    (F:Tensor K g sz m n)(hF:OwnerConditions F)
    (h : readFree F=0) : F=0 := by
  classical
  have read (p:Free g sz m n):readFree F p=0:=congrFun h p
  have oneLeft (p:Marks g sz)(j:Fin n):F 1 (.inl p) (.inr j)=0:=
    read (.inr (.inl (p,j)))
  have oneRight (i:Fin m)(p:Marks g sz):F 1 (.inr i) (.inl p)=0:=
    read (.inr (.inr (.inl (i,p))))
  funext i j k
  have cases2 : i=0∨i=1:=by omega
  cases j with
  | inr j =>
    cases k with
    | inr k=>exact read (.inl (i,j,k))
    | inl k=>
      have z1:=oneRight j k
      have z0:=hF.2.2 k (.inr j)
      rw [z1,mul_zero,add_zero] at z0
      rcases cases2 with rfl|rfl <;> assumption
  | inl j =>
    cases k with
    | inr k=>
      have z1:=oneLeft j k
      have z0:=hF.2.1 j (.inr k)
      rw [z1,mul_zero,add_zero] at z0
      rcases cases2 with rfl|rfl <;> assumption
    | inl k =>
      rcases j with ⟨u,p⟩
      rcases k with ⟨v,q⟩
      by_cases same:u=v
      · subst v
        by_cases diag:p=q
        · subst q
          exact hF.1 ⟨u,p⟩ i
        · have z1:F 1 (.inl ⟨u,p⟩) (.inl ⟨u,q⟩)=0:=
            read (.inr (.inr (.inr ⟨u,⟨(p,q),diag⟩⟩)))
          have z0:=hF.2.1 ⟨u,p⟩ (.inl ⟨u,q⟩)
          rw [z1,mul_zero,add_zero] at z0
          rcases cases2 with rfl|rfl <;> assumption
      · have eq1:=hF.2.1 ⟨u,p⟩ (.inl ⟨v,q⟩)
        have eq2:=hF.2.2 ⟨v,q⟩ (.inl ⟨u,p⟩)
        have diff : ((u.val:K)-(v.val:K))*F 1 (.inl ⟨u,p⟩) (.inl ⟨v,q⟩)=0 := by
          calc _=(F 0 (.inl ⟨u,p⟩) (.inl ⟨v,q⟩)+(u.val:K)*F 1 (.inl ⟨u,p⟩) (.inl ⟨v,q⟩))-
                   (F 0 (.inl ⟨u,p⟩) (.inl ⟨v,q⟩)+(v.val:K)*F 1 (.inl ⟨u,p⟩) (.inl ⟨v,q⟩)) := by ring
               _=0:=by rw [eq1,eq2,sub_zero]
        have nonzero:(u.val:K)-(v.val:K)≠0:=sub_ne_zero.mpr
          (fun h=>same (Fin.ext (Nat.cast_injective h)))
        have z1: F 1 (.inl ⟨u,p⟩) (.inl ⟨v,q⟩)=0:=(mul_eq_zero.mp diff).resolve_left nonzero
        rw [z1,mul_zero,add_zero] at eq1
        rcases cases2 with rfl|rfl <;> assumption

def readFreeLinear (K:Type)[Field K](g:ℕ)(sz:Fin g→ℕ)(m n:ℕ):
   OwnerSpace K g sz m n →ₗ[K] Free g sz m n→K where
 toFun F:=readFree F.1
 map_add' F G:=by
   funext p;rcases p with ⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|⟨j,p⟩ <;> rfl
 map_smul' c F:=by
   funext p;rcases p with ⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|⟨j,p⟩ <;> rfl

theorem true_off_diagonal_group_cell_count_dec27 (s:ℕ) :
    Fintype.card {p:Fin s×Fin s // p.1≠p.2} = s*(s-1) := by
  classical
  let e : Fin s≃{p:Fin s×Fin s // p.1=p.2} :=
   {toFun:=fun i=>⟨(i,i),rfl⟩,invFun:=fun i=>i.1.1,
    left_inv:=by intro i;rfl,
    right_inv:=by rintro ⟨⟨i,j⟩,h⟩;change i=j at h;subst j;rfl}
  have ec:=Fintype.card_congr e
  rw [Fintype.card_fin] at ec
  rw [Fintype.card_subtype_compl (fun p:Fin s×Fin s=>p.1=p.2),←ec,Fintype.card_prod]
  simp only [Fintype.card_fin,Nat.mul_sub_left_distrib,Nat.mul_one]
theorem true_all_free_cells_count_dec27 {g:ℕ}(sz:Fin g→ℕ)(m n:ℕ):
    Fintype.card (Free g sz m n) =
      2*m*n+(∑ j,sz j)*n+m*(∑ j,sz j)+∑ j,sz j*(sz j-1) := by
  classical
  simp only [Free,Marks,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_sigma,true_off_diagonal_group_cell_count_dec27]
  ring

/-- This is the actual §6.126 internal annihilator-dimension UPPER
bound on the original grouped-coordinate owner constraints. The basis
transport from actual marks is a further explicit physical step. -/
theorem original_two_dimensional_internal_owner_space_has_the_true_group_cell_dimension_upper_bound_dec27
    (K:Type)[Field K][CharZero K](g:ℕ)(sz:Fin g→ℕ)(m n:ℕ):
    finrank K (OwnerSpace K g sz m n)≤
      2*m*n+(∑ j,sz j)*n+m*(∑ j,sz j)+∑ j,sz j*(sz j-1) := by
  classical
  have inj : Function.Injective (readFreeLinear K g sz m n):=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro F h
    apply Subtype.ext
    change readFree F.1=0 at h
    exact true_owner_cell_read_injective_dec27 F.1 F.2 h
  have dim:=LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,true_all_free_cells_count_dec27] at dim
  exact dim

#print axioms original_two_dimensional_internal_owner_space_has_the_true_group_cell_dimension_upper_bound_dec27
end
end RectangularH3.PaperPencil.V24TwoInternalDec27

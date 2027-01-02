import U2Basic79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3100000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly

variable {d p h:ℕ} {s:C m} {x y:ℂ}

variable {A B:Submodule ℂ (C m)} {M N R:Submodule ℂ (C b)}
    {Q:C b →ₗ[ℂ] C k} (G:C m →ₗ[ℂ] C b)

theorem change_inside (full:M.map Q=⊤)
    (g:Represents A B M N R Q (Q.comp G) G)
    (I:Finset (Fin m)) (free:Disjoint (baseCols I) (A ⊔ B)) (y:↥I → C k) :
    ∃ F:C m →ₗ[ℂ] C b,(∀w,F w∈M) ∧ (∀w∈A ⊔ B,F w=G w) ∧
      (∀j:↥I,Q (F (Pi.single j.val 1))=y j) := by
  have fe:Feasible A B M N R Q (Q.comp G):=(lifting _ _ _ _ _ _ _).mpr ⟨G,g⟩
  obtain ⟨L,_,keep,ev⟩:=select_cols full fe I free y
  obtain ⟨S,into,sect⟩:=right_section M Q
  let F:=G+S.comp (L-Q.comp G)
  have eq (w):F w=G w+S (L w-Q (G w)):=rfl
  refine ⟨F,fun w=>M.add_mem (g.1 w) (into _),?_,?_⟩
  · intro w hw
    rw [eq,keep w hw,LinearMap.comp_apply,sub_self,map_zero,add_zero]
  intro j
  rw [eq,map_add,sect _ (by rw [full];exact Submodule.mem_top),ev]
  abel

variable {U:Fin a → Submodule ℂ (C b)} (D:Assembly T a b z U)
    (Q:C b →ₗ[ℂ] C k)

def Allowed (T:Table) (z:ℕ) (i:Fin a) (I:∀j:Fin a,Finset (Fin (T.M j.val))) :=
  I (killedGroup i)=∅ ∧ ∀j,(basicPart (CentralPlan.p T z j.val) (I j)).card≤allowance T z j.val

theorem modify (fl:D.Flexible) (i:Fin a)
    (full:∀j,j≠killedGroup i → (U j).map Q=⊤)
    (I:∀j:Fin a,Finset (Fin (T.M j.val))) (ok:Allowed T z i I)
    (y:∀j:Fin a,↥(I j) → C k) (G:Family78 T a b) (good:Legal D G) :
    ∃ F:Family78 T a b, Legal D F ∧ (∀ j,I j=∅ → F j=G j) ∧
      (∀ j,∀w∈(D.f j).W ⊔ latent D j,F j w=G j w) ∧
      (∀ j,∀l:↥(I j),Q (F j (Pi.single l.val 1))=y j l) := by
  have one (j:Fin a) : ∃ f:C (T.M j.val) →ₗ[ℂ] C b,(∀w,f w∈U j) ∧ (I j=∅ → f=G j) ∧
      (∀w∈(D.f j).W ⊔ latent D j,f w=G j w) ∧
      (∀l:↥(I j),Q (f (Pi.single l.val 1))=y j l) := by
    by_cases e:I j=∅
    · refine ⟨G j,(good j).1,fun _=>rfl,fun _ _=>rfl,?_⟩
      intro l
      have mem:(I j).Nonempty:=⟨l.val,l.2⟩
      exact (mem.ne_empty e).elim
    have g:Represents (D.f j).W (latent D j) (U j) (U (next59 j)) (U (Compact.B j)) Q
        (Q.comp (G j)) (G j):=by
      refine ⟨(good j).1,fun w hw=>((good j).2.1 _ hw).2,?_,fun _=>rfl⟩
      rintro _ ⟨w,hw,rfl⟩
      exact (good j).2.2 w hw
    have ne:j≠killedGroup i:=by rintro rfl;exact e ok.1
    obtain ⟨f,a1,a2,a3⟩:=change_inside (G j) (full j ne) g _ (free_axes D fl j _ (ok.2 j)) (y j)
    exact ⟨f,a1,fun u=>(e u).elim,a2,a3⟩
  choose F u e fix ev using one
  refine ⟨F,?_,e,fix,ev⟩
  intro j
  refine ⟨u j,?_,?_⟩
  · intro w hw
    rw [fix j _ (Submodule.mem_sup_left hw)]
    exact (good j).2.1 _ hw
  intro w hw
  rw [fix j _ (Submodule.mem_sup_right (show diagonal (weight (D.S j).s (D.S j).y) w∈latent D j from ⟨w,hw,rfl⟩))]
  exact (good j).2.2 w hw

#print axioms change_inside
#print axioms modify
end Receiver79
end
end RectangularH3.U2Jan.High77

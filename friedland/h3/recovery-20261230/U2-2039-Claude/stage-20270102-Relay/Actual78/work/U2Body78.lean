import U2Basic78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 19000000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
variable {m k l g r:ℕ} {B:Site} {u0:ℕ} {ι:Type}

def coreRows (h:B.Ok) (A:Local ℂ B) (Y:Points B ι u0 → C B.K)
    (Z:Points B ι u0 → C B.l) :=
  let L:=adapt (replaceY A Y) Z
  Repeat.join B.hp L.M L.L (B.omitAt h) (B.shared h) L.Y

def bulkRows (Y:Points B ι u0 → C B.K) (Z:Points B ι u0 → C B.l) :=
  fun j=>tensor (Sum.elim (spare Y) (rest Y) j) (tailZ Z j)

def fills (h:B.Ok) (A:Local ℂ B) (Y:Points B ι u0 → C B.K)
    (Z:Points B ι u0 → C B.l) :=
  LinearIndependent ℂ (coreRows h A Y Z) ∧
  span ℂ (Set.range (coreRows h A Y Z)) ⊔ span ℂ (Set.range (bulkRows Y Z))=⊤

theorem fills_iff (h:B.Ok) (A:Local ℂ B) (Y:Points B ι u0 → C B.K)
    (Z:Points B ι u0 → C B.l) (hs:Function.Injective A.M.s)
    (hw:finrank ℂ (span ℂ (Set.range A.M.w))=B.d) :
    Ranked h A Y Z ↔ fills h A Y Z := by
  exact ⟨fun a=>⟨a.1.2.2,a.2⟩,fun a=>⟨⟨hs,hw,a.1⟩,a.2⟩⟩

def front (S:Slope54 m) (hp:B.P≤m) (v:C m) (W:Submodule ℂ (C m))
    (w:Basis (Fin B.d) ℂ ↥W) (F:Fin (B.d+1) → C B.K)
    (G:Demand B.q B.f B.b → C B.K) : Local ℂ B :=
  ⟨⟨firstRows hp (S.vary 0),firstRows hp v,0,0,
    fun j=>firstRows (B.hp.trans hp) (w j).val,F,0⟩,0,G⟩

theorem front_iff (h:B.Ok) (S:Slope54 m) (hp:B.P≤m) (v:C m) (W:Submodule ℂ (C m))
    (w:Basis (Fin B.d) ℂ ↥W) (F:Fin (B.d+1) → C B.K)
    (G:Demand B.q B.f B.b → C B.K) (pEq:S.p=B.p) (sup:∀x∈W,Supp S.p x)
    (Y:Points B ι u0 → C B.K) (Z:Points B ι u0 → C B.l) :
    Ranked h (front S hp v W w F G) Y Z ↔ fills h (front S hp v W w F G) Y Z := by
  apply fills_iff
  · apply slope_subset
    have he:=h.flag
    unfold Site.P
    omega
  rw [pEq] at sup
  exact first_rows_rank _ sup _

theorem main_eq (S:Slope54 m) (hp:B.P≤m) (v:C m) (W:Submodule ℂ (C m))
    (w:Basis (Fin B.d) ℂ ↥W) (F:Fin (B.d+1) → C B.K)
    (G:Demand B.q B.f B.b → C B.K) (pEq:S.p=B.p) (sup:∀x∈W,Supp S.p x)
    (Y:Points B ι u0 → C B.K) (Z:Points B ι u0 → C B.l)
    (Φ:C m →ₗ[ℂ] C B.K) (eqY:∀ j, Y (.inl j)=Φ (Pi.single (Fin.castLE hp j) (1:ℂ)))
    (x:Fin B.P) (k:Fin B.d) :
    let A:=adapt (replaceY (front S hp v W w F G) Y) Z
    famCols B.hp A.M.s A.M.v A.M.y A.M.z A.M.w (.inr (x,k)) =
      tensor (eval54 Φ (S.vary 0) v (w k).val (Fin.castLE hp x)) (Z (.inl x)) := by
  rw [pEq] at sup
  have hd:=diff_eq B.hp hp Φ (S.vary 0) v _ (sup _ (w k).property) x
  rw [←hd]
  simp only [famCols,Sum.elim_inr,adapt,replaceY,front,eqY]

#print axioms fills_iff
#print axioms front_iff
#print axioms main_eq
end
end RectangularH3.U2Jan.High77

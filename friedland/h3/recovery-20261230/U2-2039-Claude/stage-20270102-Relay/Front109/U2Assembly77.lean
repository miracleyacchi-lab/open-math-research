import U2Entries77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 13000000
set_option maxRecDepth 38000
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared
open Compact (B)
variable {a b c n z t : ℕ} {T : Table} {I J G : Type}

structure Assembly (T : Table) (a b z : ℕ) (U : Fin a → Submodule ℂ (C b)) where
  S : (i : Fin a) → Slope54 (T.M i.val)
  sites : ∀ i, (S i).p=p T z i.val ∧ (S i).star=decide (e T z i.val=1)
  f : ∀ i, Flag54 (U (B i)) (S i)
  sizes : ∀ i, (f i).E≤(f i).W ∧ finrank ℂ ↥(f i).W=T.d i.val ∧
    finrank ℂ ↥(f i).E=kept T z i.val ∧
    (∀ j, Pi.single j (1:ℂ)∉(f i).W) ∧
    Function.Injective (f i).φ ∧ (f i).φ.range=U i ∧ (f i).W.map (f i).φ=U i ⊓ U (next59 i) ∧
    finrank ℂ ↥((f i).W.map (project54 (U (B i)) (f i).φ (S i).s (S i).x))=T.d i.val ∧
    finrank ℂ ↥((f i).W.map (project54 (U (B i)) (f i).φ (S i).s (S i).y))=T.d i.val-kept T z i.val

variable {U : Fin a → Submodule ℂ (C b)}
theorem assemble (h : ∀i, Here T z U i) : Nonempty (Assembly T a b z U) := by
  choose s x y sl using fun i : Fin a => slopes (T.M i.val)
  let S := fun i : Fin a =>
    (⟨p T z i.val,decide (e T z i.val=1),s i,x i,y i,sl i⟩ : Slope54 (T.M i.val))
  choose f hf using fun i => made (S:=S i) (h i (s i) (x i) (y i) (sl i))
  exact ⟨⟨S,fun _ => ⟨rfl,rfl⟩,f,hf⟩⟩

namespace Assembly
variable (D : Assembly T a b z U)
structure Cell (J : Type) where
  i : Fin a
  u : Fin (T.M i.val)
  w : ↥(D.f i).W
  inA : C b →ₗ[ℂ] (J → ℂ)
  inB : (C b ⧸ U (B i)) →ₗ[ℂ] (J → ℂ)
  fixed : J → ℂ

def entry (v : ∀ i : Fin a, C (T.M i.val)) (q : D.Cell J) : Entry J :=
  ⟨_,_,_,D.S q.i,D.f q.i,q.u,q.w.val,q.w.property,v q.i,q.inA,q.inB,q.fixed⟩

def Restore := ∀ {I J G : Type} [Fintype I] [Fintype J] [Fintype G]
    (v : ∀ i : Fin a, C (T.M i.val)) (R : G → I → D.Cell J),
    ∃ (τ : Unit → ℂ) (η : ℂ), (∀ i, Function.Injective ((D.S i).vary τ)) ∧ η≠0 ∧
      ∀ g,dim54 (fun k => (D.entry v (R g k)).row.initial 0) ≤
        dim54 (fun k => (D.entry v (R g k)).row.actual τ η)

theorem restore : D.Restore := by
  intro I J G _ _ _ v R
  exact restore54 (fun g k => (D.entry v (R g k)).row) 0
    (fun g k => (D.entry v (R g k)).valid) (Often.all fun i => (D.S i).distinct)

end Assembly

def Coupled (E : Plan (Fin n) b c T a z) :=
  ∃ (h : ∀ i : Fin a, (site T z i.val).Ok) (x : Coord → ℂ)
    (Y : Matrix (Fin n) (Fin b) ℂ) (Z : Matrix (Fin n) (Fin c) ℂ),
    Regular Y ∧ Regular Z ∧
    (∃ u : Idx T a ↪ Fin n, SlotsOf T a n u ∧
      ∃ D : Assembly T a b z (blocks u Y), D.Restore) ∧
    ∀ i : Fin a, (E i).Projected (h i) ((own T a z i.val).ev x) Y Z

def Returns (a b t : ℕ) : Prop :=
  let T := instanceTable a b t
  let c := a+b-2+t
  let n := expected a b c
  ∃ z, z≤120 ∧ z%15=0 ∧ ChecksRep T a z ∧ LocalGate.High86 T a z ∧
    ∃ E : Plan (Fin n) b c T a z,
      (∀ i : Fin a, Prescribed (T:=T) (a:=a) (z:=z) (i:=i.val) (E i)) ∧ Coupled E

theorem of_joint (j : Joint a b t) : Returns a b t := by
  obtain ⟨z,l,r,ck,gt,E,p0,h,x,Y,Z,ry,rz,⟨u,s,i0⟩,hp⟩ := j
  obtain ⟨D⟩ := assemble i0
  exact ⟨z,l,r,ck,gt,E,p0,h,x,Y,Z,ry,rz,⟨u,s,D,D.restore⟩,hp⟩

theorem returns (co : Core a b t) (edge : ¬ Edge a b t) (frac : 43*b<100*t) : Returns a b t :=
  of_joint (joint co edge frac)

theorem returns8 : Returns 8 20000 13337 := of_joint joint8

#print axioms assemble
#print axioms Assembly.restore
#print axioms returns
#print axioms returns8
end
end RectangularH3.U2Jan.High77

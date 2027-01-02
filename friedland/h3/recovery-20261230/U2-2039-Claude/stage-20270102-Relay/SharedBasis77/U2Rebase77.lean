import U2Aligned86
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
variable {a b c t n z : ℕ} {T:Table} {U : Fin a → Submodule ℂ (C b)}

def weighted (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (i:Fin a) (w:C (T.M i.val)) := ∑ j, w j • Y (u ⟨i,j⟩)

namespace Assembly
variable (D:Assembly T a b z U) (u:Idx T a ↪ Fin n)
def axes (v:Idx T a) := (D.f v.1).φ (Pi.single v.2 (1:ℂ))

def rebase (Y:Matrix (Fin n) (Fin b) ℂ) : Matrix (Fin n) (Fin b) ℂ :=
  Matrix.of (Function.extend u D.axes Y)
variable (Y:Matrix (Fin n) (Fin b) ℂ)
theorem readAxis (i:Fin a) (j:Fin (T.M i.val)) :
    D.rebase u Y (u ⟨i,j⟩)=(D.f i).φ (Pi.single j (1:ℂ)) :=
  u.injective.extend_apply D.axes Y ⟨i,j⟩

theorem weighted_eq (i:Fin a) (w:C (T.M i.val)) :
    weighted u (D.rebase u Y) i w = (D.f i).φ w := by
  simp only [weighted,D.readAxis]
  exact sumAxes _ _

theorem blocks_eq : blocks u (D.rebase u Y) = U := by
  funext i
  obtain ⟨_,_,_,_,_,rng,_⟩:=D.sizes i
  unfold blocks
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change D.rebase u Y (u ⟨i,j⟩)∈U i
    rw [D.readAxis u Y i j]
    exact rng.le (LinearMap.mem_range_self _ _)
  · intro x hx
    obtain ⟨w,rfl⟩:=LinearMap.mem_range.mp (rng.ge hx)
    rw [←D.weighted_eq u Y i w]
    exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

theorem exact_intersection (i:Fin a) (w:C (T.M i.val)) :
    w∈(D.f i).W ↔ weighted u (D.rebase u Y) i w∈blocks u (D.rebase u Y) (next59 i) := by
  obtain ⟨_,_,_,_,inj,rng,im,_⟩:=D.sizes i
  rw [D.blocks_eq,D.weighted_eq]
  constructor
  · intro h
    have y : (D.f i).φ w ∈ (D.f i).W.map (D.f i).φ := ⟨w,h,rfl⟩
    rw [im] at y
    exact y.2
  intro hw
  have v : (D.f i).φ w ∈ (D.f i).W.map (D.f i).φ := by
    rw [im]
    exact ⟨rng.le (LinearMap.mem_range_self _ _),hw⟩
  obtain ⟨v,hv,eq⟩:=v
  exact inj eq ▸ hv

theorem preserve_quotient {X:Type} [AddCommGroup X] [Module ℂ X] (i:Fin a)
    (Q:C b →ₗ[ℂ] X) (ker:LinearMap.ker Q=U i) :
    LinearMap.ker Q=blocks u (D.rebase u Y) i := by rw [D.blocks_eq,ker]
end Assembly

def BasisTogether (T:Table) (a b c n z:ℕ) :=
  ∃ (V:Data n b c ℂ) (x:Coord → ℂ) (u:Idx T a ↪ Fin n)
    (D:Assembly T a b z (blocks u V.A)) (Y:Matrix (Fin n) (Fin b) ℂ),
    Regular V.A ∧ Regular V.Z ∧ Function.Injective V.s ∧ SlotsOf T a n u ∧
    (∀ i,(D.S i).s=readGroup u V.s i) ∧ D.Restore ∧ Applied a z T V x ∧
    blocks u Y = blocks u V.A ∧
    (∀ i w, weighted u Y i w=(D.f i).φ w) ∧
    (∀ i w, w∈(D.f i).W ↔ weighted u Y i w∈blocks u Y (next59 i)) ∧
    (∀ i, Function.Injective (weighted u Y i))

theorem rebase_of_aligned (g:Aligned T a b c n z) : BasisTogether T a b c n z := by
  obtain ⟨V,x,hA,hZ,hs,⟨u,slots,D,ss,_,fr⟩,ap⟩:=g
  refine ⟨V,x,u,D,D.rebase u V.A,hA,hZ,hs,slots,ss,fr,ap,D.blocks_eq _ _,
    D.weighted_eq _ _,D.exact_intersection _ _,?_⟩
  intro i w w' e
  rw [D.weighted_eq,D.weighted_eq] at e
  obtain ⟨_,_,_,_,inj,_⟩:=D.sizes i
  exact inj e

def BasisBand (a b t:ℕ) :=
  let T := instanceTable a b t
  let c := a+b-2+t
  let n := expected a b c
  ∃ z, z≤120 ∧ z%15=0 ∧ ChecksRep T a z ∧ LocalGate.High86 T a z ∧ BasisTogether T a b c n z

theorem basis_upper (co:Core a b t) (edge:¬Edge a b t) (frac:43*b<100*t) :
    BasisBand a b t := by
  obtain ⟨z,l,r,check,h,good⟩:=aligned_upper co edge frac
  exact ⟨z,l,r,check,h,rebase_of_aligned good⟩

#print axioms Assembly.blocks_eq
#print axioms Assembly.exact_intersection
#print axioms Assembly.preserve_quotient
#print axioms basis_upper
end
end RectangularH3.U2Jan.High77

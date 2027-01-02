import U2Room79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2400000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

variable {m p0 h d k : ℕ} {U V H:Submodule ℂ (C b)}
theorem made79 {S:Slope54 m} (g:Incidence79 k U V H S.p d h S.s S.x S.y) :
   ∃ f:Flag54 H S, (f.E≤f.W ∧ finrank ℂ ↥f.W=d ∧ finrank ℂ ↥f.E=h ∧
    (∀ i : Fin m, Pi.single i (1:ℂ)∉f.W) ∧
    Function.Injective f.φ ∧ f.φ.range=U ∧ f.W.map f.φ=U ⊓ V ∧
    finrank ℂ ↥(f.W.map (project54 H f.φ S.s S.x))=d ∧
    finrank ℂ ↥(f.W.map (project54 H f.φ S.s S.y))=d-h) ∧
    min k (d+(d-h))≤SumSize f.W f.φ H S.s S.x S.y ∧
    Receiver79.Uniform S.p d S.s S.y f.W f.E := by
  have sl:=S.sl
  obtain ⟨W,E,sub,dw,de,su,ax,fre,_,_,φ,⟨hi,hu,hv,em,meet,r0,rs⟩,sm⟩:=g
  have kn (w : C m) (w0 : w∈W) : project54 H φ S.s S.y w=0 ↔ w∈E := by
    let D := diagonal (weight S.s S.y)
    have hd : Function.Injective D := inj _ (fun i => inv_ne_zero (sub_ne_zero.mpr (sl.2.2.1 i)))
    change H.mkQ (φ (D w))=0 ↔ _
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    constructor
    · intro h0
      have m0 : φ (D w) ∈ (W.map D).map φ ⊓ H := ⟨⟨_,⟨w,w0,rfl⟩,rfl⟩,h0⟩
      rw [meet] at m0
      obtain ⟨_,⟨v,hv,rfl⟩,eq⟩ := m0
      exact hd (hi eq) ▸ hv
    intro ew
    exact (em (show φ (D w) ∈ (E.map D).map φ from ⟨_,⟨w,ew,rfl⟩,rfl⟩)).2
  exact ⟨⟨W,E,φ,su,kn⟩,⟨sub,dw,de,ax,hi,hu,hv,(projected_dim H φ S.s S.x W).trans r0,
    (projected_dim H φ S.s S.y W).trans rs⟩,sm,fre⟩

def Assembly.Flexible {U:Fin a → Submodule ℂ (C b)} (D:Assembly T a b z U) :=
  ∀ j:Fin a,Receiver79.Uniform (p T z j.val) (T.d j.val) (D.S j).s (D.S j).y (D.f j).W (D.f j).E

#print axioms made79
end
end RectangularH3.U2Jan.High77

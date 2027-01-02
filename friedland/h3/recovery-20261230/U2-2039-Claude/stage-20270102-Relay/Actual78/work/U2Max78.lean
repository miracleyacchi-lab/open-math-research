import U2Incidence78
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
theorem made78 {S:Slope54 m} (g:Incidence78 k U V H S.p d h S.s S.x S.y) :
   ∃ f:Flag54 H S, (f.E≤f.W ∧ finrank ℂ ↥f.W=d ∧ finrank ℂ ↥f.E=h ∧
    (∀ i : Fin m, Pi.single i (1:ℂ)∉f.W) ∧
    Function.Injective f.φ ∧ f.φ.range=U ∧ f.W.map f.φ=U ⊓ V ∧
    finrank ℂ ↥(f.W.map (project54 H f.φ S.s S.x))=d ∧
    finrank ℂ ↥(f.W.map (project54 H f.φ S.s S.y))=d-h) ∧
    min k (d+(d-h))≤SumSize f.W f.φ H S.s S.x S.y := by
  have sl:=S.sl
  obtain ⟨W,E,sub,dw,de,su,ax,_,_,φ,⟨hi,hu,hv,em,meet,r0,rs⟩,sm⟩:=g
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
    (projected_dim H φ S.s S.y W).trans rs⟩,sm⟩

theorem rank_chart (Q:C b →ₗ[ℂ] C k) (ker:LinearMap.ker Q=H) (M:Submodule ℂ (C b)) :
    finrank ℂ ↥(M.map Q)=rankAt H M := by
  have e:LinearMap.ker (Q.domRestrict M)=LinearMap.ker (H.mkQ.domRestrict M) := by
    apply Submodule.ext
    intro w
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact kill_iff ker _
  have f:=(Q.domRestrict M).finrank_range_add_finrank_ker
  have g:=(H.mkQ.domRestrict M).finrank_range_add_finrank_ker
  rw [e,LinearMap.range_domRestrict] at f
  rw [LinearMap.range_domRestrict] at g
  exact Nat.add_right_cancel (f.trans g.symm)

theorem chart_sum (Q:C b →ₗ[ℂ] C k) (ker:LinearMap.ker Q=H)
    (W:Submodule ℂ (C m)) (φ:C m →ₗ[ℂ] C b) (s:C m) (x y:ℂ) :
    finrank ℂ ↥(W.map (projected Q φ s x) ⊔ W.map (projected Q φ s y))=SumSize W φ H s x y := by
  unfold SumSize
  rw [←rank_chart Q ker]
  have mc {α β γ:Type} [AddCommGroup α] [Module ℂ α] [AddCommGroup β] [Module ℂ β]
      [AddCommGroup γ] [Module ℂ γ] (f:α →ₗ[ℂ] β) (g:β →ₗ[ℂ] γ) (A:Submodule ℂ α) :
      A.map (g.comp f)=(A.map f).map g := Submodule.map_comp f g A
  have ms {α β:Type} [AddCommGroup α] [Module ℂ α] [AddCommGroup β] [Module ℂ β]
      (f:α →ₗ[ℂ] β) (A B:Submodule ℂ α) : (A ⊔ B).map f=A.map f ⊔ B.map f :=
    Submodule.map_sup _ _ _
  apply congrArg (fun P:Submodule ℂ (C k) => finrank ℂ ↥P)
  unfold projected
  rw [mc _ _ W,mc _ _ W,mc φ Q,mc φ Q,ms φ,ms Q]

theorem chart_upper (A B:Submodule ℂ (C k)) :
    finrank ℂ ↥(A ⊔ B) ≤ min k (finrank ℂ ↥A+finrank ℂ ↥B) := by
  have h:=A.finrank_sup_add_finrank_inf_eq B
  have e:=Submodule.finrank_le (A ⊔ B)
  rw [finrank_pi,Fintype.card_fin] at e
  omega

#print axioms made78
#print axioms chart_sum
#print axioms chart_upper
end
end RectangularH3.U2Jan.High77

import U2Split190
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable {m K:ℕ}

def Enough192 (U:Submodule ℂ E) (ψ:E→ₗ[ℂ](Fin K→ℂ)) (m:ℕ):Prop:=
  ∃χ:E→ₗ[ℂ](Fin m→ℂ),∀v,∃x∈U,ψ x=0 ∧ χ x=v

theorem first192 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ) (D:ι→E) (g:Fin a)
    (ψ:E→ₗ[ℂ](Fin K→ℂ)) (size:b=m+K)
    (h:Sparse183 blk tag C) (nz:C.det≠0) (v:Enough192 (block190 blk D g) ψ m):
    ∃(φ:E→ₗ[ℂ](Fin b→ℂ)) (P:Matrix (Fin K) (Fin b) ℂ),
      (∀y,P.mulVec y=0→y∈block190 blk (move183 C (φ ∘ D)) g) ∧
      P.mulVec ∘ move183 C (φ ∘ D)=move183 C (ψ ∘ D):=by
  obtain ⟨χ,hχ⟩:=v
  let e:Fin m ⊕ Fin K ≃ Fin b:=Fintype.equivOfCardEq (by simp [size])
  let φ:E→ₗ[ℂ](Fin b→ℂ):=
    { toFun:=fun x j=>Sum.elim (χ x) (ψ x) (e.symm j)
      map_add':=by
        intro x y
        funext j
        obtain ⟨(u|u),rfl⟩:=e.surjective j <;>simp
      map_smul':=by
        intro r y
        funext j
        obtain ⟨(u|u),rfl⟩:=e.surjective j <;>simp }
  let L:(Fin b→ℂ)→ₗ[ℂ](Fin K→ℂ):=
    { toFun:=fun v j=>v (e (.inr j))
      map_add':=by intros;rfl
      map_smul':=by intros;rfl }
  have back (x:E):L (φ x)=ψ x:=by
    funext i
    change Sum.elim (χ x) (ψ x) (e.symm (e (.inr i)))=_
    simp
  refine ⟨φ,LinearMap.toMatrix' L,fun y hy=>?_,?_⟩
  · rw [LinearMap.toMatrix'_mulVec] at hy
    obtain ⟨x,hx,h0,h1⟩:=hχ (fun i=>y (e (.inl i)))
    have eq:φ x=y:=by
      funext j
      obtain ⟨(u|u),rfl⟩:=e.surjective j
      · simp [φ,h1]
      have hz:y (e (.inr u))=0:=congrFun hy u
      simp [φ,h0,hz]
    have z:=inherit184 blk tag C h (φ ∘ D) g (φ x) (map185 φ D _ _ hx)
    rw [eq] at z
    have r:=Submodule.smul_mem _ (C.det)⁻¹ z
    rwa [smul_smul,inv_mul_cancel₀ nz,one_smul] at r
  funext j
  simp only [Function.comp_apply,move183,LinearMap.toMatrix'_mulVec,map_sum,map_smul,back]

#print axioms first192
end
end RectangularH3.U2Jan

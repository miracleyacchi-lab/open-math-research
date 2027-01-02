import U2Ambient78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2400000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

variable {m k d r:ℕ}

/-- The fiber of coordinates is changed only for the sender.
The projection, target and onward neighbor are kept fixed. -/
def Reach (A:Submodule ℂ (C b)) (Q:C b →ₗ[ℂ] C k)
    (W:Submodule ℂ (C m)) (φ:C m →ₗ[ℂ] C b) (s:C m) (x y:ℂ) (d r:ℕ) :=
  ∀ P R:Submodule ℂ (C k), finrank ℂ ↥P=d → finrank ℂ ↥R=r →
    finrank ℂ ↥(P ⊔ R)=min k (d+r) →
    ∃ f:C b ≃ₗ[ℂ] C b, (∀z∈Q.ker,f z=z) ∧ (∀z,f z∈A ↔ z∈A) ∧
      (∀w,φ w∈A ↔ f (φ w)∈A) ∧
      (∀ w,projected Q φ s y w=0 ↔ projected Q (f.toLinearMap.comp φ) s y w=0) ∧
      W.map (projected Q (f.toLinearMap.comp φ) s x)=P ∧
      W.map (projected Q (f.toLinearMap.comp φ) s y)=R

theorem reach (A:Submodule ℂ (C b)) (Q:C b →ₗ[ℂ] C k)
    (W:Submodule ℂ (C m)) (φ:C m →ₗ[ℂ] C b) (s:C m) (x y:ℂ)
    (sur:Function.Surjective (Q.domRestrict A))
    (one:finrank ℂ ↥(W.map (projected Q φ s x))=d)
    (two:finrank ℂ ↥(W.map (projected Q φ s y))=r)
    (high:finrank ℂ ↥(W.map (projected Q φ s x) ⊔ W.map (projected Q φ s y))=min k (d+r)) :
    Reach A Q W φ s x y d r := by
  intro P R hP hR dim
  obtain ⟨g,g0,g1⟩:=orbit _ _ P R rfl (one.trans hP.symm) (two.trans hR.symm) (high.trans dim.symm)
  obtain ⟨f,action,fix,mem⟩:=lift_quotient Q A sur g
  let ψ:=f.toLinearMap.comp φ
  have act (z:ℂ) (w:C m) : projected Q ψ s z w=g (projected Q φ s z w) := action _
  have mp (z:ℂ):W.map (projected Q ψ s z)=(W.map (projected Q φ s z)).map g.toLinearMap := by
    apply Submodule.ext
    intro w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨_,⟨v,hv,rfl⟩,(act _ _).symm⟩
    rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,act _ _⟩
  refine ⟨f,fix,mem,fun w=>(mem _).symm,?_,(mp x).trans g0,(mp y).trans g1⟩
  intro w
  rw [show projected Q (f.toLinearMap.comp φ) s y w=g (projected Q φ s y w) from act y w]
  simp

theorem key_mod (ha:3≤a) (i:Fin a) : i≠killedGroup i := by
  intro h
  have v: i.val = (i.val+2)%a :=congrArg Fin.val h
  by_cases t:i.val+2<a
  · rw [Nat.mod_eq_of_lt t] at v; omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at v
  omega

theorem onto_local (u:Idx T a ↪ Fin n) {Z:Matrix (Fin n) (Fin b) ℂ}
    (reg:Regular Z) (E:ChartPair T b c n z i)
    (lay:Prescribed (T:=T) (a:=a) (z:=z) (i:=i.val) E)
    (Y:Matrix (Fin n) (Fin b) ℂ) (q:E.left.IsQuotient Y)
    (ker:LinearMap.ker (E.left.projection Y)=blocks u Z (killedGroup i))
    (ok:(site T z i.val).Ok) :
    Function.Surjective ((E.left.projection Y).domRestrict (blocks u Z i)) := by
  apply onto_block _ q.1
  rw [ker]
  obtain ⟨w,_,_,_⟩:=lay
  have ha:=w.ha
  apply sum_rows _ _ reg _ _ (key_mod (by omega) _)
  have step:T.M (i.val+2)=T.M (killedGroup i).val := by
    rw [w.mass]
    exact (periodic (by omega:0<a) n _).symm
  have m:=w.split _ i.isLt
  have v:=w.left
  have p0:p T z i.val≥T.K i.val+3:=ok.main
  change T.M (i.val+2)+T.K i.val=b at v
  omega

#print axioms reach
#print axioms onto_local
end
end RectangularH3.U2Jan.High77

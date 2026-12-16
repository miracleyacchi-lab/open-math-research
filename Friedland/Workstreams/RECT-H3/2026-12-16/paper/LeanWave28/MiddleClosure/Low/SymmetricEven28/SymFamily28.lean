import SymEquations28
import A4TwinTransport

namespace RectangularH3.OneSided.Many.Symmetric
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {m : ℕ} {P A C X U : Type*} [Fintype P] [DecidableEq P]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
    [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]

abbrev A4 := Fin 4 → ℂ

def basisEval : FSpace A4 P (U → ℂ) →ₗ[ℂ] ((Fin 4 × P × U) → ℂ) :=
  LinearMap.pi fun p => probe (pAxis p.1) (pAxis p.2.1) (pAxis p.2.2)

theorem basis_injective : Function.Injective (basisEval (P:=P) (U:=U)) := by
  intro F G he
  have h (i : Fin 4) (j : P) (k : U) :
      F (pAxis i) (pAxis j) (pAxis k)=G (pAxis i) (pAxis j) (pAxis k) := congrFun he (i,j,k)
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  apply LinearMap.ext; intro z
  change F x y z=G x y z
  rw [p_expand x,p_expand y,p_expand z]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,h]

theorem two_families (e : FSpace A P C →ₗ[ℂ] (X → ℂ)) (he : Function.Injective e)
    (a b c d : A) (g : P → Fin m) (s : Option P → ℂ) (hs : Function.Injective s)
    (v w : SharedVar P → ℂ) (Z W : Labels P m → C)
    (zero : ∀ F : FSpace A P C,
      Annihilates F (tilted a b d s v 0) (middle g v) Z →
      Annihilates F (tilted c d b s w 0) (middle g w) W →
      Extra F d g s v Z → Extra F b g s w W → F=0) :
    ∃ z : ℂ, z≠0 ∧ ∀ F : FSpace A P C,
      Annihilates F (tilted a b d s v z) (middle g v) Z →
      Annihilates F (tilted c d b s w z) (middle g w) W → F=0 := by
  let r := equations a b d g s v Z
  let t := equations c d b g s w W
  let L := (r 0).prod (t 0)
  let M := (r 1-r 0).prod (t 1-t 0)
  have hL (F) (h : L F=0) : F=0 := by
    have h0 : r 0 F=0 := congrArg Prod.fst h
    have h1 : t 0 F=0 := congrArg Prod.snd h
    obtain ⟨ha,hb⟩ := (exact_equations a b d g s v Z 0 F).mp h0
    obtain ⟨hc,hd⟩ := (exact_equations c d b g s w W 0 F).mp h1
    exact zero F ha hc hb hd
  obtain ⟨z,hz,hM⟩ := pencil (I:=X) (V:=FSpace A P C)
    (W:=(Tests m A P C → ℂ) × (Tests m A P C → ℂ)) e he L M hL
  refine ⟨z,hz,?_⟩
  intro F hZ hW
  apply hM F
  apply Prod.ext
  · exact (affine_equations a b d g s v Z z F).trans
      ((exact_equations a b d g s v Z z F).mpr ⟨hZ,honest_extra F hs hz hZ⟩)
  · exact (affine_equations c d b g s w W z F).trans
      ((exact_equations c d b g s w W z F).mpr ⟨hW,honest_extra F hs hz hW⟩)

theorem split_grid {b c r : ℕ} (hb : Fintype.card P=b) (hc : Fintype.card U=c)
    (hr : (b+m)+(b+m)=r) (a0 a1 b0 b1 : A4)
    (g : P → Fin m) (s : Option P → ℂ) (hs : Function.Injective s)
    (v w : SharedVar P → ℂ) (Z W : Labels P m → U → ℂ)
    (zero : ∀ F : FSpace A4 P (U → ℂ),
      Annihilates F (tilted a0 a1 b1 s v 0) (middle g v) Z →
      Annihilates F (tilted b0 b1 a1 s w 0) (middle g w) W →
      Extra F b1 g s v Z → Extra F a1 g s w W → F=0) :
    GridSpan 4 b c r := by
  obtain ⟨z,_,h⟩ := two_families basisEval basis_injective a0 a1 b0 b1 g s hs v w Z W zero
  have hc' : Fintype.card (Labels P m ⊕ Labels P m)=r := by
    simpa only [Labels,Fintype.card_sum,Fintype.card_fin,hb] using hr
  exact Twin.transported_grid hb hc hc'
    (Sum.elim (tilted a0 a1 b1 s v z) (tilted b0 b1 a1 s w z))
    (Sum.elim (middle g v) (middle g w)) (Sum.elim Z W)
    (fun F H => h F
      ⟨fun i => H.armA (.inl i),fun i => H.armB (.inl i),fun i => H.armC (.inl i)⟩
      ⟨fun i => H.armA (.inr i),fun i => H.armB (.inr i),fun i => H.armC (.inr i)⟩)

#print axioms basis_injective
#print axioms two_families
#print axioms split_grid
end
end RectangularH3.OneSided.Many.Symmetric

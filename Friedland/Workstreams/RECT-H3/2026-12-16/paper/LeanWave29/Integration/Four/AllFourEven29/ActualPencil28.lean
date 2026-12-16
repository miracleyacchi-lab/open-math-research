import ActualDiff28
import SymFamily28

/-! One perturbation parameter for every label in both planes. The
quotient-valued completion constraints are constant across the pencil. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open OneSided
open scoped BigOperators

variable {m : ℕ} {P A C : Type*}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

abbrev Arms (m : ℕ) (A P C : Type*) := Fin m × (A ⊕ (P → ℂ) ⊕ C)
variable (a b c d : A) (t : Fin m → ℂ) (u : ℕ)
    (y Y : Fin m → P → ℂ) (Z W : Fin m → C)

def arms (e : ℂ) : Probes ℂ A (P → ℂ) C →ₗ[ℂ] (Arms m A P C → ℂ) :=
  LinearMap.pi fun r => r.2.elim
    (fun x => OneSided.Many.Symmetric.probe x (y r.1) (Z r.1))
    (fun w => w.elim
      (fun p => OneSided.Many.Symmetric.probe (tilted a b c t u e r.1) p (Z r.1))
      (fun v => OneSided.Many.Symmetric.probe (tilted a b c t u e r.1) (y r.1) v))

theorem arms_iff (e : ℂ) (F : Probes ℂ A (P → ℂ) C) :
    arms a b c t u y Z e F=0 ↔ Annihilates F (tilted a b c t u e) y Z := by
  constructor
  · intro h
    exact ⟨fun i x => congrFun h (i,.inl x),fun i p => congrFun h (i,.inr (.inl p)),
      fun i v => congrFun h (i,.inr (.inr v))⟩
  · intro h
    funext r
    rcases r with ⟨i,x|p|v⟩
    · exact h.armA i x
    · exact h.armB i p
    · exact h.armC i v

variable [Fintype P]
def augmented (e : ℂ) :=
  (arms a b c t u y Z e).prod (completion c t u y Z)

theorem aug_iff (e : ℂ) (F : Probes ℂ A (P → ℂ) C) :
    augmented a b c t u y Z e F=0 ↔ Annihilates F (tilted a b c t u e) y Z ∧ Extra F c t u y Z := by
  rw [←arms_iff,←completion_iff]
  exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩

theorem aug_affine (e : ℂ) (F : Probes ℂ A (P → ℂ) C) :
    augmented a b c t u y Z 0 F +
      e • ((augmented a b c t u y Z 1 - augmented a b c t u y Z 0) F) =
      augmented a b c t u y Z e F := by
  apply Prod.ext
  · funext r
    rcases r with ⟨i,x|p|v⟩ <;> simp [augmented,arms,OneSided.Many.Symmetric.probe,tilted] <;> ring
  · simp [augmented]

theorem perturb [DecidableEq P] {I : Type*} [Fintype I] [DecidableEq I]
    (ι : Probes ℂ A (P → ℂ) C →ₗ[ℂ] (I → ℂ)) (hι : Function.Injective ι)
    (hi : Function.Injective t)
    (h : ∀ F : Probes ℂ A (P → ℂ) C,
      Annihilates F (tilted a b c t u 0) y Z → Annihilates F (tilted c d a t u 0) Y W →
      Extra F c t u y Z → Extra F a t u Y W → F=0) :
    ∃ e : ℂ, e≠0 ∧ ∀ F : Probes ℂ A (P → ℂ) C,
      Annihilates F (tilted a b c t u e) y Z → Annihilates F (tilted c d a t u e) Y W → F=0 := by
  let r := augmented a b c t u y Z
  let s := augmented c d a t u Y W
  let L := (r 0).prod (s 0)
  let M := (r 1-r 0).prod (s 1-s 0)
  have hL (F) (hv : L F=0) : F=0 := by
    have hr : r 0 F=0 := congrArg Prod.fst hv
    have hs : s 0 F=0 := congrArg Prod.snd hv
    obtain ⟨hr₀,hr₁⟩ := (aug_iff a b c t u y Z 0 F).mp hr
    obtain ⟨hs₀,hs₁⟩ := (aug_iff c d a t u Y W 0 F).mp hs
    exact h F hr₀ hs₀ hr₁ hs₁
  obtain ⟨e,he,hM⟩ := OneSided.Many.Symmetric.pencil (I:=I) (V:=Probes ℂ A (P → ℂ) C)
    (W:=((Arms m A P C → ℂ) × (Fin m → ((Fin m → ℂ) ⧸ LinearMap.range (observe y)))) ×
        ((Arms m A P C → ℂ) × (Fin m → ((Fin m → ℂ) ⧸ LinearMap.range (observe Y))))) ι hι L M hL
  refine ⟨e,he,fun F H K => hM F ?_⟩
  apply Prod.ext
  · exact (aug_affine a b c t u y Z e F).trans ((aug_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨H,extra_honest F a b c t u y Z e he hi H⟩)
  · exact (aug_affine c d a t u Y W e F).trans ((aug_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨K,extra_honest F c d a t u Y W e he hi K⟩)

#print axioms aug_affine
#print axioms perturb
end
end RectangularH3.Four.Bins.Shape.Opposite

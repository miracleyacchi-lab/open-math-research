import ThirdG9PairRawTail0453
import ThirdG9ActualSingleBridgeSection0331
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.FinCases

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
noncomputable section

abbrev G9BridgeSlot0453 (O I J : Type*) :=
  ((O × I) ⊕ (O × J)) ⊕ ((Fin 3 × I) ⊕ (Fin 2 × J))

/-- Actual normalizing raw substitution on P's chart.  The tag records
the physical order: owners, retained ordinary labels, and β,k,i.
The distinguished left derivative is mark i's genuine velocity. -/
def g9ActualBridgePull0453 {a b r u : ℕ} {O I J : Type*}
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (tag : Fin u ⊕ (O ⊕ Fin 3) ↪ Fin r) :
    G9BridgeSlot0453 O I J → MvPolynomial (G9BridgeRaw0453 a b r) ℂ :=
  let x : Fin r → Fin a → _ := fun s i => X (.inl (.inl (s,i)))
  let y : Fin r → Fin b → _ := fun s i => X (.inl (.inr (s,i)))
  let own := fun i => tag (.inl i)
  let L := g9RawLeftTail0453 σ own
  let R := g9RawRightTail0453 τ own
  fun p => match p with
    | .inl (.inl (o,i)) => L (x (tag (.inr (.inl o)))) i
    | .inl (.inr (o,j)) => R (y (tag (.inr (.inl o)))) j
    | .inr (.inl (q,i)) => L (if q=1 then fun h => X (.inr (.inl h))
          else x (tag (.inr (.inr (if q=0 then 0 else 1))))) i
    | .inr (.inr (q,j)) => R (y (tag (.inr (.inr (if q=0 then 0 else 1))))) j

/-- Evaluated tail at the canonical owner frame is the literal tail. -/
private theorem g9_canonical_tail0453 {H I : Type*} [Fintype H] [DecidableEq H]
    (A : Matrix H H ℂ) (B : Matrix I H ℂ) (hA : A = 1) (hB : B = 0)
    (u : H → ℂ) (v : I → ℂ) : g9OwnerTail0453 A B u v = v := by
  rw [hA,hB,g9OwnerTail0453,Matrix.det_one,one_smul,Matrix.zero_mulVec,sub_zero]

/-- A genuine canonical original mark assignment is a section for
the entire normalized P payload, including the physical quotient.
The same labels supply ordinary X/Y, β/k, and the velocity. -/
theorem g9_actual_bridge_raw_section0453 {a b r u : ℕ} {O I J : Type*}
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (tag : Fin u ⊕ (O ⊕ Fin 3) ↪ Fin r) (α : Fin u)
    (v : G9BridgeSlot0453 O I J → ℂ) :
    ∃ p : G9BridgeRaw0453 a b r → ℂ,
      ∀ i, eval p (g9ActualBridgePull0453 σ τ tag i) = v i := by
  classical
  let Xo (o : O) (i : I) := v (.inl (.inl (o,i)))
  let Yo (o : O) (j : J) := v (.inl (.inr (o,j)))
  let V (q : Fin 3) (i : I) := v (.inr (.inl (q,i)))
  let W (q : Fin 2) (j : J) := v (.inr (.inr (q,j)))
  obtain ⟨x,y,dx,hxO,hyO,hxOrd,hyOrd,hxβ,hdx,hxk,hyβ,hyk,_,_⟩ :=
    g9_actual_single_bridge_section0331 σ τ tag α Xo Yo V W
  let p : G9BridgeRaw0453 a b r → ℂ :=
    Sum.elim (Sum.elim (fun z => x z.1 z.2) (fun z => y z.1 z.2)) (Sum.elim dx (fun _ => 0))
  let own := fun i => tag (.inl i)
  have hAx : (Matrix.of fun i j => x (own j) (σ (.inl i))) = (1 : Matrix (Fin u) (Fin u) ℂ) := by
    ext i j
    simp [own,hxO,Matrix.one_apply,Pi.single_apply]
  have hBx : (fun i j => x (own j) (σ (.inr i)) : Matrix I (Fin u) ℂ) = 0 := by
    ext i j
    exact hxO j (.inr i)
  have hAy : (Matrix.of fun i j => y (own j) (τ (.inl i))) = (1 : Matrix (Fin u) (Fin u) ℂ) := by
    ext i j
    simp [own,hyO,Matrix.one_apply,Pi.single_apply]
  have hBy : (fun i j => y (own j) (τ (.inr i)) : Matrix J (Fin u) ℂ) = 0 := by
    ext i j
    exact hyO j (.inr i)
  have hL (Z : Fin a → MvPolynomial (G9BridgeRaw0453 a b r) ℂ) (i : I) :
      eval p (g9RawLeftTail0453 σ own Z i) = eval p (Z (σ (.inr i))) := by
    exact congrFun ((g9_raw_left_tail_eval0453 σ own Z p).trans
      (g9_canonical_tail0453 _ _ hAx hBx _ _)) i
  have hR (Z : Fin b → MvPolynomial (G9BridgeRaw0453 a b r) ℂ) (i : J) :
      eval p (g9RawRightTail0453 τ own Z i) = eval p (Z (τ (.inr i))) := by
    exact congrFun ((g9_raw_right_tail_eval0453 τ own Z p).trans
      (g9_canonical_tail0453 _ _ hAy hBy _ _)) i
  dsimp [own] at hL hR
  refine ⟨p,?_⟩
  rintro ((⟨o,i⟩|⟨o,i⟩)|(⟨q,i⟩|⟨q,i⟩))
  · simp only [g9ActualBridgePull0453]
    rw [hL,eval_X]
    exact hxOrd o i
  · simp only [g9ActualBridgePull0453]
    rw [hR,eval_X]
    exact hyOrd o i
  · fin_cases q
    · simpa [g9ActualBridgePull0453,hL,p] using hxβ i
    · simpa [g9ActualBridgePull0453,hL,p] using hdx i
    · simpa [g9ActualBridgePull0453,hL,p] using hxk i
  · fin_cases q
    · simpa [g9ActualBridgePull0453,hR,p] using hyβ i
    · simpa [g9ActualBridgePull0453,hR,p] using hyk i

/-- This is the needed nonvanishing pullback, not independent conditions
on copies of the recipient variables. -/
theorem g9_actual_bridge_pull_ne_zero0453 {a b r u : ℕ} {O I J : Type*}
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (tag : Fin u ⊕ (O ⊕ Fin 3) ↪ Fin r) (α : Fin u)
    (P : MvPolynomial (G9BridgeSlot0453 O I J) ℂ)
    (v : G9BridgeSlot0453 O I J → ℂ) (h : eval v P ≠ 0) :
    bind₁ (g9ActualBridgePull0453 σ τ tag) P ≠ 0 := by
  obtain ⟨p,hp⟩ := g9_actual_bridge_raw_section0453 σ τ tag α v
  intro hz
  have e : (fun j => aeval p (g9ActualBridgePull0453 σ τ tag j)) = v := funext hp
  have he := congrArg (aeval p) hz
  rw [aeval_bind₁, e, map_zero] at he
  change eval v P = 0 at he
  exact h he

#print axioms g9_actual_bridge_raw_section0453
#print axioms g9_actual_bridge_pull_ne_zero0453
end
end RectangularH3.ThirdG9

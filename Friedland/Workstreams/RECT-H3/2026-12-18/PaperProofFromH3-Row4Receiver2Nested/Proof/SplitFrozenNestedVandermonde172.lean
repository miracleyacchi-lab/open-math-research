import SplitFrozenNestedPolynomial172
import Mathlib.LinearAlgebra.Vandermonde
import EarlyPacketLadder97

namespace RectangularH3.SmallWide.Split172
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
noncomputable section

variable {r b m s t d u v o i : ℕ}

def vandermondeSeed (m k : ℕ) : Matrix (Fin m) (Fin k) ℂ := fun j l => (j.val:ℂ)^l.val

theorem vandermonde_seed_det (m k : ℕ) (e : Fin k ↪ Fin m) :
    ((vandermondeSeed m k).submatrix e id).det≠0 := by
  let x : Fin m→ℂ := fun j => j.val
  have h : Function.Injective x := fun _ _ h => Fin.ext (Nat.cast_injective h)
  change (Matrix.vandermonde (x ∘ e)).det≠0
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (h.comp e.injective)

/-- Core-mask injectivity at one fixed full-spark seed gives the
independent donor bank for every selected ticket, including truncated
earlier prefixes. No new local chart assumptions are hidden here. -/
theorem vandermonde_nested_coeff_independent (w : ℕ)
    (hsize : (b-s)+d=m) (hd : d≤w) (hw : w≤m)
    (E : Fin (b-s) ⊕ Fin d ≃ Fin m) (U : Fin u ↪ Fin m) (V : Fin v ↪ Fin d)
    (hU : ∀ j,w≤(U j).val) :
    LinearIndependent ℂ (nestedCoeff w E U V (vandermondeSeed m (b-s))) := by
  let C : Fin d ↪ Fin m := Fin.castLEEmb (hd.trans hw)
  obtain ⟨E₀,hE₀⟩ := packet_pivot_equiv97 hsize C
  refine slot_fixed_frame_independent _ E E₀ (vandermonde_seed_det _ _ _)
    (vandermonde_seed_det _ _ _) w ?_ U hU V
  intro j
  rw [hE₀]
  change j.val<w
  exact j.isLt.trans_le hd

theorem frozen_nested_vandermonde_local
    (B : Labels r m s t o i)
    (S : Fin s ⊕ Fin (b-s) ≃ Fin b) (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (E : Fin (b-s) ⊕ Fin d ≃ Fin m) (U : Fin u ↪ Fin m) (V : Fin v ↪ Fin d)
    (w : ℕ) (J : Index u v o i ≃ Fin (b-t))
    (hSD : ∀ j k,outPart S j≠outPart D k)
    (hsize : (b-s)+d=m) (hd : d≤w) (hw : w≤m) (hU : ∀ j,w≤(U j).val) :
    ∃ p : RawVar r b→ℂ,
      (frozenNestedMatrix B S D E U V w J).map (eval p)=1 ∧
      (pivotBlock S ((markRows (b:=b) B.successor).map (eval p))).det≠0 ∧
      (pivotBlock D ((markRows (b:=b) B.receiver).map (eval p))).det=1 :=
  frozen_nested_local B S D E U V w J hSD _ (vandermonde_nested_coeff_independent (b:=b) (s:=s) w hsize hd hw E U V hU)

set_option maxRecDepth 4000 in
/-- Arbitrary common real/complex evaluation point: exact projected
physical middle in the supplied receipt column order. -/
theorem frozen_nested_column
    (B : Labels r m s t o i)
    (S : Fin s ⊕ Fin (b-s) ≃ Fin b) (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (E : Fin (b-s) ⊕ Fin d ≃ Fin m) (U : Fin u ↪ Fin m) (V : Fin v ↪ Fin d)
    (w : ℕ) (J : Index u v o i ≃ Fin (b-t))
    (p : RawVar r b→ℂ) (j : Fin (b-t)) :
    let y : ListOf r b := fun h k => p (h,k)
    vecMul (fun k => eval p (nestedRow B S E U V w (J.symm j) k))
      (literalHeadQuotient (s:=t) (b:=b) D (labels y B.receiver)) =
      ((frozenNestedMatrix B S D E U V w J).map (eval p)).col j := by
  let y : ListOf r b := fun h k => p (h,k)
  let F := literalHeadQuotient (s:=t) (b:=b) D (labels y B.receiver)
  let G : Matrix (Fin b) (Fin (b-t)) (P r b) := polyHead (s:=t) (b:=b) D (markRows B.receiver)
  let z := nestedRow B S E U V w (J.symm j)
  have hg : G.map (eval p)=F := by
    unfold G F
    rw [eval_polyHead,evalMarkRows B.receiver y]
  dsimp only
  funext k
  simp only [Matrix.col_apply,Matrix.map_apply,frozenNestedMatrix]
  have he := congrArg (fun Q : Matrix (Fin b) (Fin (b-t)) ℂ => vecMul (eval p ∘ z) Q k) hg
  exact he.symm.trans (congrFun (map_vecMul_cleared (I:=Fin b) (J:=Fin (b-t)) (eval p) z G).symm k)


/-- Choose a single fixed successor chart for a prescribed receiver
chart whenever their free-readout sets fit disjointly. This is done once
per owner, not per seat. -/
theorem choose_fixed_successor_frame
    (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (hsize : s+(b-s)=b) (hcap : b-s≤t) :
    ∃ S : Fin s ⊕ Fin (b-s) ≃ Fin b, ∀ j k,outPart S j≠outPart D k := by
  let C : Fin (b-s) ↪ Fin b := (Fin.castLEEmb hcap).trans (inPart D)
  obtain ⟨S,hS⟩ := packet_pivot_equiv97 hsize C
  refine ⟨S,fun j k => ?_⟩
  rw [hS]
  intro he
  have h' : D (.inl (Fin.castLEEmb hcap j))=D (.inr k) := he
  have hh := D.injective h'
  cases hh

#print axioms choose_fixed_successor_frame

#print axioms frozen_nested_vandermonde_local
#print axioms frozen_nested_column
end
end RectangularH3.SmallWide.Split172

import X2MixedSource77AugRead0450
import X2ActualNoneReceiverSource0225
import Mathlib.Data.Complex.Basic
namespace RectangularH3.X2
open Matrix Module Submodule
variable {B T Z A D U E H N VN VO VV : Type} 
 [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]
 [Fintype A] [Fintype D] [IsEmpty D] [Fintype U] [Fintype E]
local notation "F" => (B⊕T)
local notation "CN" => ((N ↪ (VV⊕VN)) × (VV⊕VN))
local notation "CO" => ((N ↪ (VV⊕VO)) × (VV⊕VO))
local notation "Slot" => CotypeOwnerSlot1444 B T Z A D U E H CN CO VV

/-- For a genuinely starless owner, the original source construction
with constant basic slope 1 and anchor 0 has D0=Dstar=identity on
the basic bank. The outgoing source rank test is thus a submatrix
of the already-invertible source, on disjoint literal labels. -/
theorem x2_none_source_77_rank0450 (e : F≃A⊕(D⊕U)⊕E)
    (hb : Fintype.card A≤Fintype.card B) :
    ∃ t : Slot→ℂ,
      let c := t .anchor
      Fintype.card A+Fintype.card (D⊕U)≤(x2MixedSource77Aug0450 t none e c).rank ∧
      Fintype.card A+Fintype.card U≤(x2MixedSource77Aug0450 t none e c).rank := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  obtain ⟨t,hS,hSlope,_,_,hAnchor⟩ := x2_actual_none_receiver_source0225
    (N:=N) (V₁:=VN) (V₂:=VO) (V₃:=VV) (H:=H) (J:=Z)
    (fun _=> (1:ℂ)) (fun _=>0) (fun _=>0) 0 e hb
  let S := x2MixedOwnerSource0338 t none e
  have hS' : S.det≠0 := hS
  let f : (D⊕U)⊕A → F := fun l=>e.symm (l.elim (fun j=>.inr (.inl j)) Sum.inl)
  have hF : Function.Injective f := by
    intro l r h
    have hh := e.symm.injective h
    rcases l with (l|l) <;> rcases r with (r|r)
    · exact congrArg Sum.inl (Sum.inl_injective (Sum.inr_injective hh))
    · exact (Sum.inr_ne_inl hh).elim
    · exact (Sum.inl_ne_inr hh).elim
    · exact congrArg Sum.inr (Sum.inl_injective hh)
  have hc (i : F) : cotypeBasicCleared1419 (fun b=>t (.slope (.inl b))) 0 i=1 := by
    rw [show (fun b : B=>t (.slope (.inl b)))=fun _=>1 from funext (fun b=>hSlope (.inl b))]
    cases i <;> simp [cotypeBasicCleared1419,cotypeBasicDelta1419]
  have hAug : x2MixedSource77Aug0450 t none e 0=S.submatrix _root_.id f := by
    ext i j
    rcases j with (d|a)
    · rfl
    · change (Matrix.diagonal (cotypeBasicCleared1419 (fun b=>t (.slope (.inl b))) 0) * cotypeBasicLift1444 (T:=T) (fun b j=>t (.w b j)) : Matrix F A ℂ) i a =
        (cotypeFullOutSource1444 _ _ _ _ _) i (e (e.symm (.inl a)))
      rw [e.apply_symm_apply,Matrix.diagonal_mul,hc,one_mul]
      rfl
  have hLin : LinearIndependent ℂ S.col := Matrix.mulVec_injective_iff.mp
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS')))
  have hL : LinearIndependent ℂ (x2MixedSource77Aug0450 t none e 0).col := by
    rw [hAug]
    exact hLin.comp f hF
  have hRank : (x2MixedSource77Aug0450 t none e 0).rank=Fintype.card ((D⊕U)⊕A) := by
    rw [Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card hL]
  refine ⟨t,?_⟩
  rw [hAnchor]
  dsimp only
  rw [hRank]
  simp only [Fintype.card_sum,Fintype.card_eq_zero,zero_add]
  omega
#print axioms x2_none_source_77_rank0450
end RectangularH3.X2

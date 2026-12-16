import PairWindows36
import PairGOpen36

/-! A paired scalar witness, including the mandatory extra label tests.
This file ends with one unconditional construction of the H direction. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open Shape (test)
open Shape.Opposite (axis eval_axis)
open Jet PairedPacking
open scoped BigOperators
variable {k l m D δ : ℕ}

def tailPos {v l : ℕ} (hv : v<l) (i : Fin v) : Fin l := ⟨l-v+i.val,by omega⟩

variable (H : PairData k l m D δ) (N : Nodes (m/l-1) l (m%l))

def scales : Batch m l → ℂ
  | .inl (i,_) => N.a i
  | .inr (.inl i) => ((N.u i)^(m%l))⁻¹
  | .inr (.inr _) => 1/2

def profiles (hv : m%l<l) : Batch m l → Fin l → ℂ
  | .inl (_,s) => axis s
  | .inr (.inl i) => wave (N.u i)
  | .inr (.inr i) => testAt (turnBy hv) (tailPos hv i)

theorem same_value {i j : Batch m l} (h : sameSlope m l i j) :
    scales N i=scales N j := by
  rcases i with ⟨i,a⟩|(i|i) <;> rcases j with ⟨j,b⟩|(j|j) <;>
    simp only [sameSlope] at h
  · exact congrArg N.a h
  all_goals first | contradiction | rfl

include H in
theorem final_cell (x : Cell k l → ℂ) (z : Fin l → ℂ) :
    test z last x=∑ i,z i*atRow x (start m l (D+2)) i := by
  have hp := H.endpoint
  let p : Fin k := ⟨start m l (D+2),by omega⟩
  change (∑ q : Cell k l,last q.1*z q.2*x q)=_
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · have hh : last p=1 := if_pos hp
    simp only [hh,one_mul,atRow,dif_pos (show start m l (D+2)<k by omega)]
    rfl
  · intro q _ hq
    have hh : last q=0 := if_neg (by intro h;apply hq;apply Fin.ext;change q.val=start m l (D+2);omega)
    simp [hh]

include H in
theorem samples_cover (e : Labels m δ ≃ Batch m l) (τ : Fin δ → Fin (m-δ))
    (hc : (m/l=1 ∧ ∀ s,∃ i : Fin (m%l), e (.inl (τ s))=.inr (.inr i) ∧ i.val+s.val+1=m%l) ∨
        (2≤m/l ∧ ∀ s,∃ i : Fin (m/l-1),∃ j : Fin l,
          e (.inl (τ s))=.inl (i,j) ∧ j.val+s.val+1=l)) :
    Covers (e ∘ twin τ) (profiles N (Nat.mod_lt m H.pos)) k m D (scales N) := by
  intro x h hx
  have hv := Nat.mod_lt m H.pos
  apply H.clear_windows N x
  · intro j hj
    refine ⟨fun i a => h j hj (.inl (i,a)),fun i => h j hj (.inr (.inl i)),?_⟩
    intro i hi
    let v : Fin (m%l) := ⟨i.val-(l-m%l),by omega⟩
    have he : tailPos hv v=i := by apply Fin.ext;unfold tailPos v;dsimp;omega
    rw [←he,←test_band]
    exact h j hj (.inr (.inr v))
  · intro ht
    have hl := H.hl
    have hd := H.hd'
    have lastTest (s : Fin δ) :
        ∑ i,profiles N hv (e (.inl (τ s))) i * atRow x (start m l (D+2)) i=0 := by
      rw [←H.final_cell]
      exact hx s
    rcases hc with ⟨_,hh⟩|⟨_,hh⟩
    · apply tail_kill (turnBy hv) _ ht
      intro i hi
      let s : Fin δ := ⟨l-1-i.val,by omega⟩
      obtain ⟨j,hj,he⟩ := hh s
      have hi' : tailPos hv j=i := by
        apply Fin.ext
        change l-m%l+j.val=i.val
        change j.val+(l-1-i.val)+1=m%l at he
        omega
      have hz := lastTest s
      rw [hj] at hz
      rw [←hi']
      exact hz
    · funext i
      by_cases hi : i.val+δ<l
      · exact ht i hi
      let s : Fin δ := ⟨l-1-i.val,by omega⟩
      obtain ⟨a,j,hj,he⟩ := hh s
      have hi' : j=i := by
        apply Fin.ext
        change j.val+(l-1-i.val)+1=l at he
        omega
      have hz := lastTest s
      rw [hj,hi'] at hz
      exact (eval_axis i _).symm.trans hz

include H in
theorem everyH :
    ∃ τ : Fin δ → Fin (m-δ), Function.Injective τ ∧ GoalH H τ (m+1+l) := by
  obtain ⟨N⟩ := nodes (m/l-1) l (m%l) H.pos
  obtain ⟨e,τ,hτ,he,hc⟩ := design H
  exact ⟨τ,hτ,exposedH _ H e τ (scales N) (fun s => same_value N (he s))
    (H.samples_cover N e τ hc)⟩

#print axioms same_value
#print axioms final_cell
#print axioms samples_cover
#print axioms everyH
end
end RectangularH3.Four.Bins.PairData

namespace RectangularH3.Four.Jet
open Bins

theorem four_of_oneG (hyp : ∀ k l m D δ : ℕ,∀ H:PairData k l m D δ,
    (k+1)*(l+1)+δ≤(D+3)*(m+1) → ∃ Q, suppliesG H Q) :
    ∀ b c, Strict 4 b c → GridSpan 4 b c (expected 4 b c) := by
  apply four_separate (fun _ _ _ _ _ H => H.everyH)
  intro k l m D δ H h τ hτ
  obtain ⟨Q,hQ⟩ := hyp k l m D δ H h
  exact oneG H τ hτ Q hQ

#print axioms four_of_oneG
end RectangularH3.Four.Jet

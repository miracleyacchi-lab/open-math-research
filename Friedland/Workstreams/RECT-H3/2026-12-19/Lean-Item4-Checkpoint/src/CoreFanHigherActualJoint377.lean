import CoreFanHigherJointFromProbe375
import CoreFanHigherIntrinsicProbe376

/-! The actual critical upper selection supports the full scalar+graph
construction. The input graph coordinates may be any intrinsic shifts
of a pivot chart, with all q+2 marked rows read simultaneously. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section

def higherMarkedIndex377 (m : ℕ) : Fin (m+2) ≃ HigherMarked365 m :=
  (finCongr (by simp [HigherMarked365,Nat.add_assoc])).trans (Fintype.equivFin _).symm

theorem higher_actual_joint377 [IsAlgClosed ℂ] {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q+1) :
    let B := b-(q+2)
    let E := deficit a b c
    let p := 2*q+1
    ∃ d, d+1=B ∧ ∃ mark : Fin (q+2) ↪ Fin p,
      ∀ (M₀ : HigherMarked365 q → Matrix (Fin E) (Fin (d+1)) ℂ)
        (P : HigherMarked365 q → Matrix (Fin (d+1)) (Fin E) ℂ)
        (Y : HigherMarked365 q → Matrix (Fin E) (Fin (d+1)) ℂ),
        (∀ j, P j*M₀ j=1) → (∀ j, P j*Y j=0) →
        ∀ (guard : MvPolynomial (ScalarGuardIndex199 mark (a-p) (Fin E) ⊕
          HigherJointIndex365 q d (Fin E)) ℂ) (x₀ : ScalarGuardIndex199 mark (a-p) (Fin E) → ℂ),
          eval (Sum.elim x₀ (fun j => Y j.1 j.2.1 j.2.2)) guard≠0 →
          ∃ x y, coreFanRealizes199 mark (higherReserveGraph369 (E:=E)
            (higherCanonicalRows355 q) (higherCanonicalPrefix355 q) (fun j => 1-M₀ j*P j) P) x y ∧
            eval (Sum.elim x y) guard≠0 := by
  obtain ⟨hqL,_,hB,hqE,hEB,hEp,_,hT,hcap,_,hExtra⟩ :=
    fan_actual_higher_shape350 s ha ha' hb hc he hq hh
  let B := b-(q+2)
  let E := deficit a b c
  let p := 2*q+1
  let T := B/(q+1)
  let d := B-1
  let D := E-q*B
  have hd : d+1=B := by dsimp [d]; omega
  have hD : D≤d+1 := by
    rw [hd]
    change E-q*B≤B
    change E≤(q+1)*B at hEB
    rw [Nat.add_mul,one_mul] at hEB
    omega
  have hDim : Fintype.card (Fin E)=q*(d+1)+D := by
    rw [Fintype.card_fin,hd]
    change E=q*B+(E-q*B)
    change q*B<E at hqE
    omega
  let e := higherCanonicalRows355 q
  let u := higherCanonicalPrefix355 q
  let w := higherMarkedIndex377 q
  have hqPos : 0<q := by omega
  let mark := higherMark369 hqPos e w
  obtain ⟨extra⟩ := hExtra mark
  refine ⟨d,hd,mark,fun M₀ P Y hP hY guard x₀ hg => ?_⟩
  let R := fun j => 1-M₀ j*P j
  let M₁ := fun j => M₀ j+Y j
  have hProbe (j) := higherIntrinsicProbe376 (M₀ j) (P j) (Y j) (hP j) (hY j)
  have hz : higherAllMarkedGraph365 R P M₁ = fun j => Y j.1 j.2.1 j.2.2 := by
    funext j
    exact congrFun (congrFun (hProbe j.1).2 j.2.1) j.2.2
  exact higherJointFromProbe375 (T:=T) hqPos hD e u w hDim (Fintype.card_fin _)
    (by rw [hd]; exact hEp) R P M₁ (fun j => (hProbe j).1)
    hT (by rw [hd]; exact hcap) extra guard x₀ (by rw [hz]; exact hg)

#print axioms higher_actual_joint377
end
end RectangularH3.FortyEight.SmallWide

import FAV24CyclicKernel2039
import PartAxisMono2039
import PacketQuotient

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P : Type*} [Fintype Q] [Fintype P]

/-- Correct the physical divided-column base term using real third-factor
arms of the next owner, with no correction at any other physical mark. -/
def cancelCoeff2039 (e : P → Fin r) (G : Matrix (Fin r) P ℂ)
    (z : Fin r → Fin c → ℂ) : Matrix (ArmIndex a b c r) P ℂ := fun f p =>
  match f.2 with
  | .inr (.inr k) => -G f.1 p * z (e p) k
  | _ => 0

omit [Fintype P] in
/-- Exact actual kernel cancellation for §7.77. The nonzero W entries
belong to one actual evaluation mark; the G coefficients use its actual
next owner's third arms; their y-combinations agree before quotienting. -/
theorem cyclicCancelOfOwner2039 (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (l u : Q → Fin r) (same : ∀ q, owner (l q)=owner (u q))
    (s : Fin r → ℂ) (v : Fin r → Fin a → ℂ)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (e : P → Fin r) (W : Matrix Q P ℂ) (G : Matrix (Fin r) P ℂ)
    (eval : ∀ q p, W q p≠0 → u q=e p)
    (ownerG : ∀ t p, G t p≠0 → owner t=next (owner (e p)))
    (mass : ∀ p j, (∑ q, W q p*y (l q) j) = ∑ t,G t p*y t j) :
    baseTangentFA2039 owner next s v y z * cancelCoeff2039 (a:=a) (b:=b) e G z +
      div0 owner next l u y z * W = 0 := by
  classical
  ext p j
  rcases p with ⟨i,g,k⟩
  let h : ℂ := if i=next (owner (e j)) then 1 else 0
  have dEq : (div0 owner next l u y z * W) (i,g,k) j =
      h*(∑ q,W q j*y (l q) g)*z (e j) k := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ q,h*(W q j*y (l q) g)*z (e j) k := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases zero : W q j=0
        · simp [zero]
        have hu := eval q j zero
        have ho := (same q).trans (congrArg owner hu)
        by_cases yes : i=next (owner (e j))
        · simp [div0,h,yes,ho,hu]
          ring
        · simp [div0,h,yes,ho]
      _ = _ := by rw [←Finset.sum_mul,←Finset.mul_sum]
  have tEq : (baseTangentFA2039 owner next s v y z * cancelCoeff2039 (a:=a) (b:=b) e G z) (i,g,k) j =
      -(h*(∑ t,G t j*y t g)*z (e j) k) := by
    unfold baseTangentFA2039
    change (tangentMatrix (chartX owner next s v 0 0) y z).mulVec
      (fun p => cancelCoeff2039 (a:=a) (b:=b) e G z p j) (i,g,k) = _
    rw [tangentMatrix_action]
    calc
      _ = ∑ t, -(h*(G t j*y t g)*z (e j) k) := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases zero : G t j=0
        · simp [cancelCoeff2039,zero]
        have ho := ownerG t j zero
        by_cases yes : i=next (owner (e j))
        · simp [cancelCoeff2039,chartX,h,yes,ho]
          ring
        · simp [cancelCoeff2039,chartX,h,yes,ho]
      _ = _ := by rw [Finset.sum_neg_distrib,←Finset.sum_mul,←Finset.mul_sum]
  change _ + _ = (0:ℂ)
  rw [tEq,dEq,mass,neg_add_cancel]

omit [Fintype P] in
/-- Consume the actual successor quotient kernel, not an independent
abstract subspace. The exact old quotient lemma supplies coefficients of
true next-owner marks; zero extension preserves their physical support. -/
theorem exists_cyclicCancelOfQuotient2039 (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (l u : Q → Fin r) (same : ∀ q, owner (l q)=owner (u q))
    (s : Fin r → ℂ) (v : Fin r → Fin a → ℂ)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (e : P → Fin r) (W : Matrix Q P ℂ)
    (eval : ∀ q p, W q p≠0 → u q=e p)
    (n : P → ℕ) (mark : ∀ p, Fin (n p) ↪ Fin r)
    (ownerMark : ∀ p t, owner (mark p t)=next (owner (e p)))
    (F : ∀ p, Matrix (Fin b) (Fin (b-n p)) ℂ)
    (quot : ∀ p, Packet.QuotientSplit (fun t j=>y (mark p t) j) (F p))
    (kill : ∀ p, Matrix.vecMul (fun j=>∑ q,W q p*y (l q) j) (F p)=0) :
    ∃ B : Matrix (ArmIndex a b c r) P ℂ,
      baseTangentFA2039 owner next s v y z * B + div0 owner next l u y z * W = 0 := by
  classical
  choose γ hγ using fun p => ((quot p).exact _).mp (kill p)
  let G : Matrix (Fin r) P ℂ := fun t p=>Function.extend (mark p) (γ p) (fun _=>0) t
  have support (t : Fin r) (p : P) (ht : G t p≠0) : owner t=next (owner (e p)) := by
    by_cases h : t∈Set.range (mark p)
    · obtain ⟨j,rfl⟩ := h
      exact ownerMark p j
    · exact False.elim (ht (Function.extend_apply' _ _ _ h))
  have eq (p : P) (j : Fin b) : (∑ q,W q p*y (l q) j) = ∑ t,G t p*y t j := by
    have v := congrFun (hγ p) j
    change (∑ t:Fin (n p),γ p t*y (mark p t) j) = _ at v
    rw [←v]
    symm
    simpa [G,mul_comm] using FACombo.sumExtendMul2039 (mark p) (fun t=>y t j) (γ p)
  exact ⟨cancelCoeff2039 (a:=a) (b:=b) e G z,
    cyclicCancelOfOwner2039 owner next l u same s v y z e W G eval support eq⟩

#print axioms cyclicCancelOfOwner2039
#print axioms exists_cyclicCancelOfQuotient2039
end
end RectangularH3.FA2039S

import CoreFanHigherJointOriginal367
import CoreFanHigherReserve354
import CoreFanReindex262

/-! A joint scalar+graph guard at any direct-sum candidate transfers to
one genuine HIGHER record. First hold the candidate's scalar values
constant while moving its endpoint, then fill the scalar reserve on
that very quotient and its literal rank-one kernel basis. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
open scoped BigOperators
noncomputable section

theorem higherMarked_injective369 {m : ℕ} (hm : 0<m) :
    Function.Injective (higherMarkedRow365 (m:=m)) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some i =>
      rcases m with _|m
      · omega
      · change none = some (higherOldRow214 i m) at h
        cases h
  | some i =>
    cases y with
    | none =>
      rcases m with _|m
      · omega
      · change some (higherOldRow214 i m) = none at h
        cases h
    | some j =>
      exact congrArg some (higherOldRow_injective352 m h)

def higherMark369 {m p : ℕ} (hm : 0<m) (e : HigherUpperRows354 m ≃ Fin p)
    (v : Fin (m+2) ≃ HigherMarked365 m) : Fin (m+2) ↪ Fin p :=
  v.toEmbedding.trans ((⟨higherMarkedRow365, higherMarked_injective369 hm⟩ :
    HigherMarked365 m ↪ HigherUpperRows354 m).trans e.toEmbedding)

theorem higherCoreWitness369 {m d p E : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (e : HigherUpperRows354 m ≃ Fin p) (u : Fin (m+1) ≃ Option (Fin m))
    (f : (HigherUpperRows354 m → HigherV216 ℂ d) →ₗ[ℂ] (Q→ℂ))
    (hf : HigherAllProducts213 f) (hQ : Fintype.card Q=E)
    (hs : Function.Surjective (fun v : Option (Fin m) → HigherV216 ℂ d =>
      ∑ i, f (Pi.single (higherOldRow214 i m) (v i)))) :
    ∃ W : CoreFanBaseWitness199 (B:=d+1) (E:=E) Q (higherUpperCore354 e u),
      W.M = higherRowsMatrix351 e f := by
  let k := (higherPrefixEmbedding352 (m:=m) (N:=m)).trans e.toEmbedding
  let V := Fin (d+1)
  let M : Matrix Q (Option (Fin m) × V) ℂ :=
    Matrix.of (fun q ij => higherRowsMatrix351 e f (k ij.1) q ij.2)
  have hM : Function.Surjective M.mulVec := by
    intro y
    obtain ⟨v,hv⟩ := hs y
    refine ⟨fun j => v j.1 j.2,?_⟩
    funext t
    change (∑ j : Option (Fin m) × V, higherRowsMatrix351 e f (k j.1) t j.2 * v j.1 j.2)=y t
    rw [Fintype.sum_prod_type]
    change (∑ i : Option (Fin m), (higherRowsMatrix351 e f (k i)).mulVecLin (v i) t)=y t
    simp only [higherRowsMatrix_row351]
    have he (i : Option (Fin m)) : e.symm (k i)=higherOldRow214 i m := by
      change e.symm (e (higherOldRow214 i m))=_
      exact e.symm_apply_apply _
    simpa only [he,Finset.sum_apply] using congrFun hv t
  exact higherRows_witness351 e f hf hQ (higherUpperCore354 e u)
    (fan_reindex_surj262 M (Equiv.refl Q) (Equiv.prodCongr u (Equiv.refl V)) hM)

def higherReserveGraph369 {m d p E : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (e : HigherUpperRows354 m ≃ Fin p) (u : Fin (m+1) ≃ Option (Fin m))
    (R : HigherMarked365 m → Matrix Q Q ℂ) (P : HigherMarked365 m → Matrix (Fin (d+1)) Q ℂ)
    (W : CoreFanBaseWitness199 (B:=d+1) (E:=E) Q (higherUpperCore354 e u))
    (y : HigherJointIndex365 m d Q → ℂ) : Prop :=
  let M (j : HigherMarked365 m) := W.M (e (higherMarkedRow365 j))
  (∀ j, (P j * M j).det≠0) ∧ y=higherAllMarkedGraph365 R P M

theorem higherJointReserve369 [IsAlgClosed ℂ] {m d D p E s T : ℕ} {Q : Type}
    [Fintype Q] [DecidableEq Q] (hm : 0<m)
    (e : HigherUpperRows354 m ≃ Fin p) (u : Fin (m+1) ≃ Option (Fin m))
    (w : Fin (m+2) ≃ HigherMarked365 m)
    (A : (Fin m → HigherV216 ℂ d) →ₗ[ℂ] (Q→ℂ))
    (B C₀ : HigherV216 ℂ d →ₗ[ℂ] (Q→ℂ))
    (hDim : Fintype.card Q=m*(d+1)+D) (hQ : Fintype.card Q=E) (hE : E≤p*(d+1))
    (ha : Function.Injective A)
    (hb : Function.Surjective (fun z : (Fin m → HigherV216 ℂ d) × HigherV216 ℂ d =>
      A z.1+B z.2))
    (hc : Function.Surjective (fun z : (Fin m → HigherV216 ℂ d) × HigherV216 ℂ d =>
      A z.1+C₀ z.2))
    (ht : ∀ (i : Fin m) (x : Fin m → HigherV216 ℂ d) (v : HigherV216 ℂ d),
      x i=0 → A x+B v=0 → v=0)
    (R : HigherMarked365 m → Matrix Q Q ℂ) (P : HigherMarked365 m → Matrix (Fin (d+1)) Q ℂ)
    (hp : ∀ j, (P j * LinearMap.toMatrix' (higherOriginalCandidate367 A B C₀ j)).det≠0)
    (hT : m+2≤T) (cap : T*(m+1)≤d+1)
    (extra : ReserveCell192 (higherMark369 hm e w) ↪ Fin s × Fin (T-(m+2)))
    (guard : MvPolynomial (ScalarGuardIndex199 (higherMark369 hm e w) s Q ⊕ HigherJointIndex365 m d Q) ℂ)
    (x₀ : ScalarGuardIndex199 (higherMark369 hm e w) s Q → ℂ)
    (hg : eval (Sum.elim x₀ (higherAllMarkedGraph365 R P (fun j => LinearMap.toMatrix'
      (higherOriginalCandidate367 A B C₀ j)))) guard≠0) :
    ∃ x y, coreFanRealizes199 (higherMark369 hm e w) (higherReserveGraph369 (E:=E) e u R P) x y ∧
      eval (Sum.elim x y) guard≠0 := by
  let swapped := rename (Sum.swap : (_ ⊕ _) → (_ ⊕ _)) guard
  let G := scalarSpecialize198 x₀ swapped
  have hG (y : HigherJointIndex365 m d Q → ℂ) : eval y G=eval (Sum.elim x₀ y) guard := by
    rw [show G = scalarSpecialize198 x₀ swapped from rfl,eval_scalarSpecialize198]
    change eval (Sum.elim y x₀) (rename Sum.swap guard) = _
    have h : Sum.elim y x₀ ∘ Sum.swap = Sum.elim x₀ y := by
      funext j
      cases j <;> rfl
    rw [eval_rename,h]
  obtain ⟨f,hf,hs,hpf,_,hGf⟩ := higherJointOriginal367 A B C₀ hDim ha hb hc ht R P G hp
    (by rw [hG]; exact hg)
  obtain ⟨W,hW⟩ := higherCoreWitness369 e u f hf hQ hs
  let y := higherAllMarkedGraph365 R P (fun j => W.M (e (higherMarkedRow365 j)))
  have hw (j : HigherMarked365 m) : W.M (e (higherMarkedRow365 j)) =
      LinearMap.toMatrix' (higherPhysicalRow365 f (higherMarkedRow365 j)) := by
    rw [hW]
    unfold higherRowsMatrix351 higherPhysicalRow365
    rw [e.symm_apply_apply]
  have hy : y = higherAllMarkedGraph365 R P
      (fun j => LinearMap.toMatrix' (higherPhysicalRow365 f (higherMarkedRow365 j))) := by
    funext j
    rcases j with ⟨i,a,b⟩
    change higherChartRead359 (R i) (P i) (W.M (e (higherMarkedRow365 i))) a b =
      higherChartRead359 (R i) (P i) (LinearMap.toMatrix' (higherPhysicalRow365 f
        (higherMarkedRow365 i))) a b
    rw [hw]
  have hGuard : scalarSpecialize198 y guard ≠ 0 := by
    intro hz
    apply hGf
    rw [←hy,hG,←eval_scalarSpecialize198,hz,map_zero]
  obtain ⟨S,L,J,hJ,vx,vy,hEval,hMarks,hInd,hKer⟩ := coreFan_literal_record199
    (higherMark369 hm e w) hT cap extra W.M (higherUpperCore354 e u) W.selectedOnto
    (scalarSpecialize198 y guard) hGuard W.oldX W.oldY W.independent W.annihilated
    (Fintype.card_fin _) hQ hE
  refine ⟨literalScalarValue199 L,y,⟨W,⟨?_,rfl⟩,S,L,J,hJ,vx,vy,rfl,hMarks,hInd,hKer⟩,?_⟩
  · intro i
    change (P i * W.M (e (higherMarkedRow365 i))).det≠0
    rw [hw]
    exact hpf i
  · exact (eval_scalarSpecialize198 (literalScalarValue199 L) y guard) ▸ hEval

#print axioms higherJointReserve369
end
end RectangularH3.FortyEight.SmallWide

import BraidNearFrame
import BraidValidity

open Matrix RectangularH3.Packet RectangularH3.SmallWide.Split153
open BraidNearFrameAudit BraidNearAudit BraidConcreteAudit

namespace BraidNearRealizeAudit
noncomputable section

/-- The same donor columns simultaneously supply the successor kernel
and the receiving-slot rank. No matrix rank is an input. -/
theorem realize_near_middle {m b s k d : ℕ}
    (U : Matrix (Fin s) (Fin b) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (hu : Function.Surjective U.mulVec) (hq : farRank (U*Q)) (hs : k≤s)
    (hm : m≤b) (hDim : m=(b-s)+d) (hCap : d+1≤k)
    (keep : Fin m → Bool) (i : Fin m) (core : Fin d ↪ Fin m)
    (hkeep : ∀ j, keep (core j)=true) (hi : keep i=false) :
    ∃ (F : Matrix (Fin b) (Fin (b-s)) ℂ) (Y : Matrix (Fin m) (Fin b) ℂ)
      (W : Matrix (Fin d) (Fin m) ℂ),
      QuotientSplit U F ∧ Spark (Y*F) ∧ W*(Y*F)=0 ∧
      Function.Surjective ((nearFrame keep i W)*(Y*Q)).mulVec := by
  classical
  let weights (Z : Matrix (Fin m) (Fin (b-s)) ℂ) : Matrix (Fin d) (Fin m) ℂ :=
    if h : Spark Z then Classical.choose (kernel_frame_on_core Z h hDim core) else 0
  have weights_ok (Z : Matrix (Fin m) (Fin (b-s)) ℂ) (h : Spark Z) :
      weights Z*Z=0 ∧ ∀ i j, weights Z i (core j) = if i=j then 1 else 0 := by
    simpa only [weights,dif_pos h] using Classical.choose_spec (kernel_frame_on_core Z h hDim core)
  let X : Unit → Matrix (Fin 0) (Fin k) ℂ := fun _ => 0
  let A := fun Z (_ : Unit) => nearFrame keep i (weights Z)
  have hX : ∀ u, Function.Surjective (X u).mulVec := by
    intro u v
    exact ⟨0,funext fun x => Fin.elim0 x⟩
  have hA : ∀ Z, Spark Z → ∀ u, Function.Surjective (A Z u).mulVec := by
    intro Z h u
    exact near_frame_surj keep i core hkeep hi _ (weights_ok Z h).2
  obtain ⟨F,Y,hF,hSpark,_,_,hSlot⟩ :=
    active_step X A hX hA (fun _ => by simpa using hCap) hm U Q hu hq hs
  refine ⟨F,Y,weights (Y*F),hF,hSpark,(weights_ok _ hSpark).1,?_⟩
  intro v
  obtain ⟨x,hx⟩ := hSlot () (Sum.elim Fin.elim0 v)
  refine ⟨x,funext fun j => ?_⟩
  have hz := congrFun hx (Sum.inr j)
  rw [stackRows_mulVec] at hz
  exact hz

/-- Every row in the same realized middle frame is a genuine ambient
BRAID row. The ordinary row is exact original tangent membership. -/
theorem actual_near_rows {a b c r m s d : ℕ}
    (P : Fin r → Kind a) (A B : ListOf r a) (k₀ : Fin a)
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (center : Fin r → ℂ) (j : Fin m → Fin r) (u : Fin s → Fin r) (v : Fin m)
    (ho : ∀ l, x (j l)=x (j v)) (hf : ∀ l, f (j l)=f (j v))
    (hc : ∀ l, center (j l)=center (j v)) (hu : ∀ l, x (u l)=f (j v))
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (q : QuotientSplit (labels y u) F)
    (W : Matrix (Fin d) (Fin m) ℂ) (hw : W*(labels y j*F)=0)
    (he : P (j v)=.near)
    (hA : ∀ l, A (j l)=A (j v)) (hB : ∀ l, B (j l)=B (j v))
    (hl : ∀ l, j l≠j v → nearKindLegal (P (j l))) :
    ∀ t : Fin (d+1),
      box (B (j v)) ((nearFrame (fun l => nearKeep (P (j l))) v W * labels y j) t) (z (j v)) ∈
        splitActual x y z f center (braidSlope P k₀) (braidVelocity P A B) := by
  classical
  intro t
  refine Fin.lastCases ?_ (fun i => ?_) t
  · let s₀ : Fin r → ℂ := fun _ => 0
    let p₀ : Plan Unit x f s₀ := ⟨fun _ => j v,fun _ => j v,fun _ => rfl,fun _ => rfl,fun _ => Or.inl rfl⟩
    have hFront : front x y z f s₀ p₀ ≤
        splitActual x y z f center (braidSlope P k₀) (braidVelocity P A B) :=
      front_splitActual x y z f center _ _ s₀ p₀
        (Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ _ => Or.inl rfl)
    have hOrd : (nearFrame (fun l => nearKeep (P (j l))) v W * labels y j) (Fin.last d) = y (j v) := by
      funext u₀
      simp [nearFrame,labels,Matrix.mul_apply,ite_mul]
    rw [hOrd]
    have hBase : tangentRows x y z ≤ front x y z f s₀ p₀ := le_sup_left
    exact hFront (hBase (first_mem x y z (j v) (B (j v))))
  · have hw' : vecMul (W i) (labels y j*F)=0 := by
      funext l
      have hh := congrFun (congrFun hw i) l
      simpa only [Matrix.mul_apply_eq_vecMul,Matrix.zero_apply,Pi.zero_apply] using hh
    have hr : (nearFrame (fun l => nearKeep (P (j l))) v W * labels y j) i.castSucc =
        ∑ l, if nearKeep (P (j l)) then W i l • y (j l) else 0 := by
      funext p
      simp [nearFrame,labels,Matrix.mul_apply,ite_mul,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : nearKeep (P (j l))=true
      · simp only [h,if_true,Pi.smul_apply,smul_eq_mul]
      · simp [h]
    rw [hr]
    exact scheduled_original_near P A B k₀ x y z f center (j v) j u ho hf hc hu F q (W i) hw' he hA hB hl

#print axioms realize_near_middle
#print axioms actual_near_rows
end
end BraidNearRealizeAudit

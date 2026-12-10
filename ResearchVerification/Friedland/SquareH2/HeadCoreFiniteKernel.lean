import ResearchVerification.Friedland.SquareH2.RectangularReplay1009
import ResearchVerification.Friedland.SquareH2.ModularKernelLift

/-! The head/core decomposition is a literal partition of the
coordinates of one original integer matrix, not a rank assumption. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCoreFiniteKernel

open Matrix
open scoped BigOperators
abbrev F := ZMod 1009

abbrev Coord (h b c p w : ℕ) :=
  Fin c ⊕ ((Fin h × Fin b) ⊕ (Fin p × Fin w))

def headCol {h b c p w : ℕ} (i : Fin h) (j : Fin (b+c)) : Coord h b c p w :=
  match (finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).symm j with
  | .inl k => .inr (.inl (i,k))
  | .inr k => .inl k

theorem headCol_injective {h b c p w : ℕ} (i : Fin h) :
    Function.Injective (headCol (b:=b) (c:=c) (p:=p) (w:=w) i) := by
  intro j k H
  let e : Fin b ⊕ Fin c ≃ Fin (b+c) := finSumFinEquiv
  apply e.symm.injective
  change (match e.symm j with
    | .inl u => (Sum.inr (Sum.inl (i,u)) : Coord h b c p w)
    | .inr u => Sum.inl u) =
    (match e.symm k with
    | .inl u => Sum.inr (Sum.inl (i,u))
    | .inr u => Sum.inl u) at H
  cases hj : e.symm j <;> cases hk : e.symm k <;> simp_all

theorem restricted_row_zero {K Q D U : Type} [Field K] [Fintype Q] [DecidableEq Q]
    [Fintype U] (A : Matrix D Q K) (e : U → Q) (he : Function.Injective e)
    (d : D) (v : Q → K) (hv : A.mulVec v d=0)
    (hs : ∀ q,q ∉ Set.range e → A d q*v q=0) :
    ∑ j,A d (e j)*v (e j)=0 := by
  classical
  let w : Q → K := fun q => ∑ j : U,if e j=q then v (e j) else 0
  have hprod (q : Q) : A d q*w q=A d q*v q := by
    by_cases hq : q ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hq
      simp [w,he.eq_iff]
    · have hw : w q=0 := by
        apply Finset.sum_eq_zero
        intro j _
        exact if_neg (fun hj => hq ⟨j,hj⟩)
      rw [hw,mul_zero,hs q hq]
  calc
    _ = A.mulVec w d := (TensorBorderGlue.mulVec_column_extension A e
      (fun j => v (e j)) d).symm
    _ = A.mulVec v d := by
      unfold Matrix.mulVec dotProduct
      exact Finset.sum_congr rfl (fun q _ => hprod q)
    _ = 0 := hv

variable {h b c p w l s t : ℕ} {D : Type}

def coreMatrix (A : Matrix D (Coord h b c p w) ℤ) (rows : Fin s → D) :
    Matrix (Fin s) (Fin c) ℤ := fun i j => A (rows i) (.inl j)

def localMatrix (A : Matrix D (Coord h b c p w) ℤ) (rows : Fin h → Fin l → D)
    (i : Fin h) : Matrix (Fin l) (Fin (b+c)) ℤ :=
  fun u j => A (rows i u) (headCol i j)

def crossMatrix (A : Matrix D (Coord h b c p w) ℤ) (rows : Fin p → Fin t → D)
    (i : Fin p) : Matrix (Fin t) (Fin w) ℤ :=
  fun u j => A (rows i u) (.inr (.inr (i,j)))

def modM {I J : Type} (A : Matrix I J ℤ) : Matrix I J F :=
  A.map (Int.castRingHom F)

def localVec (v : Fin c → F) (z : Fin b → F) : Fin (b+c) → F :=
  fun j => Sum.elim z v ((finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).symm j)

/-- After actual local elimination, the final core system and every
cross sector suffice. The support hypotheses refer to the actual
matrix entries, and are independent of the row-reduction method. -/
theorem global_zero (A : Matrix D (Coord h b c p w) ℤ)
    (cr : Fin s → D) (lr : Fin h → Fin l → D) (xr : Fin p → Fin t → D)
    (hcr : ∀ i q,modM A (cr i) (.inr q)=0)
    (hlb : ∀ i u j k,j≠i → modM A (lr i u) (.inr (.inl (j,k)))=0)
    (hlx : ∀ i u j k,modM A (lr i u) (.inr (.inr (j,k)))=0)
    (hxx : ∀ i u j k,j≠i → modM A (xr i u) (.inr (.inr (j,k)))=0)
    (hlocal : ∀ (v : Fin c → F) (z : Fin h → Fin b → F),
      (modM (coreMatrix A cr)).mulVec v=0 →
      (∀ i,(modM (localMatrix A lr i)).mulVec (localVec v (z i))=0) →
      v=0 ∧ ∀ i,z i=0)
    (hcross : ∀ i (v : Fin w → F),(modM (crossMatrix A xr i)).mulVec v=0 → v=0)
    (f : Coord h b c p w → F) (hf : (modM A).mulVec f=0) : f=0 := by
  classical
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  let v : Fin c → F := fun j => f (.inl j)
  let z : Fin h → Fin b → F := fun i j => f (.inr (.inl (i,j)))
  have hc : (modM (coreMatrix A cr)).mulVec v=0 := by
    funext u
    apply restricted_row_zero (modM A) Sum.inl Sum.inl_injective (cr u) f
      (congrFun hf (cr u))
    intro j hj
    cases j with
    | inl j => exact False.elim (hj ⟨j,rfl⟩)
    | inr j => rw [hcr u j,zero_mul]
  have hl (i : Fin h) : (modM (localMatrix A lr i)).mulVec (localVec v (z i))=0 := by
    funext u
    have H := restricted_row_zero (modM A) (headCol i) (headCol_injective i)
      (lr i u) f (congrFun hf (lr i u)) (by
        intro j hj
        cases j with
        | inl k =>
          exact False.elim (hj ⟨finSumFinEquiv (.inr k),by simp [headCol]⟩)
        | inr j =>
          rcases j with ⟨j,k⟩|⟨j,k⟩
          · by_cases e : j=i
            · subst j
              exact False.elim (hj ⟨finSumFinEquiv (.inl k),by simp [headCol]⟩)
            · rw [hlb i u j k e,zero_mul]
          · rw [hlx i u j k,zero_mul])
    have he (j : Fin (b+c)) : f (headCol i j)=localVec v (z i) j := by
      unfold headCol localVec
      rcases hcase : (finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).symm j with u|u <;>
        simp [hcase,v,z]
    simpa only [he,Matrix.mulVec,dotProduct,Pi.zero_apply,modM,localMatrix,Matrix.map_apply] using H
  obtain ⟨hv,hz⟩ := hlocal v z hc hl
  have hx (i : Fin p) : (fun j : Fin w => f (.inr (.inr (i,j))))=0 := by
    apply hcross i
    funext u
    apply restricted_row_zero (modM A) (fun j : Fin w => .inr (.inr (i,j)))
      (by intro j k H; simpa using H) (xr i u) f (congrFun hf (xr i u))
    intro j hj
    cases j with
    | inl j =>
      have H := congrFun hv j
      change f (.inl j)=0 at H
      rw [H,mul_zero]
    | inr j =>
      rcases j with ⟨j,k⟩|⟨j,k⟩
      · have H := congrFun (hz j) k
        change f (.inr (.inl (j,k)))=0 at H
        rw [H,mul_zero]
      · by_cases e : j=i
        · subst j
          exact False.elim (hj ⟨k,rfl⟩)
        · rw [hxx i u j k e,zero_mul]
  funext j
  rcases j with j|⟨j,k⟩|⟨j,k⟩
  · exact congrFun hv j
  · exact congrFun (hz j) k
  · exact congrFun (hx j) k

/-- Split a local row at the exact boundary/core coordinate cut. -/
theorem split_row (M : Matrix (Fin l) (Fin (b+c)) F)
    (v : Fin c → F) (z : Fin b → F) (i : Fin l) :
    M.mulVec (localVec v z) i=
      (∑ j : Fin b,M i (finSumFinEquiv (.inl j))*z j)+
      (∑ j : Fin c,M i (finSumFinEquiv (.inr j))*v j) := by
  let e : Fin b ⊕ Fin c ≃ Fin (b+c) := finSumFinEquiv
  unfold Matrix.mulVec dotProduct
  rw [← e.sum_comp (fun j => M i j*localVec v z j)]
  simp [Fintype.sum_sum_type,localVec,e]

abbrev Tab (l b c : ℕ) := RectangularReplay1009.Table l (b+c)

def reduced (A : Matrix (Fin l) (Fin (b+c)) ℤ)
    (tr : List (Fin l × Fin (b+c))) : Tab l b c :=
  RectangularReplay1009.replay (RectangularReplay1009.ofMatrix A) tr

def borderMinor (E : Tab l b c) (rb : Fin b → Fin l) : Matrix (Fin b) (Fin b) ℤ :=
  fun i j => RectangularReplay1009.entry E (rb i) (finSumFinEquiv (.inl j))

def residual (E : Tab l b c) (rr : Fin t → Fin l) : Matrix (Fin t) (Fin c) ℤ :=
  fun i j => RectangularReplay1009.entry E (rr i) (finSumFinEquiv (.inr j))

def stackMinor (C : Matrix (Fin s) (Fin c) ℤ) (E : Fin h → Tab l b c)
    (rr : Fin t → Fin l) (choose : Fin c → Fin s ⊕ (Fin h × Fin t)) :
    Matrix (Fin c) (Fin c) ℤ :=
  fun i j => match choose i with
    | .inl u => C u j
    | .inr (u,v) => residual (E u) rr v j

theorem check_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (tr : List (Fin n × Fin n))
    (hc : CompactElimination1009.check (CompactElimination1009.ofMatrix A) tr=true) :
    IsUnit (modM A) := by
  have H := CompactElimination1009.check_unit (CompactElimination1009.ofMatrix A) tr hc
  rw [CompactElimination1009.asMod_ofMatrix] at H
  exact H

/-- The certificate uses each head replay once conceptually, and then
checks only its border and the one shared residual core stack. -/
theorem local_zero (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) ℤ)
    (tr : Fin h → List (Fin l × Fin (b+c)))
    (rb : Fin b → Fin l) (rr : Fin t → Fin l)
    (choose : Fin c → Fin s ⊕ (Fin h × Fin t))
    (hz : ∀ i u j,RectangularReplay1009.entry (reduced (A i) (tr i)) (rr u)
      (finSumFinEquiv (.inl j)) % 1009=0)
    (hb : ∀ i,IsUnit (modM (borderMinor (reduced (A i) (tr i)) rb)))
    (hs : IsUnit (modM (stackMinor C (fun i => reduced (A i) (tr i)) rr choose)))
    (v : Fin c → F) (z : Fin h → Fin b → F)
    (hc : (modM C).mulVec v=0)
    (ha : ∀ i,(modM (A i)).mulVec (localVec v (z i))=0) :
    v=0 ∧ ∀ i,z i=0 := by
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  let E := fun i => reduced (A i) (tr i)
  have he (i : Fin h) : (RectangularReplay1009.asMod (E i)).mulVec (localVec v (z i))=0 := by
    apply RectangularReplay1009.replay_kernel
    rw [RectangularReplay1009.asMod_ofMatrix]
    exact ha i
  have hres (i : Fin h) (u : Fin t) : (modM (residual (E i) rr)).mulVec v u=0 := by
    have H := congrFun (he i) (rr u)
    rw [split_row] at H
    have H0 : (∑ j : Fin b,RectangularReplay1009.asMod (E i) (rr u)
        (finSumFinEquiv (.inl j))*z i j)=0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hh := hz i u j
      have hcast := congrArg (Int.castRingHom F) hh
      have hval : RectangularReplay1009.asMod (E i) (rr u)
          (finSumFinEquiv (.inl j))=0 := by
        change (RectangularReplay1009.entry (E i) (rr u)
          (finSumFinEquiv (.inl j)) : F)=0
        change ((RectangularReplay1009.entry (E i) (rr u)
          (finSumFinEquiv (.inl j)) % 1009 : ℤ) : F)=((0:ℤ):F) at hcast
        rw [ZMod.intCast_mod,Int.cast_zero] at hcast
        exact hcast
      rw [hval,zero_mul]
    rw [H0,zero_add] at H
    exact H
  have hstack : (modM (stackMinor C E rr choose)).mulVec v=0 := by
    funext i
    cases H : choose i with
    | inl u =>
      simpa [modM,stackMinor,Matrix.mulVec,dotProduct,H] using congrFun hc u
    | inr u =>
      rcases u with ⟨j,k⟩
      simpa [modM,stackMinor,Matrix.mulVec,dotProduct,H] using hres j k
  have hv : v=0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hs
    rw [hstack,Matrix.mulVec_zero]
  refine ⟨hv,?_⟩
  intro i
  apply Matrix.mulVec_injective_iff_isUnit.mpr (hb i)
  rw [Matrix.mulVec_zero]
  funext j
  have H := congrFun (he i) (rb j)
  rw [split_row,hv] at H
  simpa [modM,borderMinor,Matrix.mulVec,dotProduct,RectangularReplay1009.asMod,E] using H

#print axioms global_zero
#print axioms local_zero

end ResearchVerification.Friedland.SquareH2.HeadCoreFiniteKernel

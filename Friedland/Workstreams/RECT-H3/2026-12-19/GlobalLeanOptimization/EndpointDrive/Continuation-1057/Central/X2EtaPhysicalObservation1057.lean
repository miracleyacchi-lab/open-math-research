import X2EtaSameNativeFrame1034
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.LinearMap.End

namespace RectangularH3.X2
variable {K : Type*} [Field K] {q k v w : ℕ}

abbrev NearEtaObs1057 (q : ℕ) (len : Fin (q+1) → ℕ) :=
  Unit ⊕ ((Σ j, Fin (len j)) ⊕ (Fin q ⊕ Unit))

/-- One literal list of Eq. (72) rows, with positive steps indexed from
one and the same chronological endpoints on both sides of every join. -/
noncomputable def nearEtaPhysicalRows1057 (len : Fin (q+1) → ℕ)
    (D : NearState0945 K k v w →ₗ[K] NearState0945 K k v w)
    (N C : NearState0945 K k v w →ₗ[K] (Fin v → K)) :
    (Fin (q+1) → NearState0945 K k v w) →ₗ[K] (NearEtaObs1057 q len → Fin v → K) :=
  LinearMap.pi fun r => match r with
  | .inl _ => N.comp (LinearMap.proj 0)
  | .inr (.inl ⟨j,t⟩) => (N.comp (D ^ (t.val+1))).comp (LinearMap.proj j)
  | .inr (.inr (.inl j)) => N.comp (LinearMap.proj j.succ) -
      (C.comp (D ^ len j.castSucc)).comp (LinearMap.proj j.castSucc)
  | .inr (.inr (.inr _)) => (C.comp (D ^ len (Fin.last q))).comp (LinearMap.proj (Fin.last q))

theorem near_eta_rows_zero1057 (len : Fin (q+1) → ℕ)
    (D : NearState0945 K k v w →ₗ[K] NearState0945 K k v w)
    (N C : NearState0945 K k v w →ₗ[K] (Fin v → K))
    (S : Fin (q+1) → NearState0945 K k v w) :
    nearEtaPhysicalRows1057 len D N C S = 0 ↔
      N (S 0) = 0 ∧
      (∀ j t, 0<t → t≤len j → N ((D : NearState0945 K k v w → _)^[t] (S j)) = 0) ∧
      (∀ j : Fin q, N (S j.succ) = C ((D : NearState0945 K k v w → _)^[len j.castSucc] (S j.castSucc))) ∧
      C ((D : NearState0945 K k v w → _)^[len (Fin.last q)] (S (Fin.last q))) = 0 := by
  have hp (t : ℕ) (z : NearState0945 K k v w) : (D^t) z = (D : NearState0945 K k v w → _)^[t] z := by
    rw [Module.End.coe_pow]
  constructor
  · intro h
    refine ⟨congrFun h (.inl ()),?_,?_,?_⟩
    · intro j t ht hle
      let t' : Fin (len j) := ⟨t-1,by omega⟩
      have hh := congrFun h (.inr (.inl ⟨j,t'⟩))
      change N ((D ^ (t'.val+1)) (S j)) = 0 at hh
      have ht' : t'.val+1=t := by dsimp [t']; omega
      rwa [ht',hp] at hh
    · intro j
      have hh := congrFun h (.inr (.inr (.inl j)))
      change N (S j.succ) - C ((D ^ len j.castSucc) (S j.castSucc)) = 0 at hh
      rw [hp] at hh
      exact sub_eq_zero.mp hh
    · have hh := congrFun h (.inr (.inr (.inr ())))
      change C ((D ^ len (Fin.last q)) (S (Fin.last q))) = 0 at hh
      rwa [hp] at hh
  · rintro ⟨hstart,hpos,hjoin,hend⟩
    funext r
    rcases r with _|⟨j,t⟩|j|_
    · exact hstart
    · change N ((D ^ (t.val+1)) (S j)) = 0
      rw [hp]
      exact hpos j _ (by omega) t.isLt
    · change N (S j.succ) - C ((D ^ len j.castSucc) (S j.castSucc)) = 0
      rw [hp,hjoin,sub_self]
    · change C ((D ^ len (Fin.last q)) (S (Fin.last q))) = 0
      rw [hp]
      exact hend

theorem near_eta_rows_affine1057 (len : Fin (q+1) → ℕ)
    (D : NearState0945 K k v w →ₗ[K] NearState0945 K k v w)
    (N C₀ C₁ : NearState0945 K k v w →ₗ[K] (Fin v → K)) (η : K) :
    nearEtaPhysicalRows1057 len D N (C₀+η • C₁) =
      nearEtaPhysicalRows1057 len D N C₀ + η • nearEtaPhysicalRows1057 len D 0 C₁ := by
  apply LinearMap.ext
  intro S
  funext r j
  rcases r with _|⟨i,t⟩|i|_
  all_goals simp [nearEtaPhysicalRows1057,sub_eq_add_neg]
  all_goals ring

#print axioms near_eta_rows_zero1057
#print axioms near_eta_rows_affine1057
end RectangularH3.X2

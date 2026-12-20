import SharedSpineActualFloor
import Mathlib.Data.Fintype.EquivFin

namespace RectangularH3.SharedSpine
open scoped BigOperators

theorem halfK_label_roster {b f n : ℕ} (hn : 2 ≤ n) (hb : 2*(f+n) ≤ b) :
    let d := f+n
    let k := halfK b d n f
    let b₀ := b-k
    ∃ batch : Fin k → Option (Fin (n-1)),
      k ≤ b ∧ ∀ g : Option (Fin (n-1)),
        0 < Fintype.card {i : Fin k // batch i = g} ∧
        d * Fintype.card {i : Fin k // batch i = g} ≤ b₀ ∧
        d + f * Fintype.card {i : Fin k // batch i = g} ≤ b₀ := by
  classical
  dsimp only
  let d := f+n
  let t := halfT b d n
  let k := halfK b d n f
  let u := k - n*t
  let b₀ := b-k
  have hd : 0 < d := by omega
  have ht : 1 ≤ t := halfT_pos hd (by omega) hb
  have hU : n*t + halfCap d f t ≤ b := halfUniform hd hb
  have hk₀ : n*t ≤ k := le_max_left _ _
  have hk : k ≤ b := by
    change max (n*t) (b-halfCap d f (t+1)) ≤ b
    exact max_le (Nat.le_trans (Nat.le_add_right _ _) hU) (Nat.sub_le _ _)
  have hu : u < n := by
    by_cases h : n*t < k
    · have he : k = b-halfCap d f (t+1) := by
        have hmax : k = max (n*t) (b-halfCap d f (t+1)) := rfl
        omega
      have hEx := (halfExtra (b := b) (f := f) (n := n) hd)
        (show n*t < b-halfCap d f (t+1) by omega)
      change b-halfCap d f (t+1) < n*(t+1) ∧ _ at hEx
      rw [Nat.mul_succ] at hEx
      omega
    · have : u = 0 := by omega
      omega
  let size (g : Fin n) := t + if g.val < u then 1 else 0
  have hCap (g : Fin n) : halfCap d f (size g) ≤ b₀ := by
    by_cases h : n*t < k
    · have he : k = b-halfCap d f (t+1) := by
        have hmax : k = max (n*t) (b-halfCap d f (t+1)) := rfl
        omega
      have hEx := (halfExtra (b := b) (f := f) (n := n) hd)
        (show n*t < b-halfCap d f (t+1) by omega)
      have hle : size g ≤ t+1 := by dsimp [size]; split <;> omega
      have hm : halfCap d f (size g) ≤ halfCap d f (t+1) :=
        max_le_max (Nat.mul_le_mul_left _ hle)
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _)
      change _ ≤ b-k
      have hs : k+halfCap d f (t+1) = b := he ▸ hEx.2
      omega
    · have huk : u = 0 := by omega
      have hs : size g=t := by simp [size,huk]
      rw [hs]
      omega
  have hcardU : Fintype.card {g : Fin n // g.val < u} = u := by
    let E : {g : Fin n // g.val < u} ≃ Fin u :=
      { toFun := fun g => ⟨g.val.val,g.property⟩
        invFun := fun g => ⟨⟨g.val,g.isLt.trans hu⟩,g.isLt⟩
        left_inv := by intro g; rfl
        right_inv := by intro g; rfl }
    exact (Fintype.card_congr E).trans (Fintype.card_fin _)
  have hsize : Fintype.card (Σ g : Fin n, Fin (size g)) = k := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,size,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Finset.sum_boole]
    rw [Fintype.card_subtype] at hcardU
    rw [hcardU]
    change n*t+u = k
    exact Nat.add_sub_of_le hk₀
  let E := (Fintype.equivFinOfCardEq hsize).symm
  let eG : Option (Fin (n-1)) ≃ Fin n := Fintype.equivOfCardEq (by simp; omega)
  let batch (i : Fin k) := eG.symm (E i).1
  have hF (g : Option (Fin (n-1))) :
      Fintype.card {i : Fin k // batch i = g} = size (eG g) := by
    let e₁ : {i : Fin k // batch i = g} ≃ {v : Σ g : Fin n, Fin (size g) // v.1 = eG g} :=
      E.subtypeEquiv (by
        intro i
        constructor
        · intro hi
          simpa [batch] using congrArg eG hi
        · intro hi
          exact eG.injective (by simpa [batch] using hi))
    let e₂ : {v : Σ g : Fin n, Fin (size g) // v.1 = eG g} ≃ Fin (size (eG g)) :=
      { toFun := fun v => v.property ▸ v.val.2
        invFun := fun j => ⟨⟨eG g,j⟩,rfl⟩
        left_inv := by
          rintro ⟨⟨p,j⟩,hp⟩
          change p = eG g at hp
          subst p
          rfl
        right_inv := by intro j; rfl }
    exact (Fintype.card_congr (e₁.trans e₂)).trans (Fintype.card_fin _)
  refine ⟨batch,hk,fun g => ?_⟩
  rw [hF]
  have hp : 0 < size (eG g) := by dsimp [size]; omega
  exact ⟨hp,(le_max_left _ _).trans (hCap (eG g)),(le_max_right _ _).trans (hCap (eG g))⟩

#print axioms halfK_label_roster
end RectangularH3.SharedSpine

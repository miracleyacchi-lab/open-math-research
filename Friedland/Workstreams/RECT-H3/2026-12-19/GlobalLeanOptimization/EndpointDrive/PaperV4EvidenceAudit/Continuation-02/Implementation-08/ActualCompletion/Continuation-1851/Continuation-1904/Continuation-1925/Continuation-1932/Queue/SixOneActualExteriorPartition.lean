import SixOneActualOtherDonorFree
import SixOneD1SourceLabels
namespace RectangularH3.FirstAxes.SixOne
open Function
noncomputable section

abbrev ActualD1Exterior (k s : ℕ) (g : Fin 6) :=
  {l : ActualD1Label k s // l ∉ Set.range (actualD1RemovedEmbed k s g)}

abbrev ActualD1ExteriorOther (k s : ℕ) (g u : Fin 6) :=
  Σ d : ActualD1OtherDonor g u, Fin (d1ActualM k s d.val)

def actualD1ExteriorOtherEmbed (k s : ℕ) (g u : Fin 6) :
    ActualD1ExteriorOther k s g u ↪ ActualD1Label k s where
  toFun j := ⟨j.1.val,j.2⟩
  inj' := by
    rintro ⟨d,j⟩ ⟨d',j'⟩ h
    have hd : d=d' := Subtype.ext (congrArg Sigma.fst h)
    subst d'
    exact congrArg (Sigma.mk d) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

theorem actualD1ExteriorOther_not_removed (k s : ℕ) (g u : Fin 6)
    (l : ActualD1ExteriorOther k s g u) :
    actualD1ExteriorOtherEmbed k s g u l ∉ Set.range (actualD1RemovedEmbed k s g) := by
  rw [actualD1Removed_range]
  exact fun h => h.elim l.1.property.2.1
    (fun h' => h'.elim l.1.property.2.2.1 l.1.property.2.2.2)

def actualD1ExteriorPartition (k s : ℕ) (i : Fin 3) (side : Bool) :
    Fin (d1ActualM k s (actualD1EvenOwner i)) ⊕
      ActualD1ExteriorOther k s (d1ActualPacketTarget (i,side)) (actualD1EvenOwner i) ≃
      ActualD1Exterior k s (d1ActualPacketTarget (i,side)) := by
  let g := d1ActualPacketTarget (i,side)
  let u := actualD1EvenOwner i
  let f : Fin (d1ActualM k s u) ⊕ ActualD1ExteriorOther k s g u → ActualD1Exterior k s g :=
    Sum.elim (fun j => ⟨actualD1SourceLabelEmbed k s i j,actualD1SourceLabel_exterior k s i side j⟩)
      (fun j => ⟨actualD1ExteriorOtherEmbed k s g u j,actualD1ExteriorOther_not_removed k s g u j⟩)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (a|a) (b|b) h
    · exact congrArg Sum.inl ((actualD1SourceLabelEmbed k s i).injective (congrArg Subtype.val h))
    · exact False.elim (b.1.property.1 (congrArg (fun l : ActualD1Exterior k s g => l.val.1) h).symm)
    · exact False.elim (a.1.property.1 (congrArg (fun l : ActualD1Exterior k s g => l.val.1) h))
    · exact congrArg Sum.inr ((actualD1ExteriorOtherEmbed k s g u).injective (congrArg Subtype.val h))
  · rintro ⟨⟨d,j⟩,hd⟩
    by_cases he : d = u
    · subst d
      exact ⟨Sum.inl j,rfl⟩
    · rw [actualD1Removed_range] at hd
      let b : ActualD1OtherDonor g u :=
        ⟨d,he,fun h => hd (Or.inl h),fun h => hd (Or.inr (Or.inl h)),fun h => hd (Or.inr (Or.inr h))⟩
      exact ⟨Sum.inr ⟨b,j⟩,rfl⟩

theorem actualD1ExteriorOther_card {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (i : Fin 3) (side : Bool) :
    Fintype.card (ActualD1ExteriorOther k s (d1ActualPacketTarget (i,side)) (actualD1EvenOwner i)) =
      d1ActualExteriorCount k s (d1ActualPacketTarget (i,side)) -
        d1ActualM k s (actualD1EvenOwner i) := by
  classical
  have h := Fintype.card_congr (actualD1ExteriorPartition k s i side)
  rw [Fintype.card_sum,Fintype.card_fin] at h
  change _ + _ = Fintype.card {l : ActualD1Label k s // l ∉
    Set.range (actualD1RemovedEmbed k s (d1ActualPacketTarget (i,side)))} at h
  rw [actualD1Exterior_card hk hs] at h
  unfold d1ActualExteriorCount
  omega
end
end RectangularH3.FirstAxes.SixOne

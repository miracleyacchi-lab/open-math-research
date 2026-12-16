import CoupledPlan27
import ArcCritical27

namespace RectangularH3.OneSided.Many.Fan.Coupled
open TailPlus (Wide Tail)
open Unary (Class Block axisOf kind idx_cover)
noncomputable section
set_option maxHeartbeats 1200000

theorem geometry {t n : ℕ} (h : W t n) :
    let b := (M t+2)*n+(M t-1)
    GridSpan 4 b (b+M t+2) (2*b+M t) := by
  let C := chart h
  let i₀ : Fin n := ⟨0,by unfold W M at h;omega⟩
  let se := Fintype.equivFin (Option (P t n))
  let s (j : Option (P t n)) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ e => se.injective (Fin.ext (Nat.cast_injective e))
  let lam : P t n → ℂ := s ∘ some
  have hl : Function.Injective lam := hs.comp (Option.some_injective (P t n))
  have hcard : Fintype.card (P t n) = (M t+2)*n+(M t-1) := by
    simp only [P,Wide,Tail,T,S,X,Lot,Bucket,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_option,Fintype.card_fin,add_comm 2 (M t)]
    unfold M;omega
  have hwidth : 2≤Fintype.card (P t n) := by rw [hcard];unfold M;omega
  obtain ⟨color,hc,hw⟩ := h_any_parity hwidth s hs
  let base : K t → Labels (P t n) (M t) := fun k => .inl (.inl (k,i₀))
  have hbase : Function.Injective base := fun _ _ e => congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj e))
  refine Weighted.grid_of_weighted (by unfold M;omega : 0<M t) hcard (g C) (batch C)
    (weight C) axisOf idx_cover (support C) base hbase ?_ color hc s hs lam hl ?_ hw
  · intro k d
    by_cases e : d=k <;> simp [weight,base,tag,e]
  · intro k
    cases k with
    | none => exact Weighted.open_kills _ _ _ _ _ _ ⟨par C,mixed_kills C s hs lam hl⟩
    | some j => exact Weighted.open_kills _ _ _ _ _ _ (dep_kills C j s hs lam hl)

theorem third_top_complete (b m : ℕ) (hm : 3≤m) (hr : b%(m+2)=m-1)
    (hc : m*(m+4)<2*b+m+4) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  by_cases hs : m%3≠2
  · exact Uniform.Arc.third_top b m hm hr hs hc
  have r := Uniform.Arc.room b m (by omega) hc
  let n := b/(m+2)
  let t := m/3-1
  have ht : m=M t := by unfold M t;omega
  have h : W t n := by unfold W n;omega
  have he := Nat.mod_add_div b (m+2)
  have hw : b=(M t+2)*n+(M t-1) := by rw [←ht];unfold n;omega
  have hb : 4≤b := by nlinarith
  rw [(long_rank_iff b m hb).mpr hc,ht,hw]
  exact geometry h

#print axioms geometry
#print axioms third_top_complete
end
end RectangularH3.OneSided.Many.Fan.Coupled

import WeightedLocal27
import A4ManyParity

namespace RectangularH3.OneSided.Many.Weighted
noncomputable section
set_option linter.unusedSectionVars false

variable {m b : ℕ} {Q E : Type*} [Fintype Q] [DecidableEq Q] [Fintype E]

/-- A local atlas member may use its own finite coordinate set, colouring
and receiver classes. Only its active rows must survive in the target. -/
structure Atlas {U : Type*} [Fintype U] (g : Q → Fin m) (tag : Tags Q E m)
    (wt : Weight Q U m) (k : E) where
  P : Type
  [pfin : Fintype P]
  D : Type
  [ddec : DecidableEq D]
  e : P ≃ Q
  ρ : Equiv.Perm (Fin m)
  localG : P → Fin m
  localTag : Tags P D m
  localWt : Weight P U m
  localK : D
  color : ∀ p, g (e p)=ρ (localG p)
  active : ∀ d i, localTag (pick d i)=localK →
      tag (pick (ρ d) (e.optionCongr i))=k ∧
       ∀ u, localWt (pick d i) u = wt (pick (ρ d) (e.optionCongr i)) u
  localKernel : ∀ s : Option P → ℂ, Function.Injective s → ∀ lam : P → ℂ, Function.Injective lam →
      ∃ v, Kills localG localTag localWt localK s lam v

theorem atlas_grid {V : E → Type*} [∀ k, Fintype (V k)] (hpos : 0<m)
    (hb : Fintype.card Q=b) (g : Q → Fin m)
    (tag : Tags Q E m) (weight : Weight Q (Bucket m) m)
    (idx : ∀ d, V d ↪ Bucket m)
    (cover : ∀ k, ∃ d u, idx d u=k)
    (support : ∀ j d, tag j=d → ∀ k ∉ Set.range (idx d), weight j k=0)
    (anchor : Bucket m → Labels Q m) (hA : Function.Injective anchor)
    (hA' : ∀ k d, weight (anchor k) d=if d=k then 1 else 0)
    (hw : 2≤b)
    (charts : ∀ k, Atlas g tag (fun j u => weight j (idx k u)) k) :
    GridSpan 4 b (b+m+2) (2*b+m) := by
  let se := Fintype.equivFin (Option Q)
  let s (j : Option Q) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ e => se.injective (Fin.ext (Nat.cast_injective e))
  let lam : Q → ℂ := s ∘ some
  have hl : Function.Injective lam := hs.comp (Option.some_injective Q)
  obtain ⟨color,hc,hH⟩ := h_any_parity (by rw [hb]; exact hw : 2≤Fintype.card Q) s hs
  refine grid_of_weighted hpos hb g tag weight idx cover support anchor hA hA' color hc s hs lam hl ?_ hH
  intro k
  let M := charts k
  let _ := M.pfin
  let _ := M.ddec
  exact relabel_generic M.e M.ρ M.localG g M.color M.localTag M.localWt M.localK
    tag _ k M.active s lam (M.localKernel _ (hs.comp M.e.optionCongr.injective) _ (hl.comp M.e.injective))

#print axioms atlas_grid
end
end RectangularH3.OneSided.Many.Weighted

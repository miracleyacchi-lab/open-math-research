import TailPlusGrid
import OneTailExact

/-! Fourth long gap: extend the checked, colourwise augmented Cauchy chart
using finite tail label allocations, not dimension-specific rank checks. -/
namespace RectangularH3.OneSided.Many.TailPlus.Fourth
noncomputable section
set_option linter.unusedSectionVars false

variable {n t : ℕ}

abbrev Q (t : ℕ) := Tail (Fin t)

def extendGroup (color : Q t → Fin 4) : Wide 4 n (Fin t) → Fin 4 :=
  Sum.elim group color

def extendMark (ord : Q t → Bucket 4) (dep : Fin 4 → Bucket 4) :
    Labels (Wide 4 n (Fin t)) 4 → Bucket 4 :=
  Sum.elim (Sum.elim Prod.fst ord) dep

def ordRoute (h : 4≤2*n) (color : Q t → Fin 4)
    (ord : Q t → Bucket 4) (dep : Fin 4 → Bucket 4)
    (q : Q t) (send : Fin t → Q t) (hc : Function.Injective (color ∘ send))
    (hne : ∀ j, send j ≠ q) :
    Route h (ord q) (extendGroup (n:=n) color) (extendMark ord dep) where
  owner := .inr q
  extra := some (.inr q)
  extraKind := Or.inl rfl
  extraPair := rfl
  recvSafe := fun _ => by simp
  donorSafe := fun _ => by simp
  send := ⟨send,fun _ _ e => hc (congrArg color e)⟩
  color := ⟨color ∘ send,hc⟩
  colors := fun _ => rfl
  extraMarked := fun _ => rfl
  ownerSafe := fun u e => hne u (Sum.inr.inj e)

def depRoute (h : 4≤2*n) (color : Q t → Fin 4)
    (ord : Q t → Bucket 4) (dep : Fin 4 → Bucket 4)
    (j : Fin 4) (send : Fin t → Q t) (hc : Function.Injective (color ∘ send))
    (hp : dep (Offset.prev 4 j)=.inr j)
    (hs : ∀ v, dep (color (send v))=.inr j) :
    Route h (.inr j) (extendGroup (n:=n) color) (extendMark ord dep) where
  owner := .inl (Offset.reserve h j)
  extra := none
  extraKind := Or.inr rfl
  extraPair := by
    change dep (group (Offset.reserve h j))=.inr j
    rw [Offset.reserve_group,hp]
  recvSafe := fun i e => Offset.reserve_no_recv h j i (Sum.inl.inj e.symm)
  donorSafe := fun r e => Offset.reserve_no_donor h j r (Sum.inl.inj e.symm)
  send := ⟨send,fun _ _ e => hc (congrArg color e)⟩
  color := ⟨color ∘ send,hc⟩
  colors := fun _ => rfl
  extraMarked := hs
  ownerSafe := fun _ => by simp

theorem route_grid (b : ℕ) (hb : 13≤b) (hwidth : b=6*n+2+t)
    (hroom : 4≤2*n) (color : Q t → Fin 4)
    (ord : Q t → Bucket 4) (dep : Fin 4 → Bucket 4)
    (routes : ∀ k, Route hroom k (extendGroup (n:=n) color) (extendMark ord dep)) :
    GridSpan 4 b (b+6) (expected 4 b (b+6)) := by
  have hr := (long_rank_iff b 4 (by omega)).mpr (by omega)
  change GridSpan 4 b (b+4+2) (expected 4 b (b+4+2))
  rw [hr,hwidth]
  simpa only [Fintype.card_fin] using
    slices (by omega : 0<n) hroom (extendGroup color) (extendMark ord dep)
      (fun _ => rfl) (fun _ _ => rfl) routes

#print axioms route_grid
end
end RectangularH3.OneSided.Many.TailPlus.Fourth

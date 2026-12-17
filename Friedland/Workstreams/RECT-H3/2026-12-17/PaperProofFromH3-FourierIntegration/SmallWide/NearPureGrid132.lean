import NearPureActual132
import NearMomentColored132

/-! All geometry of an explicit zero-tail pure split receiver design
is discharged, including the common tangent-space witness and the
integer grid. Inputs are auditable fixed addresses, token colors and
scalar capacities; no subspace-rank hypothesis remains. -/
namespace RectangularH3.SmallWide.Near132
open RectangularH3.SmallWide.Near131 RectangularH3.EarlyTransport46
open RectangularH3.Packet
open scoped BigOperators
noncomputable section

variable {a b c r : ℕ} {M : Fin a → ℕ}
variable (roster : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))

theorem ext_label_of_donor {g i : Fin a} (hg : i ≠ g) (hn : next i ≠ g)
    (l : Fin (M i)) :
    extLabel roster next g (cyclicPivotLabel97 roster i l) := by
  rintro ⟨u,hu⟩
  unfold cyclicThirdLabel97 at hu
  generalize hh : finSumFinEquiv.symm u = j at hu
  cases j with
  | inl s =>
    change roster ⟨g,s⟩ = roster ⟨i,l⟩ at hu
    exact hg (congrArg Sigma.fst (roster.injective hu)).symm
  | inr s =>
    change roster ⟨next.symm g,s⟩ = roster ⟨i,l⟩ at hu
    have h := congrArg Sigma.fst (roster.injective hu)
    exact hn ((congrArg next h).symm.trans (next.apply_symm_apply g))

structure ReceiverDesign (P : Type*) (len : P → ℕ) (g : Fin a)
    (L : Layout P (fun p => len p+1) r (SlotCount (c:=c) (M:=M) next g))
    (center : Fin r → ℂ) (order : Fin r → ℕ) (velocity : ListOf r a) where
  donor : P → Fin a
  depth : P → ℕ
  packet : ∀ p, Fin (len p+1) ↪ Fin (M (donor p))
  outside : ∀ p, donor p ≠ g ∧ next (donor p) ≠ g
  match_label : ∀ p v, L.label ⟨p,v⟩ = cyclicPivotLabel97 roster (donor p) (packet p v)
  width : ∀ p, depth p ≤ len p
  balance : ∀ p, b-M (next (donor p))+depth p=M (donor p)
  sameCenter : ∀ p v w, center (L.label ⟨p,v⟩) = center (L.label ⟨p,w⟩)
  distinctCenters : ∀ p l v,
    center (cyclicPivotLabel97 roster (donor p) l) = center (L.label ⟨p,v⟩) →
    l ∈ Set.range (packet p)
  increasing : ∀ p, StrictMono (fun v => order (L.label ⟨p,v⟩))
  actual : ∀ p v j, j ∈ L.middle p v → j ≠ v → chooses (depth p) v.val j.val
  color : ∀ p v j, j ∈ L.middle p v → j ≠ v →
    ∀ t : Fin (depth p), t.val = min v.val j.val →
      velocity (L.label ⟨p,Fin.castLE (show depth p ≤ len p+1 from (width p).trans (Nat.le_succ _)) t⟩) =
        axis g

variable {P : Type*} {len : P → ℕ} {g : Fin a}
variable {L : Layout P (fun p => len p+1) r (SlotCount (c:=c) (M:=M) next g)}
variable {center : Fin r → ℂ} {order : Fin r → ℕ} {velocity : ListOf r a}

theorem ReceiverDesign.legal
    (T : ReceiverDesign (b:=b) roster next P len g L center order velocity)
    (u : Σ p, Fin (len p+1)) : extLabel roster next g (L.label u) := by
  rcases u with ⟨p,v⟩
  rw [T.match_label]
  exact ext_label_of_donor roster next (T.outside p).1 (T.outside p).2 _

theorem ReceiverDesign.origin
    (T : ReceiverDesign (b:=b) roster next P len g L center order velocity)
    (noFix : ∀ i, next i ≠ i) (bm : ∀ i, M i ≤ b) (hord : Function.Injective order)
    (z : ListOf r c) (t : L.Ticket) :
    L.mid t = L.ev t ∨
      box (axis g) (fixedMomentMiddle98 r b (L.mid t)) (z (L.ev t)) ∈
          coreSpace (cyclicPivotFirst97 roster) (fixedMomentMiddle98 r b) z
            (cyclicPivotFull97 roster next) center order velocity := by
  rcases t with ⟨p,v,j⟩
  by_cases h : j.val = v
  · apply Or.inl
    change L.label ⟨p,j.val⟩ = L.label ⟨p,v⟩
    rw [h]
  · apply Or.inr
    change box (axis g) (fixedMomentMiddle98 r b (L.label ⟨p,j.val⟩)) (z (L.label ⟨p,v⟩)) ∈ _
    rw [T.match_label,T.match_label]
    apply moment_colored_product roster next noFix bm (T.donor p) g (T.packet p) (T.width p)
      (T.balance p) center order hord velocity _ _ _ v j.val (T.actual p v j.val j.property h) _ z
    · intro v w
      rw [← T.match_label,← T.match_label]
      exact T.sameCenter p v w
    · intro l v hh
      rw [← T.match_label] at hh
      exact T.distinctCenters p l v hh
    · intro w u hh
      change order (cyclicPivotLabel97 roster (T.donor p) (T.packet p w)) <
        order (cyclicPivotLabel97 roster (T.donor p) (T.packet p u))
      rw [← T.match_label,← T.match_label]
      exact T.increasing p hh
    · intro u hu
      rw [← T.match_label]
      exact T.color p v j.val j.property h u hu

/-- The geometry endpoint of the NEAR12 pure-split route. All receiver
witnesses and their simultaneous exact GridSpan conclusion come from
the same actual tangent family, using the fixed moment middle rows. -/
theorem grid_of_receiver_design
    (noFix : ∀ g, next g ≠ g)
    (bm : ∀ g, M g ≤ b) (ct : ∀ g, M g+M (next.symm g) ≤ c)
    (full : ∀ g, b ≤ M g+M (next.symm g))
    (Q : Fin a → Type*) [∀ g, Fintype (Q g)] (rows : ∀ g, Q g → ℕ)
    (L : ∀ g, Layout (Q g) (fun p => rows g p+1) r (SlotCount (c:=c) (M:=M) next g))
    (cap : ∀ g h, (L g).load h ≤ (b-M g))
    (mass : ∀ g, SlotCount (c:=c) (M:=M) next g*(b-M g) +
      Fintype.card (Σ p : Q g, Fin (rows g p+1)) ≤
      r-(M g+M (next.symm g)) + ∑ h, (L g).load h)
    (center : Fin r → ℂ) (order : Fin r → ℕ) (hord : Function.Injective order)
    (velocity : ListOf r a)
    (T : ∀ g, ReceiverDesign (b:=b) roster next (Q g) (rows g) g (L g) center order velocity) :
    GridSpan a b c r :=
  grid_of_near_ticket_layout roster next Q (fun g p => rows g p+1) noFix bm ct full L
    (fun g => (T g).legal roster next) cap mass center order hord velocity
    (fun z g => (T g).origin roster next noFix bm hord z)

#print axioms grid_of_receiver_design
end
end RectangularH3.SmallWide.Near132

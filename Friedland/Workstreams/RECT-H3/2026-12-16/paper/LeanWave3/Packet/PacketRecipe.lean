import PacketUniversal
import PacketReceiver

/-!
# Combinatorial row recipes and their actual realization

A recipe contains an ordered allocation, not a generic rank premise.
The five constructors certify which literal products are present in
the one common limit. For plain rows all full-kernel and pivot data are
reconstructed from the label order and the raw middle Spark chart.
-/
namespace RectangularH3.Packet

open Matrix

noncomputable section

variable {a b c r : ℕ}

structure Layout (a r : ℕ) where
  owner : Fin r → Fin a
  dest : Fin r → Fin a
  color : Fin r → Fin a
  center : Fin r → ℂ
  level : Fin r → ℕ
  inj : Function.Injective level

def Layout.space (L : Layout a r) (y : ListOf r b) (z : ListOf r c) :=
  coreSpace (axis ∘ L.owner) y z (axis ∘ L.dest) L.center L.level (axis ∘ L.color)

abbrev RowKey (r b c : ℕ) := (Fin r ⊕ Fin b) × (Fin r ⊕ Fin c)

def valAt {m : ℕ} (y : ListOf r m) : Fin r ⊕ Fin m → Coords m := Sum.elim y axis

inductive Allowed (L : Layout a r) (b c : ℕ) : Fin a → RowKey r b c → Prop where
  | ordinary (g : Fin a) (i : Fin r) : Allowed L b c g (.inl i,.inl i)
  | middle (i : Fin r) (j : Fin b) : Allowed L b c (L.owner i) (.inr j,.inl i)
  | third (i : Fin r) (k : Fin c) : Allowed L b c (L.owner i) (.inl i,.inr k)
  | full (i j : Fin r) (ho : L.owner j = L.owner i) (hf : L.dest j = L.dest i) :
      Allowed L b c (L.dest i) (.inl j,.inl i)
  | plain {m s D : ℕ} (i : Fin r) (j : Fin m → Fin r) (u : Fin s → Fin r)
      (hs : s ≤ b) (hj : Function.Injective (Sum.elim u j))
      (ho : ∀ l, L.owner (j l) = L.owner i) (hf : ∀ l, L.dest (j l) = L.dest i)
      (hu : ∀ l, L.owner (u l) = L.dest i)
      (e : Fin (b-s) ⊕ Fin D ≃ Fin m) (t : Fin D)
      (ht : j (outPart e t) ≠ i) (hd : L.center (j (outPart e t)) = L.center i)
      (hsel : ∀ l, j l ≠ i → L.center (j l) = L.center i →
        L.level (j l) ≤ L.level (j (outPart e t)) → ∃ t', outPart e t' = l) :
      Allowed L b c (if L.level i < L.level (j (outPart e t))
        then L.color i else L.color (j (outPart e t))) (.inl (j (outPart e t)),.inl i)

theorem Layout.base (L : Layout a r) (y : ListOf r b) (z : ListOf r c) :
    tangentRows (axis ∘ L.owner) y z ≤ L.space y z := by
  intro v hv
  exact constant_mem fun _ _ => constant_mem fun _ _ => constant_mem fun _ _ =>
    base_le_radial _ _ _ _ hv

theorem Layout.pivot (L : Layout a r) (y : ListOf r b) (z : ListOf r c)
    (i j : Fin r) (ho : L.owner j = L.owner i) (hf : L.dest j = L.dest i) :
    box (axis (L.dest i)) (y j) (z i) ∈ L.space y z := by
  let s : Fin r → ℂ := fun l => if l = i then 0 else 1
  have hs : j = i ∨ s j ≠ s i := by
    by_cases h : j = i
    · exact .inl h
    exact .inr (by simp [s,h])
  let p : Plan Unit (axis ∘ L.owner) (axis ∘ L.dest) s :=
    ⟨fun _ => i,fun _ => j,fun _ => congrArg axis ho,fun _ => congrArg axis hf,fun _ => hs⟩
  apply front_core _ y z _ L.center L.level (axis ∘ L.color) L.inj s p
  apply (le_sup_right : LinearMap.range (pivotMap _ y z _ s p) ≤ front _ y z _ s p)
  refine ⟨fun _ => 1,?_⟩
  change (∑ _ : Unit, (1 : ℂ) • box (axis (L.dest i)) (y j) (z i)) = _
  simp

theorem Allowed.realize {L : Layout a r} {g : Fin a} {t : RowKey r b c}
    (ha : Allowed L b c g t) (y : ListOf r b) (z : ListOf r c)
    (hy : Spark (Matrix.of y)) :
    box (axis g) (valAt y t.1) (valAt z t.2) ∈ L.space y z := by
  cases ha with
  | ordinary g i => exact L.base y z (first_mem _ _ _ i _)
  | middle i j => exact L.base y z (middle_mem _ _ _ i _)
  | third i k => exact L.base y z (last_mem _ _ _ i _)
  | full i j ho hf => exact L.pivot y z i j ho hf
  | plain i j u hs hj ho hf hu e t ht hd hsel =>
    have hrow := universal_core (axis ∘ L.owner) y z (axis ∘ L.dest)
      L.center L.level (axis ∘ L.color) L.inj hy i j u hs hj
      (fun l => congrArg axis (ho l)) (fun l => congrArg axis (hf l))
      (fun l => congrArg axis (hu l)) e t ht hd hsel
    rw [apply_ite axis]
    exact hrow

end

#print axioms Layout.pivot
#print axioms Allowed.realize

end RectangularH3.Packet

import ShearRotor34
import ShearAssemble32
import ShearExc33

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f h : ℕ}

/-- The row shadow controls both the tags and the off-diagonal terms
needed to rotate debts between the head and a free column. -/
structure Profile (s d f h : ℕ) where
  shadow : Bool → Fin s
  V : Fin h → Stub s d f
  inj : Function.Injective (fun k => (V k).tag)
  ne : ∀ (k) (i : Fin s), (∀ b, i≠shadow b) → (V k).tag ≠ .inl i
  span : ∀ (S : Lab s d f) (k j), (∀ b w, cell (.inl (shadow b)) j w ∈ S) →
    ∀ w, ten (V k).x (e j) w ∈ S

namespace Profile

def Prepared (P : Profile s d f h) (a : Fin s) (S : Lab s d f) :=
  Owned a S →
  (∀ k, (P.V k).Given S) ∧
  (∀ k i, (∀ b, i≠P.shadow b) → ∀ w, ten (e (.inl i)) (P.V k).y w ∈ S) ∧
  ((∀ k, (P.V k).Paid S) → FullHead a S)

def off (i : Fin s) (j : Col s d f) : Stub s d f := ⟨e (.inl i),e j,.inl i⟩

theorem palette (P : Profile s d f h) (a : Fin s) (hs : 5≤s) :
    ∃ p : Bool ↪ Fin s, a∉Set.range p ∧ ∀ t b, p t≠P.shadow b := by
  classical
  let u : Option Bool → Fin s := fun t => t.elim a P.shadow
  let B := ((Set.range u)ᶜ : Set (Fin s))
  let : Fintype B := Fintype.ofFinite _
  have H : Fintype.card Bool≤Fintype.card B := by
    have hc := Fintype.card_range_le u
    rw [Fintype.card_option,Fintype.card_bool] at hc
    unfold B
    rw [Fintype.card_compl_set,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le H
  refine ⟨p.trans (Function.Embedding.subtype (· ∈ B)),?_,?_⟩
  · rintro ⟨t,e⟩
    exact (p t).property ⟨none,e.symm⟩
  · intro t b e
    exact (p t).property ⟨some b,e.symm⟩

theorem cross {P : Profile s d f h} {a : Fin s} {S : Lab s d f}
    (B : P.Prepared a S) (H : Owned a S) (k : Fin h) {T : Type}
    {r : T → Fin s} (ne : ∀ t b, r t≠P.shadow b) {j : Col s d f}
    (M : Left S j r) (t : T) : (P.V k).Link (off (r t) j) S := by
  refine ⟨P.span S k j ?_,(B H).2.1 k _ (ne t)⟩
  intro b
  apply M.2
  rintro ⟨t,e⟩
  exact ne t b e

#print axioms palette
#print axioms cross
end Profile
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear

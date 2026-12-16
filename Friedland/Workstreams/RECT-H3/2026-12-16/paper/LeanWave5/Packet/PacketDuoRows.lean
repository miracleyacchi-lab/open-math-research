import PacketDuoSlots
import PacketGroups

/-!
# Ordered two-colour rows obtained from the full donor kernel

The first centre has exactly d+1 labels. At any evaluation the d
other labels form the full set of out-indices. Thus every pair is
available in the colour of its earlier label. The second centre is
larger and uses a genuine ordered prefix instead.
-/
namespace RectangularH3.Packet.Duo

noncomputable section

variable {t u n d m a b c r : ℕ} {L : Layout a r}

abbrev ProductRow (L : Layout a r) (b c : ℕ) (g : Fin a) (l v : Fin r) :=
  Allowed L b c g (.inl l,.inl v)

def win (L : Layout a r) (i j : Fin r) :=
  if L.level i < L.level j then L.color i else L.color j

theorem exact_pair {A : Type*} [Fintype A]
    (j z : Fin m → Fin r) (hp : m ≤ b)
    (hj : Function.Injective (Sum.elim z j))
    (ho : ∀ v l, L.owner (j l) = L.owner (j v))
    (hf : ∀ v l, L.dest (j l) = L.dest (j v))
    (hu : ∀ v l, L.owner (z l) = L.dest (j v))
    (hm : m = b-m+d)
    (f : A ↪ Fin m) (hd : Fintype.card A = d+1)
    (he : ∀ v l, (∃ x, f x = l) ↔ L.center (j l) = L.center (j (f v)))
    (v l : A) :
    ProductRow L b c (win L (j (f v)) (j (f l))) (j (f l)) (j (f v)) := by
  classical
  by_cases h : l = v
  · subst l; exact Allowed.ordinary _ _
  let T := Finset.univ.image f
  have hT (x : Fin m) : x ∈ T ↔ ∃ y, f y = x := by simp [T]
  have hc : T.card = d+1 := by
    rw [show T = _ from rfl,Finset.card_image_of_injective _ f.injective,Finset.card_univ,hd]
  have hv : f v ∈ T := (hT _).mpr ⟨_,rfl⟩
  have hd' : (T.erase (f v)).card = d := by rw [Finset.card_erase_of_mem hv,hc]; omega
  obtain ⟨e,hout⟩ := order_parts _ hd' hm
  have hl : f l ∈ T.erase (f v) := Finset.mem_erase.mpr
    ⟨f.injective.ne h,(hT _).mpr ⟨_,rfl⟩⟩
  obtain ⟨x,hx⟩ := (hout _).mpr hl
  rw [← hx]
  refine Allowed.plain (j (f v)) j z hp hj (ho _) (hf _) (hu _) e x ?_ ?_ ?_
  · rw [hx]
    exact (Sum.elim_injective.mp hj).2.1.ne (f.injective.ne h)
  · rw [hx]
    exact (he _ _).mp ⟨_,rfl⟩
  intro y hne hy _
  exact (hout _).mpr (Finset.mem_erase.mpr
    ⟨fun h' => hne (congrArg j h'),(hT _).mpr ((he v y).mpr hy)⟩)

theorem mono_rows (j z : Fin m → Fin r) (hp : m ≤ b)
    (hj : Function.Injective (Sum.elim z j))
    (ho : ∀ v l, L.owner (j l) = L.owner (j v))
    (hf : ∀ v l, L.dest (j l) = L.dest (j v))
    (hu : ∀ v l, L.owner (z l) = L.dest (j v))
    (hm : m = b-m+d)
    (f : Fin n ↪ Fin m) (hd : d < n)
    (he : ∀ v l, (∃ x, f x = l) ↔ L.center (j l) = L.center (j (f v)))
    (g : Fin a) (hc : ∀ x, L.color (j (f x)) = g) (v : Fin n) :
    ∃ p : Fin (d+1) ↪ Fin n, ∀ i, ProductRow L b c g (j (f (p i))) (j (f v)) := by
  let T := Finset.univ.image f
  have hT (x : Fin m) : x ∈ T ↔ ∃ y, f y = x := by simp [T]
  have ht : d < T.card := by
    rw [show T = _ from rfl,Finset.card_image_of_injective _ f.injective,Finset.card_univ,
      Fintype.card_fin]
    exact hd
  have hg (l : Fin m) (hl : l ∈ T) : L.color (j l) = g := by
    obtain ⟨x,rfl⟩ := (hT _).mp hl
    exact hc x
  obtain ⟨p,hp'⟩ := group_rows (c:=c) L g j z hp hj (f v) (ho _) (hf _) (hu _) hm
    T ht (fun l => (hT l).trans (he v l)) hg
  choose q hq using fun i => (hT _).mp (hp' i).1
  have hq' : Function.Injective q := by
    intro i j h
    exact p.injective ((hq i).symm.trans ((congrArg f h).trans (hq j)))
  refine ⟨⟨q,hq'⟩,fun i => ?_⟩
  change ProductRow L b c g (j (f (q i))) _
  rw [hq]
  exact (hp' i).2

end

#print axioms exact_pair
#print axioms mono_rows

end RectangularH3.Packet.Duo

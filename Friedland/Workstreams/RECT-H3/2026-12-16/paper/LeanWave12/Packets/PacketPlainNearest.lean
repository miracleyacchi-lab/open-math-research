import PacketPlain

namespace RectangularH3.Packet
open Matrix
noncomputable section
variable {a b c m r s D : ℕ}

/-- The smallest other label in a packet can be extracted as a literal
leading tangent product. No prescribed complementary basis slot is
needed: include it among the kernel coordinates by a permutation. -/
theorem plain_nearest
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (d : Fin r → ℂ) (h : Fin r → ℕ) (E : ListOf r a)
    (hh : Function.Injective h) (i : Fin r)
    (j : Fin m → Fin r) (u : Fin s → Fin r)
    (ho : ∀ l, x (j l) = x i) (hf : ∀ l, f (j l) = f i)
    (hu : ∀ l, x (u l) = f i)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ) (hq : QuotientSplit (labels y u) F)
    (hm : Spark (labels y j * F)) (hD : 0<D) (hsum : b-s+D=m)
    (q : Fin m) (ht : j q ≠ i) (hd : d (j q)=d i)
    (hmin : ∀ l, j l ≠ i → d (j l)=d i → h (j l)≤h (j q) → l=q) :
    output y z h E i (j q) ∈ coreSpace x y z f d h E := by
  classical
  let t : Fin D := ⟨0,hD⟩
  let e₀ : Fin (b-s) ⊕ Fin D ≃ Fin m :=
    Fintype.equivFinOfCardEq (by simpa using hsum)
  let e := e₀.trans (Equiv.swap (e₀ (.inr t)) q)
  have he : outPart e t=q := by
    simp [outPart,e]
  have h₁ : j (outPart e t) ≠ i := by rwa [he]
  have h₂ : d (j (outPart e t)) = d i := by rwa [he]
  have h₃ : ∀ l, j l ≠ i → d (j l)=d i → h (j l)≤h (j (outPart e t)) →
        ∃ t', outPart e t'=l := by
    intro l hn hl hle
    rw [he] at hle
    exact ⟨t,he.trans (hmin l hn hl hle).symm⟩
  have h' := plain_core x y z f d h E hh i j u ho hf hu F hq hm e t h₁ h₂ h₃
  rwa [he] at h'

#print axioms plain_nearest
end
end RectangularH3.Packet

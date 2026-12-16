import MidColorSupply
import MidColorCapacity

namespace RectangularH3.Packet.Color
open Duo
open AllMask (digit valid)
open Crop (cut)
noncomputable section
variable {a b c r e k s p : ℕ} {g : Fin a} {L : Layout a r}

theorem receive (M C A U V W : Fin a → ℕ) (target : Fin a → ℕ → Fin a)
    (j : ∀ i, Fin (M i) → Fin r) (o : Fin s → Fin r) (u : Fin p → Fin r)
    (hs : ∀ i, Supply L b c (C i) (target i) (j i))
    (hp : ∀ i, 0<M i-A i → prefixOK (C i) g.val (A i) (Fin.val ∘ target i) = true)
    (hv : ∀ i, 0<M i-A i → valid (M i-A i) e (U i) (V i) = true)
    (hw : ∀ (i : Fin a) (x : Fin (M i-A i)),
      digit (W i) x.val ≤ width (C i) (x.val+A i) g.val (Fin.val ∘ target i))
    (hinj : Function.Injective (Sum.elim o (Sum.elim u (fun x : Support (fun i => M i-A i) =>
      j x.1 (cut (A x.1) x.2)))))
    (ho : ∀ i, L.owner (o i)=g)
    (hprev : ∀ v l, Allowed L b c g (.inl (u l),.inl (u v)))
    (hcap : ∀ z : Fin e, (∑ i : Fin a, load (M i-A i) (U i) (V i) (W i) z.val) ≤ k)
    (hpos : 0<c) (ha : b≤s+p) (hk : s+k=b) (he : s+p+e=c) (hr : s+p≤r)
    (hroom : k*e ≤ r-s-p + ∑ i : Fin a, ∑ j : Fin (M i-A i), digit (W i) j.val) :
    Nonempty (Placement L b c g) := by
  let N (i : Fin a) := M i-A i
  let X := Support N
  let J (x : X) := j x.1 (cut (A x.1) x.2)
  let D (x : X) := credit W x
  let mk (i : Fin a) : Fin (N i) ↪ X :=
    ⟨fun t => (⟨i,t⟩ : X),fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  have rows (x : X) : ∃ F : Fin (D x+1) ↪ Fin (N x.1),
      ∀ i, ProductRow L b c g (J ⟨x.1,F i⟩) (J x) := by
    obtain ⟨F,hF⟩ := (hs x.1).rows g (A x.1) (hp x.1 ((Nat.zero_le _).trans_lt x.2.isLt)) x.2
    let bound := Nat.succ_le_succ (hw x.1 x.2)
    let restr (i : Fin (D x+1)) := i.castLE bound
    have hi : Function.Injective restr := by
      intro i j heq
      exact Fin.ext (congrArg (fun z : Fin (width (C x.1) (x.2.val+A x.1) g.val
        (Fin.val ∘ target x.1)+1) => z.val) heq)
    exact ⟨⟨F ∘ restr,F.injective.comp hi⟩,fun i => hF (restr i)⟩
  choose R hR using rows
  let pick (x : X) : Fin (D x+1) ↪ X := (R x).trans (mk x.1)
  refine overlay L g o u J hinj ho hprev D (loc hv) pick ?_ ?_ (capacity hv W hcap)
    hpos ha hk he hr ?_
  · intro x y hxy _ _ hi
    have hidx := congrArg (fun t : X => t.1) hi
    exact loc_sep hv hxy hidx
  · intro x i
    exact hR x i
  change k*e ≤ r-s-p + ∑ x : Σ i : Fin a, Fin (M i-A i), digit (W x.1) x.2.val
  rw [Fintype.sum_sigma]
  exact hroom

end
#print axioms receive
end RectangularH3.Packet.Color

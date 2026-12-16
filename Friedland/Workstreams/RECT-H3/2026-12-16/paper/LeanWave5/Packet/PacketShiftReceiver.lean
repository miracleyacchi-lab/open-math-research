import PacketShiftPicker

/-! # Exact target budget for heterogeneous shifted packets -/
namespace RectangularH3.Packet.Shift
open Duo

noncomputable section

variable {a b c r m t u n d m' t' u' n' d' s p : ℕ}
  {L : Layout a r} {g h h' : Fin a}
  {w : Codes t u n m} {w' : Codes t' u' n' m'}
  {j : Fin m → Fin r} {j' : Fin m' → Fin r}

def Body (b m p t u n d : ℕ) : Prop :=
  t+u+n=m ∧ p≤b ∧ m=b-p+d ∧ d<t+u ∧ t≤d ∧ (n=0 ∨ d<n)

def Window (b c r s p d t u n d' t' u' : ℕ) : Prop :=
  b≤s+p ∧ s≤b ∧ s+p≤c ∧ s+p≤r ∧ u+n≤c-s-p ∧ t'+u'≤c-s-p ∧
  Fits d t u n d' t' u' (b-s) (c-s-p) ∧
  (b-s)*(c-s-p)≤r-s-p+(u*(d-t)+n*d+(t'*d'+u'*t'))

theorem receive {o : Fin s → Fin r} {z : Fin p → Fin r}
    (hinj : Function.Injective (Sum.elim o (Sum.elim z (pull w w' j j'))))
    (ho : ∀ i, L.owner (o i) = g)
    (hz : ∀ i l, L.owner (z l) = L.owner (z i))
    (hf : ∀ i, L.dest (z i) = g)
    (hs : Feed L b c d g h w j) (hs' : Feed L b c d' h' g w' j')
    (hpos : 0 < c) (hw : Window b c r s p d t u n d' t' u') :
    Nonempty (Placement L b c g) := by
  obtain ⟨ha,hb,hc,hr,he,he',hcaps,hroom⟩ := hw
  choose pick hpick using select hs hs'
  have hprev (v l : Fin p) : Allowed L b c g (.inl (z l),.inl (z v)) := by
    have hh := Allowed.full (L:=L) (b:=b) (c:=c) (z v) (z l) (hz v l)
      ((hf l).trans (hf v).symm)
    rw [hf] at hh
    exact hh
  refine overlay L g o z _ hinj ho hprev (weight d t d') (loc he he') pick ?_
    (fun v i => (hpick v i).2) (load_ok he he' hcaps) hpos ha
    (by omega) (by omega) hr ?_
  · intro v x hv i i' hpk
    apply separate he he' hv
    exact (hpick v i).1.symm.trans ((congrArg side hpk).trans (hpick x i').1)
  rw [total]
  exact hroom

end
#print axioms receive
end RectangularH3.Packet.Shift

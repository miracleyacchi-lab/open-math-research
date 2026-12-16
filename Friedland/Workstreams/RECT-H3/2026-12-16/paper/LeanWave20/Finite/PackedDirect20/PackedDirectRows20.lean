import PackedDirectFold20

namespace RectangularH3.QuotientBinary.Lanes.Direct20
open Binary (accum checkRange)
open FastBinary (Tree)

def cachedZ (Z : Tree) (z W c t : Nat) : Bool :=
  Z.at t == spread W z c (t*c)

def rowSum (U V : Arm) (Z : Tree) (W q t : Nat) :=
  Z.at t * (pick U W q t ^^^ pick V W q t)

def rowCheck (U V : Arm) (Z : Tree) (W c r q : Nat) : Bool :=
  (accum (rowSum U V Z W q) r == Thin19.packedTarget W c q) &&
  checkRange (fun k => digit (Thin19.packedTarget W c q) W k == 2^(q*c+k)) c

private theorem agree {f g : Nat → Nat} {n : Nat} (h : ∀ t<n, f t=g t) :
    accum f n = accum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accum,accum,ih (fun t ht => h t (by omega)), h n (by omega)]

theorem row_sound {D : Reduced} {U V : Arm} {Z : Tree} {W a b c r q : Nat}
    (hr : r≤W) (ha : a≤2^U.depth) (hb : b≤2^V.depth)
    (hu : sparseCheck U W=true) (hv : sparseCheck V W=true)
    (hcu : coeffCheck U D.uc W a q=true) (hcv : coeffCheck V D.vc W b q=true)
    (hiu : ∀ t<r, inverseCheck U D.d.u W a t=true)
    (hiv : ∀ t<r, inverseCheck V D.d.v W b t=true)
    (hz : ∀ t<r, cachedZ Z D.d.z W c t=true)
    (hout : rowCheck U V Z W c r q=true) :
    Thin19.labelsProductCheck D W a b c r q=true := by
  have h : accum (rowSum U V Z W q) r = Thin19.labelsProduct D W a b c r q := by
    unfold Thin19.labelsProduct
    apply agree
    intro t ht
    have ht' := Nat.lt_of_lt_of_le ht hr
    have hz' := hz t ht
    unfold cachedZ at hz'
    rw [rowSum,eq_of_beq hz',pick_eq ha ht' hu hcu (hiu t ht),
      pick_eq hb ht' hv hcv (hiv t ht)]
    rfl
  rw [Thin19.labelsProductCheck,← h]
  exact hout

#print axioms row_sound
end RectangularH3.QuotientBinary.Lanes.Direct20

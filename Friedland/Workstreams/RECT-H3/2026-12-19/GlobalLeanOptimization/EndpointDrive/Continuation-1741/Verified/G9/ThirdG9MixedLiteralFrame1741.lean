import ThirdG9OddActualPairLocal1328
import ThirdG9NormalizedNativeBin1034
import ThirdG9StepBOddGlobal1012
import ThirdG9ActualBridgeFloorPlacement0245

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- Shared literal roster of the differently sized receiver heads. 
The reserve is a single native donor: both bridge endpoints and
both retained books below refer to its original marks. -/
structure G9MixedLiteralFrame1741 (u v t q R c : ℕ) where
  hR : R=u+(t-q)+v*t
  hc : c=u+1+v
  ht : 6≤t
  hqt : q≤t-2
  hu : u%2=1
  d : Fin v
  chosen : Finset (Fin R)
  target : Fin R → Finset (Fin c)
  star : Fin R → Option (Fin c)

namespace G9MixedLiteralFrame1741
variable {u v t q R c : ℕ} (F : G9MixedLiteralFrame1741 u v t q R c)
include F

theorem tpos : 0<t := (show 0<6 by decide).trans_le F.ht
theorem four : 4≤t := (show 4≤6 by decide).trans F.ht
theorem two : 2≤t := (show 2≤6 by decide).trans F.ht
theorem headpos : 0<t-q := by have := F.ht; have := F.hqt; omega
theorem ordinarypos : u-1<u := by have := F.hu; omega

def p : Fin u := ⟨u-1,F.ordinarypos⟩
def a0 : Fin (t-q) := ⟨0,F.headpos⟩
def P : Fin c := g9NativeSpecialReceiver0922 F.hc
def Q : Fin c := g9NativeSingletonReceiver0922 F.hc F.p
def own : Fin R → Fin c := g9NativePhysicalOwners0331 F.hR F.hc
def key : Equiv.Perm (Fin R) := g9NativeChronologicalKey0453 F.hR
def recv : Fin c → Fin c := g9OddNativeReceiverBin0857 F.hc
def mark : G9NativeMark0331 u (t-q) v t ≃ Fin R := g9NativeMarkEquiv0331 u (t-q) v t R F.hR
def alpha : Fin R := g9NativeSpecialLabel0945 F.hR F.a0
def beta : Fin R := F.mark (.inl F.p)
def pen : Fin R := g9NativeWeightLabel0922 F.hR F.tpos F.d 1
def last : Fin R := g9NativeWeightLabel0922 F.hR F.tpos F.d 0

def WP : Finset (Fin R) :=
  (((Finset.univ.filter (fun x => F.own x≠F.P)).erase F.beta).erase F.last).erase F.pen
def WQ : Finset (Fin R) :=
  (((Finset.univ.filter (fun x => F.own x≠F.Q)).erase F.alpha).erase F.last).erase F.pen

def ordP : Fin F.WP.card ≃ ↥F.WP := g9RestrictedChronological0453 F.key F.WP
def ordQ : Fin F.WQ.card ≃ ↥F.WQ := g9RestrictedChronological0453 F.key F.WQ
def partP (k : ℕ) : Fin c :=
  if hk : k<F.WP.card then F.own (F.ordP ⟨k,hk⟩).val else F.P
def chosenP : Finset (Fin R) := Finset.univ.filter (fun x => F.target x={F.P})

def pickP (x : Fin R) : Option (Fin c) := if x∈F.chosenP then some F.P else none
def pickQ (x : Fin R) : Option (Fin c) := if x∈F.chosen then some F.Q else none

abbrev S := G9NativeOrderedEdges1034 F.own F.key
abbrev EP := G9NormalizedNativeBin1034 F.own F.key F.WP F.pickP F.P
abbrev EQ := G9NormalizedNativeBin1034 F.own F.key F.WQ F.pickQ F.Q

def l (e : F.S) : Fin R := (g9_native_weighted_pick1034 F.own F.key e).earlier
def k (e : F.S) : Fin R := (g9_native_weighted_pick1034 F.own F.key e).later
def rev (e : F.S) : Bool := (g9_native_weighted_pick1034 F.own F.key e).reverse

abbrev Slot := G8OriginalStarPlacement0245 F.WP.card F.partP
def shape (slot : F.Slot) := g8_original_star_shape0245 F.partP slot

def RankP (a b : ℕ) : Prop :=
  ∃ raw, Function.Surjective ((g9NormalizedFamily0945
    (I:=Fin (a-(t-q))) (J:=Fin (b-(t-q)))
    (fun e : F.EP => g9NormalizedNativeL1034 e)
    (fun e : F.EP => g9NormalizedNativeK1034 e)
    (fun e : F.EP => e.val.2)).map (eval raw)).mulVec

def RankQ (a b : ℕ) : Prop :=
  ∃ raw, Function.Surjective ((g9NormalizedFamily0945 (I:=Fin (b-1)) (J:=Fin (a-1))
    (fun e : F.EQ => g9NormalizedNativeL1034 e)
    (fun e : F.EQ => g9NormalizedNativeK1034 e)
    (fun e : F.EQ => !e.val.2)).map (eval raw)).mulVec

def Local (a b : ℕ) : Prop :=
  ∃ raw : G9SameOriginalRaw0412 a b R → ℂ,
    Function.Surjective ((g9OriginalRawBlock0453 F.own (g9LiteralMaskedExtra0857 F.target)
      F.l F.k F.rev {F.P,F.Q} (g9OddPairSelect1328 F.recv F.own F.star F.l (F.recv F.P))).map
        (eval raw)).mulVec

end G9MixedLiteralFrame1741

end
end RectangularH3.ThirdG9

import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
namespace N96T0
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev β : Nat := 2^28
def uTape : Nat := 0xa4da3333b100bc083cde4145cf6a066cb0f844b9d9be8a310e24dd965c481f90f93afb98f679485fb3c585efa60d12730c8c01982172868cfa5080424bd469d080b8755782af142ba8b6acd095c53687905180c99e813a90d2a9c22d34a4d7ca51e544ef655733b095e9f917c8be8965df85220af9380181a65471daf793808dced9a9fb4f05b9f3b924ecfd416a148ae20b0b39e9e85cdc6719f08878b4db0482353b0bc6a37c14995ed8c7e210bcae04b53552c8504abd0e2f453f74b501528dccbc6c54fcbabbe44011b1379ee1a7a9cea9c268e3338f8ea3ead2d6da44fddcd2cdc519f5012703f39aba9ee175f393084a8b647cde61d15975dad18ee54d86c13eaffb791b7973ebcf6d1ed652b55b4e47a46f4920c0138911909d995ff42e461db066877a0e803ec634
def vTape : Nat := 0xf836f2c793f2b9e2bf0f6545c9ff85472b81425b18e5fe10e8c5cf8e48f4487caf1767da3b7deee904a3df1e87518d210516d4ebdf812455b7d6a97bb59a56af2e5f6fc911aeb8705e2ef1efed8cb680d08de1a1dea585407d6a5305925de24cf3001de32cf44a2efe8eb1a8cc591a18091080ce8e7f60faf6570408b8
def qTape : Nat := 0x1b2b856e0176c868621c92c75c916dc871931bc8072951b5c05c6e1c528601b1825c4e10193986fa414a785559180b069ac18c1870ef2058079ec1e8b0775b1cd8040ff1a79c81921c6e48acc19934680f213b492fc222a84b9722ad467c81a1ac7d221caa45f311ef147e6c16b0459da1679069a11d97c5a4718658659c181a4686c1dbfc5fab1699860c012d586022185e047be1b6105ac213dc05c8520d7879fa17c406e6a19f50672f19d54927a1af6064a219ea858a41658470231484474dd18ec462ef1ef14746f1d99077b015d24681f1653c66f919ea47f621da7c50de19c8c771618464667a170804fe7194bc6d3c1d8e85cd71985465db217788bd422f2c7faf1ec4c7e8d1d00873051b28c525016d786bff1c85c72d01605c6c021917872081dcb066da1f07c657a1b14853941cfb0787c167405c191905c6bd71778c791a1f9f0819520e947dc01dc504090178b470c218c3c7223177805ef01c6e47ef21d93040c3251a068ee1a6ec761c1b3b459e71ba6c7b1115a1056cf16a2c708e1c57057a51ac946163192fc65d01f1545e9e1c0707217196e872111c8e05a1a230a06bc31820074aa2056c76211749471621ca6868651a09c8f3f1ac4462641c5d851b116804704c1603871241796860d91dba86d7d1f74c7a75182a868801748069931aa3c822b1dfec56181ce4c7c341879867d7188684bbf1b1d874421e47853e7183cc6003206e08bab206807a491ea2082c61b0747224
def leftRow (r : Fin 2) (i : Dt × Qt) : Nat := readWord uTape 10 (120*r.val+24*i.1.val+i.2.val) % 1009
def vWeight (r : Fin 2) (d : Dt) (g : Gt) : Nat := readWord vTape 10 (50*r.val+10*d.val+g.val) % 1009
def target (r : Fin 2) (t : Ot) (k : Gt) : Nat := if 10*t.val+k.val = 96+r.val then 1 else 0
def quotient (r : Fin 2) (t : Ot) (k : Gt) : Nat := readWord qTape 18 (120*r.val+10*t.val+k.val)
abbrev Idx := Dt × (Qt ⊕ Gt)
def coordinate (i : Idx) : Et := Sum.elim (eta i.1) (pi i.1) i.2
def aNat (r : Fin 2) (t : Ot) (i : Idx) : Nat :=
  ((L i.1 (.inr t)).toNat * Sum.elim (fun q => leftRow r (i.1,q)) (vWeight r i.1) i.2) % 1009

theorem vCast : ∀ (r : Fin 2) d g, (vWeight r d g : ZMod 1009) =
    -(∑ q : Qt, (leftRow r (d,q) : ZMod 1009) * H (.inl d) (eta d q) g) := by decide +kernel
theorem aCast (r : Fin 2) (d : Dt) (t : Ot) (i : Qt ⊕ Gt) :
    (aNat r t (d,i) : ZMod 1009) =
      (L d (.inr t) : ZMod 1009) *
        Sum.elim (fun q => (leftRow r (d,q) : ZMod 1009)) (fun g => (vWeight r d g : ZMod 1009)) i := by
  have hl : ((L d (.inr t)).toNat : ZMod 1009) = (L d (.inr t) : ZMod 1009) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun x : Int => (x : ZMod 1009)) (Int.toNat_of_nonneg (lPos _ _))
  cases i <;> simp only [aNat, ZMod.natCast_mod, Nat.cast_mul, hl, Sum.elim_inl, Sum.elim_inr]
theorem packedD0 (r : Fin 2) (b : Fin 6) :
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Idx, aNat r t i * pack β (List.ofFn (Hnat (.inr t) (coordinate i)))) =
    pack β (List.ofFn (target r t)) + 1009 * pack β (List.ofFn (quotient r t)) := by
  fin_cases r
  all_goals fin_cases b
  all_goals decide +kernel

theorem folded_matches_target1522 (r : Fin 2) (b : Fin 6) (k : Gt) :
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Idx, (aNat r t i : ZMod 1009) * H (.inr t) (coordinate i) k) =
      (target r t k : ZMod 1009) := by
  let t : Ot := ⟨0+b.val, by omega⟩
  have hh := zmod_product_row_of_exact_pack (B:=β) (p:=1009) (by decide)
    (aNat r t) (fun i => Hnat (.inr t) (coordinate i)) (target r t) (quotient r t)
  have hb (j : Gt) : (∑ i : Idx, aNat r t i * Hnat (.inr t) (coordinate i) j) < β := by
    calc
      _ ≤ ∑ _ : Idx, 1008*1008 := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (Hnat_bound _ _ _)
      _ = 170*(1008*1008) := by simp
      _ < β := by decide
  have htarget (j : Gt) : target r t j < 1009 := by unfold target; split <;> decide
  have hcarry (j : Gt) : target r t j + 1009*quotient r t j < β := by
    have hq : quotient r t j < 2^18 := Nat.mod_lt _ (by decide)
    change _ < 268435456
    unfold target
    split <;> omega
  have hp := hh hb htarget hcarry (packedD0 r b) k
  change (∑ i : Idx, (aNat r t i : ZMod 1009) * H (.inr t) (coordinate i) k) =
    (target r t k : ZMod 1009) at hp
  exact hp

#print axioms folded_matches_target1522
end
end N96T0
end RectangularH3.BandCoordinate.Mixed1522

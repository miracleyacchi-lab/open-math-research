import Init.Omega
import Lean
import Lean.Elab.Tactic.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

-- Isolated source: Seven39OrbitLocal
section




namespace RectangularH3.Seven39Orbit
open Matrix
theorem vander_onto {K : Type*} [Field K] {n : ℕ} (ω : Fin n → K)
    (hi : Function.Injective ω) (y : Fin n → K) :
    ∃ w : Fin n → K, ∀ i, (∑ j : Fin n,(ω i)^j.val * w j) = y i := by
  have h := Matrix.det_vandermonde_ne_zero_iff.mpr hi
  have hs : Function.Surjective (Matrix.vandermonde ω).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  obtain ⟨w,hw⟩ := hs y
  exact ⟨w, fun i => congrFun hw i⟩

theorem pow_class {K : Type*} [Monoid K] (ρ : K) {d : ℕ}
    (h : ρ^d=1) (n : ℕ) : ρ ^ n = ρ ^ (n%d) := by
  conv_lhs => rw [← Nat.div_add_mod n d]
  rw [pow_add,pow_mul,h,one_pow,one_mul]

def localX {K : Type*} [Monoid K] (ρ σ : K)
   (u v : Fin 7 → ℕ) (t : Fin 13 × Fin 10) (a : Fin 7) : K :=
  (ρ ^ u a)^t.1.val * (σ ^ v a)^t.2.val
def localY {K : Type*} [Monoid K] (σ : K)
   (b : Fin 3 → ℕ) (t : Fin 13 × Fin 10) (β : Fin 3) : K := (σ ^ b β)^t.2.val
def localZ {K : Type*} [Monoid K] (ρ : K)
   (c : Fin 4 → ℕ) (t : Fin 13 × Fin 10) (γ : Fin 4) : K := (ρ ^ c γ)^t.1.val

theorem local_from_incidence {K : Type*} [Field K] (ρ σ : K)
    (hr : ρ ^ 13=1) (hs : σ ^ 10=1) (hr0 : ρ ≠ 0) (hs0 : σ ≠ 0)
    (hρ : Function.Injective (fun l : Fin 13 => ρ^l.val))
    (hσ : Function.Injective (fun l : Fin 10 => σ^l.val))
    (u v : Fin 7→ℕ) (b : Fin 3→ℕ) (c : Fin 4→ℕ)
    (P : ∀ T : Fin 7→Fin 3→Fin 4→K,
      ∃ A : Fin 7→K, ∃ B : Fin 3→Fin 13→K, ∃ C : Fin 4→Fin 10→K,
        ∀ a β γ, A a + B β ⟨(u a+c γ)%13, by omega⟩ +
                       C γ ⟨(v a+b β)%10, by omega⟩ = T a β γ)
    (i : Fin 13) (j : Fin 10) (Q : Fin 7→Fin 3→Fin 4→K) :
    ∃ va : Fin 7→K, ∃ vb : Fin 13→Fin 3→K, ∃ vc : Fin 10→Fin 4→K,
      ∀ a β γ, va a * localY σ b (i,j) β * localZ ρ c (i,j) γ +
        (∑ s : Fin 13, localX ρ σ u v (s,j) a * vb s β * localZ ρ c (s,j) γ) +
        (∑ t : Fin 10, localX ρ σ u v (i,t) a * localY σ b (i,t) β * vc t γ)
        = Q a β γ := by
  let fi (a : Fin 7) (γ : Fin 4) : Fin 13 := ⟨(u a+c γ)%13, by omega⟩
  let fj (a : Fin 7) (β : Fin 3) : Fin 10 := ⟨(v a+b β)%10, by omega⟩
  let R (a : Fin 7) (γ : Fin 4) (s : Fin 13) := (ρ^(fi a γ).val)^s.val
  let S (a : Fin 7) (β : Fin 3) (t : Fin 10) := (σ^(fj a β).val)^t.val
  have main (a : Fin 7) (β : Fin 3) (γ : Fin 4) (s : Fin 13) (t : Fin 10) :
      localX ρ σ u v (s,t) a * localY σ b (s,t) β * localZ ρ c (s,t) γ =
        R a γ s * S a β t := by
    have hx : (ρ^u a)^s.val * (ρ^c γ)^s.val = R a γ s := by
      rw [← mul_pow, ← pow_add, pow_class ρ hr (u a+c γ)]
    have hy : (σ^v a)^t.val * (σ^b β)^t.val = S a β t := by
      rw [← mul_pow, ← pow_add, pow_class σ hs (v a+b β)]
    rw [← hx, ← hy]
    simp only [localX,localY,localZ]
    ring
  let M (a : Fin 7) (β : Fin 3) (γ : Fin 4) := R a γ i * S a β j
  have hM (a : Fin 7) (β : Fin 3) (γ : Fin 4) : M a β γ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hr0)) (pow_ne_zero _ (pow_ne_zero _ hs0))
  obtain ⟨A,B,C,hABC⟩ := P (fun a β γ => Q a β γ / M a β γ)
  have bh (β : Fin 3) : ∃ w : Fin 13→K, ∀ f : Fin 13,
      (∑ s : Fin 13,(ρ ^ f.val)^s.val * w s) = (ρ ^ f.val)^i.val * B β f :=
    vander_onto _ hρ (fun f => (ρ^f.val)^i.val * B β f)
  have ch (γ : Fin 4) : ∃ w : Fin 10→K, ∀ f : Fin 10,
      (∑ t : Fin 10,(σ ^ f.val)^t.val * w t) = (σ ^ f.val)^j.val * C γ f :=
    vander_onto _ hσ (fun f => (σ^f.val)^j.val * C γ f)
  choose BW hBW using bh
  choose CW hCW using ch
  refine ⟨fun a => localX ρ σ u v (i,j) a * A a,
          fun s β => localY σ b (i,j) β * BW β s,
          fun t γ => localZ ρ c (i,j) γ * CW γ t, ?_⟩
  intro a β γ
  have hB : (∑ s : Fin 13, localX ρ σ u v (s,j) a *
        (localY σ b (i,j) β * BW β s) * localZ ρ c (s,j) γ) =
      M a β γ * B β (fi a γ) := by
    calc
      _ = ∑ s : Fin 13, S a β j * (R a γ s * BW β s) := by
        apply Finset.sum_congr rfl
        intro s _
        change localX ρ σ u v (s,j) a * (localY σ b (s,j) β * BW β s) *
           localZ ρ c (s,j) γ = _
        rw [show localX ρ σ u v (s,j) a * (localY σ b (s,j) β * BW β s) *
           localZ ρ c (s,j) γ =
             (localX ρ σ u v (s,j) a * localY σ b (s,j) β * localZ ρ c (s,j) γ) *
              BW β s by ring, main]
        ring
      _ = S a β j * ∑ s : Fin 13, R a γ s * BW β s := by rw [Finset.mul_sum]
      _ = _ := by
        have hh : (∑ s : Fin 13, R a γ s * BW β s) = R a γ i * B β (fi a γ) :=
          hBW β (fi a γ)
        rw [hh]
        dsimp only [M]
        ring
  have hC : (∑ t : Fin 10, localX ρ σ u v (i,t) a * localY σ b (i,t) β *
        (localZ ρ c (i,j) γ * CW γ t)) = M a β γ * C γ (fj a β) := by
    calc
      _ = ∑ t : Fin 10, R a γ i * (S a β t * CW γ t) := by
        apply Finset.sum_congr rfl
        intro t _
        change localX ρ σ u v (i,t) a * localY σ b (i,t) β *
           (localZ ρ c (i,t) γ * CW γ t) = _
        rw [← mul_assoc, main]
        ring
      _ = R a γ i * ∑ t : Fin 10, S a β t * CW γ t := by rw [Finset.mul_sum]
      _ = _ := by
        have hh : (∑ t : Fin 10, S a β t * CW γ t) = S a β j * C γ (fj a β) :=
          hCW γ (fj a β)
        rw [hh]
        dsimp only [M]
        ring
  rw [hB,hC]
  calc
    _ = M a β γ * (A a + B β (fi a γ) + C γ (fj a β)) := by
      rw [show (localX ρ σ u v (i,j) a * A a) * localY σ b (i,j) β *
           localZ ρ c (i,j) γ = (localX ρ σ u v (i,j) a * localY σ b (i,j) β *
             localZ ρ c (i,j) γ) * A a by ring, main]
      dsimp only [M]
      ring
    _ = _ := by
      have hh : A a + B β (fi a γ) + C γ (fj a β) = Q a β γ / M a β γ :=
        hABC a β γ
      rw [hh]
      field_simp [hM a β γ]
end RectangularH3.Seven39Orbit

end

-- Isolated source: Packed3BigCore
section

/-! Kernel-only certificate checker. Row entries are base-eight digits;
matrix entries are interpreted modulo five, including noncanonical digits. -/
namespace RectangularH3.Packed3Big

inductive Tree where
  | leaf : Nat → Tree
  | fork : Tree → Tree → Tree
  | window : Tree → Nat → Tree

def Tree.at (A : Tree) (i : Nat) : Nat :=
  match A with
  | .leaf n => n
  | .fork l r => if i % 2 = 0 then l.at (i/2) else r.at (i/2)
  | .window X s => X.at (s+i)

def entry (A : Tree) (i j : Nat) : Nat :=
  (A.at i >>> (3*j)) % 8

def dots (A B : Tree) (i j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => dots A B i j k + entry A i k * entry B k j

def verifyRange (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => verifyRange P n && P n

def checkRow (A B C : Tree) (k n i : Nat) : Bool :=
  verifyRange (fun j => (dots A B i j k) % 3 == (entry C i j) % 3) n

def checkBlock (A B C : Tree) (k n start count : Nat) : Bool :=
  verifyRange (fun i => checkRow A B C k n (start+i)) count

def zeroBlock (A B : Tree) (k n start count : Nat) : Bool :=
  verifyRange (fun q => verifyRange (fun j => dots A B (start+q) j k % 3 == 0) n) count

def oneBlock (A B : Tree) (k n start count : Nat) : Bool :=
  verifyRange (fun q => verifyRange (fun j => dots A B (start+q) j k % 3 ==
     (if start+q = j then 1 else 0)) n) count

theorem verifyRange_at {P : Nat → Bool} {n i : Nat}
    (h : verifyRange P n = true) (hi : i < n) : P i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rw [verifyRange,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · exact ih h.1 hlt
    · exact h.2

theorem checkedRow {A B C : Tree} {k n i j : Nat}
    (h : checkRow A B C k n i = true) (hj : j < n) :
    (dots A B i j k) % 3 = (entry C i j) % 3 :=
  eq_of_beq (verifyRange_at (P := fun j => (dots A B i j k) % 3 == (entry C i j) % 3) h hj)

theorem checkedBlock {A B C : Tree} {k n start count : Nat}
    (h : checkBlock A B C k n start count = true) {i : Nat}
    (h₀ : start ≤ i) (h₁ : i < start+count) : checkRow A B C k n i = true := by
  have hp := verifyRange_at (P := fun j => checkRow A B C k n (start+j)) h (i := i-start) (by omega)
  rwa [Nat.add_sub_of_le h₀] at hp

theorem checkedZero {A B : Tree} {k n start count i j : Nat}
    (h : zeroBlock A B k n start count = true)
    (h₀ : start ≤ i) (h₁ : i < start+count) (hj : j < n) :
    dots A B i j k % 3 = 0 := by
  have hp := verifyRange_at
    (P := fun q => verifyRange (fun j => dots A B (start+q) j k % 3 == 0) n) h
    (i := i-start) (by omega)
  rw [Nat.add_sub_of_le h₀] at hp
  exact eq_of_beq (verifyRange_at (P := fun j => dots A B i j k % 3 == 0) hp hj)

theorem checkedOne {A B : Tree} {k n start count i j : Nat}
    (h : oneBlock A B k n start count = true)
    (h₀ : start ≤ i) (h₁ : i < start+count) (hj : j < n) :
    dots A B i j k % 3 = if i = j then 1 else 0 := by
  have hp := verifyRange_at
    (P := fun q => verifyRange (fun j => dots A B (start+q) j k % 3 ==
        (if start+q = j then 1 else 0)) n) h (i := i-start) (by omega)
  rw [Nat.add_sub_of_le h₀] at hp
  exact eq_of_beq (verifyRange_at (P := fun j => dots A B i j k % 3 ==
     (if i = j then 1 else 0)) hp hj)

end RectangularH3.Packed3Big

end

-- Isolated source: KernelBool
section

open Lean Lean.Elab.Tactic

/-!
This tactic assigns the literal proof `Eq.refl Bool.true` without
doing an additional pre-kernel definitional-equality check. The Lean
kernel still checks every emitted theorem statement. If the Boolean
does not reduce to true, the declaration is rejected.
-/
elab "kernel_bool_refl" : tactic => do
  let g ← getMainGoal
  g.assign (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true))
  replaceMainGoal []

theorem trueTest : (1+2 == 3) = true := by kernel_bool_refl

end

-- Isolated source: Seven39OrbitNum
section


namespace RectangularH3.Seven39Orbit.Num
open Packed3Big (Tree verifyRange verifyRange_at)
def u (k : Nat) := ([9,10,3,8,7,0,11] : List Nat)[k]?.getD 0
def v (k : Nat) := ([3,2,6,4,1,5,9] : List Nat)[k]?.getD 0
def bExp (k : Nat) := ([7,0,2] : List Nat)[k]?.getD 0
def cExp (k : Nat) := ([9,2,7,1] : List Nat)[k]?.getD 0
def acol (r : Nat) := r/12
def bcol (r : Nat) := 7+13*(r/4%3)+(u (r/12)+cExp (r%4))%13
def ccol (r : Nat) := 46+10*(r%4)+(v (r/12)+bExp (r/4%3))%10
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

def inverseWords : Tree := .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f2300000173000059520028000000006a006304215b3c000000310000195f5f00621f005200492020201e0064472424002164005b313a3b4f5f312a6363650062284700001000001900207f3424215900000000) (.leaf 0x5a1c0000822200005d26006f000000003400584638146b0000007100004f1212004b5a0012007f2b2b2b5a002918717100382a00145d046c34125d26585829004b6f1800006100004f002b3d4f71385d00000000)) (.leaf 0xd7c0000003400002e1b0000000000004f002e6f70002d0000002e000034424200130d005500625555550e0076564141007076000068212e764268552e2e750013005600004f0000340055140d41702e00000000)) (.fork (.fork (.leaf 0x7b5c00000032000066560047000000004c005763373c100000001f0000377777004c7c006400152c2c2c7c0008730c0c003707003c2d6e1026772d1d575707004c4773000051000037002c205d0c376600000000) (.leaf 0x633100008200000031420000000000004200735111007200000031000041212100726300520031101110630020116262001120000041527321214152737320007200110000000000410010326262113100000000)) (.leaf 0x423c0000822600004f320065000000003a00687e481e020100006d0000496d6d003b41001600751b1b1b420041811616004842001e510e03106d5134686841003b658100005d000049001b057316484f00000000))) (.fork (.fork (.fork (.leaf 0x671f0000000a000070600029000000000f00393b195a10000000470000748181006b67003c007a4a4a4a68001c73020200181c005a2309100881231339391b006a2973000079000074004a487b02197000000000) (.leaf 0x1f800000821600004602000a000000002200696149795e0000003c0000610808003a1f0047005c1a1a1a1f0064257b7b004964007982275f1e08813d696964003a0a2500006d000061001a22657b494600000000)) (.leaf 0x555d0001002800001779001e000000003c003f088065210000007c00004737370003550007003f44444456002e624c4b00802e00650a442160370a6c3f3f2d00031e6200005b00004700447b234c801700000000)) (.fork (.leaf 0x3a1f0000000c0000172500650000000012007268721e0d000000360000710a0a00113a004d00231111113b0049767979007249001f5e600d160a5e6c7272480011657600007700007100111b6d79721700000000) (.leaf 0x6616000000570000083f006f00000000820003332314170000001c00000153530060660067005f80808066001d6c303000231d00144424172753447b03031d00606f6c00822c0000010080505c30230800000100)))) (.fork (.fork (.fork (.fork (.leaf 0x310b0000012f000043070050000000000300575d143308000000760000807d7d006f31000d00722c2c2c3000527b060600145200337c1107297d7c40575753006f507b000054000080002c265a06144300000000) (.leaf 0x472b0000823000000b50000a0000000008002e675079230000000000007b4a4a0033470000003b55555547003c60393900503c00783348247a4a33782e2e3c00330b6000005300007b00551c0939500b00000000)) (.leaf 0x4b800000001400001c3d0051000000001e0030357232620000004e0100657e7e00114b0035002f5353534c003821050500723800324654620f7e46673030370011512100006f00006500534e7405721b00000000)) (.fork (.fork (.leaf 0x2f420000007b01001d6b00140000000076006313626f4f0000000900000d505000212f007a0014202020300054343333006254006f186f4f485018676363530021143400000882000d0020703b33621c00000000) (.leaf 0x3b450000826900002b760000000000005c006c0a4b006c0000002b000027626200383b005800111617173b0048172121014b4800000d726d48620d586c6c480038001700001a0000270017793b214b2b00000000)) (.leaf 0x1a0f0000820c0000076600650000000054002078411e3e0000002500002f2b2b00421a005e00136363631a0069455858004169001e1d703f372b1d7c2020690042654500007700002f00630b4c58410700000000))) (.fork (.fork (.fork (.leaf 0x717f0000001e00006b1a0079000000002d00480e270a52000000750000563a3a005c71000e00063b3b3b720012314949002712000a697d52583a6a18484811005c7931000065000056003b752b49276b00000000) (.leaf 0x75f0000821b0000790d000000000000280038581700370000007900005b6362006c07000a00114b4b4b07007c4c202100177c00007672387d62760a38387c006c004c00006800005b004b2b0621177901000000)) (.leaf 0x1e190000003c00007433006f000000005b002d7e2e144100000005000028333300551e007e002d5655561f0065425050002e6500145056416f33500f2e2d6400556f4200004700002800560514502e7400000000)) (.fork (.leaf 0x447f00000020000012610033000000003100813a82504e0000006200015247470001450021003202020245003e353c3c00823e005022514e6747227181813e000133350000630000520002491c3c821200000000) (.leaf 0x814a0000823c00002275006f000000001a001d4c3f1430000000360000695454004481004d005e666666820002532f2f003f0200140e25310d540e611d1d0200446f53000047000069006637762f3f2200000000))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x5c7b0000014300004e02001e000000006300351f556518000000300000201616002e5c0053000e4e4e4e5b00276b6d6d005527006581751759168135353528002e1e6b000040000020004e642a6d554e00000000) (.leaf 0x39730000827f00001f36000a000000003c00423a217937000000150000470808006239826e001b4141413a004a4c7b7b00214a01794d683804084d6442424900620a4c0000040000470041497f7b211f00010000)) (.leaf 0x5710000000900003f1f0029000000005100496c095a20000001160000326061007a05006d00483a3a3a06007e63232200097e005a643b206a60644449497d007a296300007a000032003a171922093f00000000)) (.fork (.fork (.leaf 0x814a0000823c00002275006f000000001a001d4c3f1430000000360000695454004481004d005e666666820002532f2f003f0200140e25310d540e611d1d0100446f53000147000069006637762f3f2200000000) (.leaf 0x706c0000823400001e5c0000000000000e005f7f3f005e0000001d000075636300447000660052242424700013252020003f13000027315f146327655f5f130044002500004f0000750024046f203f1e00000000)) (.leaf 0x4f360000825a00007d4c0065000000000600136a351e300000001700007d2c2c004e4f006c00547070704f0134535757003534001d372f31032c3706131334004e655300002900007d0070198057357d00000000))) (.fork (.fork (.fork (.leaf 0x2b700000001400000b7e005100000000600061454132100000003d0000231c1c00422b0146001f2222222b00587367670041588232056410301c05786161580042517300006f00002300223e5367410b00000000) (.leaf 0x6e590000824a0000531c000a000000007100766e56796b000000490000120808002d6e003a001a0d0d0d6e0015187b7b005715007967696c52086730767615002d0a18000039000012000d15317b565300000000)) (.leaf 0x196c00000032000076150047000000000a002653683c62000000300000795656001b19005400255d5d5d1a006a212d2d00686a003c6e5e6205566e0d262669001b4721000051000079005d307e2d687600000000)) (.fork (.leaf 0x3f0e0000001600005643000a00000000630038517a792e8200004c0000206a6a0009400037006c4b4b4b400044551919007a43007940172e806a402d38384300090a5501006d000020004b3203197a5600000000) (.leaf 0x7451000082080000775a006f000000004e007260521403000000080000351212003174007b007f11111174000f80717100520f00142904031a12290c72720f00316f8100007b0000350011236971527700000000)))) (.fork (.fork (.fork (.fork (.leaf 0x76070000014f00005568000000000000340055141300560000005500004f4141007076002e00212e2e2e75000d2d424200130d00001b62550d411b2e55550e0070002d00003400004f002e6f7642135500000000) (.leaf 0x1204000082650000186a000a0000000056003b755c79310000000e00002d49490027120075007d474848120071523a3a005c7100791906322b49196b3b3c7100270a5200001e00002d00480e583a5c1800000000)) (.leaf 0x506f0000001e00005b5b0079000000006f00791e790a00000000650000145b5b000a50001e00790a0a0a510033002828007933000a280a00795b2828797932000a7900000065000014000a650a28795b00000000)) (.fork (.leaf 0x77510000000100007c07003d0000000045004a5d4b460c0000003f00003e70700038770044007d3a393a78000c771313004b0c00467c060c71707c074a490b00383d7700008200003e00392612134b7c00000000) (.leaf 0x2708000082400000358100650000000020004e642e1e6b000000530000636d6d0055270030007535353528005c181616002e5c011e020e6c2a6d024e4e4e5b0055651800004300006300351f59162e3500000000))) (.fork (.fork (.fork (.leaf 0x766d0000002800002738001f000000007e000e7a2f6572000000090000051717005476007a004f75757577000d116c6c002f0d00654b34723f174b5c0e0e0c00541e1100005b000005007509446c2f2700000000) (.leaf 0x56790000824e00004528000000000000770003236700020000004500000c6363001c56003e001080808056002d81202000672d00005b73032e635b3e03032d001d008100003500000c0080605520664500000000)) (.leaf 0x766400008275000042170065000000006f005b713b1e78000000600000146d6d0048760023003428282876000d0b1616003b0d001e6c4f795f6d6b415b5b0d0048650b00000e00001400281224163b4200000001)) (.fork (.leaf 0x80b0000002a0000727f005b000000008100680368280d000000170000026565001b08006c00191b1b1b09007b761e1e00687b0028046a0d0c65041168687a001b5b76000059000002001b80771e687200000000) (.leaf 0x4d230000827000002f0c006f0000000069002a594c143d0000004300001a545400374d0040001d5959594d0036462f2f004c36001477673e415477542a2a3600376f4600001300001a00592a422f4c2f00000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x239000001470000610e00140000000069006637446f530000004d00001a2f2f003f02003600251d1d1d010081305454004481006f755e52762f7522666682003f143000003c00001a001d4c0d54446100000000) (.leaf 0x613a0000823c00001133006f000000005c004e5c0e1461000000250000277575007561005e004e353535610022220e0e000e2200145035622e7550714e4e2200756f22000047010027003527550e0e1200000000)) (.leaf 0x6428010000460000515100140000000028001447146f000000003d00005b5051006f64004600146f6f6f65001f00323200141f006f326f001451323214141e006f140000003d00005b006f3c6f32145100000000)) (.fork (.fork (.leaf 0x5d010000007800003424005b0000000074006b274b28100000005c00000f444500385d002700291818185e0026733f3e004b2600285f5a103a455f4f6b6b2500385b7300000b00000f00185c493e4b3400000000) (.leaf 0x282e0000821a0000484f0000000000006a004806070047000000480000194242007c28003b00623b3b3b28005b3c414100075b00003421485c42343b48485b007c003c00006900001a003b7d2741074800000000)) (.leaf 0x77b000082400000243f00650000000062007f74801e19000000420000210b0b0003070041006504040407007c6a787800807c001e441e1a4b0b445f7f7f7c0003656a00004300002100040f3878802500000000))) (.fork (.fork (.fork (.leaf 0x49470000005000003e2e003d0000000038004d812d46100000000100004b4f4f0056490082000b3636364a003a743434002d3a00465578101c4f55454d4d3900563d7300003300004b00360267342d3e00000000) (.leaf 0x683b0082823000001b0f000b000100004a008056827874000000100000392a2a0001680073004b03030368001b0f595a00821b0078743875592a746880801b00010b0f00005300003900032d2a59821b00000000)) (.leaf 0x79230000006e000005470033000000006500742d7550410001005500001e4747000e79002e00730f0f0f7a000a423c3c00750a00503c104132473c7e747409000e334200001500001e000f56503c750500000000)) (.fork (.leaf 0x5d6800000053000006750079000000003a00240b650a2e000000100000491919001e5d007300585f5f5f5e0026556a6a006526000a0e2b2e6c190e7d242425001e7955000030000049005f78176a650600000000) (.leaf 0x2c54000082710000604d006f0000000027001a285c142d0000007400005c757400272c000f004e6969692c0057560f0f005c57001436352e627436231a1a5700276f5600001200005c00695b210f5c6000000000)))) (.fork (.fork (.fork (.fork (.leaf 0x496e0000012b0000517e005a00000000800047250429710000007a0000032222007f490009007c3c3c3c48003a12616100043a00290507704d22053247473b007f5a12000058000003003c5e3661045100000000) (.leaf 0x4d070000824b0000015d000a000000002f00663d66795b0000007a0000542928001d4d0009004c1d1d1d4d0036285a5b006636007926375c73292682666636001d0a28000038000054001d46105b660100000000)) (.leaf 0x6f460000005a00000a0b0065000000004700655a661e820000002800003c0b0b001d6f005b00641f1e1e700014017878006614001e781f82650b7879656513001d650100002900003c001e291e78660a00000000)) (.fork (.fork (.leaf 0x126a0000003e00006d390029000000001d007758785a4e000000440000671f1f000b12003f00280c0c0c130071356464007871005a4a5b4e5d1f4a16777770000b2935000045000066000c2b2664786d00000000) (.leaf 0x0)) (.leaf 0x212c0000822600003f730065000000017c00160b171e330000005c0000070b0b006c21002600656d6d6d210062507878001762001e101e34310b1044161662006c655000005d000007006d785278173f00000000))) (.fork (.fork (.fork (.leaf 0x1203000000640082186b000b0000000056013b745e78300000000d01002d4a4a0025120076007b484848130071533939005e7100781808302b4a186b3b3b7000250b5300001f00012d82480f58395e1700000000) (.leaf 0xe7c0000823400002e1b0000000000004f002e6f70002d0000002e000034424200130d005500625555550e0076564141007076000068212e764268552e2e750013005600004f0000340055140d41702e00000000)) (.leaf 0x0)) (.fork (.leaf 0x2624000000660000632f00470000000059001281133c4e0000001c00002a15150070260067004671717127005d356e6e00135d003c543d4e7b15542012125c0070473500001d00002a007102086e136300000000) (.leaf 0x46470000825700003981006f00000000410076013414060000004d0000427474004f460036000d0d0e0d46003d7d0f0f00343d00140276074874024a75763d004f6f7d00002c000042000e823b0f343900000000))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x7d2e0000011d00007212003c000000006b0081345f4746000000360000184d4d00247d004d000c0202027c00063d3636005f0600477177456a4d711181810700243c3d00006600001800024f19365f7200000000) (.leaf 0x400e0000821600005643000a00000000630038517a792d0000004c0000206a6a0009400037006c4b4b4b400043561919007a43007940172e806a402d38384300090a5600006d000020004b3203197a5600000000)) (.leaf 0x6a580000005000004e6f003d0000000079001c715e46620000001100000a2e2e00256a0072011b6767676b0019215555005e1900461368627e2e14351c1c1800253d2100003300000a00671205555e4e00000000)) (.fork (.fork (.leaf 0x201000000000000011420000000000004100527331005200000011000042626200522000720010313131210063312121003163000041735262624173525262005200310000000000420031102121311000000000) (.leaf 0x35270000824f00007669000001000000350076757600750000827600004e0100000d35000d00420d0d0d35004e0e820000764e00001a41764f011a0d76764e000d000e00003400004e000d0e3400767600000000)) (.leaf 0x147400008275000052590065000000002d002a616c1e47000000700000564c4c0017140013004459595914006f3c3737006c6f001e2a3f483e4c2a312a2a6f0017653c00000e00005600592345376c5200000000))) (.fork (.fork (.fork (.leaf 0x4e360000005a00007d4c0065000000000500136b341e310000001800007e2b2b004f4e006b00547070704f0035525858003435001e372f31032b3706131334004f655200002900007e0070188058347d00000000) (.leaf 0x33140000826500002829000a0000000015000a640b79820000001e00006e29290078330065000a797979330050015a5a000b5000795a79000a295a5b0a0a5000780a0100001f00006e00791f795a0b2800000000)) (.leaf 0x3c320000007900006565005b0000000032005b795b28000000000a000051656500283c0079005b2828283d0047001e1e005b4700281e28005b651e1e5b5b4600285b0000000a00005100280a281e5b6500000000)) (.fork (.leaf 0x21350000005c00002411001f0000000008014c140c642d0000000501007b3838007721007e007f373737220062564b4b000c62006472042d1138725f4c4c6100771f5600002700007b82376f724b0c2300000000) (.leaf 0x390c0000822200004d67006f00000000760006560714190000006100000d3333007c390022006f7d7d7d39004a6a505000074a00141c141a55331c3606064a007c6f6a00006100000d007d2d2e50074d00000000)))) (.fork (.fork (.fork (.fork (.leaf 0x4359000000470000820f01140000000069000416246f730000006e00001a7171005f43001500457f7f7f440040101212002440006f743d733571740104043f005f141000003c00001a007f6d4e12248200000000) (.leaf 0x19630000827f00000e77000a000000007e00734a737968000000048200052929001019007f000b10101019006a1b5a5a00736a00790c786925290c7573736a00100a1b0000040000050110395e5a730f00000000)) (.leaf 0x32140000006500002829000a0000000014000a650a79000000001f00006f28280079320064000a797979338251005b5b000a51007a5a79000a285a5b0a0a5001790a0000001e00006f00791e795b0a2800000000)) (.fork (.leaf 0x175900000048000029570051000000006d003d427f326f0000005b0000167e7f0004170028007146464618006c140504007f6c00322c126f447e2c5a3d3d6b0004511400003b0000160046413f057f2900000000) (.leaf 0x6f470000825b00010a0a0064000000004782655b641f000000002982003c0a0a001f6f005a00661e1e1e6f0014007979006414001f791d01650a7979656514001f640000002800003c011e281e79640b00000000))) (.fork (.fork (.fork (.leaf 0x17330000006e000015060033000000002400431c24500f0000006500005f2727015f17001e000041404018006c745c5c82246c00507d000f12277d6e43436b005f337400001500005f004067715c241500000000) (.leaf 0x5c550000826900003b350000000000001b003b7c7d003a0000003b000068424200065c004800214848485c0027494141007d2700004e623b28424e483b3b270006004900001a0000680048075c417d3b00000000)) (.leaf 0x3b1f0000820c0000172500650000000013007267731e0c000000350000700b0b00103b004e00231111113b0048777879007348001e5e600d160b5e6c7272480010657700007700007000111c6d78731700000000)) (.fork (.leaf 0x2b54000000710000604d006f0000000026001a295b142e0000007400005d747400282b000f004e6969692c0058550f0f005b58001436352e627436231a1a5700286f5500001200005d00695a210f5c6000000000) (.leaf 0x53400000820800006719006f000001000d0020702114330000007b00007633330062530008826f63636353003050505000213000146b14343b336a1c20203000626f5000007b0000760063134850216700000000))))))

def octet (k j : Nat) : Nat := (inverseWords.at k >>> (8*j)) % 256
def good (i j : Nat) : Bool :=
  (octet (acol i) j+octet (bcol i) j+octet (ccol i) j)%131 ==
    (if i=j then 1 else 0)
def goodBlock (start count : Nat) : Bool :=
  verifyRange (fun k => verifyRange (good (start+k)) 84) count
theorem good_at {s n i j : Nat} (h : goodBlock s n=true)
    (hi : s ≤ i) (hir : i<s+n) (hj : j<84) : good i j=true := by
  have hp := verifyRange_at
    (P:=fun k => verifyRange (good (s+k)) 84) h (i:=i-s) (by omega)
  rw [Nat.add_sub_of_le hi] at hp
  exact verifyRange_at hp hj

theorem checked0 : goodBlock 0 7=true := by kernel_bool_refl
theorem checked7 : goodBlock 7 7=true := by kernel_bool_refl
theorem checked14 : goodBlock 14 7=true := by kernel_bool_refl
theorem checked21 : goodBlock 21 7=true := by kernel_bool_refl
theorem checked28 : goodBlock 28 7=true := by kernel_bool_refl
theorem checked35 : goodBlock 35 7=true := by kernel_bool_refl
theorem checked42 : goodBlock 42 7=true := by kernel_bool_refl
theorem checked49 : goodBlock 49 7=true := by kernel_bool_refl
theorem checked56 : goodBlock 56 7=true := by kernel_bool_refl
theorem checked63 : goodBlock 63 7=true := by kernel_bool_refl
theorem checked70 : goodBlock 70 7=true := by kernel_bool_refl
theorem checked77 : goodBlock 77 7=true := by kernel_bool_refl
theorem all_good {i j : Nat} (hi : i < 84) (hj : j < 84) : good i j=true := by
  by_cases h0 : i<7
  · exact good_at checked0 (by omega) h0 hj
  by_cases h7 : i<14
  · exact good_at checked7 (by omega) h7 hj
  by_cases h14 : i<21
  · exact good_at checked14 (by omega) h14 hj
  by_cases h21 : i<28
  · exact good_at checked21 (by omega) h21 hj
  by_cases h28 : i<35
  · exact good_at checked28 (by omega) h28 hj
  by_cases h35 : i<42
  · exact good_at checked35 (by omega) h35 hj
  by_cases h42 : i<49
  · exact good_at checked42 (by omega) h42 hj
  by_cases h49 : i<56
  · exact good_at checked49 (by omega) h49 hj
  by_cases h56 : i<63
  · exact good_at checked56 (by omega) h56 hj
  by_cases h63 : i<70
  · exact good_at checked63 (by omega) h63 hj
  by_cases h70 : i<77
  · exact good_at checked70 (by omega) h70 hj
  exact good_at checked77 (by omega) (by omega) hj
end RectangularH3.Seven39Orbit.Num

end

-- Isolated source: ProjectedLift
section


/-!
# Rank via a projection and a kernel block

These are exact linear-map interfaces, with no finite-dimensional or matrix
enumeration assumptions. They let a tangent-rank proof work in a projected
target after accounting for the rows that vanish in that projection.
-/

namespace RectangularH3

section Projected

variable {K M N Q P H : Type*} [Semiring K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup Q] [Module K Q] [AddCommGroup P] [Module K P]
  [AddCommGroup H] [Module K H]

/-- Fill a target by first hitting its projection and then hitting the
remaining vector in the projection kernel. The second lift must produce
actual values of the same map, not independent abstract replacement rows. -/
theorem surjective_of_projected_and_kernel
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q)
    (hp : Function.Surjective (π.comp F))
    (hk : ∀ n ∈ LinearMap.ker π, ∃ m, F m = n) :
    Function.Surjective F := by
  intro n
  obtain ⟨m, hm⟩ := hp (π n)
  change π (F m) = π n at hm
  have hd : n - F m ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_sub, hm, sub_self]
  obtain ⟨u, hu⟩ := hk (n - F m) hd
  exact ⟨u + m, by rw [map_add, hu, sub_add_cancel]⟩

/-- A commuting certificate for the kernel block. The ambient target N
never becomes a computed square matrix. The witness D can be rectangular. -/
theorem surjective_of_projected_lift
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q)
    (e : P →ₗ[K] N) (u : H →ₗ[K] M) (D : H →ₗ[K] P)
    (hp : Function.Surjective (π.comp F))
    (he : LinearMap.range e = LinearMap.ker π)
    (hu : F.comp u = e.comp D)
    (hD : Function.Surjective D) :
    Function.Surjective F := by
  refine surjective_of_projected_and_kernel F π hp ?_
  intro n hn
  rw [← he] at hn
  obtain ⟨p, hp⟩ := LinearMap.mem_range.mp hn
  obtain ⟨h, hh⟩ := hD p
  have hcomp := DFunLike.congr_fun hu h
  change F (u h) = e (D h) at hcomp
  exact ⟨u h, by rw [hcomp, hh, hp]⟩

/-- If the projection is onto, the projected and kernel conditions together
are also necessary. -/
theorem surjective_iff_projected_and_kernel
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q) (hπ : Function.Surjective π) :
    Function.Surjective F ↔
      Function.Surjective (π.comp F) ∧
      (∀ n ∈ LinearMap.ker π, ∃ m, F m = n) := by
  constructor
  · intro hF
    exact ⟨hπ.comp hF, fun n _ => hF n⟩
  · rintro ⟨hp, hk⟩
    exact surjective_of_projected_and_kernel F π hp hk

end Projected

section Triangular

variable {K X Y U V : Type*} [Semiring K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Rectangular lower triangular block map. Off-diagonal values are not
needed to certify rank, only to produce preimages. -/
theorem lower_block_surjective (A : X →ₗ[K] U) (B : X →ₗ[K] V) (D : Y →ₗ[K] V)
    (hA : Function.Surjective A) (hD : Function.Surjective D) :
    Function.Surjective (fun x : X × Y => (A x.1, B x.1 + D x.2)) := by
  rintro ⟨u, v⟩
  obtain ⟨x, hx⟩ := hA u
  obtain ⟨y, hy⟩ := hD (v - B x)
  refine ⟨(x,y), Prod.ext hx ?_⟩
  change B x + D y = v
  rw [hy, add_comm, sub_add_cancel]

end Triangular

end RectangularH3

end

-- Isolated source: ModularLift
section



/-!
# Lift certificates from reduction modulo n to characteristic zero

No map from ZMod n into a characteristic-zero field is assumed.
The proof lifts a modular right inverse entrywise to integers and uses the
fact that a determinant reducing to 1 cannot have been zero. This avoids
choosing or computing a square ambient minor during certificate replay.
-/

namespace RectangularH3

open Matrix

section Base

variable {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  [Field F] [CharZero F]

/-- One nonzero modular determinant suffices for a nonzero characteristic-zero
determinant. There is no primality premise. -/
theorem int_det_nonzero_of_mod {p : ℕ} (A : Matrix I I ℤ)
    (h : (A.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    (A.map (Int.castRingHom F)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h ⊢
  intro hz
  have hcast : ((A.det : ℤ) : F) = (0 : F) := hz
  have hz' : A.det = 0 := Int.cast_eq_zero.mp hcast
  exact h (by rw [hz', map_zero])

/-- Use a modular right inverse for a possibly rectangular integer matrix.
Neither the lifted square product nor its determinant is evaluated. -/
theorem int_matrix_surjective_of_mod_rightInverse {p : ℕ} [Nontrivial (ZMod p)]
    (A : Matrix I J ℤ) (B : Matrix J I (ZMod p))
    (hAB : A.map (Int.castRingHom (ZMod p)) * B = 1) :
    Function.Surjective (A.map (Int.castRingHom F)).mulVec := by
  let B₀ : Matrix J I ℤ := B.map ZMod.cast
  have hB : B₀.map (Int.castRingHom (ZMod p)) = B := by
    ext j i
    exact ZMod.intCast_zmod_cast (B j i)
  have h₀ : ((A * B₀).map (Int.castRingHom (ZMod p))).det ≠ 0 := by
    rw [Matrix.map_mul, hB, hAB, Matrix.det_one]
    exact one_ne_zero
  have hdet : ((A * B₀).map (Int.castRingHom F)).det ≠ 0 :=
    int_det_nonzero_of_mod _ h₀
  let A' : Matrix I J F := A.map (Int.castRingHom F)
  let B' : Matrix J I F := B₀.map (Int.castRingHom F)
  have hdet' : (A' * B').det ≠ 0 := by
    simpa only [A', B', Matrix.map_mul] using hdet
  have hs : Function.Surjective (A' * B').mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet'))
  intro y
  obtain ⟨u, hu⟩ := hs y
  exact ⟨B'.mulVec u, (Matrix.mulVec_mulVec _ _ _).trans hu⟩

/-- A compact block proof of modular surjectivity can be lifted directly;
there is no need to emit the modular right inverse. -/
theorem int_matrix_surjective_of_mod {p : ℕ} [Nontrivial (ZMod p)]
    (A : Matrix I J ℤ)
    (h : Function.Surjective (A.map (Int.castRingHom (ZMod p))).mulVec) :
    Function.Surjective (A.map (Int.castRingHom F)).mulVec := by
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  exact int_matrix_surjective_of_mod_rightInverse A B hB

/-- Square finite-field kernel certificates imply characteristic-zero
surjectivity. Requires a field structure for the modular matrix. -/
theorem int_square_surjective_of_mod_injective {p : ℕ} [Fact p.Prime]
    (A : Matrix I I ℤ)
    (h : Function.Injective (A.map (Int.castRingHom (ZMod p))).mulVec) :
    Function.Surjective (A.map (Int.castRingHom F)).mulVec := by
  have hu : IsUnit (A.map (Int.castRingHom (ZMod p))) :=
    Matrix.mulVec_injective_iff_isUnit.mp h
  have hs : Function.Surjective (A.map (Int.castRingHom (ZMod p))).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hu
  exact int_matrix_surjective_of_mod (F := F) A hs

end Base

end RectangularH3

end

-- Isolated source: Coverage
section

/-!
# Rectangular H3: the exact parameter partition of the manuscript

This module is deliberately independent of Mathlib and tensor algebra.
The deficit is an explicit parameter; the partition holds for every natural deficit.
No geometric statement or certificate is imported as an axiom.
-/
namespace RectangularH3

def L (a b : Nat) : Nat := a + b - 2

def Upper (a b : Nat) : Nat := (a - 1) * (b - 1)

structure Strict (a b c : Nat) : Prop where
  first : 4 ≤ a
  ordered₁ : a ≤ b
  ordered₂ : b < c
  upper : c < Upper a b

structure Inclusive (a b c : Nat) : Prop where
  first : 4 ≤ a
  ordered₁ : a ≤ b
  ordered₂ : b < c
  upper : c ≤ Upper a b

theorem inclusive_cases {a b c : Nat} (h : Inclusive a b c) :
    Strict a b c ∨ c = Upper a b := by
  rcases Nat.lt_or_eq_of_le h.upper with hlt | heq
  · exact Or.inl ⟨h.first, h.ordered₁, h.ordered₂, hlt⟩
  · exact Or.inr heq

/-- Section 4 uses arguments with addition in place of Nat subtraction.
For example, lower means c+6 ≤ 2L and upper means 2L ≤ c+5. -/
inductive Piece (a b c E : Nat) : Prop where
  | firstAxes (ha : a ≤ 12) : Piece a b c E
  | largeFirst (ha : 48 ≤ a) : Piece a b c E
  | smallWide (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : 65 ≤ b) : Piece a b c E
  | early (hc : c ≤ L a b + 4) : Piece a b c E
  | smallDeficit (hE : E ≤ 3 * b) : Piece a b c E
  | smallLower (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : b ≤ 64)
      (hc : L a b + 5 ≤ c) (hc' : c + 6 ≤ 2 * L a b) :
      Piece a b c E
  | smallUpper34 (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : b ≤ 34)
      (hc : 2 * L a b ≤ c + 5) (hE : 3 * b < E) : Piece a b c E
  | smallUpper35 (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : 35 ≤ b) (hb' : b ≤ 64)
      (hc : 2 * L a b ≤ c + 5) (hE : 3 * b < E) : Piece a b c E
  | outer (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 400 * a ≤ b) : Piece a b c E
  | braid (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 4 * a ≤ b) (hb' : b < 400 * a)
      (hc : L a b + 5 ≤ c) (hc' : c ≤ L a b + b) : Piece a b c E
  | projective (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 4 * a ≤ b)
      (hc : L a b + b < c) : Piece a b c E
  | centered (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : b < 4 * a)
      (hc : L a b + 5 ≤ c) (hc' : c + 6 ≤ 2 * L a b) : Piece a b c E
  | upper47 (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : b < 4 * a)
      (hc : 2 * L a b ≤ c + 5) : Piece a b c E

/-- The covering partition has no omitted integer seam. -/
theorem partition (a b c E : Nat) : Piece a b c E := by
  by_cases h₁ : a ≤ 12
  · exact .firstAxes h₁
  by_cases h₂ : 48 ≤ a
  · exact .largeFirst h₂
  by_cases hr : c ≤ L a b + 4
  · exact .early hr
  by_cases he : E ≤ 3 * b
  · exact .smallDeficit he
  have hlate : L a b + 5 ≤ c := by omega
  by_cases hs : a ≤ 24
  · have ha : 13 ≤ a := by omega
    by_cases hw : 65 ≤ b
    · exact .smallWide ha hs hw
    have hb : b ≤ 64 := by omega
    by_cases hlow : c + 6 ≤ 2 * L a b
    · exact .smallLower ha hs hb hlate hlow
    have hup : 2 * L a b ≤ c + 5 := by omega
    by_cases hb34 : b ≤ 34
    · exact .smallUpper34 ha hs hb34 hup (by omega)
    · exact .smallUpper35 ha hs (by omega) hb hup (by omega)
  · have ha : 25 ≤ a := by omega
    have ha' : a ≤ 47 := by omega
    by_cases ho : 400 * a ≤ b
    · exact .outer ha ha' ho
    by_cases hw : 4 * a ≤ b
    · by_cases ht : c ≤ L a b + b
      · exact .braid ha ha' hw (by omega) hlate ht
      · exact .projective ha ha' hw (by omega)
    · by_cases hlow : c + 6 ≤ 2 * L a b
      · exact .centered ha ha' (by omega) hlate hlow
      · exact .upper47 ha ha' (by omega) (by omega)

theorem early_split {l c : Nat} (h : c ≤ l + 4) :
    c < l ∨ c = l ∨ c = l + 1 ∨ c = l + 2 ∨ c = l + 3 ∨ c = l + 4 := by
  omega

end RectangularH3

end

-- Isolated source: GridBase
section





/-! Reused from the merged upstream reduction R1, blob 34ef7941b6dc9418c877acd25fef135c4b446715.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.lean
Apache-2.0; original contributors retain credit. Only namespace renamed for
standalone research CI; this is not a new mathematical result. -/

namespace ResearchVerification.Friedland.BoundedGrid.Grid

open MvPolynomial

/-- A nonzero polynomial of total degree at most `D` has a nonzero value on
`{0, …, D}` in each coordinate, even if the ambient variable type is infinite. -/
lemma nonvanishing {V : Type*} (P : MvPolynomial V ℂ) (D : ℕ)
    (hP : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ v : V → Fin (D+1), eval (fun i => ((v i).val : ℂ)) P ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨n,f,hf,Q,rfl⟩ := exists_fin_rename P
  apply hP
  suffices hQ : Q=0 by rw [hQ,map_zero]
  let castGrid : Fin (D+1) ↪ ℂ := ⟨fun j => (j.val : ℂ),fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  let S : Finset ℂ := Finset.univ.map castGrid
  apply eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S)
  · intro i
    have hq := (degreeOf_le_totalDegree (rename f Q) (f i)).trans hd
    rw [degreeOf_rename_of_injective hf] at hq
    simpa [S] using Nat.lt_succ_of_le hq
  · intro x hx
    have hhit (i : Fin n) : ∃ j : Fin (D+1), castGrid j=x i := by
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (hx i)
      exact ⟨j,hj⟩
    choose u hu using hhit
    let v := Function.extend f u (fun _ => (0 : Fin (D+1)))
    have he : (fun i => ((v i).val : ℂ)) ∘ f=x := by
      funext i
      change ((Function.extend f u (fun _ => (0 : Fin (D+1))) (f i)).val : ℂ) = x i
      rw [hf.extend_apply]
      exact hu i
    simpa only [eval_rename,he] using hall v

/-- A degree bound on each entry bounds the determinant through the Leibniz formula. -/
lemma degree_det {I V : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I (MvPolynomial V ℂ))
    (d : ℕ) (hd : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ d*Fintype.card I := by
  classical
  have ci (z : ℤ) : ((z : MvPolynomial V ℂ)).totalDegree=0 := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ) z,totalDegree_C]
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [ci,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum (fun i _ => hd (σ i) i)).trans_eq (by simp [Nat.mul_comm])

/-- A surjective specialization of an entrywise quadratic matrix can be chosen with
all parameter coordinates integers between zero and twice the number of rows. -/
lemma quadratic_matrix {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (hm : ∀ i j, (M i j).totalDegree ≤ 2)
    (x₀ : V → ℂ) (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ v : V → Fin (2*Fintype.card I+1),
      Function.Surjective (M.map (eval (fun i => ((v i).val : ℂ)))).mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have hs (x : V → ℂ) : eval x L.det = (M.map (eval x)*B).det := by
    have hb : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show L = _ from rfl,Matrix.map_mul,hb]
  have h₁ : eval x₀ L.det=1 := by rw [hs,hB,Matrix.det_one]
  have hn : L.det ≠ 0 := by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  have hd : L.det.totalDegree ≤ 2*Fintype.card I := by
    apply degree_det
    intro i j
    change (∑ k, M i k * C (B k j)).totalDegree ≤ 2
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,add_zero] using hm i k)
  obtain ⟨v,hv⟩ := nonvanishing L.det _ hn hd
  refine ⟨v,?_⟩
  let x : V → ℂ := fun i => ((v i).val : ℂ)
  have hdet : (M.map (eval x)*B).det ≠ 0 := hs x ▸ hv
  have hsur : Function.Surjective (M.map (eval x)*B).mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨B.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

end ResearchVerification.Friedland.BoundedGrid.Grid

namespace ResearchVerification.Friedland.BoundedGrid

/-- One complex spanning tangent configuration gives a configuration whose
factor coordinates are integers between zero and twice the tensor dimension. -/
theorem bounded_of_witness {a b c r : ℕ} (h :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∃ x : Fin r → Fin a → Fin (2*(a*b*c)+1), ∃ y : Fin r → Fin b → Fin (2*(a*b*c)+1),
      ∃ z : Fin r → Fin c → Fin (2*(a*b*c)+1), ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  classical
  let I := Fin a × Fin b × Fin c
  let J := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M : Matrix I J (MvPolynomial J ℂ) := fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v=i then MvPolynomial.X (t,.inr (.inl j)) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inl j)) else 0
  have degree (s t : J) : ((MvPolynomial.X s : MvPolynomial J ℂ)*MvPolynomial.X t).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hm : ∀ i j, (M i j).totalDegree ≤ 2 := by
    rintro ⟨i,j,k⟩ ⟨t,v|v|v⟩ <;> simp only [M] <;> split <;> first | apply degree | simp
  have action (p q : J → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
      (M.map (MvPolynomial.eval p)).mulVec q (i,j,k) = ∑ t : Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
    change (∑ s : J, MvPolynomial.eval p (M (i,j,k) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [M,apply_ite,ite_mul,Finset.sum_ite_eq']
    ring
  let pack (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) : J → ℂ :=
    fun (t,s) => s.elim (x t) (Sum.elim (y t) (z t))
  obtain ⟨x,y,z,hspan⟩ := h
  have hs : Function.Surjective (M.map (MvPolynomial.eval (pack x y z))).mulVec := by
    intro T
    obtain ⟨u,v,w,hu⟩ := hspan fun i j k => T (i,j,k)
    refine ⟨pack u v w,?_⟩
    funext ⟨i,j,k⟩
    rw [action]
    exact (hu i j k).symm
  have hcard : Fintype.card I = a*b*c := by simp [I,Nat.mul_assoc]
  obtain ⟨g₀,hg₀⟩ := Grid.quadratic_matrix M hm (pack x y z) hs
  let g (s : J) : Fin (2*(a*b*c)+1) := Fin.cast (congrArg (fun n => 2*n+1) hcard) (g₀ s)
  have hg : Function.Surjective (M.map (MvPolynomial.eval (fun s => ((g s).val : ℂ)))).mulVec := hg₀
  refine ⟨fun t i => g (t,.inl i), fun t j => g (t,.inr (.inl j)), fun t k => g (t,.inr (.inr k)), ?_⟩
  intro T
  obtain ⟨q,hq⟩ := hg (fun s => T s.1 s.2.1 s.2.2)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)), fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (action _ q i j k)

end ResearchVerification.Friedland.BoundedGrid

end

-- Isolated source: Target
section



/-!
# Rectangular H3: day-one assembly against the exact bounded-grid target

The inputs below are explicit propositions, not axioms or admitted lemmas.
This file proves that their genuine complex tangent witnesses imply the literal
official grid statement. Formalizing the individual geometric inputs remains
separate. See the manuscript's Proposition 2 and Section 4.
-/

namespace RectangularH3

open scoped Nat BigOperators

def expected (a b c : Nat) : Nat :=
  a * b * c ⌈/⌉ (a + b + c - 2)

def deficit (a b c : Nat) : Nat := a * b - expected a b c

def ComplexSpan (a b c r : Nat) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))

def GridSpan (a b c r : Nat) : Prop :=
  let D := 2 * (a * b * c) + 1
  ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
          ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
          ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- The literal official H3 target, not a generic-rank paraphrase. -/
def H3Exact : Prop :=
  ∀ a b c : Nat, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D,
    ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

/-- Reused arbitrary-three-axis grid interpolation; both the bound and
the quantifier order are exactly those of the official target. -/
theorem grid_of_complex {a b c r : Nat} (h : ComplexSpan a b c r) :
    GridSpan a b c r :=
  ResearchVerification.Friedland.BoundedGrid.bounded_of_witness h

theorem exact_iff_grid :
    H3Exact ↔ ∀ a b c : Nat, Strict a b c → GridSpan a b c (expected a b c) := by
  constructor
  · intro h a b c h₀
    exact h a b c h₀.first h₀.ordered₁ h₀.ordered₂ h₀.upper
  · intro h a b c ha hab hbc hc
    exact h a b c ⟨ha, hab, hbc, hc⟩

abbrev SpanAt (a b c : Nat) : Prop := ComplexSpan a b c (expected a b c)

/-- Exactly the sufficient-region statements required by the manuscript's
coverage theorem. This structure has no inhabitant asserted here. -/
structure PaperInputs : Prop where
  firstAxes : ∀ {a b c}, Strict a b c → a ≤ 12 → SpanAt a b c
  largeFirst : ∀ {a b c}, Strict a b c → 48 ≤ a → SpanAt a b c
  smallWide : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 65 ≤ b → SpanAt a b c
  early : ∀ {a b c}, Strict a b c → c ≤ L a b + 4 → SpanAt a b c
  smallDeficit : ∀ {a b c}, Strict a b c → deficit a b c ≤ 3 * b → SpanAt a b c
  smallLower : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  outer : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 400 * a ≤ b → SpanAt a b c
  braid : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b → b < 400 * a →
    L a b + 5 ≤ c → c ≤ L a b + b → SpanAt a b c
  projective : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b →
    L a b + b < c → SpanAt a b c
  centered : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  upper47 : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    2 * L a b ≤ c + 5 → SpanAt a b c

theorem span_of_paper_inputs (p : PaperInputs) {a b c : Nat} (h : Strict a b c) :
    SpanAt a b c := by
  cases partition a b c (deficit a b c) with
  | firstAxes ha => exact p.firstAxes h ha
  | largeFirst ha => exact p.largeFirst h ha
  | smallWide ha ha' hb => exact p.smallWide h ha ha' hb
  | early hc => exact p.early h hc
  | smallDeficit hE => exact p.smallDeficit h hE
  | smallLower ha ha' hb hc hc' => exact p.smallLower h ha ha' hb hc hc'
  | smallUpper34 ha ha' hb hc he => exact p.smallUpper34 h ha ha' hb hc he
  | smallUpper35 ha ha' hb hb' hc he => exact p.smallUpper35 h ha ha' hb hb' hc he
  | outer ha ha' hb => exact p.outer h ha ha' hb
  | braid ha ha' hb hb' hc hc' => exact p.braid h ha ha' hb hb' hc hc'
  | projective ha ha' hb hc => exact p.projective h ha ha' hb hc
  | centered ha ha' hb hc hc' => exact p.centered h ha ha' hb hc hc'
  | upper47 ha ha' hb hc => exact p.upper47 h ha ha' hb hc

theorem official_of_paper_inputs (p : PaperInputs) : H3Exact :=
  exact_iff_grid.mpr (fun _ _ _ h => grid_of_complex (span_of_paper_inputs p h))

end RectangularH3

end

-- Isolated source: ProjectedTangent
section




/-!
# Interface to the literal rectangular-H3 tangent matrix

The finite certificate can prove surjectivity of the integral tangent at its
modular coordinates by a projected front + residual test. Lifting to complex
coefficients and then to the bounded integer grid needs no ambient finite
elimination. This module does not discharge any H3 format's certificate.
-/

namespace RectangularH3

open Matrix
open scoped BigOperators

abbrev TensorIndex (a b c : Nat) := Fin a × Fin b × Fin c
abbrev ArmIndex (a b c r : Nat) := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))

/-- Columns of the literal derivatives with respect to each factor
coordinate. No tensor-product bases need to be expanded by the checker. -/
def tangentMatrix {R : Type*} [Semiring R] {a b c r : Nat}
    (x : Fin r → Fin a → R) (y : Fin r → Fin b → R) (z : Fin r → Fin c → R) :
    Matrix (TensorIndex a b c) (ArmIndex a b c r) R :=
  fun (i,j,k) (t,s) =>
    match s with
    | .inl h => if h = i then y t j * z t k else 0
    | .inr (.inl h) => if h = j then x t i * z t k else 0
    | .inr (.inr h) => if h = k then x t i * y t j else 0

theorem tangentMatrix_map {R S : Type*} [Semiring R] [Semiring S] {a b c r : Nat}
    (f : R →+* S)
    (x : Fin r → Fin a → R) (y : Fin r → Fin b → R) (z : Fin r → Fin c → R) :
    (tangentMatrix x y z).map f =
      tangentMatrix (fun t i => f (x t i)) (fun t j => f (y t j)) (fun t k => f (z t k)) := by
  ext ⟨i,j,k⟩ ⟨t,s|s|s⟩ <;> simp only [Matrix.map_apply, tangentMatrix] <;>
    split <;> simp

theorem tangentMatrix_action {R : Type*} [CommSemiring R] {a b c r : Nat}
    (x : Fin r → Fin a → R) (y : Fin r → Fin b → R) (z : Fin r → Fin c → R)
    (q : ArmIndex a b c r → R) (i : Fin a) (j : Fin b) (k : Fin c) :
    (tangentMatrix x y z).mulVec q (i,j,k) = ∑ t : Fin r,
      (q (t,.inl i) * (y t j * z t k) + x t i * (q (t,.inr (.inl j)) * z t k) +
        x t i * (y t j * q (t,.inr (.inr k)))) := by
  change (∑ s : ArmIndex a b c r, tangentMatrix x y z (i,j,k) s * q s) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [tangentMatrix, ite_mul, Finset.sum_ite_eq']
  ring

theorem complexSpan_of_tangent_matrix {a b c r : Nat}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (h : Function.Surjective (tangentMatrix x y z).mulVec) :
    ComplexSpan a b c r := by
  refine ⟨x,y,z,?_⟩
  intro T
  obtain ⟨q,hq⟩ := h (fun (i,j,k) => T i j k)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)),
    fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (tangentMatrix_action x y z q i j k)

theorem complexSpan_of_mod_tangent {a b c r p : Nat} [Nontrivial (ZMod p)]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (h : Function.Surjective (tangentMatrix x y z).mulVec) :
    ComplexSpan a b c r := by
  let x₀ : Fin r → Fin a → ℤ := fun t i => ZMod.cast (x t i)
  let y₀ : Fin r → Fin b → ℤ := fun t i => ZMod.cast (y t i)
  let z₀ : Fin r → Fin c → ℤ := fun t i => ZMod.cast (z t i)
  have hm : (tangentMatrix x₀ y₀ z₀).map (Int.castRingHom (ZMod p)) =
      tangentMatrix x y z := by
    have hx : (fun t i => Int.castRingHom (ZMod p) (x₀ t i)) = x := by
      funext t i
      exact ZMod.intCast_zmod_cast (x t i)
    have hy : (fun t i => Int.castRingHom (ZMod p) (y₀ t i)) = y := by
      funext t i
      exact ZMod.intCast_zmod_cast (y t i)
    have hz : (fun t i => Int.castRingHom (ZMod p) (z₀ t i)) = z := by
      funext t i
      exact ZMod.intCast_zmod_cast (z t i)
    rw [tangentMatrix_map, hx, hy, hz]
  have hc : Function.Surjective ((tangentMatrix x₀ y₀ z₀).map (Int.castRingHom ℂ)).mulVec :=
    int_matrix_surjective_of_mod _ (hm ▸ h)
  rw [tangentMatrix_map] at hc
  exact complexSpan_of_tangent_matrix _ _ _ hc

/-- Projected modular certificates feed directly into the existing literal
bounded-grid theorem. Q, P and H are only the certificate spaces. -/
theorem grid_of_mod_projected_tangent {a b c r p : Nat} [Nontrivial (ZMod p)]
    {Q P H : Type*}
    [AddCommGroup Q] [Module (ZMod p) Q] [AddCommGroup P] [Module (ZMod p) P]
    [AddCommGroup H] [Module (ZMod p) H]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (π : (TensorIndex a b c → ZMod p) →ₗ[ZMod p] Q)
    (e : P →ₗ[ZMod p] (TensorIndex a b c → ZMod p))
    (u : H →ₗ[ZMod p] (ArmIndex a b c r → ZMod p)) (D : H →ₗ[ZMod p] P)
    (hp : Function.Surjective (π.comp (tangentMatrix x y z).mulVecLin))
    (he : LinearMap.range e = LinearMap.ker π)
    (hu : (tangentMatrix x y z).mulVecLin.comp u = e.comp D)
    (hD : Function.Surjective D) :
    GridSpan a b c r :=
  grid_of_complex (complexSpan_of_mod_tangent x y z
    (surjective_of_projected_lift _ π e u D hp he hu hD))

end RectangularH3

end

-- Isolated source: SymmetricBlockSlice
section




/-! Blockwise assembly for genuine paired-support tensor tangent spaces. -/

namespace RectangularH3.SymmetricBlocks

open scoped BigOperators

abbrev Label (p q : ℕ) := Fin p × Fin q

variable {F : Type*} [CommSemiring F]
variable {a p q m n : ℕ}

/-- All third labels are retained; the first factors have no support constraint. -/
def packedX (x : Label p q → Fin a → F) : Fin (p*q) → Fin a → F :=
  fun t => x (finProdFinEquiv.symm t)

/-- Only the label's own second block is supported. -/
def packedY (y : Label p q → Fin m → F) : Fin (p*q) → Fin (p*m) → F :=
  fun t b =>
    let g : Label p q := finProdFinEquiv.symm t
    let d : Fin p × Fin m := finProdFinEquiv.symm b
    if g.1 = d.1 then y g d.2 else 0

/-- Only the label's own third block is supported. -/
def packedZ (z : Label p q → Fin n → F) : Fin (p*q) → Fin (q*n) → F :=
  fun t c =>
    let g : Label p q := finProdFinEquiv.symm t
    let d : Fin q × Fin n := finProdFinEquiv.symm c
    if g.2 = d.1 then z g d.2 else 0

/-- A target block sees one A arm, all B arms with its third group, and
all C arms with its second group. Each pair-dependent velocity is local
to this target; no compatibility between different targets is assumed. -/
def LocalFull (x : Label p q → Fin a → F) (y : Label p q → Fin m → F)
    (z : Label p q → Fin n → F) : Prop :=
  ∀ i j (Q : Fin a → Fin m → Fin n → F),
    ∃ (va : Fin a → F) (vb : Fin p → Fin m → F) (vc : Fin q → Fin n → F),
      ∀ u β γ,
        va u * y (i,j) β * z (i,j) γ +
          (∑ i' : Fin p, x (i',j) u * vb i' β * z (i',j) γ) +
          (∑ j' : Fin q, x (i,j') u * y (i,j') β * vc j' γ) = Q u β γ


/-- Reindex the local block velocities to the real global coefficient arrays. -/
theorem velocity_of_local
    (x : Label p q → Fin a → F) (y : Label p q → Fin m → F)
    (z : Label p q → Fin n → F) (h : LocalFull x y z)
    (out : Fin a × Fin (p*m) × Fin (q*n) → F) :
    ∃ (A : Fin (p*q) → Fin a → F)
      (B : Fin (p*q) → Fin (p*m) → F) (C : Fin (p*q) → Fin (q*n) → F),
      ∀ u b c, (∑ t : Fin (p*q),
        (A t u * (packedY y t b * packedZ z t c) +
         packedX x t u * (B t b * packedZ z t c) +
         packedX x t u * (packedY y t b * C t c))) = out (u,b,c) := by
  classical
  let et : Label p q ≃ Fin (p*q) := finProdFinEquiv
  let eb : Fin p × Fin m ≃ Fin (p*m) := finProdFinEquiv
  let ec : Fin q × Fin n ≃ Fin (q*n) := finProdFinEquiv
  let Q (i : Fin p) (j : Fin q) (u : Fin a) (β : Fin m) (γ : Fin n) :=
    out (u, eb (i,β), ec (j,γ))
  choose va vb vc hv using fun i j => h i j (Q i j)
  let A (t : Fin (p*q)) (u : Fin a) := va (et.symm t).1 (et.symm t).2 u
  let B (t : Fin (p*q)) (b : Fin (p*m)) :=
    vb (eb.symm b).1 (et.symm t).2 (et.symm t).1 (eb.symm b).2
  let C (t : Fin (p*q)) (c : Fin (q*n)) :=
    vc (et.symm t).1 (ec.symm c).1 (et.symm t).2 (ec.symm c).2
  refine ⟨A,B,C,?_⟩
  intro u b c
  obtain ⟨⟨i,β⟩, rfl⟩ := eb.surjective b
  obtain ⟨⟨j,γ⟩, rfl⟩ := ec.surjective c
  rw [← et.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [A, B, C, et.symm_apply_apply, eb.symm_apply_apply, ec.symm_apply_apply,
    packedX, packedY, packedZ, et, eb, ec]
  change _ = Q i j u β γ
  rw [← hv i j u β γ]
  simp [Finset.sum_add_distrib, mul_ite, ite_mul, mul_assoc, Finset.sum_ite_irrel]
end RectangularH3.SymmetricBlocks


end

-- Isolated source: SymmetricBlocks
section


namespace RectangularH3.SymmetricBlocks

variable {F : Type*} [CommSemiring F]
variable {a p q m n : ℕ}

theorem surj_of_local
    (x : Label p q → Fin a → F) (y : Label p q → Fin m → F)
    (z : Label p q → Fin n → F) (h : LocalFull x y z) :
    Function.Surjective (tangentMatrix (packedX x) (packedY y) (packedZ z)).mulVec := by
  intro out
  obtain ⟨A,B,C,heq⟩ := velocity_of_local x y z h out
  let coeff : ArmIndex a (p*m) (q*n) (p*q) → F := fun (t,s) =>
    match s with
    | .inl u => A t u
    | .inr (.inl b) => B t b
    | .inr (.inr c) => C t c
  refine ⟨coeff, ?_⟩
  funext k
  obtain ⟨u,b,c⟩ := k
  rw [tangentMatrix_action]
  exact heq u b c

theorem existsGridMod_of_local {P : ℕ} [Nontrivial (ZMod P)]
    (x : Label p q → Fin a → ZMod P) (y : Label p q → Fin m → ZMod P)
    (z : Label p q → Fin n → ZMod P) (h : LocalFull x y z) :
    GridSpan a (p*m) (q*n) (p*q) :=
  grid_of_complex (complexSpan_of_mod_tangent _ _ _ (surj_of_local x y z h))

end RectangularH3.SymmetricBlocks


end

-- Isolated source: Seven39Orbit
section





namespace RectangularH3.Seven39Orbit
abbrev F := ZMod 131
local instance : Fact (Nat.Prime 131) := ⟨by decide⟩

theorem incidence_span (Q : Fin 7→Fin 3→Fin 4→F) :
    ∃ A : Fin 7→F, ∃ B : Fin 3→Fin 13→F, ∃ C : Fin 4→Fin 10→F,
      ∀ a β γ, A a + B β ⟨(Num.u a.val+Num.cExp γ.val)%13,by omega⟩ +
        C γ ⟨(Num.v a.val+Num.bExp β.val)%10,by omega⟩ = Q a β γ := by
  let Qf (r : Fin 84) : F :=
    Q ⟨r.val/12,by omega⟩ ⟨r.val/4%3,by omega⟩ ⟨r.val%4,by omega⟩
  let W (s : ℕ) : F := ∑ j : Fin 84, (Num.octet s j.val : F) * Qf j
  have hcoeff (r j : Fin 84) :
      (Num.octet (Num.acol r.val) j.val : F) +
      (Num.octet (Num.bcol r.val) j.val : F) +
      (Num.octet (Num.ccol r.val) j.val : F) = if r=j then 1 else 0 := by
    have hn : (Num.octet (Num.acol r.val) j.val+
       Num.octet (Num.bcol r.val) j.val+
       Num.octet (Num.ccol r.val) j.val)%131 = if r.val=j.val then 1 else 0 :=
      eq_of_beq (Num.all_good r.isLt j.isLt)
    have hf := congrArg (fun z : Nat => (z : F)) hn
    have hI : r.val=j.val ↔ r=j := ⟨Fin.ext,congrArg Fin.val⟩
    simpa only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,hI] using hf
  have hW (r : Fin 84) :
      W (Num.acol r.val)+W (Num.bcol r.val)+W (Num.ccol r.val)=Qf r := by
    simp only [W,← Finset.sum_add_distrib,← add_mul,hcoeff]
    simp [ite_mul]
  refine ⟨fun a => W a.val, fun β f => W (7+13*β.val+f.val),
    fun γ g => W (46+10*γ.val+g.val), ?_⟩
  intro a β γ
  let r : Fin 84 := ⟨12*a.val+4*β.val+γ.val,by omega⟩
  have ha : r.val/12=a.val := by dsimp [r]; omega
  have hb : r.val/4%3=β.val := by dsimp [r]; omega
  have hc : r.val%4=γ.val := by dsimp [r]; omega
  have hQa : Qf r = Q a β γ := by
    unfold Qf
    congr 1 <;> apply Fin.ext <;> first | exact ha | exact hb | exact hc
  rw [← hQa]
  simpa only [Num.acol,Num.bcol,Num.ccol,ha,hb,hc] using hW r

theorem local_literal :
    ∀ i j (Q : Fin 7→Fin 3→Fin 4→F),
     ∃ (va : Fin 7→F) (vb : Fin 13→Fin 3→F) (vc : Fin 10→Fin 4→F),
      ∀ a β γ,
       va a * localY (70:F) (fun i => Num.bExp i.val) (i,j) β *
         localZ (107:F) (fun i => Num.cExp i.val) (i,j) γ +
       (∑ s : Fin 13, localX (107:F) (70:F) (fun i => Num.u i.val)
          (fun i => Num.v i.val) (s,j) a * vb s β *
          localZ (107:F) (fun i => Num.cExp i.val) (s,j) γ) +
       (∑ t : Fin 10, localX (107:F) (70:F) (fun i => Num.u i.val)
          (fun i => Num.v i.val) (i,t) a * localY (70:F) (fun i => Num.bExp i.val) (i,t) β *
          vc t γ) = Q a β γ := by
  have hr : (107:F)^13=1 := by decide +kernel
  have hs : (70:F)^10=1 := by decide +kernel
  have hiR : ∀ i j : Fin 13, (107:F)^i.val=(107:F)^j.val → i=j := by decide +kernel
  have hiS : ∀ i j : Fin 10, (70:F)^i.val=(70:F)^j.val → i=j := by decide +kernel
  exact local_from_incidence 107 70 hr hs (by decide) (by decide) hiR hiS _ _ _ _ incidence_span

theorem seven_39_40_orbit : GridSpan 7 39 40 130 :=
  SymmetricBlocks.existsGridMod_of_local
    (localX (107:F) 70 (fun i => Num.u i.val) (fun i => Num.v i.val))
    (localY (70:F) (fun i => Num.bExp i.val))
    (localZ (107:F) (fun i => Num.cExp i.val))
    local_literal
end RectangularH3.Seven39Orbit

end

theorem representative_seven39 : RectangularH3.GridSpan 7 39 40 130 :=
  RectangularH3.Seven39Orbit.seven_39_40_orbit

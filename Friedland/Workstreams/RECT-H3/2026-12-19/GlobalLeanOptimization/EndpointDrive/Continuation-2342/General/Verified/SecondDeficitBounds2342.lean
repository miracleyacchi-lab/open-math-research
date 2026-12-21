import P28SmallArithmetic2320
import OfficialOddPencil2320

namespace RectangularH3.Backwards107

private theorem second_int_forms2342 {a b c : ℕ} (hs : Strict a b c)
    (he : deficit a b c = L a b + 2) :
    (L a b : ℤ) = (a:ℤ)+b-2 ∧
    (deficit a b c : ℤ) = (a:ℤ)+b ∧
    (expected a b c : ℤ) = (a:ℤ)*b-a-b := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hr := (expected_pos_lt_product hs).2.le
  have hL : 2 ≤ a+b := by omega
  have hd : (deficit a b c : ℤ) = (a:ℤ)*b-expected a b c := by
    unfold deficit
    rw [Nat.cast_sub hr,Nat.cast_mul]
  have hL' : (L a b : ℤ) = (a:ℤ)+b-2 := by
    unfold L
    rw [Nat.cast_sub hL,Nat.cast_add]
    rfl
  have he' : (deficit a b c : ℤ) = (L a b : ℤ)+2 := by exact_mod_cast he
  omega

private theorem second_int_slack2342 {a b c : ℕ} (hs : Strict a b c)
    (he : deficit a b c = L a b+2) :
    let r := (expected a b c : ℤ)
    let e := (deficit a b c : ℤ)
    let h := (expected a b c-c : ℕ)
    let s := (expected a b c*L a b-deficit a b c*c : ℕ)
    (s:ℤ) = e*h-2*r ∧ 2*r≤e*h := by
  dsimp only
  obtain ⟨hh,ss⟩ := strict_slack_readback_2320 hs
  have he' : (deficit a b c : ℤ) = (L a b:ℤ)+2 := by exact_mod_cast he
  rw [hh,ss,show (L a b:ℤ) = (deficit a b c:ℤ)-2 by omega]
  constructor
  · ring
  · have hs0 : (0:ℤ) ≤ ((expected a b c*L a b-deficit a b c*c : ℕ):ℤ) := Int.natCast_nonneg _
    rw [ss,show (L a b:ℤ) = (deficit a b c:ℤ)-2 by omega] at hs0
    linarith only [hs0,show (expected a b c:ℤ)*((deficit a b c:ℤ)-2)-(deficit a b c:ℤ)*c =
      (deficit a b c:ℤ)*((expected a b c:ℤ)-c)-2*expected a b c by ring]

private theorem second_nearsquare_has_slack2342 {a b c : ℕ} (hs : Strict a b c)
    (he : deficit a b c = L a b+2) (hb : b=a+1) :
    expected a b c-c ≤ expected a b c*L a b-deficit a b c*c := by
  obtain ⟨_,hE,hR⟩ := second_int_forms2342 hs he
  obtain ⟨hsI,hceil⟩ := second_int_slack2342 hs he
  have ha : (4:ℤ) ≤ a := by exact_mod_cast hs.first
  let A := (a:ℤ)
  let h := ((expected a b c-c : ℕ):ℤ)
  have hB : (b:ℤ) = A+1 := by
    change (b:ℤ)=(a:ℤ)+1
    exact_mod_cast hb
  rw [hB] at hE hR
  change (deficit a b c:ℤ) = A+(A+1) at hE
  change (expected a b c:ℤ) = A*(A+1)-A-(A+1) at hR
  rw [hE,hR] at hsI hceil
  change 2*(A*(A+1)-A-(A+1)) ≤ (A+(A+1))*h at hceil
  have hA : (4:ℤ) ≤ A := ha
  have hh : A-1 ≤ h := by
    by_contra! hh
    have hb' : h ≤ A-2 := by omega
    have hmul := mul_le_mul_of_nonneg_left hb' (show 0≤A+(A+1) by omega)
    nlinarith only [hceil,hmul,hA]
  have hmul := mul_le_mul_of_nonneg_left hh (show 0≤2*A by omega)
  have h' : h ≤ ((expected a b c*L a b-deficit a b c*c : ℕ):ℤ) := by
    change _ = (A+(A+1))*h-2*(A*(A+1)-A-(A+1)) at hsI
    nlinarith only [hmul,hsI]
  change ((expected a b c-c : ℕ):ℤ) ≤ _ at h'
  exact_mod_cast h'

theorem p30_second_a_ge9_empty_2342 {a b c : ℕ} (hs : Strict a b c)
    (hp : scopeAfterOddPencil2320 a b c) (ha : 9≤a)
    (he : deficit a b c = L a b+2) : False := by
  obtain ⟨hb,_,hslack⟩ := p29_second_nearsquare_2320 hs hp.1 ha he
  exact (Nat.not_lt_of_ge (second_nearsquare_has_slack2342 hs he hb)) hslack

theorem p30_second_bounded_2342 {a b c : ℕ} (hs : Strict a b c)
    (hp : scopeAfterOddPencil2320 a b c)
    (he : deficit a b c = L a b+2) : a≤8 ∧ b≤2*a*a-a := by
  constructor
  · by_contra! ha
    exact p30_second_a_ge9_empty_2342 hs hp (by omega) he
  · by_contra! hb
    obtain ⟨hL,hE,hR⟩ := second_int_forms2342 hs he
    obtain ⟨hsI,hceil⟩ := second_int_slack2342 hs he
    have ha : (4:ℤ)≤a := by exact_mod_cast hs.first
    let A := (a:ℤ)
    let E := (deficit a b c:ℤ)
    let R := (expected a b c:ℤ)
    let h := ((expected a b c-c : ℕ):ℤ)
    have hnonneg : a ≤ 2*a*a := by
      calc
        a = 1*a := by simp
        _ ≤ (2*a)*a := Nat.mul_le_mul_right _ (by omega : 1≤2*a)
        _ = 2*a*a := by rfl
    have hb' : (2:ℤ)*A*A-A < (b:ℤ) := by
      have hh := Nat.cast_sub (R:=ℤ) hnonneg
      have hh0 : ((2*a*a-a:ℕ):ℤ) < (b:ℤ) := by exact_mod_cast hb
      rw [hh,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hh0
      exact hh0
    have hw : 8 ≤ L a b := by
      have hA4 : (4:ℤ)≤A := ha
      have hmul := mul_le_mul_of_nonneg_left hA4 (show 0≤2*A by omega)
      have hh : (8:ℤ)≤(L a b:ℤ) := by linarith [show (L a b:ℤ) = A+b-2 from hL,hb',hmul]
      exact_mod_cast hh
    have hbig : 2*A*A < E := by change 2*A*A < (deficit a b c:ℤ); linarith [hE]
    have hform : R = (A-1)*E-A*A := by dsimp only [R,E,A]; rw [hR,hE]; ring
    have hEp : 0 ≤ E := Int.natCast_nonneg _
    have hh : 2*A-2 ≤ h := by
      by_contra! hn
      have hn' : h≤2*A-3 := by omega
      have hm := mul_le_mul_of_nonneg_left hn' hEp
      change 2*R≤E*h at hceil
      nlinarith only [hceil,hm,hform,hbig]
    have h1E : 0 ≤ E-1 := by change 0≤(deficit a b c:ℤ)-1; linarith [hE,Int.natCast_nonneg b]
    have hm := mul_le_mul_of_nonneg_left hh h1E
    have hA4 : (4:ℤ)≤A := ha
    have hm2 := mul_le_mul_of_nonneg_left hA4 (show 0≤2*A by omega)
    have hslack : h ≤ ((expected a b c*L a b-deficit a b c*c : ℕ):ℤ) := by
      change _ = E*h-2*R at hsI
      nlinarith only [hm,hm2,hform,hsI,hA4]
    have hNat : expected a b c-c ≤ expected a b c*L a b-deficit a b c*c := by
      change ((expected a b c-c : ℕ):ℤ) ≤ _ at hslack
      exact_mod_cast hslack
    apply hp.1.2.2
    refine ⟨hw,he,?_⟩
    have hm' : L a b%2≤1 := by omega
    exact (Nat.mul_le_mul_left _ hm').trans (by simpa only [Nat.mul_one] using hNat)

#print axioms p30_second_a_ge9_empty_2342
#print axioms p30_second_bounded_2342
end RectangularH3.Backwards107

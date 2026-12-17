import ThirdThinRemainder109

/-! This explicit unbounded family is already in the genuine thin branch;
it has a smaller, exactly fitting number of uniform owners. -/
namespace RectangularH3.EarlyTransport46
open scoped Nat

private theorem third_family_labels109 {k : ℕ} (hk : 6≤k) :
    let a := 5*k
    let b := 20*k-2
    let c := a+b+1
    expected a b c = c*(2*k) ∧ a*b-expected a b c=(2*k)*(a+b-2) := by
  let a := 5*k
  let b := 20*k-2
  let c := a+b+1
  let L := a+b-2
  let D := a+b+c-2
  have hA : a=5*k := rfl
  have hB : b+2=20*k := by dsimp only [b]; omega
  have hC : c+1=25*k := by dsimp only [c,a,b]; omega
  have hL : L+4=25*k := by dsimp only [L,a,b]; omega
  have hD : D+5=50*k := by dsimp only [D,a,b,c]; omega
  have hP : a*b=D*(2*k) := by
    have h := calc
      a*b+a*2 = a*(b+2) := by rw [Nat.mul_add]
      _ = (D+5)*(2*k) := by rw [hB,hD,hA]; ring
      _ = D*(2*k)+5*(2*k) := Nat.add_mul _ _ _
    rw [show a*2=5*(2*k) by rw [hA]; ring] at h
    exact Nat.add_right_cancel h
  have hden : 0<D := by omega
  have hR : expected a b c=c*(2*k) := by
    change (a*b*c) ⌈/⌉ D=c*(2*k)
    rw [hP,show D*(2*k)*c=(c*(2*k))*D by ac_rfl]
    apply le_antisymm
    · apply (ceilDiv_le_iff_le_mul hden).mpr
      rw [Nat.mul_comm D (c*(2*k))]
    · have hx := (ceilDiv_le_iff_le_mul hden).mp
        (le_rfl : (c*(2*k)*D) ⌈/⌉ D ≤ (c*(2*k)*D) ⌈/⌉ D)
      apply Nat.le_of_mul_le_mul_left _ hden
      calc D*(c*(2*k)) = c*(2*k)*D := Nat.mul_comm _ _
           _ ≤ D*((c*(2*k)*D) ⌈/⌉ D) := hx
  refine ⟨hR,?_⟩
  rw [hR,hP,show D=L+c by dsimp only [D,L]; omega,Nat.add_mul,Nat.add_sub_cancel]
  exact Nat.mul_comm _ _

/-- All widths of this one unbounded family have actual GridSpan. -/
theorem third_gap_thin_family_grid109 {k : ℕ} (hk : 6≤k) :
    GridSpan (5*k) (20*k-2) (5*k+(20*k-2)+1)
      (expected (5*k) (20*k-2) (5*k+(20*k-2)+1)) := by
  obtain ⟨hR,hE⟩ := third_family_labels109 hk
  exact third_gap_canonical_matching_grid104 (by omega) (by omega)
    (t:=2*k) (by omega) hR.ge hE.le

/-- The family really has a canonical shortage, even after the unequal
first-axis, strict-format, and direct-four tests. -/
theorem third_gap_thin_family_member109 {k : ℕ} (hk : 6≤k) :
    ∃ s, ThirdThin107 (5*k) (20*k-2) s := by
  let a := 5*k
  let b := 20*k-2
  let c := a+b+1
  let L := a+b-2
  let E := a*b-expected a b c
  let u := 2*k
  have hA : a=5*k := rfl
  have hB : b+2=20*k := by dsimp only [b]; omega
  have hC : c+1=25*k := by dsimp only [c,a,b]; omega
  have hL : L+4=25*k := by dsimp only [L,a,b]; omega
  have ha : 4≤a := by omega
  have hab : a≤b := by omega
  obtain ⟨hR,hE⟩ := third_family_labels109 hk
  change expected a b c=c*u at hR
  change E=u*L at hE
  obtain ⟨s,hs,hlo,hhi⟩ := third_canonical_critical_band101 ha hab
  change s*(L-s+1)≤E at hlo
  change E<(s+1)*(L-s) at hhi
  have hQuad : L≤u*(u+1) := by
    have hh := Nat.mul_le_mul_right k (show 24≤4*k by omega)
    dsimp only [u]
    nlinarith only [hL,hh,show 6≤k from hk]
  have hLs : u≤L := by dsimp only [u]; omega
  have hlo' : (u+1)*(L-u) ≤ E := by
    rw [hE,Nat.mul_sub,Nat.add_mul,Nat.one_mul]
    have hh := Nat.mul_comm (u+1) u
    omega
  have hus : u<s := by
    by_contra! bad
    let w := L-u-s-1
    have hw1 : L-s=u+1+w := by dsimp only [w,u] at *; omega
    have hw2 : L-u=s+1+w := by dsimp only [w,u] at *; omega
    have ht : (s+1)*(L-s)≤(u+1)*(L-u) := by
      rw [hw1,hw2,Nat.mul_add (s+1) (u+1) w,Nat.mul_add (u+1) (s+1) w,
        Nat.mul_comm (s+1) (u+1)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right w (Nat.add_le_add_right bad 1)) _
    exact (Nat.not_lt_of_ge (ht.trans hlo') hhi)
  have hnd : ¬a ∣ expected a b c := by
    have hρ : c*u=a*(10*k-1)+3*k := by
      have he : c*u+u=(25*k)*u := by rw [←hC,Nat.add_mul c 1 u,Nat.one_mul]
      have ht : a*(10*k-1)+a=a*(10*k) := by
        calc
          _ = a*(10*k-1+1) := by rw [Nat.mul_add,Nat.mul_one]
          _ = _ := by rw [show 10*k-1+1=10*k by omega]
      have hg : (25*k)*u=a*(10*k) := by rw [hA]; dsimp only [u]; ring
      rw [hg] at he
      have hcomp : c*u+2*k=a*(10*k) := he
      rw [←ht,hA] at hcomp
      omega
    rw [hR,hρ,Nat.dvd_iff_mod_eq_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega : 3*k<a)]
    omega
  have hd : 4*(c*u)<a*(2*b+3) := by
    have he : 4*(c*u)+4*u=4*((25*k)*u) := by
      rw [←hC,Nat.add_mul c 1 u,Nat.one_mul,Nat.mul_add]
    have hl : 2*b+3+1=2*(b+2) := by omega
    have ht : a*(2*b+3)+a=(5*k)*(2*(20*k)) := by
      calc
        _ = a*(2*b+3+1) := by rw [Nat.mul_add a (2*b+3) 1,Nat.mul_one]
        _ = _ := by rw [hl,hB,hA]
    have hg : 4*((25*k)*u)=(5*k)*(2*(20*k)) := by dsimp only [u]; ring
    rw [hg] at he
    have hu : u=2*k := rfl
    omega
  have hf : expected a b c≠(a*(2*b+3)) ⌈/⌉ 4 := by
    intro hh
    have hud := (ceilDiv_le_iff_le_mul (by decide : 0<4)).mp hh.ge
    rw [hR] at hud
    omega
  have hn : expected a b c < c*s := hR.trans_lt
    (Nat.mul_lt_mul_of_pos_left hus (by omega))
  have hUpper := third_canonical_thin_bounds105 ha hab hs hlo hn
  have hfix : ¬ThirdFourFixture105 a b := by unfold ThirdFourFixture105; omega
  have hEpos : E≤s*L := hE.trans_le (Nat.mul_le_mul_right _ hus.le)
  exact ⟨s,⟨by omega,hab,hnd,hfix,fun _ => hf,hs,hlo,hhi⟩,
    by dsimp only [u] at hus; omega,hEpos,hn,hUpper⟩

#print axioms third_gap_thin_family_grid109
#print axioms third_gap_thin_family_member109
end RectangularH3.EarlyTransport46

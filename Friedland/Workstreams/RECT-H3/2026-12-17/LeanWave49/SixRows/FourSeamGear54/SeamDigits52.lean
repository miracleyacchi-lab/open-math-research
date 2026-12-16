import SeamTerms52

/-! A signed seam: the same argument treats offsets on either side
of E=2b. The integer gear is forced into 0,…,3h by the critical rank,
not by a finite scan in b,c,j. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam
open scoped Nat
variable {b c m K D l u h : ℕ} {j p r : ℤ}

structure Width (b : ℕ) (j : ℤ) : Prop where
  base : 34≤b ∨ (27≤b ∧ j=1)
  quad : 3*(j*j)+4≤2*(b:ℤ)+25*j
  line : 11*j≤2*(b:ℤ)+14

theorem critical_eq (hw : Width b j) (he : (deficit 6 b c : ℤ)=2*b+j) :
    (expected 6 b c : ℤ)+j=4*b ∧ b+4<c := by
  have hb := hw.base
  have hq := hw.quad
  have hl := hw.line
  have h₀ := mul_self_nonneg j
  have hr : (expected 6 b c : ℤ)+j=4*b := by unfold deficit at he;omega
  refine ⟨hr,?_⟩
  by_contra! hc
  have hy : expected 6 b c≤3*b := by
    unfold expected
    rw [show 6+b+c-2=b+c+4 by omega]
    apply (_root_.ceilDiv_le_iff_le_mul (by omega)).mpr
    have hz := Nat.mul_le_mul_left (3*b) hc
    nlinarith only [hz]
  omega

structure Gear (b c m h K D l u : ℕ) (j p r : ℤ) : Prop where
  hb : b=K+D
  hm : m=b+D
  hc : c=m+l
  he : 2*b*c=m*(b+c+4)+u
  hD : 8≤D
  hh : 9≤D ∨ j=1
  hp : p=j+h
  hk : (K:ℤ)=2*(D:ℤ)+p
  hx : 3*j≤2*(D:ℤ)+6
  hn : 0≤(D:ℤ)+5*j
  hl : 2*(l:ℤ)+p=4*(D:ℤ)+16+r
  lower : 0≤r
  upper : r≤3*(h:ℤ)
  identity : 2*(u:ℤ)+p*p=(K:ℤ)*r+8*p
  price : 6*(u:ℤ)≤(h:ℤ)*(18*(D:ℤ)+3*p+24+r)

set_option maxHeartbeats 700000 in
theorem extract (hw : Width b j) (hr : (expected 6 b c : ℤ)+j=4*b) (hl : b+4<c)
    (hm : expected 6 b c=3*m+h) (h₁ : 1≤h) (h₂ : h≤2) :
    ∃ K D l u p r,Gear b c m h K D l u j p r := by
  let d := b+c+4
  let R := expected 6 b c
  have hd : 0<d := by unfold d;omega
  have he : R=6*b*c ⌈/⌉ d := by unfold R expected;rw [show 6+b+c-2=d by unfold d;omega]
  have hq : 6*b*c≤d*R := (_root_.ceilDiv_le_iff_le_mul hd).mp he.ge
  have hq' : m*d<2*b*c := by
    by_contra! h
    have hz : R≤3*m := by
      rw [he]
      apply (_root_.ceilDiv_le_iff_le_mul hd).mpr
      nlinarith only [h]
    unfold R at hz
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hq'.le
  have hprice : 3*u≤h*d := by
    unfold R at hq
    rw [hm] at hq
    nlinarith only [hu,hq]
  have h₀ : c≥m := by
    by_contra! hh
    have hA := Nat.mul_le_mul_right m (show 2*b≤d by unfold d; omega)
    have hB := Nat.mul_le_mul_left (2*b) hh.le
    nlinarith only [hA,hB,hq']
  let D := m-b
  let K := b-D
  let l := c-m
  let p : ℤ := j+h
  let r : ℤ := 2*(l:ℤ)+p-4*(D:ℤ)-16
  have hB := hw.base
  have hQ := hw.quad
  have hL := hw.line
  have hz := mul_self_nonneg j
  have hj : 0≤j*j+j := by
    rcases le_or_gt 0 j with h|h
    · omega
    have h' := mul_nonneg_of_nonpos_of_nonpos h.le (show j+1≤0 by omega)
    nlinarith only [h']
  have hM : m=b+D := by unfold D;omega
  have hK : b=K+D := by unfold K;omega
  have hD : 8≤D ∧ (9≤D ∨ j=1) ∧ 3*j≤2*(D:ℤ)+6 ∧ 0≤(D:ℤ)+5*j ∧
      j*j≤2*(D:ℤ)+9*j := by omega
  have hp : p=j+h := rfl
  have hk : (K:ℤ)=2*(D:ℤ)+p := by omega
  have hc : c=m+l := by unfold l;omega
  have hx : 2*(l:ℤ)+p=4*(D:ℤ)+16+r := by unfold r;omega
  have hi : 2*(u:ℤ)+p*p=(K:ℤ)*r+8*p := by
    have hy := basebill hK hM hc (show 2*b*c=m*(b+c+4)+u from hu)
    have hy' : (K:ℤ)*l=((D:ℤ)+4)*m+u := by exact_mod_cast hy
    have hm' : (m:ℤ)=4*(D:ℤ)+p := by omega
    rw [hm',hk] at hy'
    rw [hk]
    unfold r
    nlinarith only [hy']
  have hc₀ : 6*(u:ℤ)≤(h:ℤ)*(18*(D:ℤ)+3*p+24+r) := by
    have hc' : 2*(d:ℤ)=18*(D:ℤ)+3*p+24+r := by unfold d;omega
    have hy : 3*(u:ℤ)≤h*(d:ℤ) := by exact_mod_cast hprice
    rw [←hc']
    nlinarith only [hy]
  have hk' : 17≤(K:ℤ) := by omega
  have hlow : 0≤r := by
    by_contra! H
    have hn := mul_le_mul_of_nonneg_left (show r≤-1 by omega) (show 0≤(K:ℤ) by omega)
    nlinarith only [hn,hi,hk',sq_nonneg (p-4),Int.natCast_nonneg u]
  have hhigh : r≤3*(h:ℤ) := by
    by_contra! H
    have hz := mul_nonneg (show 0≤3*(K:ℤ)-h by omega) (show 0≤r-3*(h:ℤ)-1 by omega)
    rw [hk,hp] at hz hi
    rw [hp] at hc₀
    have hd' : 1≤(h:ℤ) := by omega
    nlinarith only [hz,hi,hc₀,hd',hD.2.2.2.2]
  exact ⟨K,D,l,u,p,r,hK,hM,hc,hu,hD.1,hD.2.1,hp,hk,hD.2.2.1,
    hD.2.2.2.1,hx,hlow,hhigh,hi,hc₀⟩

#print axioms critical_eq
#print axioms extract
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam

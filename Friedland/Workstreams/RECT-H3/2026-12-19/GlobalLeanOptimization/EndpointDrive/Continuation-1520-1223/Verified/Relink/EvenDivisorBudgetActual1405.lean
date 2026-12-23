import EvenDivisorResidualBudget1302
namespace RectangularH3.EvenDivisor

/-- V24 §6.155 directly from the ceiling inequalities on the original
rank r=s*m. Either even axis may be selected; no order of 2*s and B
is used. Supplies the genuine budget for subsequent 2-plane blocks. -/
theorem even_divisor_original_budget1405 (s B c L m r : ℕ)
    (hs:3≤s) (hB:5≤B) (hL:L=2*s+B-2)
    (hc:L<c) (hstrict:c+L<2*s*B)
    (hr:r=s*m) (hceil:2*s*B*c≤r*(L+c))
    (hprev:(r-1)*(L+c)<2*s*B*c) :
    let D:=m-B
    let k:=2*B-m
    let ell:=c-m
    B<m ∧ m<2*B ∧ m<c ∧ c<r ∧
    m=k+2*D ∧ L=2*s+D+k-2 ∧
    0<ell ∧ ell≤(s-1)*m ∧ k*ell≤m*(D+2*(s-1)) := by
  have hs0 : 0<s := by omega
  have hce : 2*B*c≤m*(L+c) := by
    apply Nat.le_of_mul_le_mul_left (c:=s) _ hs0
    calc
      s*(2*B*c)=2*s*B*c := by ring
      _≤r*(L+c) := hceil
      _=s*(m*(L+c)) := by rw [hr];ring
  have hBm:B<m := by
    by_contra! h
    have hh := Nat.mul_le_mul_right (L+c) h
    have hh2 := Nat.mul_lt_mul_of_pos_left (show L+c<c+c by omega) (by omega : 0<B)
    simp only [Nat.mul_add] at hh hh2 hce
    have he : 2*B*c=B*c+B*c := by ring
    rw [he] at hce
    omega
  have hrc:c<r := by
    by_contra! h
    have hh:=Nat.mul_le_mul_right (L+c) h
    have hh2:=Nat.mul_lt_mul_of_pos_left hstrict (by omega : 0<c)
    rw [Nat.mul_comm c (2*s*B),Nat.add_comm c L] at hh2
    omega
  have hrpos:0<r:=by omega
  have rprod : (r-1)*(L+c)+(L+c)=r*(L+c) := by
    rw [←Nat.add_one_mul,show r-1+1=r by omega]
  have hLpos : 0<L := by omega
  have h2Bm : m<2*B := by
    by_contra! h
    have hrle : 2*s*B≤r := by
      have hh := Nat.mul_le_mul_left s h
      rw [hr]
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
    have hh:=Nat.mul_le_mul_right (L+c) hrle
    have he : 2*s*B*(L+c)=2*s*B*L+2*s*B*c := by ring
    have hLl : 2*s*B≤2*s*B*L := by
      simpa using Nat.mul_le_mul_left (2*s*B) (show 1≤L by omega)
    rw [he] at hh
    omega
  have hmc : m<c := by
    by_contra! h
    have hrge:s*c≤r := by rw [hr];exact Nat.mul_le_mul_left _ h
    have hh := Nat.mul_le_mul_right (L+c) hrge
    have hden : 2*B+1≤L+c := by omega
    have hstep : (s*c)*(2*B+1)≤(s*c)*(L+c) := Nat.mul_le_mul_left _ hden
    have hsc : L+c≤s*c := by
      have h2 := Nat.mul_le_mul_right c (show 2≤s by omega)
      rw [show 2*c=c+c by ring] at h2
      omega
    have he : s*c*(2*B+1)=2*s*B*c+s*c := by ring
    rw [he] at hstep
    omega
  dsimp only
  have hsum : (m-B)+B=m := by omega
  have hk : (2*B-m)+m=2*B := by omega
  have he : (c-m)+m=c := by omega
  have hm' : m=(2*B-m)+2*(m-B) := by omega
  have hL' : L=2*s+(m-B)+(2*B-m)-2 := by omega
  have hsr : (s-1)*m+m=r := by
    rw [←Nat.add_one_mul,show s-1+1=s by omega,hr]
  have hd : c-m≤(s-1)*m := by omega
  have hL2:L=(2*B-m)+(m-B)+2*(s-1) := by omega
  have hge : (2*B-m)*(c-m)+m*(L+c)=m*((m-B)+2*(s-1))+2*B*c := by
    have hpoly (k ell D T:ℕ) : k*ell+m*(k+D+T+(ell+m))=
        m*(D+T)+(k+m)*(ell+m) := by ring
    have h:=hpoly (2*B-m) (c-m) (m-B) (2*(s-1))
    rw [←hL2,he,hk] at h
    exact h
  refine ⟨hBm,h2Bm,hmc,hrc,hm',hL',by omega,hd,?_⟩
  omega
#print axioms even_divisor_original_budget1405
end RectangularH3.EvenDivisor

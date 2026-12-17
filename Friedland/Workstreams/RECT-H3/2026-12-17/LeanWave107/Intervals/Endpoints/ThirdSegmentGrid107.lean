import ThirdSegment107
import ThirdRobustGrid107
import StrideSurplus107

namespace RectangularH3.EarlyTransport46.ThirdSegment107

set_option maxHeartbeats 1800000 in
theorem grid (d : Row) (h : Valid d) {m : ℕ} (hl : d.l≤m) (hu : m≤d.u) :
    let b := 2*m-d.p
    GridSpan d.a b (d.a+b+1) (expected d.a b (d.a+b+1)) := by
  obtain ⟨ha,hp,hlo,hh,hcnt,hdegree,hn₁,hn₂,ho,hodd,heven,hk,hs₁,hs₂⟩ := h.1
  obtain ⟨hσlo,hσhi,hv,ht,hX,hzl,hzh,hK,hq₁,hq₂,hu₁,hu₂,h₁,h₁',h₂,h₂'⟩ :=
    segment d hl hu h.2.1 h.2.2
  let b := 2*m-d.p
  let r := d.a*m+d.h
  let σ := (strideSlack107 d.a d.p d.h m).toNat
  let N₁ := d.n₁*m+d.o₁
  let N₂ := d.n₂*m+d.o₂
  let V := N₂-d.k*d.a
  let T := N₁+2*V
  have hb : m+1≤b := by dsimp only [b]; omega
  have hp' : b + d.p = 2*m := Nat.sub_add_cancel (by omega)
  have hm : 1≤m := by omega
  have ha' : 1≤d.a := by omega
  have hr : expected d.a b (d.a+b+1)=r := stride_ceiling107 ha' hp hm hσlo hσhi
  have hσ : (σ:ℤ) = strideSlack107 d.a d.p d.h m := Int.toNat_of_nonneg hσlo
  have hs := stride_budget107 ha' hp hm hσ.symm
  have hn : d.a*(b+1)+d.n₂=2*r := by
    have he := congrArg (d.a*·) hp'
    change d.a*(b+d.p)=d.a*(2*m) at he
    rw [Nat.mul_add,Nat.mul_left_comm d.a 2] at he
    rw [Nat.mul_add,Nat.mul_one]
    dsimp only [r]
    omega
  have hN : N₁+N₂=r := by
    dsimp only [N₁,N₂,r]
    have hsum := congrArg (·*m) hcnt
    change (d.n₁+d.n₂)*m = d.a*m at hsum
    rw [Nat.add_mul] at hsum
    omega
  have hv' : d.k*d.a≤N₂ := by
    apply Int.ofNat_le.mp
    simp only [N₂,Nat.cast_mul,Nat.cast_add]
    exact sub_nonneg.mp hv
  have hV : V+d.k*d.a=N₂ := Nat.sub_add_cancel hv'
  have hN₁ : (N₁:ℤ)=(d.n₁:ℤ)*m+d.o₁ := by simp only [N₁,Nat.cast_mul,Nat.cast_add]
  have hV' : (V:ℤ)=(d.n₂:ℤ)*m+d.o₂-(d.k:ℤ)*d.a := by
    dsimp only [V]
    rw [Nat.cast_sub hv']
    simp only [N₂,Nat.cast_add,Nat.cast_mul]
  have hT' : (T:ℤ)=(d.n₁:ℤ)*m+d.o₁+2*((d.n₂:ℤ)*m+d.o₂-(d.k:ℤ)*d.a) := by
    dsimp only [T]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hV',hN₁]
  have hpos : 0<T := by
    apply Int.ofNat_lt.mp
    rw [Nat.cast_zero,hT']
    exact ht
  have hb' : (b:ℤ)=2*(m:ℤ)-d.p := by
    dsimp only [b]
    rw [Nat.cast_sub (by omega : d.p≤2*m)]
    simp only [Nat.cast_mul,Nat.cast_ofNat]
  have hm' : ((b-m : ℕ):ℤ) = 2*(m:ℤ)-d.p-m := by
    rw [Nat.cast_sub (by omega : m≤b),hb']
  have hmk : ((b-m-1 : ℕ):ℤ)=2*(m:ℤ)-d.p-m-1 := by
    rw [Nat.cast_sub (by omega : 1≤b-m),hm',Nat.cast_one]
  have ha₁ : ((d.a-1 : ℕ):ℤ)=(d.a:ℤ)-1 := by rw [Nat.cast_sub ha',Nat.cast_one]
  have ha₂ (n : ℕ) : ((d.a+n-1 : ℕ):ℤ)=(d.a:ℤ)+n-1 := by
    rw [Nat.cast_sub (by omega : 1≤d.a+n),Nat.cast_add,Nat.cast_one]
  have hr' : (r:ℤ)=(d.a:ℤ)*m+d.h := by simp only [r,Nat.cast_add,Nat.cast_mul]
  change GridSpan d.a b (d.a+b+1) (expected d.a b (d.a+b+1))
  rw [hr]
  apply grid_of_third_scalar107 (m:=m) (σ:=σ) (n₁:=d.n₁) (n₂:=d.n₂) (N₁:=N₁) (N₂:=N₂)
    (k:=d.k) (V:=V) (T:=T) (zlo:=d.zlo) (zhi:=d.zhi) (U₁:=d.U₁) (U₂:=d.U₂)
    ha hb (by omega) (by dsimp only [r]; rw [Nat.mul_comm m]; omega)
    (by dsimp only [r]; rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm m]; omega)
    hcnt hn hn₁ hn₂ hN
    (fun he => by dsimp only [N₁]; rw [hodd (by omega),Nat.add_zero])
    (fun he => by dsimp only [N₂]; rw [heven (by omega),Nat.mul_add,Nat.mul_one]) hs
    _ _ _ _ hk hV rfl hpos _ _ _ _ (hs₁.trans hl) (by omega)
  all_goals
    apply Int.ofNat_le.mp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      hb',hm',hmk,ha₁,ha₂,hr',hN₁,hV',hT',hσ]
    assumption

#print axioms grid
end RectangularH3.EarlyTransport46.ThirdSegment107

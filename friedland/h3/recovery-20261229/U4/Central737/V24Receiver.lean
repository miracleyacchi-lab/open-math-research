import V24Offset
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.EarlyTransport46
namespace RectangularH3.V24Central
set_option maxHeartbeats 2000000

/-- V24 (75), (87) and (X1), with the same remainder and the same ordinary columns. -/
theorem receiver {a m D g d₁ k₁ l₁ S v : ℕ}
    (ha : 25≤a) (gstep : g+4≤D)
    (bulk : (a-3)*k₁+(D+2)≤v)
    (extra : m+1+(g+1)*l₁ ≤ v)
    (long : d₁-1 + g*(k₁-D-1)+(k₁-1) ≤ v)
    {M J K d dj y yj ell s cells : ℕ}
    (ml : m≤M) (mh : M≤m+1) (jl : J≤m+1)
    (mk : m≤K+D+1) (dk : dj+K≤J+1) (km : K≤k₁)
    (kp : 0<K) (dm : D≤d) (du : d≤d₁) (dj0 : D≤dj)
    (mm : D≤m) (ll : ell≤l₁) (sl : s≤S)
    (cash : v+(m+1)+g+1+S≤cells)
    (qg : y/d ≤ g) (qjg : yj/dj ≤ g)
    (flow : M*d+yj+cells=K*ell+y+s) :
    let q := y/d
    let rem := y%d
    let e := if rem=0 then 0 else 1
    let p := M-q-e
    let qj := yj/dj
    let remj := yj%dj
    let ej := if remj=0 then 0 else 1
    let rj := if remj=0 then dj else remj
    let pj := J-qj-ej
    let δ := cells-p-e-qj-ej-s
    (qj+ej<ell ∧ (p+e)*(d+1) ≤ K*(ell-(qj+ej))) ∧
    (p+e)*(d+1)-rem+(qj*(dj+1)+ej*(rj+1))+δ=K*ell ∧
    (a-4)*K+pj ≤ δ ∧
    (0<remj → pj+(K-min K (pj-(dj-rj)))*ell ≤ δ) ∧
    (a-3)*K ≤ δ := by
  intro q rem e p qj remj ej rj pj δ
  have dp : 0<d := by omega
  have jp : 0<dj := by omega
  have lr : rem<d := Nat.mod_lt _ dp
  have jr : remj<dj := Nat.mod_lt _ jp
  have el : e≤1 := by unfold e;split <;> omega
  have ejl : ej≤1 := by unfold ej;split <;> omega
  have pe : p+e+q=M := by unfold p q; omega
  have pt : 0<p+e := by unfold q at pe;omega
  have paid : v+(p+e+qj+ej+s)≤cells := by
    clear flow
    change qj ≤ g at qjg
    have plen : p+e ≤ m+1 := (Nat.le.intro pe).trans mh
    exact (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add plen qjg) ejl) sl) v).trans (by simpa only [Nat.add_assoc] using cash)
  have bal : δ+(p+e+qj+ej+s)=cells := by
    unfold δ
    simp only [Nat.sub_sub, Nat.add_assoc] at *
    exact Nat.sub_add_cancel (by omega)
  have vd : v≤δ := by clear flow; omega
  have mass : (p+e)*(d+1)-rem+(qj*(dj+1)+ej*(rj+1))+δ=K*ell := by
    have h := x3_native_flow_counts0031 M d dj y yj dp jp (by change q+e ≤ M;omega)
    change (p+e)*(d+1)-rem+(qj*(dj+1)+ej*(rj+1))+y=M*d+yj+(p+e+qj+ej) at h
    omega
  have lg := x3_actual_long_capacity1037 pt kp du lr dj0 km qjg ejl mass (long.trans vd)
  rw [Nat.sub_sub] at lg
  have bg := Nat.mul_le_mul_left (a-3) km
  exact ⟨lg,mass,reserve (a:=a) (by omega) jl mk dk jr qjg ll (by omega) (extra.trans vd)⟩

end RectangularH3.V24Central

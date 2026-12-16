import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.AC.Main

namespace RectangularH3.PencilBudget31

private theorem wall_left {q a b A S : Nat}
    (h : 2*q*a+2*q*b+1 ≤ 3*a*b+3*q+S)
    (ha : a ≤ A) (hb : q ≤ b) :
    2*q*A+2*q*b+1 ≤ 3*A*b+3*q+S := by
  let x := A-a
  have hx : A=a+x := by dsimp [x]; omega
  have hc : (2*q)*x ≤ (3*b)*x := Nat.mul_le_mul_right _ (by omega)
  have t₁ : 2*q*A=2*q*a+(2*q)*x := by rw [hx,Nat.mul_add]
  have t₂ : 3*A*b=3*a*b+(3*b)*x := by rw [hx];grind
  omega

/-- Arithmetic of the compressed head, independent of its geometry.
The exact sharp ceiling and failed singleton assumptions are explicit. -/
theorem compressed_layout {a b c r q L S t : Nat}
    (hab : a ≤ b) (hq : 4 ≤ q) (hqa : q ≤ a)
    (hL : L=a+b-2) (hc : L<c) (hc₃ : c%3=1)
    (hfit : 3*a<4*q) (hqt : q+1=3*t) (hS : S≤4)
    (he : 3*r=c*q+1) (hbase : 3*a*b+S=q*(L+c)+1)
    (hloss : L+S<3*t*(t-1)) :
    ∃ n g h d f : Nat,
      a=(4*(n+1)+3)+2*(2*g+h)+d ∧
      b=(4*(n+1)+3)+4*(2*g+h)+f ∧
      3*((4*(n+1)+3)+4*(2*g+h))=4*q+1 ∧
      4*(a*b)+4*(2*g+h)+2*h≤4*r+((4*(n+1)+3)+4*(2*g+h))*L := by
  have ht : 3 ≤ t := by
    by_cases ht : 3≤t
    · exact ht
    have et : t=2 := by omega
    rw [et] at hloss
    omega
  let U := 4*t-1
  have hU : 3*U=4*q+1 := by dsimp [U];omega
  let D := U-a
  have hD : 0<D := by dsimp [D,U];omega
  have had : a+D=U := by dsimp [D,U];omega
  have hd : D≤t := by dsimp [D,U];omega
  have hsum : L+2=a+b := by omega
  have hh : 2*L+1 ≤ L+c := by omega
  have hm := Nat.mul_le_mul_left q hh
  have eq₁ : q*(2*L+1)+3*q=2*q*a+2*q*b := by grind
  have wall : 2*q*a+2*q*b+1≤3*a*b+3*q+S := by omega
  have wall_eq : 3*a*b+S+3*q=2*q*a+2*q*b+1+q*(c-(L+1)) := by
    have hef : c=(L+1)+(c-(L+1)) := by omega
    have hprod : q*(L+c)=q*(2*L+1)+q*(c-(L+1)) := by grind
    omega
  have hb : U≤b := by
    by_cases hn : U≤b
    · exact hn
    have hn' : b<U := by omega
    let A := U-2
    let B := U-1
    let u := t-3
    have hu : t=u+3 := by dsimp [u];omega
    have hQ : q=3*u+8 := by omega
    have hA : A=4*u+9 := by dsimp [A,U];omega
    have hB : B=4*u+10 := by dsimp [B,U];omega
    by_cases h : a≤A
    · have wl := wall_left wall h (show q≤b by omega)
      have wr₀ : 2*q*b+2*q*A+1≤3*b*A+3*q+S := by
        have hh : 3*b*A=3*A*b := by ac_rfl
        rw [Nat.add_comm (2*q*b) (2*q*A),hh]
        exact wl
      have wr₁ := wall_left wr₀ (show b≤B by dsimp [B];omega)
        (show q≤A by omega)
      have wr : 2*q*A+2*q*B+1≤3*A*B+3*q+S := by
        have hh : 3*A*B=3*B*A := by ac_rfl
        rw [Nat.add_comm (2*q*A) (2*q*B),hh]
        exact wr₁
      have eq₂ : 2*q*A+2*q*B+1=3*A*B+3*q+5*u+11 := by
        rw [hQ,hA,hB];grind
      omega
    · have haB : a=B := by dsimp [A,B] at *;omega
      have hbB : b=B := by dsimp [B] at *;omega
      have eq₃ : 3*a*b+3*q=2*q*a+2*q*b+1+t := by
        rw [haB,hbB,hQ,hB,hu];grind
      have heq : q*(c-(L+1))=t+S := by omega
      have hpos : 1≤c-(L+1) := by
        by_cases hgood : 1≤c-(L+1)
        · exact hgood
        have hz : c-(L+1)=0 := by omega
        rw [hz,Nat.mul_zero] at heq
        omega
      have hbnd := Nat.mul_le_mul_left q hpos
      rw [Nat.mul_one] at hbnd
      omega
  have hbroad : 9*D-3 ≤ L+4*S := by
    let k := a-q
    have hk : a=q+k := by dsimp [k];omega
    have hkd : k+D=t := by omega
    by_cases hk₀ : k=0
    · have haq : a=q := by omega
      have eq : q*(3*b)+S=q*(L+c)+1 := by
        rw [← hbase,haq]
        ac_rfl
      have eqlc : 3*b=L+c := by
        by_cases hless : 3*b < L+c
        · have hh := Nat.mul_le_mul_left q (show 3*b+1≤L+c by omega)
          rw [Nat.mul_add,Nat.mul_one] at hh
          omega
        · by_cases hgreater : L+c < 3*b
          · have hh := Nat.mul_le_mul_left q (show L+c+1≤3*b by omega)
            rw [Nat.mul_add,Nat.mul_one] at hh
            omega
          · omega
      have hS₁ : S=1 := by rw [eqlc] at eq;omega
      have hb₀ : 2*q-3≤b := by omega
      have hbmod : b%3=2 := by omega
      have hb₁ : 2*q-2≤b := by omega
      omega
    · have hk₁ : 1≤k := by omega
      let T := 2*q-4*k-3
      have hT : T+4*k+3=2*q := by dsimp [T];omega
      have hcoef : q+3*k+2*q=3*a := by omega
      have e₄ : (q+3*k)*b+2*q*b=3*a*b := by
        rw [show 2*q*b=(2*q)*b by rfl, ← Nat.add_mul, hcoef]
      have e₅ : (q+3*k)*T+3*q+(12*k*k+9*k+1)=2*q*a+1 := by
        have hh := congrArg ((q+3*k)*·) hT
        grind
      have hwall' : 2*q*a+1≤(q+3*k)*b+3*q+S := by omega
      have ht_b : T≤b := by
        by_cases hgood : T≤b
        · exact hgood
        have hh := Nat.mul_le_mul_left (q+3*k) (show b≤T by omega)
        omega
      omega
  let K := (D+1)/2
  let h := K%2
  let g := K/2
  have hK : K≤t-2 := by
    by_cases hlarge : 4≤t
    · dsimp [K];omega
    · have ht3 : t=3 := by omega
      by_cases hd2 : D≤2
      · dsimp [K];omega
      have hD3 : D=3 := by omega
      have haq : a=q := by omega
      have eq : q*(3*b)+S=q*(L+c)+1 := by
        rw [← hbase,haq]
        ac_rfl
      have eqlc : 3*b=L+c := by
        by_cases hless : 3*b < L+c
        · have hh := Nat.mul_le_mul_left q (show 3*b+1≤L+c by omega)
          rw [Nat.mul_add,Nat.mul_one] at hh
          omega
        · by_cases hgreater : L+c < 3*b
          · have hh := Nat.mul_le_mul_left q (show L+c+1≤3*b by omega)
            rw [Nat.mul_add,Nat.mul_one] at hh
            omega
          · omega
      rw [ht3] at hloss
      omega
  have hbudget : 12*K+6*h≤L+4*S := by
    by_cases hbig : 5≤D
    · dsimp [K,h] at *;omega
    by_cases hmedium : 3≤D
    · dsimp [K,h] at *
      have cases : D=3 ∨ D=4 := by omega
      rcases cases with eq|eq <;> rw [eq] at * <;> omega
    dsimp [K,h] at *
    omega
  let n := t-2-K
  let d := 2*K-D
  let f := b-U
  have hm : 2*g+h=K := by dsimp [g,h];omega
  have head : (4*(n+1)+3)+4*(2*g+h)=U := by
    rw [hm];dsimp [n,U];omega
  refine ⟨n,g,h,d,f,?_,?_,?_,?_⟩
  · dsimp [d];rw [hm];dsimp [n,U] at *;dsimp [K] at *;omega
  · rw [head];dsimp [f];omega
  · rw [head]; exact hU
  · rw [head,hm]
    have eq₁ : 3*r+q*L=3*a*b+S := by grind
    have eq₂ : 3*(4*r+U*L)=3*(4*(a*b))+L+4*S := by grind
    have eq₃ : 3*(4*(a*b)+4*K+2*h)=3*(4*(a*b))+12*K+6*h := by omega
    omega

#print axioms compressed_layout
end RectangularH3.PencilBudget31

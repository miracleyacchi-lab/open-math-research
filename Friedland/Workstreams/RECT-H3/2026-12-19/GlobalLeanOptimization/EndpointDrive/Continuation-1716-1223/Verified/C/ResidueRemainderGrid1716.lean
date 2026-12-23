import ResidueRemainderColour1716
import ResidueRemainderPeriod1716

namespace RectangularH3.AxisGraph
open Nodal Gale
noncomputable section

/-- A k-row periodic construction for the q>1 case of V24 §6.79.
This sufficient branch uses balanced colour counts instead of the
paper's common quotient. Extra integer slots are allowed when the
row budget still fits. All pair and third-factor data are supplied. -/
theorem strict_residue_remainder_slack_grid1716 {a b c m s k p : ℕ}
    (hs : Strict a b c) (hk : 3≤k) (hs3 : 2≤s) (hp2 : 2≤p) (hpk : p<k) (hm : k+p+2≤m) (hsm : p*s≤m)
    (htb : k*m+p≤b) (hE : deficit a b c=L a b+k*s)
    (he : s*(k*m+p)≤L a b+k*s)
    (hbudget : k*expected a b c≤(k*m+p)*(expected a b c-c))
    (hround : p*((expected a b c-c)%k)<k) :
    GridSpan a b c (expected a b c) := by
  classical
  let R := expected a b c
  let h := R-c
  have hks : 3≤k*s := by
    have h := Nat.mul_le_mul_left k (by omega : 1≤s)
    rw [mul_one] at h
    omega
  obtain ⟨hc,_⟩:=unit_budget1630 hs (by omega : 0<k*s) hE
  have hbR : b≤R := by have := hs.ordered₂; dsimp [R]; omega
  have hR : a*b=R+(L a b+k*s) := by dsimp [R]; unfold deficit at hE; omega
  have hsp : s≤p*s := by
    simpa only [one_mul] using Nat.mul_le_mul_right s (show 1≤p by omega)
  have hsle : s≤m := hsp.trans hsm
  have hdb : k*s+1≤b := by
    have h := Nat.mul_le_mul_left k hsle
    omega
  obtain ⟨q,w,rows,hw,hrows,hkind⟩:=residue_remainder_period_budget1716
    (by omega : 0<k) hbudget hround
  have hlocal : MultiColourBudget1338 a b (k*s) (k*m+p) k :=
    residue_remainder_colour_budget1716 hs.first hk hs3 hp2 hpk hm hsm htb he
  obtain ⟨full,Γfull,X,Y,hfull⟩:=marked_gale_multi1338 hs.first hdb htb hR hlocal
  have hdq : (k*s)*(m-1)≤L a b := by
    have h1 : (k*s)*(m-1)+k*s=(k*s)*m := by
      calc
        _ = (k*s)*(m-1+1) := by rw [Nat.mul_add,mul_one]
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤m)]
    have h2 : (k*s)*m+p*s≤L a b+k*s := by
      calc _ = s*(k*m+p) := by ring
           _ ≤ _ := he
    omega
  have hl (i : Fin q) :
      ∃ e : Fin (w i)↪Fin R,∃ Γ : Fin (rows i)→Fin (w i)→ℂ,
      ∃ x : Fin R→Fin a→ℂ,∃ y : Fin R→Fin b→ℂ,GaleDirect e Γ x y := by
    rcases hkind i with ⟨hw1,hr1⟩|⟨hwk,hrk⟩
    · rw [hr1]
      have hmk : m≤k*m := by
        simpa only [one_mul] using Nat.mul_le_mul_right m (show 1≤k by omega)
      let e : Fin (w i)↪Fin R := Fin.castLEEmb (by omega)
      obtain ⟨x,y,hd⟩:=unit_marked_direct1630 hs.first hs.ordered₁
        hks hR (by omega : 2≤m-1) hdq
        (by simpa only [Fintype.card_fin] using (show w i≤m-1+1 by omega)) e
      refine ⟨e,(fun (_ : Fin 1) (_ : Fin (w i))=>(1:ℂ)),x,y,?_⟩
      intro F hF hz t
      apply hd F hF _ t
      intro b a
      simpa using hz 0 b a
    · rw [hrk]
      let sub : Fin (w i)↪Fin (k*m+p) := Fin.castLEEmb hwk
      exact ⟨sub.trans full,(fun j t=>Γfull j (sub t)),X,Y,gale_subset2258 hfull sub⟩
  choose e Γ x y hg using hl
  have hkc : (∑ i,rows i)+c=R := by rw [hrows]; exact Nat.sub_add_cancel hc
  exact grid_of_gale_variable_period1225 w rows hw hkc e Γ (fun t=>⟨x t,y t,hg t⟩)

/-- In the exact q>1 region the row inequality is not an extra
geometric hypothesis: it follows from the expected-rank arithmetic. -/
theorem strict_residue_remainder_grid1716 {a b c m s k p : ℕ}
    (hs : Strict a b c) (hk : 3≤k) (hs3 : 2≤s) (hp2 : 2≤p) (hpk : p<k) (hm : k+p+2≤m) (hsm : p*s≤m)
    (htb : k*m+p≤b) (hE : deficit a b c=L a b+k*s)
    (he : s*(k*m+p)=L a b+k*s)
    (hround : p*((expected a b c-c)%k)<k) :
    GridSpan a b c (expected a b c) := by
  let R := expected a b c
  let h := R-c
  have hks : 0<k*s := Nat.mul_pos (by omega) (by omega)
  obtain ⟨hc,hcap⟩:=unit_budget1630 hs hks hE
  have hcap' : R*(k*s)≤h*(L a b+k*s) := by
    have hh : h*(L a b+k*s)+c*(L a b+k*s)=R*(L a b+k*s) := by
      rw [←Nat.add_mul]
      simp only [h,R,Nat.sub_add_cancel hc]
    have hcap'' : c*(L a b+k*s)≤R*L a b := by simpa [R,mul_comm] using hcap
    rw [Nat.mul_add R] at hh
    omega
  have hbudget : k*R≤(k*m+p)*h := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0<s)).mp
    rw [←he] at hcap'
    calc
      s*(k*R)=R*(k*s) := by ring
      _ ≤ _ := hcap'
      _ = s*((k*m+p)*h) := by ring
  exact strict_residue_remainder_slack_grid1716 hs hk hs3 hp2 hpk hm hsm htb hE he.le hbudget hround

#print axioms strict_residue_remainder_slack_grid1716
#print axioms strict_residue_remainder_grid1716
end
end RectangularH3.AxisGraph

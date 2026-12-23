import HalfRemainderColourCounts1338
import HalfRemainderPeriodBudget1338
import AxisGraphGaleColourCounts1338

namespace RectangularH3.AxisGraph
open Nodal Gale
noncomputable section

private theorem pad_rows1338 {I R A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    {j k : ℕ} (hjk : j≤k) {s : I→R} {Γ : Fin j→I→ℂ}
    {x : R→A→ℂ} {y : R→B→ℂ} (h : GaleDirect s Γ x y) :
    ∃ Γ' : Fin k→I→ℂ,GaleDirect s Γ' x y := by
  let Γ' (r : Fin k) (i : I) : ℂ := if hr:r.val<j then Γ ⟨r.val,hr⟩ i else 0
  refine ⟨Γ',?_⟩
  intro F hF hs t
  apply h F hF _ t
  intro r b a
  simpa [Γ',show (r.castLE hjk).val<j from r.isLt] using hs (r.castLE hjk) b a

/-- A genuine sufficient family in the small-deficit domain:
d=2s≥4, E=s(2m+1), m≥max(5,s), 2m+1≤b. Every full period uses two
physical Gale equations with zero rounding loss; a remainder ≤m is
handled by the old one-row AxisGraph, longer remainders by truncation.
The global budget follows from the expected-rank inequality. -/
theorem strict_half_remainder_grid1338 {a b c m s : ℕ}
    (hs : Strict a b c) (hsm : s≤m) (hs2 : 2≤s) (hm : 5≤m)
    (htb : 2*m+1≤b) (hE : deficit a b c=L a b+2*s)
    (he : s*(2*m+1)=L a b+2*s) :
    GridSpan a b c (expected a b c) := by
  classical
  let R := expected a b c
  let h := R-c
  obtain ⟨hc,hcap⟩ := budget hs (by omega : 0<2*s) hE
  have hbR : b≤R := by have := hs.ordered₂; dsimp [R]; omega
  have hR : a*b=R+(L a b+2*s) := by dsimp [R]; unfold deficit at hE; omega
  have hcap' : R*(2*s)≤h*(L a b+2*s) := by
    have hh : h*(L a b+2*s)+c*(L a b+2*s)=R*(L a b+2*s) := by
      rw [←Nat.add_mul]
      simp only [h,R,Nat.sub_add_cancel hc]
    have hcap'' : c*(L a b+2*s)≤R*L a b := by simpa [R,mul_comm] using hcap
    rw [Nat.mul_add R] at hh
    omega
  have hbudget : 2*R≤(2*m+1)*h := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0<s)).mp
    rw [←he] at hcap'
    calc
      s*(2*R)=R*(2*s) := by ring
      _ ≤ _ := hcap'
      _ = s*((2*m+1)*h) := by ring
  obtain ⟨q,w,k,hw,hk,hkind⟩:=half_remainder_period_budget1338 hbudget
  obtain ⟨n,D,hn,hslots,hroom,hbase,hbc⟩:=
    half_remainder_colour_counts1338 hs.first hs2 hm hsm htb he
  have hlocal : MultiColourBudget1338 a b (2*s) (2*m+1) 2 :=
    multi_colour_budget_of_counts1338 n D hn hslots hroom hbase hbc
  obtain ⟨full,Γfull,X,Y,hfull⟩:=marked_gale_multi1338 hs.first
    (by omega : 2*s+1≤b) htb hR hlocal
  have hdq : (2*s)*(m-1)≤L a b := by
    have h1 : (2*s)*(m-1)+2*s=2*s*m := by
      calc
        _ = (2*s)*(m-1+1) := by rw [Nat.mul_add,mul_one]
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤m)]
    have h2 : 2*s*m+s=L a b+2*s := by
      calc _ = s*(2*m+1) := by ring
           _ = _ := he
    omega
  have hl (i : Fin q) :
      ∃ e : Fin (w i) ↪ Fin R,∃ Γ : Fin (k i)→Fin (w i)→ℂ,
      ∃ x : Fin R→Fin a→ℂ,∃ y : Fin R→Fin b→ℂ,GaleDirect e Γ x y := by
    rcases hkind i with h0|⟨hw1,hk1⟩|⟨hw2,hk2⟩
    · rw [h0]
      refine ⟨Fin.castLEEmb (Nat.zero_le R),0,0,0,?_⟩
      intro F hF hs j
      exact Fin.elim0 j
    · let e : Fin (w i) ↪ Fin R := Fin.castLEEmb (by omega)
      obtain ⟨x,y,hd⟩:=marked_direct hs.first hs.ordered₁
        (by omega : 3≤2*s) hR (by omega : 2≤m-1) hdq
        (by simpa only [Fintype.card_fin] using (show w i≤m-1+1 by omega)) e
      have hg : GaleDirect e (fun (_ : Fin 1) (_ : Fin (w i))=>(1:ℂ)) x y := by
        intro F hF hz t
        apply hd F hF _ t
        intro b a
        simpa using hz 0 b a
      obtain ⟨Γ,hΓ⟩:=pad_rows1338 hk1 hg
      exact ⟨e,Γ,x,y,hΓ⟩
    · let sub : Fin (w i) ↪ Fin (2*m+1) := Fin.castLEEmb hw2
      let e : Fin (w i) ↪ Fin R := sub.trans full
      have hg : GaleDirect e (fun j t=>Γfull j (sub t)) X Y :=
        gale_subset2258 hfull sub
      obtain ⟨Γ,hΓ⟩:=pad_rows1338 hk2 hg
      exact ⟨e,Γ,X,Y,hΓ⟩
  choose e Γ x y hg using hl
  have hkc : (∑ i,k i)+c=R := by rw [hk]; exact Nat.sub_add_cancel hc
  exact grid_of_gale_variable_period1225 w k hw hkc e Γ (fun t=>⟨x t,y t,hg t⟩)

#print axioms strict_half_remainder_grid1338
end
end RectangularH3.AxisGraph

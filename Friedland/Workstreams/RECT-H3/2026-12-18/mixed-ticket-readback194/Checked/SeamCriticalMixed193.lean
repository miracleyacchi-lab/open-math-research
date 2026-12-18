import SeamLateTransport193
import SeamMixedWidth193

/-! Arithmetic interface for the projected-slot branch of GATES in the
critical upper seam. Consumes actual signed cyclic balances and delivers
one common shift with the paper's mixed-width margin. -/
namespace RectangularH3.SmallWide

theorem seam_critical_mixed_from_balances193 {a b c : ℕ} [NeZero a]
    (strict : Strict a b c) (ha : 13≤a) (haa : a≤24) (hb : 600≤b)
    (hg : L a b+5≤c) (hu : c+6≤2*L a b) (ht : 3*b≤4*(c-L a b))
    (hl : (17/20:ℝ)*b<(c-L a b:ℕ))
    (S : ZMod a → ℤ)
    (hbal : let R := expected a b c
      let m : ℝ := (R/a:ℕ)
      let D := 2*m-(b:ℝ)
      let t : ℝ := (c-L a b:ℕ)
      let y := t-2*D
      let h : ZMod a := R%a
      let u := seamMechanical193 h
      let σN := R*(L a b+c)-a*b*c
      let σ : ZMod a := σN
      ∀ i : ZMod a, (S i:ℝ)-(S (i-1):ℝ) =
        (m+(u i:ℝ))*(D+(u i:ℝ)+u (i+1)) -
        (((b:ℝ)-m-u (i+2))*(D+y+a-2-u (i+1)-u (i+2))-
        ((R:ℝ)-2*m-u (i+1)-u (i+2))+(σN:ℝ)/(a:ℝ)+
        ((σ*(i+2)).val:ℝ)/(a:ℝ)-((σ*(i+3)).val:ℝ)/(a:ℝ))) :
    let R := expected a b c
    let m := R/a
    let D := 2*m-b
    let h : ZMod a := R%a
    let u := seamMechanical193 h
    ∃ j : ZMod a, (∀ i, S j≤S i) ∧ ∃ sh : Fin D, ∀ i : ZMod a,
      let C := (S i-S j).toNat
      let d := D+u i+u (i+1)
      let q := (C+sh.val)/d; let r := (C+sh.val)%d
      let p : ℤ := (m:ℤ)+u i-q-1
      r=0 ∨ (d:ℤ)<p-d+r := by
  let R := expected a b c
  let m := R/a
  let D := 2*m-b
  let h : ZMod a := R%a
  let u := seamMechanical193 h
  let σN := R*(L a b+c)-a*b*c
  let σ : ZMod a := σN
  let H := (h.val:ℝ)/(a:ℝ)
  let t : ℝ := (c-L a b:ℕ)
  let l := (a:ℝ)+b-2
  have hcL : L a b≤c := by omega
  have hRn : (R:ℝ)=(a:ℝ)*((m:ℝ)+H) :=
    (seam_critical_normalizations193 strict hcL).1
  have hSn : (σN:ℝ)/(a:ℝ)=((m:ℝ)+H)*(2*l+t)-(b:ℝ)*(l+t) :=
    (seam_critical_normalizations193 strict hcL).2
  obtain ⟨j,hj,sh,hshift⟩ := seam_late_from_balances193 strict ha haa hb hg hu ht hl h σ S (by
    dsimp only
    intro i
    have hi := hbal i
    change _ = (_:ℝ)-(_-((R:ℝ)-2*(m:ℝ)-u (i+1)-u (i+2))+
      (σN:ℝ)/(a:ℝ)+_ - _) at hi
    rw [hRn,hSn] at hi
    exact hi)
  have facts := upper_smallwide_actual148 strict ha haa hb hg hu ht
  have hDlo : (262/1000:ℝ)*b<2*(m:ℝ)-b := facts.2.1
  have hdN : b≤2*m := by
    have h0 : (0:ℝ)≤b := Nat.cast_nonneg _
    have hh : (b:ℝ)≤2*(m:ℝ) := by linarith only [hDlo,h0]
    exact_mod_cast hh
  have hd : (D:ℤ)=2*(m:ℤ)-b := by
    unfold D
    rw [Int.ofNat_sub hdN]
    push_cast
    rfl
  have haR : (a:ℝ)≠0 := by exact_mod_cast NeZero.ne a
  have hquot : (R:ℝ)/(a:ℝ)=(m:ℝ)+H := by rw [hRn]; field_simp [haR]
  have hΔ : (3:ℝ)/2<3*((b:ℝ)-m-H)-b := by
    have H0 := facts.2.2.2.1
    change (3:ℝ)/2<3*((b:ℝ)-(R:ℝ)/(a:ℝ))-b at H0
    rw [hquot] at H0
    linarith only [H0]
  exact ⟨j,hj,sh,seam_late_mixed_width193 h b m D hd hΔ (fun i => (S i-S j).toNat) sh.val hshift⟩

#print axioms seam_critical_mixed_from_balances193
end RectangularH3.SmallWide

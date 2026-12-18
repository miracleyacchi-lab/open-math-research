import SeamIntegerPrimitive195

/-! Eliminate the signed-balance existence assumption in the critical
late-seam arithmetic. This does not prove the projected tangent lift. -/
namespace RectangularH3.SmallWide

noncomputable def actualSeamStep195 (a b c : ℕ) [NeZero a] (i : ZMod a) : ℤ :=
  let R := expected a b c
  let m : ℤ := (R/a:ℕ)
  let h : ZMod a := R%a
  let D := 2*m-(b:ℤ)
  let t : ℤ := (c-L a b:ℕ)
  let y := t-2*D
  let σN := R*(L a b+c)-a*b*c
  let σ : ZMod a := σN
  let u := seamMechanical193 h
  (m+(u i:ℤ))*(D+(u i:ℤ)+u (i+1)) -
    (((b:ℤ)-m-u (i+2))*(D+y+a-2-u (i+1)-u (i+2)) -
      ((R:ℤ)-2*m-u (i+1)-u (i+2))+
      (σN/a:ℕ)+seamMechanical193 σ (i+2))

theorem critical_seam_balance_exists195 {a b c : ℕ} [NeZero a]
    (strict : Strict a b c) (hg : L a b≤c) :
    ∃ S : ZMod a → ℤ, let R := expected a b c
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
        ((σ*(i+2)).val:ℝ)/(a:ℝ)-((σ*(i+3)).val:ℝ)/(a:ℝ)) := by
  let R := expected a b c
  let m : ℝ := (R/a:ℕ)
  let D := 2*m-(b:ℝ)
  let t : ℝ := (c-L a b:ℕ)
  let y := t-2*D
  let h : ZMod a := R%a
  let u := seamMechanical193 h
  let σN := R*(L a b+c)-a*b*c
  let σ : ZMod a := σN
  let H := (h.val:ℝ)/(a:ℝ)
  let l := (a:ℝ)+b-2
  obtain ⟨hR,hσ⟩ := seam_critical_normalizations193 strict hg
  change (R:ℝ)=(a:ℝ)*(m+H) at hR
  change (σN:ℝ)/(a:ℝ)=(m+H)*(2*l+t)-(b:ℝ)*(l+t) at hσ
  have hb : 2*m-D=(b:ℝ) := by dsimp [D]; ring
  obtain ⟨F,hF⟩ := seam_real_primitive195 h σ m D t
  let d := actualSeamStep195 a b c
  have cast_d (i : ZMod a) :
      (d i:ℝ) =
        (m+(u i:ℝ))*(D+(u i:ℝ)+u (i+1)) -
        (((b:ℝ)-m-u (i+2))*(D+y+a-2-u (i+1)-u (i+2))-
        ((R:ℝ)-2*m-u (i+1)-u (i+2))+(σN:ℝ)/(a:ℝ)+
        ((σ*(i+2)).val:ℝ)/(a:ℝ)-((σ*(i+3)).val:ℝ)/(a:ℝ)) := by
    have hslack := seam_slack_cast195 σN i
    change (σN:ℝ)/(a:ℝ)+((σ*(i+2)).val:ℝ)/(a:ℝ)-((σ*(i+3)).val:ℝ)/(a:ℝ) =
      ((σN/a+seamMechanical193 σ (i+2):ℕ):ℝ) at hslack
    dsimp only [d,actualSeamStep195]
    simp only [Nat.cast_add] at hslack
    simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    change (m+(u i:ℝ))*(D+(u i:ℝ)+u (i+1)) -
        (((b:ℝ)-m-u (i+2))*(D+y+a-2-u (i+1)-u (i+2))-
        ((R:ℝ)-2*m-u (i+1)-u (i+2))+(σN/a:ℕ)+seamMechanical193 σ (i+2)) = _
    linear_combination hslack
  have hstep (i : ZMod a) : (d i:ℝ)=F i-F (i-1) := by
    have hh := hF i
    change _ = (m+(u i:ℝ))*(D+(u i:ℝ)+u (i+1)) -
        ((2*m-D-m-u (i+2))*(D+y+a-2-u (i+1)-u (i+2))-
        ((a:ℝ)*(m+H)-2*m-u (i+1)-u (i+2))+
        ((m+H)*(2*((a:ℝ)+(2*m-D)-2)+t)-(2*m-D)*(((a:ℝ)+(2*m-D)-2)+t))+
        ((σ*(i+2)).val:ℝ)/(a:ℝ)-((σ*(i+3)).val:ℝ)/(a:ℝ)) at hh
    rw [hb,←hR] at hh
    change _ = (m+(u i:ℝ))*(D+(u i:ℝ)+u (i+1)) -
        (((b:ℝ)-m-u (i+2))*(D+y+a-2-u (i+1)-u (i+2))-
        ((R:ℝ)-2*m-u (i+1)-u (i+2))+((m+H)*(2*l+t)-(b:ℝ)*(l+t))+
        ((σ*(i+2)).val:ℝ)/(a:ℝ)-((σ*(i+3)).val:ℝ)/(a:ℝ)) at hh
    rw [←hσ] at hh
    exact (cast_d i).trans hh.symm
  obtain ⟨S,hS⟩ := cyclic_integer_primitive195 F d hstep
  exact ⟨S,fun i => (hS i).trans (cast_d i)⟩

theorem seam_critical_mixed195 {a b c : ℕ} [NeZero a]
    (strict : Strict a b c) (ha : 13≤a) (haa : a≤24) (hb : 600≤b)
    (hg : L a b+5≤c) (hu : c+6≤2*L a b) (ht : 3*b≤4*(c-L a b))
    (hl : (17/20:ℝ)*b<(c-L a b:ℕ)) :
    let R := expected a b c
    let m := R/a
    let D := 2*m-b
    let h : ZMod a := R%a
    let u := seamMechanical193 h
    ∃ S : ZMod a → ℤ, ∃ j : ZMod a, (∀ i, S j≤S i) ∧ ∃ sh : Fin D, ∀ i : ZMod a,
      let C := (S i-S j).toNat
      let d := D+u i+u (i+1)
      let q := (C+sh.val)/d; let r := (C+sh.val)%d
      let p : ℤ := (m:ℤ)+u i-q-1
      r=0 ∨ (d:ℤ)<p-d+r := by
  obtain ⟨S,hS⟩ := critical_seam_balance_exists195 strict (by omega)
  exact ⟨S,seam_critical_mixed_from_balances193 strict ha haa hb hg hu ht hl S hS⟩

#print axioms critical_seam_balance_exists195
#print axioms seam_critical_mixed195
end RectangularH3.SmallWide

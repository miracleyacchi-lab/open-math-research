import FlagAssembly34
import FlagCuts34

/-! All genuine Jacobian obstructions in the deep high-aspect strip are
    impossible, by the estimated local-plane differential and the
    strict drop of the crossed costs up to saturation. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c r H M p L₀ E w : ℕ}

theorem strip_large_plane34 (hs : Strict a b c)
    (hl : 3*L a b ≤ c) (hd : deep34 a b c)
    (hv : GenuineMax33 a b c H M) (h : SharpWindow33 a b c H M) :
    b < widthGate34 a + M := by
  by_contra! hsmall
  obtain ⟨hp,hK,h₁,h₂,h₃⟩ := strip_cuts34 hs hl hd
  have he := h.2.2.1
  have hm := h.1.2.2.2.2.1
  have hflag := strict_flag34 (d:=M) hs hv h.1 hK h₂
    (fun k hk => Or.inl (le_min le_rfl (by omega)))
  have hlo := local_lower34 hs hv (hp.trans hK) (by omega) h₁
  exact flag_collision34 (Nat.sub_add_cancel hm) he.le (by omega) hflag hlo h₃

theorem strip_excludes34 (hs : Strict a b c) (hwide : 6*a ≤ b)
    (hl : 3*L a b ≤ c) (hd : deep34 a b c)
    (hv : GenuineMax33 a b c H M) (h : SharpWindow33 a b c H M) : False := by
  obtain ⟨K,_,h₀,h₁,h₂,h₃,h₄,h₅⟩ := gate_minima34 hs hl hd
  have hlarge := strip_large_plane34 hs hl hd hv h
  have ha := hs.first
  have hcost := h.2.2.2.2.2.1
  have htri := h.2.2.2.2.1
  have he := h.2.2.1
  have hm := h.1.2.2.2.2.1
  have hK : K ≤ a ∧ K ≤ M ∧ 5*(L a b-M) ≤ L a b := by
    unfold L widthGate34 at *
    omega
  have hflag := strict_flag34 (d:=M-K) hs hv h.1 hK.1 h₅
    (fun p hp => Or.inr (by omega))
  exact large_flag_impossible34 (by unfold L;omega : 0 < L a b) hl
    (Nat.add_sub_of_le (show H ≤ deficit a b c by omega))
    (Nat.add_sub_of_le hm) hK.2.1 hcost (by omega) hK.2.2
    h₀ h₂ h₃ h₄ (critical34 hs) (slack34 hs) hflag htri (actual_clip34 hs hv hK.1 h₅)

theorem strip_spans34 (hs : Strict a b c) (hb : 6*a ≤ b)
    (hl : 3*L a b ≤ c) (hd : deep34 a b c) : SpanAt a b c := by
  by_contra hf
  obtain ⟨_,_,hv,h,_⟩ := all_depths33 hs (by omega) hf
  exact strip_excludes34 hs hb hl hd hv h

theorem strip_grid34 (hs : Strict a b c) (hb : 6*a ≤ b)
    (hl : 3*L a b ≤ c) (hd : 5*L a b ≤ (deficit a b c / L a b+1)*(deficit a b c / L a b+1)) :
    GridSpan a b c (expected a b c) :=
  grid_of_complex (strip_spans34 hs hb hl hd)

theorem ratio_grid34 (hs : Strict a b c) (hb : 6*a ≤ b)
    (hsz : 2000*L a b ≤ a*a) (hl : 3*L a b ≤ c) (hu : c ≤ 8*L a b) :
    GridSpan a b c (expected a b c) := by
  have hf := hs.first
  have ha : 1000 ≤ a := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right h (show 0 < a by omega)
    unfold L at hsz
    omega
  exact grid_of_complex (strip_spans34 hs hb hl (deep_band34 hs ha hsz hl hu))

#print axioms strip_large_plane34
#print axioms strip_excludes34
#print axioms strip_spans34
#print axioms strip_grid34
#print axioms ratio_grid34
end
end RectangularH3.FortyEight

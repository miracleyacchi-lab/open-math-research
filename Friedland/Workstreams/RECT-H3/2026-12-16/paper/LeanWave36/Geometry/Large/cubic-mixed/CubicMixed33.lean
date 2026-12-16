import CubicEndpoint33
import WordExit31

/-!
Apply the exact mixed point test to the selected marks on the
actual equivariant Jacobian word. The final conclusion rules out all
small local-contact dimensions in an explicit axis band, not all
of the large contacts in that band.
-/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c q H M : ℕ}

theorem cubic_exit33 (hs : Strict a b c) (hw : CubicWindow33 a b c q)
    (h : WordWindow31 a b c H M) (hM : 512*M ≤ a) (hM' : 32*M ≤ q) :
    ExitTest30 a b c H (expected a b c-selected32 a b) (excess32 a b H M) M := by
  have ha : 512 ≤ a := by have := h.2.2.1;omega
  have hb := hs.ordered₁
  have hL : a+b ≤ L a b-M+M+2 := by
    have hm := h.2.2.2.2.1
    unfold L at hm ⊢
    omega
  obtain ⟨hc,hq,hq₁,hq₂,hq₃⟩ := hw
  have hρ := (word_route32 hs (Or.inl hc) h).2.2.2.1
  obtain ⟨hN,hN'⟩ := cubic_old33 hs ha hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cubic_owners33 hs ⟨hc,hq,hq₁,hq₂,hq₃⟩ h hM hM'
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  refine ⟨L a b-M,2,q,a,(a:ℝ)*a,a,hρ,hL,hq₂,le_rfl,
    mul_pos ha' ha',ha'.le,?_,?_,cubic_test33 ha hb hq hq₃ hq₁ h₁ h₂ hN hN' hρ h₃ h₄⟩
  · rw [full_box33 (n:=3) (by decide) hq hq₁]
    exact pow_pos hq _
  · intro j
    have hr := expected_pos_lt_product hs
    have he : deficit a b c < a*b := by unfold deficit;omega
    exact_mod_cast quota_bound (by omega : 0 < b) he j

theorem no_small_word33 (hs : Strict a b c) (hw : CubicWindow33 a b c q)
    (h : WordWindow31 a b c H M)
    (u : KernelWord31 (expected a b c) a b c) (hu : WordSym31 u)
    (hg : Contact.Generic (fun z =>
        finrank ℂ (wordSpace31 u z) = expected a b c+H ∧
        (∀ i, finrank ℂ (wordPlane31 u z i) = M) ∧
        (∀ i, finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
          (wordSpace31 u z).mkQ) = L a b-M))) :
    a < 512*M ∨ q < 32*M := by
  by_contra! hn
  have hd := hg.mono (fun _ hz => hz.1)
  have hm := hg.mono (fun _ hz i => (hz.2.1 i).ge)
  have hc : Contact.Generic (fun z => CostCap30 (z ∘ Sum.inl) (wordSpace31 u z) (L a b-M)) :=
    hg.mono (fun _ hz i => (hz.2.2 i).le)
  obtain ⟨hp,hb,hsize,_,he⟩ := word_route32 hs (Or.inl hw.1) h
  apply no_family_planes31 (word_family31 u hu) hs hd hm hc
  exact ⟨_,_,_,hp,hb,hsize,he.le,cubic_exit33 hs hw h hn.1 hn.2⟩

theorem band_contact33 (hs : Strict a b c) (ha : 1000 ≤ a)
    (hl : 3*L a b ≤ c) (hu : c ≤ 8*L a b) (hf : ¬SpanAt a b c) :
    ∃ H M, WordWindow31 a b c H M ∧ a < 512*M := by
  obtain ⟨u,H,M,hsym,_,h,hg⟩ := word_movement31 hs hf
  have hcut := no_small_word33 hs (cubic_band33 hs ha hl hu) h u hsym hg
  exact ⟨H,M,h,by omega⟩

#print axioms cubic_exit33
#print axioms no_small_word33
#print axioms band_contact33
end
end RectangularH3.FortyEight

/-! Subsampling the **same** local planes rules out subquadratic H
    throughout the band. The price is L-M, not L-d. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c q H M d : ℕ}

def depthCap33 (a q : ℕ) := min (a/512) (q/32)

theorem subsample_exit33 (hs : Strict a b c) (hw : CubicWindow33 a b c q)
    (h : WordWindow31 a b c H M) (hm : d ≤ M) (hd : 512*d ≤ a) (hd' : 32*d ≤ q)
    (hlo : 3*H ≤ min (2*a) b*d) : PlaneTest30 a b c H M := by
  let p := selected32 a b
  let ρ := p*d-H
  have h₀ := h.1
  have hd₀ : 0 < d := by
    by_contra! hn
    rw [show d = 0 by omega,Nat.mul_zero] at hlo
    omega
  have ha : 512 ≤ a := by omega
  have hb := hs.ordered₁
  have hp : p ≤ a ∧ p+d ≤ b ∧ min (2*a) b ≤ 2*p := by
    unfold p selected32
    omega
  have h₁ : 3*H ≤ b*d := hlo.trans (Nat.mul_le_mul_right _ (min_le_right _ _))
  have h₂ : 3*H ≤ 2*(p*d) := by
    rw [← Nat.mul_assoc]
    exact hlo.trans (Nat.mul_le_mul_right _ hp.2.2)
  have hρ : 0 < ρ := by unfold ρ;omega
  have he : H+ρ = p*d := by unfold ρ;omega
  have h₃ : H+ρ ≤ 3*ρ := by omega
  have h₄ := Nat.mul_le_mul_left b hd
  have h₅ := Nat.mul_le_mul_left b hd'
  have h₆ := Nat.mul_le_mul_left a hd
  have h₇ := Nat.mul_le_mul_right d hp.1
  rw [Nat.mul_left_comm b 512] at h₄
  rw [Nat.mul_left_comm b 32] at h₅
  rw [Nat.mul_left_comm a 512] at h₆
  have hW : (H+ρ)*(L a b-M) ≤ 6*(b*ρ) := by
    calc
      _ ≤ (3*ρ)*(2*b) := Nat.mul_le_mul h₃ (by unfold L;omega)
      _ = _ := by ring
  have hL : a+b ≤ L a b-M+M+2 := by
    have ht := h.2.2.2.2.1
    unfold L at ht ⊢
    omega
  obtain ⟨hc,hq,hq₁,hq₂,hq₃⟩ := hw
  obtain ⟨hN,hN'⟩ := cubic_old33 hs ha hc
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  refine ⟨p,d,ρ,hp.1,hp.2.1,hm,he.le,L a b-M,2,q,a,(a:ℝ)*a,a,hρ,hL,hq₂,le_rfl,
    mul_pos ha' ha',ha'.le,?_,?_,cubic_test33 ha hb hq hq₃ hq₁
      (by omega) (by omega) hN hN' hρ (by omega) hW⟩
  · rw [full_box33 (n:=3) (by decide) hq hq₁]
    exact pow_pos hq _
  · intro j
    have hr := expected_pos_lt_product hs
    have hx : deficit a b c < a*b := by unfold deficit;omega
    exact_mod_cast quota_bound (by omega : 0 < b) hx j

theorem cubic_floor33 (hs : Strict a b c) (hw : CubicWindow33 a b c q)
    (h : WordWindow31 a b c H M) (hp : ¬ PlaneTest30 a b c H M)
    (hcut : a < 512*M ∨ q < 32*M) :
    min (2*a) b * depthCap33 a q < 3*H := by
  by_contra! hn
  exact hp (subsample_exit33 hs hw h (by unfold depthCap33;omega)
    (by unfold depthCap33;omega) (by unfold depthCap33;omega) hn)

theorem cubic_quadratic33 (hs : Strict a b c) (ha : 1000 ≤ a)
    (h : min (2*a) b * depthCap33 a (a/9) < 3*H) : a*a < 3072*H := by
  have hb := hs.ordered₁
  have hd : a ≤ 1024 * depthCap33 a (a/9) := by unfold depthCap33;omega
  calc
    _ ≤ min (2*a) b * (1024 * depthCap33 a (a/9)) := Nat.mul_le_mul (by omega) hd
    _ = 1024 * (min (2*a) b * depthCap33 a (a/9)) := by ring
    _ < 1024 * (3*H) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = 3072*H := by ring

#print axioms subsample_exit33
#print axioms cubic_floor33
#print axioms cubic_quadratic33
end
end RectangularH3.FortyEight

import SharpBound33
import CubicMixed33

/-! The small-contact exclusion and the gauge-sharp constraints apply
    to the *same* maximal polynomial Jacobian relation. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c H M q : ℕ}

def GenuineMax33 (a b c H M : ℕ) : Prop :=
  ∃ u : KernelWord31 (expected a b c) a b c,
    WordSym31 u ∧ WordKer31 u ∧ WordMax32 (expected a b c) a b c H ∧
    Contact.Generic (fun z =>
      finrank ℂ (wordSpace31 u z) = expected a b c+H ∧
      (∀ i, finrank ℂ (wordPlane31 u z i) = M) ∧
      (∀ i, finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
        (wordSpace31 u z).mkQ) = L a b-M))

theorem genuine_plane33 (hs : Strict a b c) (hv : GenuineMax33 a b c H M) :
    ¬ PlaneTest30 a b c H M := by
  obtain ⟨u,hu,_,_,hg⟩ := hv
  exact no_family_planes31 (word_family31 u hu) hs (hg.mono fun _ hz => hz.1)
    (hg.mono fun _ hz i => (hz.2.1 i).ge) (hg.mono fun _ hz i => (hz.2.2 i).le)

theorem genuine_bounds33 (hs : Strict a b c) (hv : GenuineMax33 a b c H M)
    (h : WordWindow31 a b c H M) (hw : CubicWindow33 a b c q) :
    (a < 512*M ∨ q < 32*M) ∧ min (2*a) b * depthCap33 a q < 3*H := by
  have hp := genuine_plane33 hs hv
  obtain ⟨u,hu,_,_,hg⟩ := hv
  have hlo := no_small_word33 hs hw h u hu hg
  exact ⟨hlo,cubic_floor33 hs hw h hp hlo⟩

theorem no_small_band33 (hs : Strict a b c) (ha : 1000 ≤ a)
    (hl : 3*L a b ≤ c) (hu : c ≤ 8*L a b)
    (hlo : 512*M ≤ a ∨ 3072*H ≤ a*a) :
    ¬ (GenuineMax33 a b c H M ∧ WordWindow31 a b c H M) := by
  rintro ⟨hv,h⟩
  obtain ⟨hm,hd⟩ := genuine_bounds33 hs hv h (cubic_band33 hs ha hl hu)
  have := cubic_quadratic33 hs ha hd
  omega

theorem all_depths33 (hs : Strict a b c) (hc : L a b ≤ c) (hf : ¬ SpanAt a b c) :
    ∃ H M, GenuineMax33 a b c H M ∧ SharpWindow33 a b c H M ∧
      (¬ PlaneTest30 a b c H M) ∧ ∀ q, CubicWindow33 a b c q →
      (a < 512*M ∨ q < 32*M) ∧ min (2*a) b * depthCap33 a q < 3*H := by
  obtain ⟨u,H,M,hu,hk,hmax,h,hg⟩ := long_sharp33 hs hc hf
  have hv : GenuineMax33 a b c H M := ⟨u,hu,hk,hmax,hg⟩
  exact ⟨H,M,hv,h,genuine_plane33 hs hv,fun _ hw => genuine_bounds33 hs hv h.1 hw⟩

theorem sharp_mixed33 (hs : Strict a b c) (hw : CubicWindow33 a b c q)
    (hf : ¬ SpanAt a b c) :
    ∃ H M, GenuineMax33 a b c H M ∧ SharpWindow33 a b c H M ∧
      (a < 512*M ∨ q < 32*M) ∧ min (2*a) b * depthCap33 a q < 3*H ∧
      ¬ PlaneTest30 a b c H M := by
  have hc := hw.1
  obtain ⟨H,M,hv,h,hp,hall⟩ := all_depths33 hs (by omega) hf
  exact ⟨H,M,hv,h,(hall q hw).1,(hall q hw).2,hp⟩

theorem band_sharp33 (hs : Strict a b c) (ha : 1000 ≤ a)
    (hl : 3*L a b ≤ c) (hu : c ≤ 8*L a b) (hf : ¬ SpanAt a b c) :
    ∃ H M, GenuineMax33 a b c H M ∧ SharpWindow33 a b c H M ∧
      a < 512*M ∧ a*a < 3072*H ∧ ¬ PlaneTest30 a b c H M := by
  obtain ⟨H,M,hv,h,hcut,hfloor,hp⟩ := sharp_mixed33 hs (cubic_band33 hs ha hl hu) hf
  exact ⟨H,M,hv,h,by omega,cubic_quadratic33 hs ha hfloor,hp⟩

theorem band_grid33 (hs : Strict a b c) (ha : 1000 ≤ a)
    (hl : 3*L a b ≤ c) (hu : c ≤ 8*L a b)
    (hlarge : ∀ H M, GenuineMax33 a b c H M → SharpWindow33 a b c H M →
      a < 512*M → a*a < 3072*H → PlaneTest30 a b c H M) :
    GridSpan a b c (expected a b c) := by
  apply grid_of_complex
  by_contra hf
  obtain ⟨H,M,hv,h,hcut,hfloor,hp⟩ := band_sharp33 hs ha hl hu hf
  exact hp (hlarge H M hv h hcut hfloor)

#print axioms genuine_plane33
#print axioms genuine_bounds33
#print axioms no_small_band33
#print axioms all_depths33
#print axioms sharp_mixed33
#print axioms band_sharp33
#print axioms band_grid33
end
end RectangularH3.FortyEight

import LowDeficitProjection127
import PaperOrder126

/-! Only paper row 4. Literal fixed-deficit maxima for the separate
near and upper routes, without per-third-axis tangent checks. -/
namespace RectangularH3.SmallWide.Caps148
open EarlyTransport46 RectangularH3.Backwards107 RectangularH3.LowDeficit127
open scoped Nat

def NearHi (a b e : ℕ) : ℕ := min (liveHi a b e) (2*L a b-6)
def UpperLo (a b e : ℕ) : ℕ := max (liveLo a b e) (2*L a b-5)

def NearEnds : Prop :=
  ∀ a b e, 13≤a → a≤24 → 65≤b → 3*b<e → e<a*b →
    liveLo a b e≤NearHi a b e → GridSpan a b (NearHi a b e) (a*b-e)

def UpperEnds : Prop :=
  ∀ a b e, 13≤a → a≤24 → 65≤b → 3*b<e → e<a*b →
    UpperLo a b e≤liveHi a b e → GridSpan a b (liveHi a b e) (a*b-e)

def ExactRow4 : Prop :=
  ∀ {a b c}, Late full a b c → a≤24 → 65≤b → Goal a b c

theorem exactRow4_of_bandEnds148 (h : NearEnds ∧ UpperEnds) : ExactRow4 := by
  intro a b c hL ha hb
  let e := deficit a b c
  let r := expected a b c
  have he : 0<e := by have := hL.cost; omega
  have hR : 0<r := expected_pos hL.strict
  have hRle : r≤a*b := by
    have hD : 0<a+b+c-2 := by have := hL.row; omega
    change a*b*c ⌈/⌉ (a+b+c-2) ≤ a*b
    apply (_root_.ceilDiv_le_iff_le_mul hD).mpr
    rw [Nat.mul_comm (a+b+c-2)]
    exact Nat.mul_le_mul_left (a*b) (by have := hL.row; omega)
  have hE : e<a*b := by unfold e deficit; change 0 < expected a b c at hR; omega
  have hab := hL.strict.ordered₁
  obtain ⟨hlo,hhi⟩ := (live_iff hL.row hab he (by omega : 0<a*b-e)).mp
    ⟨hL.strict,hL.gap,rfl⟩
  by_cases hnear : c+6≤2*L a b
  · have hcn : c≤NearHi a b e := by unfold NearHi; exact le_min hhi (by omega)
    exact concrete_grid_from_live_point hL.row hab he (by omega) hlo hcn (min_le_left ..)
      (h.1 a b e hL.row ha hb hL.cost hE (hlo.trans hcn))
  · have hcu : UpperLo a b e≤c := by unfold UpperLo; exact max_le hlo (by omega)
    exact concrete_grid_from_live_point hL.row hab he (by omega) hlo hhi le_rfl
      (h.2 a b e hL.row ha hb hL.cost hE (hcu.trans hhi))

theorem exactRow4_of_globalEnds148
    (h : ∀ a b e, 13≤a → a≤24 → 65≤b → 3*b<e → e<a*b →
      liveLo a b e≤liveHi a b e → GridSpan a b (liveHi a b e) (a*b-e)) :
    ExactRow4 := by
  intro a b c hL ha hb
  let e := deficit a b c
  let r := expected a b c
  have he : 0<e := by have := hL.cost; omega
  have hR : 0<r := expected_pos hL.strict
  have hRle : r≤a*b := by
    have hD : 0<a+b+c-2 := by have := hL.row; omega
    change a*b*c ⌈/⌉ (a+b+c-2) ≤ a*b
    apply (_root_.ceilDiv_le_iff_le_mul hD).mpr
    rw [Nat.mul_comm (a+b+c-2)]
    exact Nat.mul_le_mul_left (a*b) (by have := hL.row; omega)
  have hE : e<a*b := by unfold e deficit; change 0 < expected a b c at hR; omega
  have hab := hL.strict.ordered₁
  obtain ⟨hlo,hhi⟩ := (live_iff hL.row hab he (by omega : 0<a*b-e)).mp
    ⟨hL.strict,hL.gap,rfl⟩
  exact concrete_grid_from_live_point hL.row hab he (by omega) hlo hhi le_rfl
    (h a b e hL.row ha hb hL.cost hE (hlo.trans hhi))

theorem globalEnds_of_exactRow4148 (h : ExactRow4) :
    ∀ a b e, 13≤a → a≤24 → 65≤b → 3*b<e → e<a*b →
      liveLo a b e≤liveHi a b e → GridSpan a b (liveHi a b e) (a*b-e) := by
  intro a b e ha ha' hb hc he hI
  let d := liveHi a b e
  have hab : a≤b := by omega
  have he' : 0<e := by omega
  have hR : 0<a*b-e := by omega
  obtain ⟨hs,hg,hE⟩ := (live_iff ha hab he' hR).mpr ⟨hI,le_rfl⟩
  change deficit a b d = e at hE
  change L a b + 5 ≤ d at hg
  have hr : expected a b d = a*b-e := by unfold deficit at hE; omega
  have hp : Cap full a b d := by
    intro hu _ heq
    have hs' : Strict a b (d+1) := ⟨hs.first,hab,by have := hs.ordered₂; omega,hu⟩
    have hE' : deficit a b (d+1)=e := by unfold deficit; rw [heq,hr]; omega
    have hhi := ((live_iff ha hab he' hR).mp ⟨hs',by omega,hE'⟩).2
    change d+1≤d at hhi
    omega
  rw [←hr]
  apply h (⟨⟨hs,trivial,hp,?_⟩,ha,hg,by omega⟩ : Late full a b d) ha' hb
  intro hd
  unfold L at hg
  omega

#print axioms exactRow4_of_bandEnds148
#print axioms exactRow4_of_globalEnds148
#print axioms globalEnds_of_exactRow4148
end RectangularH3.SmallWide.Caps148

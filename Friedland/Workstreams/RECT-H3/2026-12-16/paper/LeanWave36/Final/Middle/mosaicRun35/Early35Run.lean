import Early35Extension
import Early35Ribbon
import WideGeneral36
import ShearRoundedGate33

/-! A finite scanner and an exact residual. No imported table of all
earlier exit proofs is necessary. For strict inputs the bounded scanner
is extensionally the whole plateau lift, not just the endpoint. -/
namespace RectangularH3.Middle35.Run
open ShortPencil ShortPencil.Steiner SubmissionWave32 Middle33 Boundary.Matching
variable {a b c R : ℕ}

instance (a b c R : ℕ) : Decidable (Face a b c R) := by
  unfold Face
  infer_instance

instance (a b c R : ℕ) : Decidable (Combined a b c R) := by
  unfold Combined
  infer_instance

private def shape (a b c : ℕ) : Decidable (Strict a b c) :=
  if h : 4≤a ∧ a≤b ∧ b<c ∧ c<Upper a b then
    isTrue ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else isFalse (fun g => h ⟨g.first,g.ordered₁,g.ordered₂,g.upper⟩)

instance (a b c : ℕ) : Decidable (Bonus a b c) := by
  letI := shape a b c
  unfold Bonus
  infer_instance

/-- Definitionally ConstructedGate27 Directed.Certified32, with no
need to load the complete older small-rank atlas into this scanner. -/
def DirectedAt (a b c : ℕ) :=
  AllSteinerCertified a b c ∨ MixedOptimalCertified a b c ∨ Directed.Certified32 a b c

def Base (a b c : ℕ) :=
  Bidirectional a b c ∨ (Wide.Certified a b c ∨ Wide.OddCertified a b c)

def Rounded (a b c : ℕ) :=
  let r := expected a b c
  Directed.Shear.Gate33 a b c r ∨ Directed.Shear.Gate33 a c b r ∨
    Directed.Shear.Gate33 b c a r

/-- A constant-size candidate of unbounded denominator, with every
hypothesis checked. It need not be a complete divisor search. -/
def RibbonHit (a b c R : ℕ) : Prop :=
  let q := Nat.gcd (a-3) c
  let s := R/(c/q)-q
  (s+1)*(s+2)+1≤q ∧ a=3+q*((a-3)/q) ∧ q≤a ∧ q-1≤b ∧
    (q*a-(q+s))*b≤(q+s)*(a-2)+q*R ∧ c=q*(c/q) ∧ (q+s)*(c/q)≤R

instance (a b c R : ℕ) : Decidable (RibbonHit a b c R) := by
  unfold RibbonHit
  infer_instance

theorem RibbonHit.grid (h : RibbonHit a b c R) : GridSpan a b c R := by
  obtain ⟨ht,hk,ha,hb,hc,hw,hr⟩ := h
  exact Ribbon.grid ht hk ha hb hc hw hr

def Broad (a b c R : ℕ) : Prop :=
  let n := Nat.gcd c R
  let q := c/n
  let s := R/n-q
  4≤a ∧ 1≤s ∧ s+2≤q ∧ s+2≤a ∧ s*s≤q ∧ (2+(a-4)%q)*(q-1)≤b ∧
    0<n ∧ c=q*n ∧ R=(q+s)*n ∧ a*c*b≤(a+c-2+b)*R

instance (a b c R : ℕ) : Decidable (Broad a b c R) := by
  unfold Broad
  infer_instance

theorem Broad.grid (h : Broad a b c R) : GridSpan a b c R := by
  obtain ⟨ha,hs,hq,hsa,hsq,hw,hn,hc,hr,hv⟩ := h
  have H := Wide29.ribbon_volume ha hs hq hsa hsq hw hn (by rw [←hc,←hr];exact hv)
  rw [←hc,←hr] at H
  exact swap_last H

def Spot (a b c : ℕ) : Prop :=
  DirectedAt a b c ∨ Rounded a b c ∨ RibbonHit a b c (expected a b c) ∨
  RibbonHit b a c (expected a b c) ∨ Broad a b c (expected a b c) ∨
  Broad b a c (expected a b c) ∨ Bonus a b c

instance (a b c : ℕ) : Decidable (Spot a b c) := by
  unfold Spot DirectedAt Rounded
  infer_instance

instance (a b c : ℕ) : Decidable (Base a b c) := by
  unfold Base
  infer_instance

theorem base_grid (h : Base a b c) : GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact bidirectional_grid h
  · exact Wide.certified_grid h
  · exact Wide.odd_certified_grid h

theorem spot_grid (a b c : ℕ) (h : Spot a b c) : GridSpan a b c (expected a b c) := by
  rcases h with (h|h|h)|(h|h|h)|h|h|h|h|h
  · exact all_steiner_certified_grid h
  · exact mixed_optimal_certified_grid h
  · exact Directed.certified_grid32 h
  · exact Directed.Shear.gate_grid33 h
  · exact swap_last (Directed.Shear.gate_grid33 h)
  · exact swap_first (swap_last (Directed.Shear.gate_grid33 h))
  · exact h.grid
  · exact swap_first h.grid
  · exact h.grid
  · exact swap_first h.grid
  · exact bonus_grid a b c h

def cap (a b c : ℕ) := expected a b c*L a b/deficit a b c

/-- One short list, indexed by offsets, even if c is very large. -/
def scan (a b c : ℕ) : Bool :=
  (List.range (cap a b c + 1 - c)).any (fun k => decide (Spot a b (c+k)))

theorem scan_iff (hs : Strict a b c) :
    scan a b c = true ↔ Lift Spot a b c := by
  rw [scan,List.any_eq_true,lift_iff_interval hs]
  constructor
  · rintro ⟨k,hk,hw⟩
    have he := List.mem_range.mp hk
    unfold cap at he
    exact ⟨c+k,by omega,by omega,of_decide_eq_true hw⟩
  · rintro ⟨t,hl,hu,hw⟩
    refine ⟨t-c,List.mem_range.mpr (by unfold cap;omega),?_⟩
    rw [Nat.add_sub_of_le hl]
    exact decide_eq_true hw

def check (a b c : ℕ) := decide (Base a b c) || scan a b c

theorem check_iff (hs : Strict a b c) :
    check a b c=true ↔ Base a b c ∨ Lift Spot a b c := by
  rw [check,Bool.or_eq_true,decide_eq_true_eq,scan_iff hs]

theorem check_grid (hs : Strict a b c) (hc : check a b c=true) :
    GridSpan a b c (expected a b c) :=
  ((check_iff hs).mp hc).elim base_grid (lift_grid spot_grid a b c)

/-- The older Economic33 expression, by definitional unfolding only. -/
def Legacy (a b c : ℕ) :=
  Bidirectional a b c ∨ (Wide.Certified a b c ∨ Wide.OddCertified a b c) ∨
    Lift DirectedAt a b c

theorem covers_previous (hs : Strict a b c) (h : Extend Legacy a b c) :
    check a b c=true := by
  apply (check_iff hs).mpr
  rcases h with (g|g|⟨t,ht,he,g⟩)|⟨t,ht,he,g⟩
  · exact .inl (.inl g)
  · exact .inl (.inr g)
  · exact .inr ⟨t,ht,he,.inl g⟩
  · exact .inr ⟨t,ht,he,.inr (.inr (.inr (.inr (.inr (.inr g)))))⟩

/-- Preserve the old implication even if a consumer asks for it on
an ill-ordered triple. In the official strict domain this guard reduces
to the executable boolean alone. -/
def Gate (a b c : ℕ) : Prop :=
  @ite Prop (Strict a b c) (shape a b c) (check a b c=true) (Legacy a b c)

theorem exit_update (a b c : ℕ) :
    Exit Legacy a b c ↔ Exit Gate a b c := by
  by_cases hs : Strict a b c
  · simp only [Exit,Gate,if_pos hs]
    constructor
    · exact fun h f => h (fun g => f (covers_previous hs (.inl g)))
    intro h _
    cases e : check a b c with
    | false => exact h (by simp [e])
    | true => exact check_grid hs e
  simp only [Exit,Gate,if_neg hs]

theorem exact_executable :
    H3Exact ↔ ∀ a b c, Strict a b c → check a b c=false →
      GridSpan a b c (expected a b c) := by
  refine exact_iff_grid.trans ⟨fun h a b c hs _ => h a b c hs,?_⟩
  intro h a b c hs
  cases e : check a b c with
  | true => exact check_grid hs e
  | false => exact h a b c hs e

#print axioms spot_grid
#print axioms check_iff
#print axioms covers_previous
#print axioms exit_update
#print axioms exact_executable
end RectangularH3.Middle35.Run

namespace RectangularH3.Middle35.Run
open Middle29 SplitBatch27.Upper35

/-- Exactly the deficit keys left after the executable combined scan.
No implicit geometry hypothesis and no preselected finite sample. -/
def Last (a b : ℕ) : Prop :=
  ∀ d, L a b + 3 ≤ d → d ≤ 3*b →
    let t := endFor a b d
    Strict a b t → 2*L a b ≤ t+5 → expected a b t = a*b-d →
    simple a b t = false → check a b t = false →
    GridSpan a b t (expected a b t)

theorem last_iff {a b : ℕ} : DeficitEnds a b ↔ Last a b := by
  constructor
  · intro h d lo hi
    dsimp only
    intro hs hx he hf hk
    apply h d lo hi hs hx he hf
    intro hw
    have hon := (check_iff hs).mpr (.inl (.inr (.inl hw)))
    rw [hk] at hon
    cases hon
  intro h d lo hi
  dsimp only
  intro hs hx he hf _
  cases e : check a b (endFor a b d) with
  | false => exact h d lo hi hs hx he hf e
  | true => exact check_grid hs e

theorem last_upper {a b c : ℕ} (ha : 13≤a) (hs : Strict a b c)
    (hc : 2*L a b≤c+5) (hd : deficit a b c≤3*b)
    (h : Last a b) : GridSpan a b c (expected a b c) :=
  upper_of_endpoints ha hs hc hd (last_iff.mpr h)

#print axioms last_iff
#print axioms last_upper
end RectangularH3.Middle35.Run

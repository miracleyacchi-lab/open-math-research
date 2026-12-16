import Early36Balanced
import Early36Census
import WideAllRates36
import WideBalanceFinal36
import WideHighRates36
import ShearPooledGate34

/-! The arithmetic scanner consumes only proved public grid theorems.
Every chosen parameter is checked; missing an alternative presentation
of the same rational slope cannot cause unsound certification. -/
namespace RectangularH3.Middle37
open ShortPencil.Steiner Middle35.Run Middle36 Middle36.Census
open Middle29 SplitBatch27.Upper35 Wide29
variable {a b c q s j t n v k h w e : ℕ}

def Rate (a b c q s : ℕ) :=
  let d := 2+(a-4)%q
  q∣c ∧ q*expected a b c=(q+s)*c ∧
    ((2≤q ∧ 1≤s ∧ Nat.Coprime q s ∧ 2*q*s+2≤a ∧ 2*q*(q+s)≤b) ∨
     (4≤q ∧ q≤s ∧ Nat.Coprime q s ∧ q*s+2≤a) ∨
     (1≤s ∧ s≤d ∧ s+2≤q ∧ q%s≤q/s+1 ∧ a=d+2+q*((a-4)/q) ∧ d*(q-1)≤b) ∨
     (1≤s ∧ s+2≤a ∧ s+2≤q ∧ q%s≤q/s+1 ∧ (a-2)*(q-1)≤b) ∨
     (4≤q ∧ q≤s ∧ a=s+2+q*((a-s-2)/q) ∧ 2*s+2≤b))

instance (a b c q s : ℕ) : Decidable (Rate a b c q s) := by
  unfold Rate
  infer_instance

theorem Rate.grid (H : Strict a b c) (h₀ : Rate a b c q s) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hc,hr,g⟩ := h₀
  rcases g with ⟨hq,hs,hg,ha,hb⟩|⟨hq,hs,hg,ha⟩|⟨hs,hd,hq,hm,ha,hb⟩|
    ⟨hs,ha,hq,hm,hb⟩|⟨hq,hs,ha,hb⟩
  · exact all_rates H hq hs hg ha hb hr
  · exact high_rates H hq hs hg ha hr
  · exact balanced_critical H (by omega) hs hd hq hm ha hb hc hr
  · exact linear_width H hs ha hq hm hb hc hr
  exact high_progression (e:=1) (k:=(a-s-2)/q) H hq hs (by decide) (by rw [Nat.one_mul];exact ha) hb hc hr

def Elevated (a b c q j t n v k : ℕ) :=
  2≤j ∧ t+2≤n ∧ v≤t ∧ q=j*((t+1)*n+v)+1 ∧ q≤a ∧ a=2*j+q*k ∧
  (2*j-2)*(q-1)≤b ∧ q∣c ∧ q*expected a b c=(j*q+j*t)*c

instance (a b c q j t n v k : ℕ) : Decidable (Elevated a b c q j t n v k) := by
  unfold Elevated
  infer_instance

theorem Elevated.grid (H : Strict a b c) (h₀ : Elevated a b c q j t n v k) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hj,hn,hv,hq,ha,hk,hw,hc,hr⟩ := h₀
  exact balanced_rate H hj hn hv hq ha hk hw hc hr

def Extra (a b c : ℕ) :=
  let R := expected a b c
  let g := Nat.gcd c R
  let q := c/g
  let p := R/g
  let j := p/q
  let t := (p%q)/j
  let u := (q-1)/j
  let h := a/2-1
  Directed.Wide34 a b c ∨ Rate a b c q (p-q) ∨
    Elevated a b c q j t (u/(t+1)) (u%(t+1)) ((a-2*j)/q) ∨
    (a=2*h+2 ∧ (h+h+1)*R=(h+1)*(h+1)*c)

instance (a b c : ℕ) : Decidable (Extra a b c) := by
  unfold Extra
  infer_instance

theorem Extra.grid (H : Strict a b c) (h₀ : Extra a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h₀ with g|g|g|⟨ha,hr⟩
  · exact Directed.certified_grid34 (.inr g)
  · exact g.grid H
  · exact g.grid H
  generalize a/2-1=i at ha hr
  subst a
  exact square_rate H hr

def check37 (a b c : ℕ) := check a b c || decide (Extra a b c)

theorem check37_grid (H : Strict a b c) (h₀ : check37 a b c=true) :
    GridSpan a b c (expected a b c) := by
  rw [check37,Bool.or_eq_true] at h₀
  rcases h₀ with h₁|h₂
  · exact check_grid H h₁
  exact Extra.grid H (of_decide_eq_true h₂)

theorem executable37 : H3Exact ↔
    ∀ a b c, Strict a b c → check37 a b c=false →
      GridSpan a b c (expected a b c) := by
  refine exact_iff_grid.trans ⟨fun h a b c hs _ => h a b c hs,?_⟩
  intro h a b c hs
  cases e : check37 a b c with
  | true => exact check37_grid hs e
  | false => exact h a b c hs e

def tailKeys (a b : ℕ) :=
  (rest a b).filter (fun d => !(decide (Extra a b (endFor a b d))))

theorem tail_iff (hw : Wing a b) :
    DeficitEnds a b ↔ ∀ d ∈ tailKeys a b, GridSpan a b (endFor a b d)
      (expected a b (endFor a b d)) := by
  have ha : 4≤a := le_trans (by decide) hw.1
  rw [reduced_iff ha hw.2.2.1]
  refine ⟨fun h d hd => h d (List.mem_filter.mp hd).1,?_⟩
  intro h d hd
  obtain ⟨_,⟨_,hb,hc,_,_,_,_⟩,_⟩ := entry.mp hd
  by_cases hg : Extra a b (endFor a b d)
  · exact hg.grid ⟨ha,hw.2.2.1,hb,hc⟩
  exact h d (List.mem_filter.mpr ⟨hd,by simp [hg]⟩)

#print axioms Rate.grid
#print axioms Elevated.grid
#print axioms Extra.grid
#print axioms check37_grid
#print axioms executable37
#print axioms tail_iff
end RectangularH3.Middle37

import Early47Wing
import Early48Compact

/-! A rank-keyed lookup. Reading the payload of every old chart on every
query is unnecessary: proof by membership gives a checked chart for the
critical rank. Projection from the literal upper endpoint produces the
official witness at any query point with that rank. -/
namespace RectangularH3.Middle48
open Middle29 Middle36.Census Middle37 Middle47 SplitBatch27.Upper35
variable {a b c d : ℕ} {xs : List ℕ}

def keysAt (xs : List ℕ) (a b : ℕ) :=
  (xs.filter (fun n => decide (a=n%32 ∧ b=n/32%128))).map (fun n => n/4096%256)

/-- This interface never relies on how the payload was encoded. In
particular, differently encoded seed proofs can use the same key join. -/
def Trust (xs : List ℕ) :=
  ∀ n∈xs, let x := read n; 3≤x.a ∧ 0<x.r ∧ x.r<x.a*x.b ∧
          x.r*L x.a x.b<(x.a*x.b-x.r)*(x.hi+1) ∧ GridSpan x.a x.b x.hi x.r

theorem from_charts (ok : passed xs=true) : Trust xs := by
  intro n hn
  have good : Good (read n) := of_decide_eq_true (List.all_eq_true.mp ok n hn)
  obtain ⟨ha,_,_,_,_,_,_,hr,hr',_,_,hx,f,hw,hy⟩ := good
  exact ⟨le_trans (by decide) ha,hr,hr',hx,Middle38.SplitPrice.covered f hw hy⟩

theorem Trust.append {ys : List ℕ} (x : Trust xs) (y : Trust ys) : Trust (xs++ys) := by
  intro n hn
  exact (List.mem_append.mp hn).elim (x n) (y n)

theorem lookup (ok : Trust xs) (h : Strict a b c)
    (k : deficit a b c ∈ keysAt xs a b) : GridSpan a b c (expected a b c) := by
  obtain ⟨n,hn,he⟩ := List.mem_map.mp k
  obtain ⟨hm,hf⟩ := List.mem_filter.mp hn
  obtain ⟨ha,hb⟩ := of_decide_eq_true hf
  let x := read n
  have good := ok n hm
  have ea : a=x.a := ha
  have eb : b=x.b := hb
  have q := (expected_pos_lt_product h).2
  have e : expected a b c=x.r := by
    change expected a b c=n%32*(n/32%128)-n/4096%256
    rw [←ha,←hb,he]
    unfold deficit;omega
  rw [ea,eb] at h e ⊢
  obtain ⟨h₁,hr,hr',hx,grid⟩ := good
  have hc := h.ordered₂
  have hu : c≤x.hi := by
    have ht := ((critical_plateau (by omega) hr hr'.le (by omega)).mp e).2
    by_contra! h'
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left _ h').trans ht)) hx
  rw [e]
  exact grid_of_complex (span_project_last hu (complex_of_grid grid))

def ranked (ok : Trust xs) : Router where
  test a b c := decide (deficit a b c ∈ keysAt xs a b)
  correct _ _ _ h hk := lookup ok h (of_decide_eq_true hk)

def left (xs : List ℕ) (a b : ℕ) :=
  let ks := keysAt xs a b
  (survivors a b).filter (fun d => !decide (d∈ks))

theorem left_iff (ok : Trust xs) (hw : Wing a b) : DeficitEnds a b ↔
    ∀ d∈left xs a b, GridSpan a b (endFor a b d) (expected a b (endFor a b d)) := by
  rw [survivors_iff hw]
  refine ⟨fun h d hd => h d (List.mem_filter.mp hd).1,?_⟩
  intro h d hd
  by_cases hk : d∈keysAt xs a b
  · have hu := (uncovered hw hd).2.1
    rw [survivors_eq] at hd
    have hr := (List.mem_filter.mp (List.mem_filter.mp hd).1).1
    obtain ⟨_,⟨_,hb,hc,_,he,_,_⟩,_⟩ := entry.mp hr
    have ha := hw.1
    have hab := Nat.mul_le_mul_right b ha
    apply lookup ok ⟨by omega,hw.2.2.1,hb,hc⟩
    rw [show deficit a b (endFor a b d)=d by unfold deficit;rw [he];omega]
    exact hk
  exact h d (List.mem_filter.mpr ⟨hd,by simp [hk]⟩)

theorem outside (ok : Trust xs) (w : Wing a b) (h : Strict a b c)
    (hc : 2 * L a b ≤ c + 5) (hd : deficit a b c ≤ 3*b)
    (hf : deficit a b c∉left xs a b) : GridSpan a b c (expected a b c) := by
  by_cases hk : deficit a b c∈keysAt xs a b
  · exact lookup ok h hk
  exact omitted_grid w h hc hd (fun hn => hf (List.mem_filter.mpr ⟨hn,by simp [hk]⟩))

theorem restricted (ok : Trust xs) : H3Exact ↔
    ∀ a b c, Strict a b c → front.hit a b c=false →
      deficit a b c∉keysAt xs a b → GridSpan a b c (expected a b c) := by
  refine ⟨fun q a b c h hf _ => Middle47.exact_iff.mp q a b c h hf,?_⟩
  intro q
  apply Middle47.exact_iff.mpr
  intro a b c h hf
  by_cases hk : deficit a b c∈keysAt xs a b
  · exact lookup ok h hk
  exact q a b c h hf hk

#print axioms from_charts
#print axioms Trust.append
#print axioms lookup
#print axioms left_iff
#print axioms outside
#print axioms restricted
end RectangularH3.Middle48


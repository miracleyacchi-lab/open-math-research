import Early39Merged
import Early39Limit
import CascadeGrid40

/-! The upper middle wing: critical plateaux, both actual even-axis
constructions and the charged first layer. Keep the exact list executable
without re-traversing the full certificates once per third coordinate. -/
namespace RectangularH3.Middle47
open Middle29 Middle37 Middle36.Census Middle36.WingJoin Middle39
open SplitBatch27.Upper35
variable {a b c d : ℕ}

def ExtraGate (a b c : ℕ) :=
  let r := expected a b c
  let e := deficit a b c
  let x := e-L a b
  (L a b<c ∧ ((6≤a ∧ Even a ∧ a∣2*r) ∨ (6≤b ∧ Even b ∧ b∣2*r))) ∨
  (e=L a b+x ∧ 3≤x ∧ x*max 3 (x-2)≤L a b ∧
     2*(L a b+x)+x.descFactorial (x/2)/(x/2).factorial≤a*b+1)

instance (a b c : ℕ) : Decidable (ExtraGate a b c) := by
  unfold ExtraGate
  infer_instance

def axes : Router where
  test a b c := decide (ExtraGate a b c)
  correct a b c h e := by
    rcases of_decide_eq_true e with ⟨hl,hg⟩|⟨he,hd,hl,hf⟩
    · exact Four.either_even_axis h hl hg
    apply AxisGraph.Many.rainbow_area h he hd hl
    unfold AxisGraph.Many.toll
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact hf

def front := axes.fusion latest

private theorem slice_any {X : Type} (l : List X) (q p : X → Bool)
    (h : ∀ x, p x=true → q x=true) :
    (l.filter q).any p=l.any p := by
  have e : (l.filter q).any p=true ↔ l.any p=true := by
    rw [List.any_eq_true,List.any_eq_true]
    exact ⟨fun ⟨x,hx,he⟩ => ⟨x,(List.mem_filter.mp hx).1,he⟩,
      fun ⟨x,hx,he⟩ => ⟨x,List.mem_filter.mpr ⟨hx,h x he⟩,he⟩⟩
  cases hl : (l.filter q).any p <;> cases hr : l.any p <;> first | rfl | simp [hl,hr] at e

def sr (a b : ℕ) := Sample.rows.filter (fun x => decide (a=x.a ∧ b=x.b))
def dr (a b : ℕ) := Dual.rows.filter (fun x => decide (a=x.a ∧ b=x.b))

theorem sliceS (a b c : ℕ) :
    (sr a b).any (Sample.inRange a b c)=Sample.rows.any (Sample.inRange a b c) := by
  unfold sr
  apply slice_any
  intro x h
  unfold Sample.inRange at h
  obtain ⟨ha,hb,_⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨ha,hb⟩

theorem sliceD (a b c : ℕ) :
    (dr a b).any (Dual.inRange a b c)=Dual.rows.any (Dual.inRange a b c) := by
  unfold dr
  apply slice_any
  intro x h
  unfold Dual.inRange at h
  obtain ⟨ha,hb,_⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨ha,hb⟩

def compact (a b c : ℕ) (r : List Sample.Row) (z : List Dual.Row) :=
  axes.test a b c || (geometry.test a b c ||
    (rules.test a b c || (Middle38.paid.test a b c ||
     (Middle38.LayerScope.atIntegers.test a b c ||
       (r.any (Sample.inRange a b c) || z.any (Dual.inRange a b c))))))

theorem compact_eq (a b c : ℕ) : compact a b c (sr a b) (dr a b)=front.test a b c := by
  unfold compact
  rw [sliceS,sliceD]
  rfl

def survivors (a b : ℕ) :=
  let s := sr a b
  let t := dr a b
  (tailKeys a b).filter fun d => !compact a b (endFor a b d) s t

theorem survivors_eq (a b : ℕ) : survivors a b=front.pending a b := by
  unfold survivors Router.pending
  simp only [compact_eq]

theorem survivors_iff (hw : Wing a b) : DeficitEnds a b ↔
    ∀ d∈survivors a b, GridSpan a b (endFor a b d) (expected a b (endFor a b d)) := by
  rw [survivors_eq]
  exact front.pending_iff hw

theorem new_iff : Older ↔ front.left54 := front.shrink54

theorem exact_iff : H3Exact ↔
    ∀ a b c, Strict a b c → front.hit a b c=false →
      GridSpan a b c (expected a b c) := front.official

theorem uncovered (hw : Wing a b) (hn : d∈survivors a b) :
    L a b+6<d ∧ d≤3*b ∧ ¬(a-2∣d-L a b) ∧
      (Even a → ¬a∣2*(a*b-d)) ∧ (Even b → ¬b∣2*(a*b-d)) := by
  rw [survivors_eq] at hn
  obtain ⟨hg,hh⟩ := List.mem_filter.mp hn
  obtain ⟨he,hl⟩ := Bool.or_eq_false_iff.mp
    (show front.test a b (endFor a b d)=false by simpa using hh)
  have hx : ¬ExtraGate a b (endFor a b d) := of_decide_eq_false he
  have hnd := (latest_nondvd hw (List.mem_filter.mpr ⟨hg,by simp [hl]⟩)).1
  obtain ⟨hu,⟨h3,_,_,hc,hr,_,_⟩,_⟩ := entry.mp (List.mem_filter.mp hg).1
  have ha := hw.1
  have hb := hw.2.2.1
  have hab := Nat.mul_le_mul_right b ha
  have hs : L a b<endFor a b d := by unfold L at hc ⊢;omega
  have hd : deficit a b (endFor a b d)=d := by unfold deficit;rw [hr];omega
  refine ⟨?_,hu,hnd,fun h v => hx (.inl ⟨hs,.inl ⟨by omega,h,by rw [hr];exact v⟩⟩),
    fun h v => hx (.inl ⟨hs,.inr ⟨by omega,h,by rw [hr];exact v⟩⟩)⟩
  by_contra! h
  unfold ExtraGate at hx
  rw [hd] at hx
  apply hx
  right
  have hz : 2*(L a b+6)+20≤a*b+1 := by unfold L;omega
  have ht : 24≤L a b := by unfold L;omega
  rcases (show d-L a b=3 ∨ d-L a b=4 ∨ d-L a b=5 ∨ d-L a b=6 by omega) with v|v|v|v
  · rw [v]
    exact ⟨by omega,by decide,by change 9≤L a b;omega,
      by change 2*(L a b+3)+3≤a*b+1;omega⟩
  · rw [v]
    exact ⟨by omega,by decide,by change 12≤L a b;omega,
      by change 2*(L a b+4)+6≤a*b+1;omega⟩
  · rw [v]
    exact ⟨by omega,by decide,by change 15≤L a b;omega,
      by change 2*(L a b+5)+10≤a*b+1;omega⟩
  · rw [v]
    exact ⟨by omega,by decide,by change 24≤L a b;omega,
      by change 2*(L a b+6)+20≤a*b+1;omega⟩

theorem omitted_endpoint (h : Strict a b (endFor a b d))
    (hk : d∈keys a b) (hd : d∉survivors a b) :
    GridSpan a b (endFor a b d) (expected a b (endFor a b d)) := by
  rw [survivors_eq] at hd
  cases g : front.hit a b (endFor a b d) with
  | true => exact front.hit_grid h g
  | false =>
    apply False.elim
    obtain ⟨hh,hl⟩ := Bool.or_eq_false_iff.mp g
    obtain ⟨hw,he⟩ := Bool.or_eq_false_iff.mp hh
    apply hd
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hk,by simp [hw]⟩,
      by simp [he]⟩,by simp [hl]⟩

theorem omitted_grid (w : Wing a b) (h : Strict a b c)
    (hc : 2 * L a b ≤ c + 5) (hd : deficit a b c ≤ 3*b)
    (hf : deficit a b c∉survivors a b) : GridSpan a b c (expected a b c) := by
  by_cases small : deficit a b c ≤ L a b + 2
  · exact through_two w.1 h small
  have hu := h.upper
  have hcap : c ≤ Upper a b - 1 := by omega
  have ht := strict_plateauTop_of_cap h hcap (by omega)
  obtain ⟨hct,_,hr,_⟩ := plateauTop_spec h hcap
  let t := plateauTop a b (expected a b c) (Upper a b - 1)
  apply grid_from_plateauTop h hcap
  apply complex_of_grid
  by_cases hs : simple a b t = true
  · exact simple_grid ht hs
  by_cases hw : ShortPencil.Wide.Certified a b t
  · exact ShortPencil.Wide.certified_grid hw
  have hp := (expected_pos_lt_product h).2
  have he : a*b - deficit a b c = expected a b c := by unfold deficit; omega
  have teq : endFor a b (deficit a b c) = t := by
    unfold endFor
    rw [he]
    rfl
  have hk : deficit a b c∈keys a b := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),decide_eq_true ?_⟩
    unfold BaseKey
    rw [teq]
    exact ⟨by omega,ht.ordered₂,ht.upper,hc.trans (Nat.add_le_add_right hct _),
      hr.trans he.symm, Bool.eq_false_iff.mpr hs,hw⟩
  have hh : Strict a b (endFor a b (deficit a b c)) := by rw [teq]; exact ht
  have hz := omitted_endpoint hh hk hf
  rw [teq] at hz
  exact hz

#print axioms survivors_eq
#print axioms survivors_iff
#print axioms new_iff
#print axioms exact_iff
#print axioms uncovered
#print axioms omitted_grid

/-! The following are bookkeeping observations. No proof above consumes
an interpreter result. Each list is precisely a machine-checkable predicate. -/
def report (a : ℕ) :=
  (List.range (65-a)).map fun i =>
    let b := a+i
    let ds := survivors a b
    let bits := ds.foldl (fun n d => n+2^d) (0:ℕ)
    (a,b,ds.length,bits)

#eval (List.range 12).flatMap (fun i => report (i+13))

end RectangularH3.Middle47

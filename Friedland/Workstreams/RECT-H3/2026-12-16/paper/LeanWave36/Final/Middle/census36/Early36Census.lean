import Early35Run

/-! The exact finite residuals for the upper-small-deficit region.
The equivalence is mathematical; statistics printed by #eval are a
separate computational observation, not a proof of any survivor. -/
namespace RectangularH3.Middle36.Census
open Middle29 Middle35.Run SplitBatch27.Upper35

def BaseKey (a b d : ℕ) : Prop :=
  let t := endFor a b d
  L a b + 3 ≤ d ∧ b<t ∧ t<Upper a b ∧ 2*L a b≤t+5 ∧
    expected a b t=a*b-d ∧ simple a b t=false ∧ ¬ShortPencil.Wide.Certified a b t

instance (a b d : ℕ) : Decidable (BaseKey a b d) := by
  unfold BaseKey
  infer_instance

def keys (a b : ℕ) : List ℕ :=
  (List.range (3*b+1)).filter (fun d => decide (BaseKey a b d))

def rest (a b : ℕ) := (keys a b).filter (fun d => !check a b (endFor a b d))

def Unsettled (a b : ℕ) : Prop :=
  ∀ d ∈ rest a b, GridSpan a b (endFor a b d) (expected a b (endFor a b d))

theorem entry {a b d : ℕ} : d∈rest a b ↔
    d≤3*b ∧ BaseKey a b d ∧ check a b (endFor a b d)=false := by
  simp only [rest,keys,List.mem_filter,List.mem_range,decide_eq_true_eq,
    Bool.not_eq_true',Nat.lt_succ_iff,and_assoc]

theorem reduced_iff {a b : ℕ} (ha : 4≤a) (hb : a≤b) : DeficitEnds a b ↔ Unsettled a b := by
  constructor
  · intro h d hd
    obtain ⟨hi,⟨lo,hb',hu,hc,he,hf,hw⟩,_⟩ := entry.mp hd
    exact h d lo hi ⟨ha,hb,hb',hu⟩ hc he hf hw
  intro h d lo hi
  dsimp only
  intro hs hc he hf hw
  cases e : check a b (endFor a b d) with
  | true => exact check_grid hs e
  | false => exact h d (entry.mpr
      ⟨hi,⟨lo,hs.ordered₂,hs.upper,hc,he,hf,hw⟩,e⟩)

theorem all_ends : (∀ a b, Wing a b → DeficitEnds a b) ↔
    (∀ a b, Wing a b → Unsettled a b) := by
  constructor
  · intro h a b w
    exact (reduced_iff (le_trans (by decide) w.1) w.2.2.1).mp (h a b w)
  intro h a b w
  exact (reduced_iff (le_trans (by decide) w.1) w.2.2.1).mpr (h a b w)

def weight (a b d : ℕ) :=
  let L₀ := L a b
  let lo := max (2*L₀-5) ((a*b-d-1)*L₀/(d+1)+1)
  endFor a b d-lo+1

structure Counter where
  started : ℕ := 0
  allLengths : ℕ := 0
  pending : ℕ := 0
  pendingLengths : ℕ := 0
  deriving Repr

def add (a b : ℕ) (x : Counter) (d : ℕ) :=
  let w := weight a b d
  let y := {x with started:=x.started+1, allLengths:=x.allLengths+w}
  if check a b (endFor a b d) then y
  else {y with pending:=y.pending+1, pendingLengths:=y.pendingLengths+w}

def byAxis (x : Counter) (a : ℕ) :=
  (List.range (65-a)).foldl (fun k i =>
    (keys a (a+i)).foldl (add a (a+i)) k) x

#print axioms entry
#print axioms reduced_iff
#print axioms all_ends
#eval (List.range 12).foldl (fun x n => byAxis x (13+n)) ({} : Counter)
end RectangularH3.Middle36.Census

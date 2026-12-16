import Early38SplitBoard

/-! Compact proof-carrying coordinates for the upper middle wing.
All word fields are untrusted data. Only the decoded geometry, exact
ceiling inequalities and actual paid assembly give a witness. -/
namespace RectangularH3.Middle48
open Middle38.SplitPrice

def tile (n : ℕ) : Tile :=
  ⟨n%128,n/128%8,n/1024%64,n/65536%2048,n/134217728%2048,n/274877906944%128⟩

def tiles : ℕ → ℕ → List Tile × ℕ
  | 0, n => ([],n)
  | k+1, n =>
    let z := tiles k (n/35184372088832)
    (tile n :: z.1,z.2)

def charts : ℕ → ℕ → List Chart
  | 0, _ => []
  | k+1, n =>
    let z := tiles (n/8589934592%64) (n/549755813888)
    ⟨n%2048,n/2048%2048,n/4194304%2048,z.1⟩ :: charts k z.2

structure Claim where
  a : ℕ
  b : ℕ
  lo : ℕ
  hi : ℕ
  r : ℕ
  data : List Chart

def read (n : ℕ) : Claim :=
  let a := n%32
  let b := n/32%128
  let d := n/4096%256
  let r := a*b-d
  let lo := max (b+1) ((r-1)*L a b/(d+1)+1)
  ⟨a,b,lo,r*L a b/d,r,charts (n/1048576%16) (n/16777216)⟩

def Good (x : Claim) : Prop :=
  let a := x.a
  let b := x.b
  let r := x.r
  13≤a ∧ a≤24 ∧ a≤b ∧ b≤64 ∧ b<x.lo ∧ x.lo≤x.hi ∧
  x.hi<Upper a b ∧ 0<r ∧ r<a*b ∧
  (r-1)*L a b<(a*b-r+1)*x.lo ∧ (a*b-r)*x.hi≤r*L a b ∧
  r*L a b<(a*b-r)*(x.hi+1) ∧
  x.data.all (fun z => decide (Both a b r z))=true ∧
  addUp x.data Chart.q=x.hi ∧ addUp x.data Chart.p≤r

instance (x : Claim) : Decidable (Good x) := by unfold Good;infer_instance

theorem Good.project {x : Claim} (h : Good x) {t : ℕ} (hl : x.lo≤t) (hu : t≤x.hi) :
    Strict x.a x.b t ∧ expected x.a x.b t=x.r ∧ GridSpan x.a x.b t (expected x.a x.b t) := by
  obtain ⟨ha,_,hb,_,hc,_,hk,hr,hr',h₁,h₂,_,f,hw,hy⟩ := h
  have e : expected x.a x.b t=x.r := by
    apply (critical_plateau (by omega) hr hr'.le (by omega)).mpr
    exact ⟨h₁.trans_le (Nat.mul_le_mul_left _ hl),(Nat.mul_le_mul_left _ hu).trans h₂⟩
  refine ⟨⟨by omega,hb,by omega,by omega⟩,e,?_⟩
  rw [e]
  exact grid_of_complex (span_project_last hu (complex_of_grid (covered f hw hy)))

def passed (xs : List ℕ) := xs.all (fun n => decide (Good (read n)))

def carries (a b c : ℕ) (n : ℕ) :=
  let x := read n
  decide (a=x.a ∧ b=x.b ∧ x.lo≤c ∧ c≤x.hi)

theorem all_intervals {xs : List ℕ} (ok : passed xs=true)
    {n : ℕ} (hn : n∈xs) {t : ℕ} (hl : (read n).lo≤t) (hu : t≤(read n).hi) :
    Strict (read n).a (read n).b t ∧ expected (read n).a (read n).b t=(read n).r ∧
      GridSpan (read n).a (read n).b t (expected (read n).a (read n).b t) :=
  Good.project (of_decide_eq_true (List.all_eq_true.mp ok n hn)) hl hu

theorem project {xs : List ℕ} (ok : passed xs=true)
    {a b c : ℕ} (h : xs.any (carries a b c)=true) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨n,hn,h⟩ := List.any_eq_true.mp h
  simp only [carries,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hl,hu⟩ := h
  rw [ha,hb]
  exact (all_intervals ok hn hl hu).2.2

theorem merge {xs ys : List ℕ} (hx : passed xs=true) (hy : passed ys=true) :
    passed (xs++ys)=true := by
  unfold passed at *
  simp [List.all_append,hx,hy]

#print axioms all_intervals
#print axioms project
#print axioms merge
end RectangularH3.Middle48

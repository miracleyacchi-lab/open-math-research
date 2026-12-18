import SmallWideStrictPure148

/-! A supplied integer common shift replaces repeated quadratic
Finset scans in the compiled NEAR certificate. -/
namespace RectangularH3.SmallWide.Near134
open RectangularH3.SmallWide.Near133 EarlyTransport46
open scoped BigOperators

def prefixFast148 {a : ℕ} (δ : Fin a → ℤ) (i : Fin a) : ℤ :=
  (List.ofFn (fun j : Fin a => if j.val ≤ i.val then δ j else 0)).sum

theorem prefixFast_spec148 {a : ℕ} (δ : Fin a → ℤ) (i : Fin a) :
    prefixFast148 δ i=inclusivePrefix δ i := by
  simp only [prefixFast148,inclusivePrefix,List.sum_ofFn,Finset.sum_filter]

def fastShift148 {n : ℕ} (b c : ℕ) (off : Fin (n+1)) (shift : ℤ) : Bool :=
  decide (2≤off.val ∧ off.val+2≤n+1) &&
    (List.finRange (n+1)).all (fun i =>
      decide (pointwisePure (n+1) b c off i) &&
      let pre := prefixFast148 (delta (n+1) b c off) i
      decide (2-pre≤shift ∧ shift≤((owners (n+1) b c i*degree (n+1) b c i : ℕ):ℤ)-2-pre))

theorem fastShift_sound148 {n b c : ℕ} (off : Fin (n+1)) (shift : ℤ)
    (h : fastShift148 b c off shift=true) : PureGate (n+1) b c off := by
  simp only [fastShift148,Bool.and_eq_true] at h
  have h' := h
  have hh : 2≤off.val ∧ off.val+2≤n+1 := of_decide_eq_true h'.1
  have q (i : Fin (n+1)) := List.all_eq_true.mp h'.2 i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at q
  have pi (i : Fin (n+1)) : pointwisePure (n+1) b c off i := of_decide_eq_true (q i).1
  have cut (i : Fin (n+1)) :
      2-inclusivePrefix (delta (n+1) b c off) i≤shift ∧
      shift≤((owners (n+1) b c i*degree (n+1) b c i : ℕ):ℤ)-2-inclusivePrefix (delta (n+1) b c off) i := by
    simpa only [prefixFast_spec148] using of_decide_eq_true (q i).2
  exact ⟨hh.1,hh.2,fun i=>(pi i).1,fun i=>(pi i).2.1,fun i=>(pi i).2.2.1,
     fun i=>(pi i).2.2.2.1,fun i j=>(cut i).1.trans (cut j).2,fun i=>(pi i).2.2.2.2⟩

theorem grid_of_fastShift148 {n b c : ℕ}
    (ha : 12≤n+1) (hb : 65≤b) (hs : Strict (n+1) b c)
    (hc : (n+1)+b-2+5≤c) (off : Fin (n+1)) (shift : ℤ)
    (h : fastShift148 b c off shift=true) :
    GridSpan (n+1) b c (expected (n+1) b c) := by
  obtain ⟨bm,ct,full⟩ := strict_head_bounds148 ha hb hs hc
  exact grid_of_pure_gate off (fastShift_sound148 off shift h) bm ct full

#print axioms grid_of_fastShift148
end RectangularH3.SmallWide.Near134

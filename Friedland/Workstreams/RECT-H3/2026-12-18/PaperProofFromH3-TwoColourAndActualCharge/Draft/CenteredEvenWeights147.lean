import CenteredPaperFree147

namespace RectangularH3.Centered.MaskChoice

def down147 (n : ℕ) := (List.range n).map (fun j => n-j)

theorem down147_step (n : ℕ) : down147 (n+1) = (n+1)::down147 n := by
  unfold down147
  rw [List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,Function.comp_apply,Nat.sub_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  omega

theorem down147_sum_lower (n : ℕ) : n≤(down147 n).sum := by
  induction n with
  | zero => decide
  | succ n ih => rw [down147_step,List.sum_cons]; omega

theorem down147_full (n : ℕ) : ∀ x, x≤(down147 n).sum → Has147 (down147 n) x := by
  induction n with
  | zero =>
    intro x hx
    have he : x=0 := by simpa [down147] using hx
    subst x
    exact has147_zero _
  | succ n ih =>
    rw [down147_step]
    intro x hx
    apply has147_add_interval (l:=0) (u:=(down147 n).sum)
      (fun x _ hx => ih x hx) (by have := down147_sum_lower n; omega) x (by omega)
    simpa only [List.sum_cons,Nat.add_comm] using hx

theorem has147_append_choices {xs ys : List ℕ} {p q : ℕ}
    (hp : Has147 xs p) (hq : Has147 ys q) : Has147 (xs++ys) (p+q) := by
  obtain ⟨bs,hb⟩ := (has147_enc _ _).mp hp
  obtain ⟨cs,hc⟩ := (has147_enc _ _).mp hq
  apply (has147_enc _ _).mpr
  refine ⟨bs++cs,?_⟩
  induction hb with
  | nil => simpa using hc
  | skip h ih => exact .skip ih
  | take h ih => simpa only [List.cons_append,Nat.add_assoc] using Encodes.take ih

theorem has147_scale {xs : List ℕ} {n : ℕ} (s : ℕ) (h : Has147 xs n) :
    Has147 (xs.map (s*·)) (s*n) := by
  obtain ⟨bs,hb⟩ := (has147_enc _ _).mp h
  apply (has147_enc _ _).mpr
  refine ⟨bs,?_⟩
  induction hb with
  | nil => simp only [List.map_nil,Nat.mul_zero]; exact .nil
  | skip h ih => exact .skip ih
  | take h ih => simpa only [List.map_cons,Nat.mul_add] using Encodes.take ih

theorem desc147_twice_down (n : ℕ) : desc147 (2*n) n = (down147 n).map (2*·) := by
  unfold desc147 down147
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,Nat.mul_sub_left_distrib]

theorem paperTokens_evenBalance147 (d y : ℕ) (hd : 1≤d)
    (heven : y%2=0) (hy : y≤2*d*d) :
    Has147 ((paperTokens (2*d) d (d-1)).map Prod.fst) y := by
  rw [weightLists147,show 2*d-(d-1)+d-1=2*d by omega,
    show d+(d-1)-1=2*(d-1) by omega,desc147_twice_down,desc147_twice_down,←List.map_append]
  let A := (down147 d).sum
  let B := (down147 (d-1)).sum
  have hsum : 2*(A+B)=2*d*d := by
    have hcore := oneLineSum147 d (d+1) (by omega)
    have htail := oneLineSum147 (d-1) d (by omega)
    have mulSum (xs : List ℕ) : (xs.map (2*·)).sum = 2*xs.sum := by
      induction xs with
      | nil => simp
      | cons w l ih => simp [ih,Nat.mul_add]
    have h0 : (desc147 (2*d) d).sum = 2*A := by
      rw [desc147_twice_down]
      exact mulSum _
    have h1 : (desc147 (2*(d-1)) (d-1)).sum = 2*B := by
      rw [desc147_twice_down]
      exact mulSum _
    rw [show d+1+d-1=2*d by omega,h0] at hcore
    rw [show d+(d-1)-1=2*(d-1) by omega,h1] at htail
    have hd' : d-1+1=d := by omega
    calc
      2*(A+B) = 2*A+2*B := by ring
      _ = d*(d+1)+(d-1)*d := by rw [hcore,htail]
      _ = 2*d*d := by
        have hd' : (d-1)*d + d=d*d := by
          have eq := congrArg (fun n : ℕ => n*d) (show d-1+1=d by omega)
          simpa only [Nat.add_mul,Nat.one_mul] using eq
        nlinarith
  let x := y/2
  let p := min x A
  let q := x-p
  have hx : x≤A+B := by dsimp [x]; omega
  have hp : p≤A := min_le_right _ _
  have hq : q≤B := by
    dsimp [q,p]
    by_cases h : x≤A
    · rw [min_eq_left h]; omega
    · rw [min_eq_right (by omega : A≤x)]; omega
  have hxy : 2*(p+q)=y := by
    dsimp [p,q,x]
    have hh := min_le_left (y/2) A
    omega
  rw [←hxy]
  exact has147_scale 2 (has147_append_choices (down147_full _ _ hp) (down147_full _ _ hq))

#print axioms paperTokens_evenBalance147
end RectangularH3.Centered.MaskChoice

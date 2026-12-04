import Std
namespace Erdos1052.CapacityCut

def total (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum
def product (xs : List α) (f : α → Nat) : Nat := (xs.map f).prod

private theorem prod_mul (xs : List α) (f g : α → Nat) :
    product xs (fun x => f x * g x) = product xs f * product xs g := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [product, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    ac_rfl

private theorem product_pos (xs : List α) (f : α → Nat) (h : ∀ a ∈ xs, 1 ≤ f a) :
    1 ≤ product xs f := by
  induction xs with
  | nil => change 1 ≤ 1; decide
  | cons a xs ih =>
    change 1 ≤ f a * product xs f
    exact Nat.mul_pos (h a (.head _)) (ih (fun b hb => h b (.tail _ hb)))

private theorem prod_congr (xs : List α) (f g : α → Nat) (h : ∀ a ∈ xs, f a = g a) :
    product xs f = product xs g := by
  unfold product
  congr 1
  exact List.map_congr_left h

/-- Whole-source powers can be accumulated in either order, without any condition
that different sources have disjoint sets of recipients. -/
theorem multiplicity_transpose (parents : List α) (targets : List β)
    (base : β → Nat) (supply : α → β → Nat) :
    product targets (fun q => base q ^ total parents (fun p => supply p q)) =
      product parents (fun p => product targets (fun q => base q ^ supply p q)) := by
  induction parents with
  | nil =>
    induction targets with
    | nil => rfl
    | cons q qs ih => simpa [product, total] using ih
  | cons p ps ih =>
    change product targets (fun q => base q ^ (supply p q + total ps (fun y => supply y q))) = _
    calc
      _ = product targets ((fun q => base q ^ supply p q * base q ^ total ps (fun y => supply y q))) :=
          prod_congr _ _ _ (fun q _ => Nat.pow_add ..)
      _ = _ := by rw [prod_mul, ih]; rfl

/-- Multiplicative cut form of equality of every target's valuation. -/
theorem source_split (H L : List α) (Q : List β) (base target : β → Nat)
    (s : α → β → Nat) (exactIncoming : ∀ q ∈ Q,
      target q = total H (fun p => s p q) + total L (fun p => s p q)) :
    product Q (fun q => base q ^ target q) =
    product H (fun p => product Q (fun q => base q ^ s p q)) *
    product L (fun p => product Q (fun q => base q ^ s p q)) := by
  calc
    _ = product Q (fun q => base q ^ total H (fun p => s p q) * base q ^ total L (fun p => s p q)) :=
      prod_congr _ _ _ (fun q hq => by rw [exactIncoming q hq, Nat.pow_add])
    _ = _ := by rw [prod_mul, multiplicity_transpose, multiplicity_transpose]

/-- Clearing the leakage factor yields an equality, not a penalty for a shared target. -/
theorem leakage_cleared (target highIn lowIn allHigh highLeak : Nat)
    (cut : target = highIn * lowIn) (partition : allHigh = highIn * highLeak) :
    target * highLeak = allHigh * lowIn := by rw [cut, partition]; ac_rfl

/-- Combining two nonempty fronts costs at least the same factor two as a single front. -/
theorem merge_fronts (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a+1)*(b+1) ≤ 2*(a*b+1) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hb
  subst a; subst b
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- A single complete generation of a descending odd-singleton forest: all odd
children of each parent divide its shifted value after removing a factor of two. -/
theorem frontier_step (rows : List (Nat × Nat))
    (h : ∀ r ∈ rows, 1 ≤ r.1 ∧ 2*r.2 ≤ r.1+1) :
    2 * product rows Prod.snd ≤ product rows Prod.fst + 1 := by
  induction rows with
  | nil => decide
  | cons r rs ih =>
    have hf := h r (.head _)
    have ht := ih (fun x hx => h x (.tail _ hx))
    have hn := product_pos rs Prod.fst (fun x hx => (h x (.tail _ hx)).1)
    change 2 * (r.2 * product rs Prod.snd) ≤ r.1 * product rs Prod.fst + 1
    have bounds := Nat.mul_le_mul hf.2 ht
    have merge := merge_fronts r.1 (product rs Prod.fst) hf.1 hn
    have rewrite : 2*r.2*(2*product rs Prod.snd) = 2*(2*(r.2*product rs Prod.snd)) := by ac_rfl
    rw [rewrite] at bounds
    omega

/-- Dyadic decay of the product of all labels at depth j. It holds for all
levels, including the empty front whose product is 1. -/
theorem frontier_depth (F : Nat → Nat) (step : ∀ j, 2*F (j+1) ≤ F j + 1)
    (j : Nat) : 2^j * F j + 1 ≤ F 0 + 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_left (2^j) (step j)
    rw [Nat.mul_add, Nat.mul_one] at h
    rw [Nat.pow_succ, Nat.mul_assoc]
    omega

/-- Kernel-recomputed unitary products of the five sets of primary blocks.
    These values also exhibit the merged odd target 3 in N=90:
    both the binary row and 5-row contribute a factor of 3. -/
private def controls : List (Nat × List Nat) :=
  [(6,[2,3]),(60,[2^2,3,5]),(90,[2,3^2,5]),(87360,[2^6,3,5,7,13]),
   (146361946186458562560000,[2^18,3,5^4,7,11,13,19,37,79,109,157,313])]

theorem known_products : controls.all (fun (n,blocks) =>
    decide (blocks.prod = n ∧ (blocks.map (· + 1)).prod = 2*n)) = true := by
  decide +kernel

theorem merge_at_three_of_ninety :
    2*3^2*5 = 90 ∧ (2+1) * (5+1) = 3^2*2 ∧ 3 ∣ 3^2 ∧ ¬3 ∣ 3^2+1 := by decide

#print axioms multiplicity_transpose
#print axioms source_split
#print axioms leakage_cleared
#print axioms frontier_step
#print axioms frontier_depth
#print axioms known_products
#print axioms merge_at_three_of_ninety
end Erdos1052.CapacityCut

import ResearchVerification.Friedland.SquareWidthAnchors
import ResearchVerification.Friedland.PairIncidenceArithmetic

/-! Arithmetic part of the existing square grouped-collision proofs:
even-grouped-closure/PROOF.md (A)--(D) and
odd-axis-complete-rank-strata/PROOF.md §7.
The carry decompositions are explicit lists of actual group sizes.
The analytic inequalities are over the rationals, with the exact
thresholds from the paper. Geometry and the finite exceptional
schedules are separate obligations. -/

namespace ResearchVerification.Friedland.SquareGroupedArithmetic

open scoped Nat BigOperators

def carry (groups : List ℕ) : ℕ := (groups.map (fun g => g*(g-1))).sum

theorem carry_append (xs ys : List ℕ) :
    carry (xs++ys)=carry xs+carry ys := by
  simp [carry]

theorem carry_replicate (k g : ℕ) :
    carry (List.replicate k g)=k*(g*(g-1)) := by
  simp [carry]

def remFour : Fin 6 → List ℕ :=
  ![[],[2],[2,2],[3],[3,2],[3,2,2]]

def remFive : Fin 10 → List ℕ :=
  ![[],[2],[2,2],[3],[3,2],[3,2,2],[4],[4,2],[4,2,2],[4,3]]

theorem rem_four_ok (i : Fin 6) :
    carry (remFour i)=2*i.val ∧
      (∀ g ∈ remFour i,2 ≤ g ∧ g ≤ 4) ∧
      3*(remFour i).sum ≤ 2*i.val+11 := by
  fin_cases i <;> simp [remFour,carry]

theorem rem_five_ok (i : Fin 10) :
    carry (remFive i)=2*i.val ∧
      (∀ g ∈ remFive i,2 ≤ g ∧ g ≤ 5) ∧
      4*(remFive i).sum ≤ 2*i.val+18 := by
  fin_cases i <;> simp [remFive,carry]

/-- Every even carry has a literal group list of sizes at most four.
The cost is bounded by the exact remainder budget in the paper. -/
theorem pack_four (S : ℕ) (hS : S%2=0) :
    ∃ gs : List ℕ,carry gs=S ∧ (∀ g ∈ gs,2 ≤ g ∧ g ≤ 4) ∧
      3*gs.sum ≤ S+11 := by
  let i : Fin 6 := ⟨(S%12)/2,by omega⟩
  have H : S=12*(S/12)+2*i.val := by dsimp [i]; omega
  obtain ⟨hc,hg,hb⟩ := rem_four_ok i
  refine ⟨List.replicate (S/12) 4++remFour i,?_,?_,?_⟩
  · rw [carry_append,carry_replicate,hc]
    omega
  · intro g hg'
    rcases List.mem_append.mp hg' with hh|hh
    · have he := List.eq_of_mem_replicate hh
      omega
    · exact hg g hh
  · rw [List.sum_append_nat,List.sum_replicate_nat]
    omega

/-- The corresponding exact size-five packing, including all ten
even residues modulo twenty. -/
theorem pack_five (S : ℕ) (hS : S%2=0) :
    ∃ gs : List ℕ,carry gs=S ∧ (∀ g ∈ gs,2 ≤ g ∧ g ≤ 5) ∧
      4*gs.sum ≤ S+18 := by
  let i : Fin 10 := ⟨(S%20)/2,by omega⟩
  have H : S=20*(S/20)+2*i.val := by dsimp [i]; omega
  obtain ⟨hc,hg,hb⟩ := rem_five_ok i
  refine ⟨List.replicate (S/20) 5++remFive i,?_,?_,?_⟩
  · rw [carry_append,carry_replicate,hc]
    omega
  · intro g hg'
    rcases List.mem_append.mp hg' with hh|hh
    · have he := List.eq_of_mem_replicate hh
      omega
    · exact hg g hh
  · rw [List.sum_append_nat,List.sum_replicate_nat]
    omega

theorem pack_two (S : ℕ) (hS : S%2=0) :
    ∃ gs : List ℕ,carry gs=S ∧ (∀ g ∈ gs,g=2) ∧ gs.sum=S := by
  refine ⟨List.replicate (S/2) 2,?_,?_,?_⟩
  · rw [carry_replicate]
    omega
  · intro g hg
    exact List.eq_of_mem_replicate hg
  · rw [List.sum_replicate_nat]
    omega

/-- Exact floor carry used before the terminal group. The possible
extra parity unit is explicit. -/
theorem fixed_carry (L v b eps : ℕ) (hL : 0 < L) (he : eps ≤ 1) :
    let N := b*v/L
    let S := b*v%L+eps
    S+L*N=b*v+eps ∧ S ≤ L := by
  dsimp only
  have H := Nat.mod_add_div (b*v) L
  constructor
  · omega
  · have H := Nat.mod_lt (b*v) hL
    omega

/-- The parity correction produces an even carry in both the all-even
and the triple-plus-pairs allocations. -/
theorem carry_parity (L v b eps : ℕ) (hL : L%2=0)
    (he : eps=(b*v)%2) : (b*v%L+eps)%2=0 := by
  have hd : 2 ∣ L := ⟨L/2,by omega⟩
  rw [Nat.add_mod,Nat.mod_mod_of_dvd _ hd,he]
  omega

/-- The exact transition identity for variable nondecreasing slack.
No local rank condition is implicit in this arithmetic identity. -/
theorem transition (b d v L N k c₀ c₁ S₀ S₁ : ℤ)
    (h₀ : S₀=b*v-N*L+c₀)
    (h₁ : S₁=(b+d)*v-(N+k)*L+c₁) :
    d*v-k*L+S₀=S₁+c₀-c₁ := by
  rw [h₀,h₁]
  ring

/-- Both sides of the actual ceiling, and the trivial total-pair
budget. Retain the original denominator without real approximation. -/
theorem rounding_bounds (a m : ℕ) (ha : 3 ≤ a) (hm : a ≤ m) :
    let L := 2*m-2
    let r := SquareWidthAnchors.expected a m
    r ≤ m*m ∧ a*m*m ≤ (a+L)*r ∧
      (a+L)*r < a*m*m+(a+L) := by
  let L := 2*m-2
  let r := SquareWidthAnchors.expected a m
  change r ≤ m*m ∧ a*m*m ≤ (a+L)*r ∧ (a+L)*r < a*m*m+(a+L)
  have hD : 0 < a+L := by omega
  have hden : a+m+m-2=a+L := by dsimp [L]; omega
  have hR : r=a*m*m ⌈/⌉ (a+L) := by
    dsimp [r,SquareWidthAnchors.expected]
    rw [hden]
  have hlow : a*m*m ≤ (a+L)*r := by
    rw [hR]
    exact (ceilDiv_le_iff_le_mul hD).mp le_rfl
  have hcap : r ≤ m*m := by
    rw [hR]
    apply (ceilDiv_le_iff_le_mul hD).mpr
    calc
      _ = a*(m*m) := by ring
      _ ≤ (a+L)*(m*m) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hr : 0 < r := by
    by_contra! hz
    have hrz : r=0 := by omega
    rw [hrz,mul_zero] at hlow
    have hp : 0 < a*m*m := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  have hs : (a+L)*(r-1) < a*m*m := by
    by_contra! hn
    have hh : r ≤ r-1 := by
      rw [hR] at ⊢
      exact (ceilDiv_le_iff_le_mul hD).mpr (by simpa only [← hR] using hn)
    omega
  have heq : (a+L)*r=(a+L)*(r-1)+(a+L) := by
    calc
      _ = (a+L)*((r-1)+1) := by rw [show r-1+1=r by omega]
      _ = _ := by ring
  exact ⟨hcap,hlow,by rw [heq]; omega⟩

/-- The exact slack interval and its parity are those of the original
critical rank, not an enlarged point count. -/
theorem slack_bounds (a m : ℕ) (ha : 3 ≤ a) (hm : a ≤ m) :
    let L := 2*m-2
    let r := SquareWidthAnchors.expected a m
    let v := m*m-r
    let S := r*L-a*v
    a*v ≤ r*L ∧ S < a+L ∧ S%2=(a*v)%2 := by
  let L := 2*m-2
  let r := SquareWidthAnchors.expected a m
  let v := m*m-r
  let S := r*L-a*v
  change a*v ≤ r*L ∧ S < a+L ∧ S%2=(a*v)%2
  obtain ⟨hcap,hlow,hhigh⟩ := rounding_bounds a m ha hm
  change r ≤ m*m at hcap
  change a*m*m ≤ (a+L)*r at hlow
  change (a+L)*r < a*m*m+(a+L) at hhigh
  have hsum : a*v+a*r=a*m*m := by
    dsimp [v]
    rw [← Nat.mul_add,Nat.sub_add_cancel hcap]
    ring
  have heq : (a+L)*r=a*r+r*L := by ring
  rw [heq,← hsum] at hlow hhigh
  have hv : a*v ≤ r*L := by omega
  have hS : S+a*v=r*L := Nat.sub_add_cancel hv
  have hmodL : L%2=0 := by dsimp [L]; omega
  have hmod : (r*L)%2=0 := by rw [Nat.mul_mod,hmodL,mul_zero,Nat.zero_mod]
  have hh := congrArg (fun n : ℕ => n%2) hS
  change (S+a*v)%2=(r*L)%2 at hh
  rw [Nat.add_mod,hmod] at hh
  exact ⟨hv,by omega,by omega⟩

/-- A quadratic with nonnegative leading coefficient and derivative
at the initial endpoint is nondecreasing to its right. -/
theorem quadratic_nonneg (A B C T x : ℚ)
    (hA : 0 ≤ A) (hD : 0 ≤ 2*A*T+B)
    (hC : 0 ≤ A*T^2+B*T+C) (hx : T ≤ x) :
    0 ≤ A*x^2+B*x+C := by
  calc
    0 ≤ (A*T^2+B*T+C)+(x-T)*(2*A*T+B)+A*(x-T)^2 :=
      add_nonneg (add_nonneg hC (mul_nonneg (sub_nonneg.mpr hx) hD))
        (mul_nonneg hA (sq_nonneg _))
    _ = _ := by ring

/-- Even far-width regime (A): the pair scalar gate and the h=6
closed structured-minrank gate. -/
theorem even_far_pair (a m u E : ℚ)
    (ha : 22 ≤ a) (hm : 2*a ≤ m) (hu0 : 0 ≤ u) (hu : u ≤ a/2)
    (hE : (2*a/5-5/3)*m-3 ≤ E) :
    (u+4)^2-4 ≤ E ∧ 6*(m+u)-27 ≤ E := by
  have h1 := quadratic_nonneg (11/20) (-22/3) (-15) 22 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have h2 := quadratic_nonneg (4/5) (-55/3) 24 22 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have hm1 := mul_nonneg (show 0 ≤ 2*a/5-5/3 by linarith)
    (sub_nonneg.mpr hm)
  have hm2 := mul_nonneg (show 0 ≤ 2*a/5-23/3 by linarith)
    (sub_nonneg.mpr hm)
  have hs := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ a/2+u+8 by linarith)
  constructor
  · nlinarith only [hE,h1,hm1,hs]
  · nlinarith only [hE,h2,hm2,hu]

/-- Even near-width regime (B): the size-five scalar gate and h=8
structured-minrank gate. -/
theorem even_near_pair (a m u E : ℚ)
    (ha : 40 ≤ a) (hm : a ≤ m) (hu0 : 0 ≤ u)
    (hu : u ≤ 2*a/5+3/5) (hE : (a/3-3/2)*m-4 ≤ E) :
    (u+5)^2-5 ≤ E ∧ 8*(m+u)-48 ≤ E := by
  have h1 := quadratic_nonneg (13/75) (-299/50) (-759/25) 40 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have h2 := quadratic_nonneg (1/3) (-127/10) (196/5) 40 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have hm1 := mul_nonneg (show 0 ≤ a/3-3/2 by linarith)
    (sub_nonneg.mpr hm)
  have hm2 := mul_nonneg (show 0 ≤ a/3-19/2 by linarith)
    (sub_nonneg.mpr hm)
  have hs := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 2*a/5+3/5+u+10 by linarith)
  constructor
  · nlinarith only [hE,h1,hm1,hs]
  · nlinarith only [hE,h2,hm2,hu]

/-- Odd far-width regime: the paper's stronger h=7 pair bound
and its exact scalar gate, for all real/rational widths in range. -/
theorem odd_far_pair (a m u E : ℚ)
    (ha : 27 ≤ a) (hm : 2*a ≤ m) (hu0 : 0 ≤ u)
    (hu : u ≤ (a-1)/2) (hE : (2*a/5-5/3)*m-3 ≤ E) :
    (u+4)^2-4 ≤ E ∧ 7*(m+u) ≤ E := by
  have h1 := quadratic_nonneg (11/20) (-41/6) (-45/4) 27 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have h2 := quadratic_nonneg (4/5) (-125/6) (1/2) 27 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have hm1 := mul_nonneg (show 0 ≤ 2*a/5-5/3 by linarith)
    (sub_nonneg.mpr hm)
  have hm2 := mul_nonneg (show 0 ≤ 2*a/5-26/3 by linarith)
    (sub_nonneg.mpr hm)
  have hs := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ (a-1)/2+u+8 by linarith)
  constructor
  · nlinarith only [hE,h1,hm1,hs]
  · nlinarith only [hE,h2,hm2,hu]

/-- Odd near-width regime, including the sharp a=39 endpoint. -/
theorem odd_near_pair (a m u E : ℚ)
    (ha : 39 ≤ a) (hm : a ≤ m) (hu0 : 0 ≤ u)
    (hu : u ≤ 2*a/5+3/5) (hE : (a/3-3/2)*m-4 ≤ E) :
    (u+5)^2-5 ≤ E ∧ 9*(m+u)-61 ≤ E := by
  have h1 := quadratic_nonneg (13/75) (-299/50) (-759/25) 39 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have h2 := quadratic_nonneg (1/3) (-141/10) 48 39 a
    (by norm_num) (by norm_num) (by norm_num) ha
  have hm1 := mul_nonneg (show 0 ≤ a/3-3/2 by linarith)
    (sub_nonneg.mpr hm)
  have hm2 := mul_nonneg (show 0 ≤ a/3-21/2 by linarith)
    (sub_nonneg.mpr hm)
  have hs := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 2*a/5+3/5+u+10 by linarith)
  have hu' : u ≤ 2*a/5+1 := by linarith
  constructor
  · nlinarith only [hE,h1,hm1,hs]
  · nlinarith only [hE,h2,hm2,hu']

/-- Actual triple minrank budget at large widths, h=8. -/
theorem odd_far_triple (a m r₀ : ℚ)
    (ha : 27 ≤ a) (hm : 2*a ≤ m)
    (hr : 2*a*m/5-2*m/3-3 ≤ r₀) :
    3*m+2 ≤ r₀ ∧ 18*m-82 ≤ 2*(r₀-m) := by
  have H := mul_nonneg (show 0 ≤ a-27 by linarith)
    (show 0 ≤ m by linarith)
  have hm' : 54 ≤ m := by linarith
  constructor <;> nlinarith only [hr,H,hm']

/-- Actual triple minrank budget at near widths, h=10. -/
theorem odd_near_triple (a m r₀ : ℚ)
    (ha : 39 ≤ a) (hm : a ≤ m)
    (hr : a*m/3-m/2-4 ≤ r₀) :
    3*m+2 ≤ r₀ ∧ 22*m-122 ≤ 2*(r₀-m) := by
  have H := mul_nonneg (show 0 ≤ a-39 by linarith)
    (show 0 ≤ m by linarith)
  have hm' : 39 ≤ m := by linarith
  constructor <;> nlinarith only [hr,H,hm']

/-- The fixed even axes 16,18,20 at their exact analytic thresholds,
as in case (C) of the paper. -/
theorem even_middle_pair (a m u E : ℚ)
    (ha : (a=16 ∧ 240 ≤ m) ∨ (a=18 ∧ 77 ≤ m) ∨ (a=20 ∧ 54 ≤ m))
    (hu0 : 0 ≤ u) (hu : u ≤ a/2)
    (hE : (a/2-5/3)*m-a*(a-2)/4-3 ≤ E) :
    (u+4)^2-4 ≤ E ∧ 6*(m+u)-27 ≤ E := by
  have hs := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ a/2+u+8 by rcases ha with h|h|h <;> rcases h with ⟨rfl,_⟩ <;> linarith)
  rcases ha with ⟨rfl,hm⟩|⟨rfl,hm⟩|⟨rfl,hm⟩
  · constructor <;> nlinarith only [hE,hs,hu,hm]
  · constructor <;> nlinarith only [hE,hs,hu,hm]
  · constructor <;> nlinarith only [hE,hs,hu,hm]

/-- Fixed even-axis size-two tail (D), with no upper bound on d or m. -/
theorem even_tail_pair (d m u E : ℚ)
    (hd : 3 ≤ d) (hm : 4*d^3+4*d^2+4*d+10 ≤ m)
    (hu0 : 0 ≤ u) (hu : u ≤ d)
    (hE : d*m-d^2-2*d^3+2*d ≤ E) :
    (u+2)^2-2 ≤ E ∧ 2*(m+d)-3 ≤ E := by
  have hd0 : 0 ≤ d := by linarith
  have hcube := mul_nonneg hd0 (sq_nonneg d)
  have hm0 : 0 ≤ m := by nlinarith only [hm,hcube,sq_nonneg d,hd]
  have h1 := mul_nonneg (show 0 ≤ d-1 by linarith) hm0
  have h2 := mul_nonneg (show 0 ≤ d-3 by linarith) hm0
  have hs := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ d+u+4 by linarith)
  constructor
  · nlinarith only [hE,hm,h1,hs,hcube,sq_nonneg d,hd]
  · nlinarith only [hE,hm,h2,hs,hcube,sq_nonneg d,hd]

#print axioms pack_four
#print axioms pack_five
#print axioms rounding_bounds
#print axioms slack_bounds
#print axioms even_far_pair
#print axioms even_near_pair
#print axioms odd_far_pair
#print axioms odd_near_pair
#print axioms odd_far_triple
#print axioms odd_near_triple
#print axioms even_middle_pair
#print axioms even_tail_pair

end ResearchVerification.Friedland.SquareGroupedArithmetic

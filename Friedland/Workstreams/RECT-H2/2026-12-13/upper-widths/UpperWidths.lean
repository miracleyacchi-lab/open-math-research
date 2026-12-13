import RoutedWidth
namespace ResearchVerification.Friedland.RectH2.SlotWidth
open OrderedPathWitness

theorem remainder (a g u d b c r : ℕ)
    (ha : 0<a) (hg : 0<g)
    (hq : r=5*a+2*g) (hb : b=3*a+g) (hp : r=4*u+d) (hc : c=3*u+d)
    (hneed : r<a*d) (hroom : a*d≤g*u+r) (hmod : a*(d%u)≤r) :
    BoundedWitness b c r := by
  let k := min g (a*(d/u))
  have hk₁ : k≤g := min_le_left _ _
  have hk₂ : k≤a*(d/u) := min_le_right _ _
  have hr : a*d≤k*u+r := by
    unfold k
    rcases le_total g (a*(d/u)) with hh|hh
    · rw [min_eq_left hh];exact hroom
    rw [min_eq_right hh]
    nlinarith only [congrArg (fun x => a*x) (Nat.div_add_mod d u),hmod]
  have hk : 0<k := by
    by_contra! h
    have he : k=0 := by omega
    rw [he,zero_mul] at hr
    omega
  let n := (k-1)/a+1
  have hi : a*(n-1) ≤ k-1 := by
    unfold n
    rw [Nat.add_sub_cancel]
    exact Nat.mul_div_le _ _
  have hkn : k≤a*n := by
    have hh := Nat.div_add_mod (k-1) a
    have hm := Nat.mod_lt (k-1) ha
    unfold n
    rw [Nat.mul_add,mul_one]
    omega
  have hn : n≤d/u := by
    by_contra! he
    have he' := Nat.mul_le_mul_left a (show d/u≤n-1 by omega)
    omega
  exact criterion b c r a g u d n k hq hb hp hc hg (Nat.succ_pos _)
    (by omega) ((Nat.mul_le_mul_left u hn).trans (Nat.mul_div_le _ _))
    hkn hk₁ (by rw [← hp];exact hr)

theorem upper (b c : ℕ) (hb : 5≤b) (hs : b<c) (hc : c<2*(b-1))
    (ht : (2*b-c)^2≤4*expected b c) : BoundedWitness b c (expected b c) := by
  by_cases hsmall : b≤29
  · exact to29 b c hb hs hc hsmall
  by_cases he : c=b+1
  · subst c;exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  by_cases htest : GapBound.Test b c
  · exact GapBound.by_test b c hb (by omega) hc htest
  let r := expected b c
  let a := 2*b-r
  let k := 2*r-3*b
  let u := r-c
  let J := 3*c-2*r
  let t := 2*b-c
  obtain ⟨ha,hk,hu,hJ,hr₁,hb₁,hr₂,hc₁,_⟩ := global_path_parameters b c hb (by omega) hc
  change t^2≤4*r at ht
  have hdiv : a/k=u/J := by
    by_contra hn
    exact htest (.inl hn)
  have ht₀ : t=a+u := by omega
  have hak : a<k := by
    by_contra! he
    have he' : 1≤a/k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    rw [hdiv] at he'
    have hu' := (Nat.le_div_iff_mul_le hJ).mp he'
    have h₁ : 3*b≤4*t := by omega
    have h₂ : r≤2*b := by omega
    nlinarith only [ht,h₂,show 30≤b by omega,Nat.pow_le_pow_left h₁ 2]
  have huJ : u<J := by
    have h₀ := Nat.div_eq_of_lt hak
    rw [hdiv] at h₀
    exact (Nat.div_eq_zero_iff).mp h₀ |>.resolve_left (by omega)
  let g := k-a
  let d := J-u
  have hn : r<a*d := by
    by_contra! h
    apply htest
    right;left
    change (a%k)*(J-u%J)≤r
    rw [Nat.mod_eq_of_lt hak,Nat.mod_eq_of_lt huJ]
    exact h
  have hroom : a*d ≤ g*u+r := by
    have hrr : 3*b*c ≤ (b+c+1)*r := NarrowStrip.rank_budget b c
    have h₁ : a+g=k := by omega
    have h₂ : u+d=J := by omega
    have heq : a*d+(b+c)*r=g*u+3*b*c := by
      have hb' : b=3*a+g := by omega
      have hc' : c=3*u+d := by omega
      rw [hb',hc',add_mul]
      have hr' : r=5*a+2*g := by omega
      have hr'' : r=4*u+d := by omega
      nlinarith only [congrArg (fun x => (3*a+g)*x) hr'',congrArg (fun x => (3*u+d)*x) hr']
    nlinarith only [hrr,heq]
  have hmod : a*(d%u)≤r := by
    have h₁ := Nat.mul_le_mul_left a (Nat.mod_lt d hu).le
    rw [ht₀] at ht
    nlinarith only [ht,h₁,sq_nonneg ((a:ℤ)-u)]
  exact remainder a g u d b c r ha (by omega) (by omega) (by omega) (by omega)
    (by omega) hn hroom hmod
end ResearchVerification.Friedland.RectH2.SlotWidth

import ResearchVerification.Friedland.RectH2.UnequalFloorWitness

/-! Original paper 206ad431 §3 and f1228468 §5:
general unequal-floor witnesses from the original actual path
criterion and the exact dimension/slack identities. -/
namespace ResearchVerification.Friedland.RectH2.OrderedPathWitness

open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
open scoped Nat BigOperators

section Paths
variable {G H : Type} [Fintype G] [Fintype H]

/-- In the ordered case the actual residual kernel is zero. -/
theorem ordered_witness (s : G → ℕ) (t : H → ℕ)
    (b T q p : ℕ) (hpq : p≤q)
    (hq : Fintype.card (Index s 1)=q)
    (hp : Fintype.card (Index t 0)=p)
    (hb : Fintype.card (Output s ⊕ Input s)=b)
    (hT : Fintype.card (Output t ⊕ Input t)=T)
    (horder : ∀ g h,s g≤t h) : Witness b T q p := by
  classical
  have hz (g : G) (h : H) : s g-t h=0 :=
    Nat.sub_eq_zero_of_le (horder g h)
  apply LocalPathWitness.witness_of_paths s t b T q p hpq hq hp hb hT
  · intro g h
    rw [hz]
    exact Nat.zero_le _
  · simp only [hz,Finset.sum_const_zero,Nat.zero_le]

/-- The reverse-ordered residual dimension is exactly p minus the
signed slack. This is the original paper's dimension identity. -/
theorem reverse_budget (s : G → ℕ) (t : H → ℕ)
    (b T q p : ℕ)
    (hq : Fintype.card (Index s 1)=q)
    (hp : Fintype.card (Index t 0)=p)
    (hb : Fintype.card (Output s ⊕ Input s)=b)
    (hT : Fintype.card (Output t ⊕ Input t)=T)
    (horder : ∀ g h,t h≤s g) :
    ((∑ g : G, ∑ h : H,(s g-t h) : ℕ):ℤ) =
      (p:ℤ)-slack b T q p := by
  classical
  let U := ∑ g : G,s g
  let R := ∑ h : H,t h
  let K := Fintype.card G
  let J := Fintype.card H
  let k := ∑ g : G, ∑ h : H,(s g-t h)
  have hq' : q=3*U+2*K := by
    simpa only [index_card] using hq.symm
  have hp' : p=3*R+J := by
    simpa only [index_card,Nat.add_zero,one_mul] using hp.symm
  have hb' : b=2*U+K := by
    simpa only [factor_card] using hb.symm
  have hT' : T=2*R+J := by
    simpa only [factor_card] using hT.symm
  have hdim := GroupedPathKernel.grouped_kernel_dimension_of_reverse s t horder
  rw [GroupedPathKernel.grouped_kernel_dimension] at hdim
  change k+K*R=J*U at hdim
  have hdimz : (k:ℤ)+(K:ℤ)*R=(J:ℤ)*U := by exact_mod_cast hdim
  have hqz : (q:ℤ)=3*(U:ℤ)+2*(K:ℤ) := by exact_mod_cast hq'
  have hpz : (p:ℤ)=3*(R:ℤ)+(J:ℤ) := by exact_mod_cast hp'
  have hbz : (b:ℤ)=2*(U:ℤ)+(K:ℤ) := by exact_mod_cast hb'
  have hTz : (T:ℤ)=2*(R:ℤ)+(J:ℤ) := by exact_mod_cast hT'
  change (k:ℤ)=(p:ℤ)-slack b T q p
  have he : slack b T q p=(p:ℤ)+(K:ℤ)*R-(J:ℤ)*U := by
    unfold slack
    rw [hqz,hpz,hbz,hTz]
    ring
  rw [he]
  linarith only [hdimz]

/-- The original local cap and nonnegative slack suffice in the
reverse-ordered case. The actual tangent lemma supplies the factors. -/
theorem reverse_witness (s : G → ℕ) (t : H → ℕ)
    (b T q p : ℕ) (hpq : p≤q)
    (hq : Fintype.card (Index s 1)=q)
    (hp : Fintype.card (Index t 0)=p)
    (hb : Fintype.card (Output s ⊕ Input s)=b)
    (hT : Fintype.card (Output t ⊕ Input t)=T)
    (horder : ∀ g h,t h≤s g)
    (hcap : ∀ g h,s g-t h≤3*t h+1)
    (hslack : 0≤slack b T q p) : Witness b T q p := by
  classical
  apply LocalPathWitness.witness_of_paths s t b T q p hpq hq hp hb hT hcap
  have he := reverse_budget s t b T q p hq hp hb hT horder
  have hle : ((∑ g : G, ∑ h : H,(s g-t h) : ℕ):ℤ)≤(p:ℤ) := by
    linarith only [he,hslack]
  exact_mod_cast hle

end Paths

/-- Balanced original path lengths with a high and a low group. -/
def balanced (d a g : ℕ) : Fin a ⊕ Fin g → ℕ :=
  Sum.elim (fun _ => d+1) (fun _ => d)

theorem balanced_sum (d a g : ℕ) :
    (∑ i : Fin a ⊕ Fin g,balanced d a g i)=(d+1)*a+d*g := by
  simp [balanced,Fintype.sum_sum_type,Nat.mul_comm]

theorem balanced_bounds (d a g : ℕ) (i : Fin a ⊕ Fin g) :
    d≤balanced d a g i ∧ balanced d a g i≤d+1 := by
  rcases i with i|i
  · change d≤d+1 ∧ d+1≤d+1
    omega
  · change d≤d ∧ d≤d+1
    omega

/-- Both general unequal-floor cases of the original paper, when
the longer left floor satisfies the original path cap d≤4e.
The dimension parameters are the genuine partial tangent dimensions. -/
theorem balanced_floor_witness (d e a g B D b T q p : ℕ)
    (hpq : p≤q)
    (hq : q=3*((d+1)*a+d*g)+2*(a+g))
    (hb : b=2*((d+1)*a+d*g)+(a+g))
    (hp : p=3*((e+1)*B+e*D)+(B+D))
    (hT : T=2*((e+1)*B+e*D)+(B+D))
    (hfloor : d<e ∨ (e<d ∧ d≤4*e))
    (hslack : 0≤slack b T q p) : Witness b T q p := by
  let s := balanced d a g
  let t := balanced e B D
  have hq' : Fintype.card (Index s 1)=q := by
    simp only [s,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hq.symm
  have hp' : Fintype.card (Index t 0)=p := by
    simp only [t,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin,
      Nat.add_zero,one_mul]
    exact hp.symm
  have hb' : Fintype.card (Output s ⊕ Input s)=b := by
    rw [factor_card]
    simp only [s,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hb.symm
  have hT' : Fintype.card (Output t ⊕ Input t)=T := by
    rw [factor_card]
    simp only [t,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hT.symm
  rcases hfloor with hlt|⟨hlt,hcap⟩
  · apply ordered_witness s t b T q p hpq hq' hp' hb' hT'
    intro i j
    have hi := (balanced_bounds d a g i).2
    have hj := (balanced_bounds e B D j).1
    change balanced d a g i≤balanced e B D j
    omega
  · apply reverse_witness s t b T q p hpq hq' hp' hb' hT' ?_ ?_ hslack
    · intro i j
      have hi := (balanced_bounds d a g i).1
      have hj := (balanced_bounds e B D j).2
      change balanced e B D j≤balanced d a g i
      omega
    · intro i j
      have hi := (balanced_bounds d a g i).2
      have hj := (balanced_bounds e B D j).1
      change balanced d a g i-balanced e B D j≤3*balanced e B D j+1
      omega

/-- The zero-remainder equal-floor cases of the pinned outside-strip
proof. If A=0 the kernel is zero; if B=0 all left lengths exceed or
equal right lengths, the original slack bounds the residual, and the
difference of lengths is at most one. No new geometric premise. -/
theorem equal_floor_zero_witness (d a g B D b T q p : ℕ)
    (hpq : p≤q)
    (hq : q=3*((d+1)*a+d*g)+2*(a+g))
    (hb : b=2*((d+1)*a+d*g)+(a+g))
    (hp : p=3*((d+1)*B+d*D)+(B+D))
    (hT : T=2*((d+1)*B+d*D)+(B+D))
    (hzero : a=0 ∨ B=0) (hslack : 0≤slack b T q p) :
    Witness b T q p := by
  let s := balanced d a g
  let t := balanced d B D
  have hq' : Fintype.card (Index s 1)=q := by
    simp only [s,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hq.symm
  have hp' : Fintype.card (Index t 0)=p := by
    simp only [t,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin,
      Nat.add_zero,one_mul]
    exact hp.symm
  have hb' : Fintype.card (Output s ⊕ Input s)=b := by
    rw [factor_card]
    simp only [s,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hb.symm
  have hT' : Fintype.card (Output t ⊕ Input t)=T := by
    rw [factor_card]
    simp only [t,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hT.symm
  rcases hzero with ha|hB
  · apply ordered_witness s t b T q p hpq hq' hp' hb' hT'
    intro i j
    have hj := (balanced_bounds d B D j).1
    have hi : s i=d := by
      rcases i with i|i
      · have hz := i.isLt
        omega
      · rfl
    change s i≤t j
    rw [hi]
    exact hj
  · apply reverse_witness s t b T q p hpq hq' hp' hb' hT' ?_ ?_ hslack
    · intro i j
      have hi := (balanced_bounds d a g i).1
      have hj : t j=d := by
        rcases j with j|j
        · have hz := j.isLt
          omega
        · rfl
      change t j≤s i
      rw [hj]
      exact hi
    · intro i j
      have hi := (balanced_bounds d a g i).2
      have hj := (balanced_bounds d B D j).1
      change balanced d a g i-balanced d B D j≤3*balanced d B D j+1
      omega

/-- The original global arithmetic for every non-adjacent width:
the four path dimensions are positive, have the exact original
cardinalities, and obey u J ≤ 2 R K. -/
theorem global_path_parameters (b c : ℕ) (hb : 5≤b)
    (hs : b+2≤c) (hc : c<2*(b-1)) :
    let r := expected b c
    let u := 2*b-r
    let k := 2*r-3*b
    let R := r-c
    let J := 3*c-2*r
    0<u ∧ 0<k ∧ 0<R ∧ 0<J ∧
    r=3*u+2*k ∧ b=2*u+k ∧ r=3*R+J ∧ c=2*R+J ∧
    u*J≤2*R*k ∧ 0≤slack b c r r := by
  dsimp only
  let r := expected b c
  have hr : 3*b*c≤(b+c+1)*r := NarrowStrip.rank_budget b c
  have hrz : 3*(b:ℤ)*c≤((b:ℤ)+c+1)*(r:ℤ) := by exact_mod_cast hr
  have hrupper : r≤2*b-1 := by
    change expected b c≤2*b-1
    rw [expected_eq]
    apply (ceilDiv_le_iff_le_mul (by omega : 0<b+c+1)).mpr
    have he : ((2*b-1:ℕ):ℤ)=2*(b:ℤ)-1 := by omega
    have hgap := mul_nonneg (by positivity : 0≤(b:ℤ)+1)
      (by omega : 0≤2*(b:ℤ)-1-(c:ℤ))
    have hz : 3*(b:ℤ)*c≤((b:ℤ)+c+1)*(2*(b:ℤ)-1) := by
      nlinarith only [hgap]
    rw [← he] at hz
    exact_mod_cast hz
  have hrc : c<r := by
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_left
      (by exact_mod_cast hh : (r:ℤ)≤(c:ℤ))
      (by positivity : 0≤(b:ℤ)+c+1)
    have hg := mul_pos (by omega : 0<(c:ℤ))
      (by omega : 0<2*(b:ℤ)-c-1)
    nlinarith only [hrz,hm,hg]
  have hmin : ¬ 3*b*c≤(b+c+1)*(r-1) := by
    intro h
    have hh : expected b c≤r-1 := by
      rw [expected_eq]
      exact (ceilDiv_le_iff_le_mul (by omega : 0<b+c+1)).mpr h
    change r≤r-1 at hh
    omega
  have hminz : ((b:ℤ)+c+1)*((r:ℤ)-1)<3*(b:ℤ)*c := by
    have hn := lt_of_not_ge hmin
    have he : ((r-1:ℕ):ℤ)=(r:ℤ)-1 := by omega
    have hz : ((b:ℤ)+c+1)*((r-1:ℕ):ℤ)<3*(b:ℤ)*c := by
      exact_mod_cast hn
    rwa [he] at hz
  have hj : 2*r<3*c := by
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_right
      (by omega : 3*(c:ℤ)-2≤2*((r:ℤ)-1))
      (by positivity : 0≤(b:ℤ)+c+1)
    have hg := mul_nonneg (by positivity : 0≤3*(c:ℤ))
      (by omega : 0≤(c:ℤ)-b-2)
    have hg' : 0<7*(c:ℤ)-2*b-2 := by omega
    nlinarith only [hm,hg,hg',hminz]
  have hk := NarrowStrip.width_gap_le b c r (by omega) hc hr
  let u := 2*b-r
  let k := 2*r-3*b
  let R := r-c
  let J := 3*c-2*r
  have huR : u≤R := by dsimp [u,R,k,J]; omega
  have hJk : J≤2*k := by dsimp [J,k]; omega
  have hratio : u*J≤2*R*k := by
    calc
      u*J≤R*(2*k) := Nat.mul_le_mul huR hJk
      _=2*R*k := by ring
  have hslack : 0≤slack b c r r := by
    unfold slack
    nlinarith only [hrz]
  change 0<u ∧ 0<k ∧ 0<R ∧ 0<J ∧
    r=3*u+2*k ∧ b=2*u+k ∧ r=3*R+J ∧ c=2*R+J ∧
    u*J≤2*R*k ∧ 0≤slack b c r r
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hratio,hslack⟩ <;>
    dsimp [u,k,R,J] <;> omega

/-- At q=p all labels are actual full owners; the partial tangent
is the literal complex witness, with the same quantifier order. -/
theorem full_owner_witness (b T p : ℕ) (h : Witness b T p p) :
    ComplexWitness b T p := by
  let e : Fin p ≃ Fin p ⊕ Fin (p-p) :=
    (finCongr (by omega : p=p+(p-p))).trans finSumFinEquiv.symm
  have hown (i : Fin p ⊕ Fin (p-p)) : leftOwner i=true := by
    rcases i with i|i
    · rfl
    · have hi := i.isLt
      omega
  obtain ⟨x,y,z,hs⟩ := reindex_labels e
    (leftOwner (R:=Fin p) (S:=Fin (p-p))) h
  refine ⟨x,y,z,?_⟩
  intro A
  obtain ⟨u,v,w,ht⟩ := hs A
  refine ⟨u,v,w,?_⟩
  intro i j k
  simpa only [Function.comp_apply,hown,if_true] using ht i j k

#print axioms ordered_witness
#print axioms reverse_budget
#print axioms reverse_witness
#print axioms balanced_sum
#print axioms balanced_bounds
#print axioms balanced_floor_witness
#print axioms equal_floor_zero_witness
#print axioms global_path_parameters
#print axioms full_owner_witness
end ResearchVerification.Friedland.RectH2.OrderedPathWitness

import ResearchVerification.Friedland.RectH2.DenseSupportMoments
import ResearchVerification.Friedland.RectH2.UnequalFloorWitness
import ResearchVerification.Friedland.RectH2.AlignedSingleProduct
import ResearchVerification.Friedland.RectH2.OrderedPathWitness

/-! Original f1228468 §4, dense-right gate. Choose triple/pair
supports on the left and triple/pair or pair/singleton supports on
the right, respecting the exact q,p,b,T dimensions. The reciprocal
cross criterion is supplied by the actual three-moment support lemma. -/
namespace ResearchVerification.Friedland.RectH2.DenseSupportWitness

open Matrix WeightedMoments PartialTangent LocalParameters
  ConormalElimination DenseInverseLift DenseSupportMoments
open scoped BigOperators

section Chart
variable {G H : Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

/-- Full actual partial tangent for any such support partitions with
the indicated shared owner labels. -/
theorem spans_of_supports (a : G → ℕ) (b : H → ℕ) {J : Type} [Fintype J]
    (e : Output b ⊕ J ≃ Output a)
    (ha : ∀ g,a g≤2) (hb : ∀ h,b h≤2)
    (own : Output a → Bool) (hown : ∀ o : Output b,own (e (.inl o))=true) :
    Spans (I:=Fin 3) (J:=Input a) (K:=Input b) own := by
  classical
  let x : Output a → ℂ := fun n => (((Fintype.equivFin (Output a) n).val+1 : ℕ):ℂ)
  let d : Output b → Output a := fun o => e (.inl o)
  let y : Output b → ℂ := x ∘ d
  have hx : Function.Injective x := by
    intro i j he
    apply (Fintype.equivFin (Output a)).injective
    apply Fin.ext
    have hh : (Fintype.equivFin (Output a) i).val+1 =
        (Fintype.equivFin (Output a) j).val+1 := by
      change (((Fintype.equivFin (Output a) i).val+1 : ℕ):ℂ) =
        (((Fintype.equivFin (Output a) j).val+1 : ℕ):ℂ) at he
      exact_mod_cast he
    omega
  have hn : ∀ n,x n≠0 := by
    intro n
    change (((Fintype.equivFin (Output a) n).val+1 : ℕ):ℂ)≠0
    exact_mod_cast (Nat.succ_ne_zero (Fintype.equivFin (Output a) n).val)
  have hy : Function.Injective y := by
    intro i j he
    exact Sum.inl.inj (e.injective (hx he))
  have hny : ∀ o,y o≠0 := fun o => hn (d o)
  let P := support a
  let Q := (support b).transpose
  let Y := factor a
  let Z := factor b
  let z : Output a → Input b → ℂ :=
    fun n k => (e.symm n).elim (fun o => Z o k) (fun _ => 0)
  have hz : rightFactors d z=Z.transpose := by
    ext k o
    simp only [rightFactors,Matrix.of_apply,z,d,Equiv.symm_apply_apply,
      Sum.elim_inl,Matrix.transpose_apply]
  have hP : P*leftFactors Y=0 := factor_annihilator a
  have hQ : rightFactors d z*Q=0 := by
    rw [hz]
    simpa only [Z,Q,Matrix.transpose_mul,Matrix.transpose_zero] using
      congrArg (fun M : Matrix H (Input b) ℂ => M.transpose) (factor_annihilator b)
  have hL : leftInverse a*leftFactors Y=1 := factor_left_inverse a
  have hR : rightFactors d z*(leftInverse b).transpose=1 := by
    rw [hz]
    simpa only [Z,Matrix.transpose_mul,Matrix.transpose_one] using
      congrArg (fun M : Matrix (Input b) (Input b) ℂ => M.transpose)
        (factor_left_inverse b)
  have hkill : ∀ M : Matrix (Output a) (Output b) ℂ,
      P*M=0 → M*Q=0 → P*diagonal x*M=0 →
      M*diagonal (x ∘ d)*Q=0 →
      (P*diagonal (fun n => (x n)⁻¹))*M*
        (diagonal (fun o => (x (d o))⁻¹)*Q)=0 → M=0 := by
    intro M h0 h1 h2 h3 h4
    exact reciprocal_cross_kill a b x y ha hb hx hy hn hny M h0 h1 h2 h3 h4
  obtain ⟨eps,_,hspan⟩ := exists_inverse_tangent P Q own d hown x hx hn Y z
    hP hQ (leftInverse a) (leftInverse b).transpose hL hR hkill
  exact ⟨_,Y,z,hspan⟩

/-- Reindex the actual factors and owners to the original natural
dimensions, without adding any tangent points. -/
theorem witness_of_supports (a : G → ℕ) (b : H → ℕ)
    (B T q p : ℕ) (hpq : p≤q)
    (hq : Fintype.card (Output a)=q) (hp : Fintype.card (Output b)=p)
    (hB : Fintype.card (Input a)=B) (hT : Fintype.card (Input b)=T)
    (ha : ∀ g,a g≤2) (hb : ∀ h,b h≤2) :
    Witness B T q p := by
  classical
  have hc : Fintype.card (Output b ⊕ Fin (q-p))=Fintype.card (Output a) := by
    rw [Fintype.card_sum,Fintype.card_fin,hq,hp]
    omega
  let e : Output b ⊕ Fin (q-p) ≃ Output a := Fintype.equivOfCardEq hc
  let own : Output a → Bool :=
    (leftOwner (R:=Output b) (S:=Fin (q-p))) ∘ e.symm
  have hown (o : Output b) : own (e (.inl o))=true := by
    simp [own,leftOwner]
  have hs := spans_of_supports a b e ha hb own hown
  let ep : Fin p ≃ Output b :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hp])
  let eR : Fin p ⊕ Fin (q-p) ≃ Output a :=
    (ep.sumCongr (Equiv.refl (Fin (q-p)))).trans e
  have hlabels : own ∘ eR=leftOwner (R:=Fin p) (S:=Fin (q-p)) := by
    funext n
    cases n <;> simp [own,eR,leftOwner]
  have hr := reindex_labels eR own hs
  rw [hlabels] at hr
  let eJ : Fin B ≃ Input a := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hB])
  let eK : Fin T ≃ Input b := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hT])
  exact LocalPathWitness.reindex_axes eJ eK _ hr

end Chart

/-- Triple, pair, singleton supports have respectively two, one,
zero free factor coordinates. -/
def smallLengths (u v w : ℕ) : Fin u ⊕ (Fin v ⊕ Fin w) → ℕ :=
  Sum.elim (fun _ => 2) (Sum.elim (fun _ => 1) (fun _ => 0))

theorem small_le_two (u v w : ℕ) (i : Fin u ⊕ (Fin v ⊕ Fin w)) :
    smallLengths u v w i≤2 := by
  rcases i with i|i|i
  · exact le_rfl
  · exact Nat.le_succ 1
  · exact Nat.zero_le _

theorem small_input_card (u v w : ℕ) :
    Fintype.card (Input (smallLengths u v w))=2*u+v := by
  simp only [Input,Fintype.card_sigma,Fintype.card_fin]
  simp [smallLengths,Fintype.sum_sum_type,Nat.mul_comm]

theorem small_output_card (u v w : ℕ) :
    Fintype.card (Output (smallLengths u v w))=3*u+2*v+w := by
  have H : Fintype.card (Output (smallLengths u v w)) =
      Fintype.card (Input (smallLengths u v w))+
        Fintype.card (Fin u ⊕ (Fin v ⊕ Fin w)) := by
    simp [Output,Input,Fintype.card_sigma,Finset.sum_add_distrib]
  rw [H,small_input_card]
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

/-- The exact dense-right gate of the original proof. On the right
the positive part of 2T-p counts triples; when p≥2T the extra
p-2T labels are singleton supports instead. -/
theorem dense_gate (b T q p : ℕ) (h : NarrowChart b T q p)
    (hd : DenseRight T p) : Witness b T q p := by
  have hl0 := h.left_pos
  have hl1 := h.left_small
  unfold leftU at hl0
  unfold leftU leftL at hl1
  have hr0 : (3:ℤ)*T≤2*(p:ℤ) := by
    unfold DenseRight rightV rightR at hd
    omega
  let ul := 2*b-q
  let vl := 2*q-3*b
  let ur := 2*T-p
  let vr := T-2*ur
  let wr := p-2*T
  have hb : 2*ul+vl=b := by dsimp [ul,vl]; omega
  have hq : 3*ul+2*vl=q := by dsimp [ul,vl]; omega
  have hT : 2*ur+vr=T := by dsimp [ur,vr]; omega
  have hp : 3*ur+2*vr+wr=p := by dsimp [ur,vr,wr]; omega
  apply witness_of_supports (smallLengths ul vl 0) (smallLengths ur vr wr)
    b T q p h.owners_le
  · rw [small_output_card,add_zero]
    exact hq
  · rw [small_output_card]
    exact hp
  · rw [small_input_card]
    exact hb
  · rw [small_input_card]
    exact hT
  · exact small_le_two ul vl 0
  · exact small_le_two ur vr wr

/-- Supply the dense and unequal gates in the already implemented
paper assembly. The other three geometric gates remain explicit. -/
theorem exact_of_three_gates
    (outside : ∀ b c : ℕ,5≤b → b+1<c → c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
        ComplexWitness b c (expected b c))
    (aligned : ∀ b T q p : ℕ,NarrowChart b T q p →
      Aligned T p → Witness b T q p)
    (unbalanced : ∀ b T q p : ℕ,NarrowChart b T q p →
      Unbalanced T p → Witness b T q p) : H2Exact :=
  UnequalFloorWitness.exact_of_four_gates outside dense_gate aligned unbalanced

/-- Realize the exact aligned floor-zero dimensions using the
original shared/extra owner labeling and the actual common pole
chart. The assumptions are only the arithmetic budgets. -/
theorem binary_aligned_witness (a g u d b T q p : ℕ)
    (hga : g≤a) (hud : u≤d) (hpq : p≤q)
    (hq : q=5*a+2*g) (hb : b=3*a+g)
    (hp : p=4*u+d) (hT : T=3*u+d)
    (hbudget : a*d-g*u≤p) : Witness b T q p := by
  classical
  let s : Fin a ⊕ Fin g → ℕ := AlignedSingleProduct.binaryLength
  let t : Fin u ⊕ Fin d → ℕ := AlignedSingleProduct.binaryLength
  have hs : (∑ i : Fin a ⊕ Fin g,s i)=a := by
    simp [s,AlignedSingleProduct.binaryLength,Fintype.sum_sum_type]
  have ht : (∑ i : Fin u ⊕ Fin d,t i)=u := by
    simp [t,AlignedSingleProduct.binaryLength,Fintype.sum_sum_type]
  have hq' : Fintype.card (Index s 1)=q := by
    rw [UnequalFloorWitness.index_card,hs]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hp' : Fintype.card (Index t 0)=p := by
    rw [UnequalFloorWitness.index_card,ht]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hb' : Fintype.card (Output s ⊕ Input s)=b := by
    rw [UnequalFloorWitness.factor_card,hs]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hT' : Fintype.card (Output t ⊕ Input t)=T := by
    rw [UnequalFloorWitness.factor_card,ht]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  let f : Fin g → Fin a := fun i => ⟨i.val,i.isLt.trans_le hga⟩
  let h : Fin u → Fin d := fun i => ⟨i.val,i.isLt.trans_le hud⟩
  have hf : Function.Injective f := fun i j he => Fin.ext
    (congrArg (fun k : Fin a => k.val) he)
  have hh : Function.Injective h := fun i j he => Fin.ext
    (congrArg (fun k : Fin d => k.val) he)
  have hc : Fintype.card (PolynomialRightChart.Nodes t ⊕ Fin (q-p))=
      Fintype.card (Index s 1) := by
    change Fintype.card (Index t 0 ⊕ Fin (q-p))=Fintype.card (Index s 1)
    rw [Fintype.card_sum,Fintype.card_fin,hp',hq']
    omega
  let e : PolynomialRightChart.Nodes t ⊕ Fin (q-p) ≃ Index s 1 :=
    Fintype.equivOfCardEq hc
  let own : Index s 1 → Bool :=
    (leftOwner (R:=PolynomialRightChart.Nodes t) (S:=Fin (q-p))) ∘ e.symm
  have hown (o : PolynomialRightChart.Nodes t) : own (e (.inl o))=true := by
    simp [own,leftOwner]
  have hcap : Fintype.card (Fin a)*Fintype.card (Fin d)-
      Fintype.card (Fin g)*Fintype.card (Fin u)≤
        Fintype.card (PolynomialRightChart.Nodes t) := by
    change Fintype.card (Fin a)*Fintype.card (Fin d)-
      Fintype.card (Fin g)*Fintype.card (Fin u)≤Fintype.card (Index t 0)
    rw [hp']
    simpa only [Fintype.card_fin] using hbudget
  have hspan := AlignedSingleProduct.spans_of_aligned_chart f h hf hh e own hown hcap
  let ep : Fin p ≃ PolynomialRightChart.Nodes t :=
    Fintype.equivOfCardEq (by
      change Fintype.card (Fin p)=Fintype.card (Index t 0)
      rw [Fintype.card_fin,hp'])
  let eR : Fin p ⊕ Fin (q-p) ≃ Index s 1 :=
    (ep.sumCongr (Equiv.refl (Fin (q-p)))).trans e
  have hlabels : own ∘ eR=leftOwner (R:=Fin p) (S:=Fin (q-p)) := by
    funext n
    cases n <;> simp [own,eR,leftOwner]
  have hspan' := reindex_labels eR own hspan
  rw [hlabels] at hspan'
  let eJ : Fin b ≃ Output s ⊕ Input s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hb'])
  let eK : Fin T ≃ Output t ⊕ Input t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hT'])
  exact LocalPathWitness.reindex_axes eJ eK _ hspan'

/-- Exact original aligned gate for every narrow-strip chart.
No geometric hypothesis remains in this declaration. -/
theorem aligned_gate (b T q p : ℕ) (h : NarrowChart b T q p)
    (ha : Aligned T p) : Witness b T q p := by
  let a := (A b q).toNat
  let g := (G b q).toNat
  let u := (B T p).toNat
  let d := (D T p).toNat
  have ha0 : 0≤A b q := le_of_lt h.left_pos
  have hg0 : 0≤G b q := le_of_lt h.positive_G
  have hu0 : 0≤B T p := le_of_lt ha.1
  have hd0 : 0≤D T p := hu0.trans ha.2.2
  have ha' : (a:ℤ)=A b q := Int.toNat_of_nonneg ha0
  have hg' : (g:ℤ)=G b q := Int.toNat_of_nonneg hg0
  have hu' : (u:ℤ)=B T p := Int.toNat_of_nonneg hu0
  have hd' : (d:ℤ)=D T p := Int.toNat_of_nonneg hd0
  have hbudget := AlignedSingleProduct.aligned_budget b T q p h ha
  change g≤a ∧ u≤d ∧ a*d-g*u≤p at hbudget
  obtain ⟨hga,hud,hcap⟩ := hbudget
  have hqz : (q:ℤ)=5*(a:ℤ)+2*(g:ℤ) := by
    rw [ha',hg']
    exact (signed_identities b T q p).1
  have hbz : (b:ℤ)=3*(a:ℤ)+(g:ℤ) := by
    rw [ha',hg']
    exact (signed_identities b T q p).2.1
  have hpz : (p:ℤ)=4*(u:ℤ)+(d:ℤ) := by
    rw [hu',hd']
    exact (signed_identities b T q p).2.2.1
  have hTz : (T:ℤ)=3*(u:ℤ)+(d:ℤ) := by
    rw [hu',hd']
    exact (signed_identities b T q p).2.2.2.1
  exact binary_aligned_witness a g u d b T q p hga hud h.owners_le
    (by exact_mod_cast hqz) (by exact_mod_cast hbz)
    (by exact_mod_cast hpz) (by exact_mod_cast hTz) hcap

/-- Source assembly with the aligned, dense, unequal and adjacent
branches supplied. The outside-strip and unbalanced gates remain. -/
theorem exact_of_two_gates
    (outside : ∀ b c : ℕ,5≤b → b+1<c → c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
        ComplexWitness b c (expected b c))
    (unbalanced : ∀ b T q p : ℕ,NarrowChart b T q p →
      Unbalanced T p → Witness b T q p) : H2Exact :=
  exact_of_three_gates outside aligned_gate unbalanced

/-- Original f1228468 §5, direct Euclidean floor-zero aligned case.
This uses the already assembled one-pole witness with the original
full-owner dimensions; no additional geometric hypothesis. -/
theorem direct_floor_zero_aligned (b c : ℕ) (hb : 5≤b)
    (hs : b+2≤c) (hc : c<2*(b-1)) :
    let r := expected b c
    let u := 2*b-r
    let k := 2*r-3*b
    let R := r-c
    let J := 3*c-2*r
    u<k → R<J → k-u≤u → R≤J-R → ComplexWitness b c r := by
  dsimp only
  let r := expected b c
  let u := 2*b-r
  let k := 2*r-3*b
  let R := r-c
  let J := 3*c-2*r
  let g := k-u
  let d := J-R
  intro hleft hright hga hRd
  change u<k at hleft
  change R<J at hright
  change g≤u at hga
  change R≤d at hRd
  have hpar := OrderedPathWitness.global_path_parameters b c hb hs hc
  change 0<u ∧ 0<k ∧ 0<R ∧ 0<J ∧
    r=3*u+2*k ∧ b=2*u+k ∧ r=3*R+J ∧ c=2*R+J ∧
    u*J≤2*R*k ∧ 0 ≤ LocalParameters.slack b c r r at hpar
  obtain ⟨hu,hk,hR,hJ,hq0,hb0,hp0,hT0,_,hS⟩ := hpar
  have hg : u+g=k := by dsimp [g]; omega
  have hd : R+d=J := by dsimp [d]; omega
  have hA : (u:ℤ)=LocalParameters.A b r := by
    unfold LocalParameters.A leftU
    dsimp [u]
    omega
  have hK : (k:ℤ)=leftK b r := by
    unfold leftK leftL leftU
    dsimp [k]
    omega
  have hG : (g:ℤ)=LocalParameters.G b r := by
    have he : (g:ℤ)=(k:ℤ)-(u:ℤ) := by dsimp [g]; omega
    rw [he,hK,hA]
    rfl
  have hB : (R:ℤ)=LocalParameters.B c r := by
    unfold LocalParameters.B rightR
    dsimp [R]
    omega
  have hJz : (J:ℤ)=rightJ c r := by
    unfold rightJ rightV rightR
    dsimp [J]
    omega
  have hD : (d:ℤ)=LocalParameters.D c r := by
    have he : (d:ℤ)=(J:ℤ)-(R:ℤ) := by dsimp [d]; omega
    rw [he,hJz,hB]
    rfl
  have he := (signed_identities b c r r).2.2.2.2
  rw [← hA,← hG,← hB,← hD] at he
  have hcapz : (u:ℤ)*d≤(g:ℤ)*R+r := by
    linarith only [he,hS]
  have hcap : u*d≤g*R+r := by exact_mod_cast hcapz
  have hW : Witness b c r r :=
    binary_aligned_witness u g R d b c r r hga hRd le_rfl
      (by omega) (by omega) (by omega) (by omega) (by omega)
  exact OrderedPathWitness.full_owner_witness b c r hW

/-- The direct cases already supplied by the faithful implementation
of f1228468 §5. The residual outside-strip obligation excludes these
actual solved-by-source branches; it is not a new external split. -/
def DirectSimpleCase (b c : ℕ) : Prop :=
  let r := expected b c
  let u := 2*b-r
  let k := 2*r-3*b
  let R := r-c
  let J := 3*c-2*r
  (u/k<R/J ∨ (R/J<u/k ∧ 0<R/J) ∨
    (u/k=R/J ∧ (u%k=0 ∨ R%J=0))) ∨
  (u<k ∧ R<J ∧ k-u≤u ∧ R≤J-R)

theorem direct_simple_complex (b c : ℕ) (hb : 5≤b)
    (hs : b+2≤c) (hc : c<2*(b-1))
    (hcase : DirectSimpleCase b c) : ComplexWitness b c (expected b c) := by
  unfold DirectSimpleCase at hcase
  dsimp only at hcase
  rcases hcase with hfloor|⟨hl,hr,hga,hBd⟩
  · exact complex_of_bounded
      (OrderedPathWitness.global_simple_floor_exact b c hb hs hc hfloor)
  · exact direct_floor_zero_aligned b c hb hs hc hl hr hga hBd

/-- More precise final endpoint: the outside-strip obligation is
only the original residual cases after the direct ordered and
floor-zero aligned branches. The other obligation is unchanged. -/
theorem exact_of_remaining_gates
    (outside : ∀ b c : ℕ,5≤b → b+1<c → c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
      ¬ DirectSimpleCase b c → ComplexWitness b c (expected b c))
    (unbalanced : ∀ b T q p : ℕ,NarrowChart b T q p →
      Unbalanced T p → Witness b T q p) : H2Exact := by
  apply exact_of_two_gates ?_ unbalanced
  intro b c hb hbc hc hstrip
  by_cases hcase : DirectSimpleCase b c
  · exact direct_simple_complex b c hb (by omega) hc hcase
  · exact outside b c hb hbc hc hstrip hcase

#print axioms direct_floor_zero_aligned
#print axioms direct_simple_complex
#print axioms exact_of_remaining_gates
#print axioms binary_aligned_witness
#print axioms aligned_gate
#print axioms exact_of_two_gates
#print axioms spans_of_supports
#print axioms witness_of_supports
#print axioms small_le_two
#print axioms small_input_card
#print axioms small_output_card
#print axioms dense_gate
#print axioms exact_of_three_gates
end ResearchVerification.Friedland.RectH2.DenseSupportWitness

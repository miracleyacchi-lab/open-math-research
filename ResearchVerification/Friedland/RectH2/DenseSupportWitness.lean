import ResearchVerification.Friedland.RectH2.DenseSupportMoments
import ResearchVerification.Friedland.RectH2.UnequalFloorWitness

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

#print axioms spans_of_supports
#print axioms witness_of_supports
#print axioms small_le_two
#print axioms small_input_card
#print axioms small_output_card
#print axioms dense_gate
#print axioms exact_of_three_gates
end ResearchVerification.Friedland.RectH2.DenseSupportWitness

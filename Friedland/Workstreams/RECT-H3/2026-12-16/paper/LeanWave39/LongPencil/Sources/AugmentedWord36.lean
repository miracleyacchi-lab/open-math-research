import FlagAssembly34

/-! Adjoin the entire marked tangent block to the single word before
    taking a pencil. The new maximum can coexist with maximal word
    rank: symmetry is restored by orbit interpolation after taking the
    common open of two polynomial pencils. -/
namespace RectangularH3.FortyEight
open Matrix Module MvPolynomial
noncomputable section
variable {I J U R : Type*} {r a b c H J₀ : ℕ}

def joinCols36 (A : Matrix I J R) (B : Matrix I U R) : Matrix I (J ⊕ U) R :=
  Matrix.of fun i => Sum.elim (A i) (B i)

theorem join_range36 [Fintype J] [Fintype U] (A : Matrix I J ℂ) (B : Matrix I U ℂ) :
    LinearMap.range (joinCols36 A B).mulVecLin =
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j|j,rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self j))
    · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self j))
  · refine sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨j,rfl⟩
      exact ⟨.inl j,rfl⟩
    · rintro _ ⟨j,rfl⟩
      exact ⟨.inr j,rfl⟩

def coordFn36 (r a b c : ℕ) : Eqns30 r a b c :=
  fun p j k => if p.1=j then (if p.2=k then 1 else 0) else 0

theorem coord_map36 (z : TripleMarks28 r a b c → ℂ) :
    sectionMap28 z (coordFn36 r a b c) = flat28 a b := by
  classical
  refine LinearMap.ext fun x => ?_
  funext ⟨j,k⟩
  simp [coordFn36,sectionMap28,flat28,ite_mul,apply_ite]

def arm36 (a b c : ℕ) (i : Fin r) := localEq30 (coordFn36 r a b c) i
def joint36 (u : KernelWord31 r a b c) (i : Fin r) :=
  joinCols36 (wordMatrix31 u) (arm36 a b c i)

theorem arm_range36 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    LinearMap.range ((arm36 a b c i).map (eval z)).mulVecLin =
      (LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map (flat28 a b) := by
  have h := local_equation30 (coordFn36 r a b c) i z
  rw [coord_map36] at h
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact ⟨_,in_tangent30 _ _ _,(h v).symm⟩
  · rintro _ ⟨_,⟨⟨x,y⟩,rfl⟩,rfl⟩
    exact ⟨Sum.elim x y,h _⟩

theorem joint_eval36 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    (joint36 u i).map (eval z) =
      joinCols36 ((wordMatrix31 u).map (eval z)) ((arm36 a b c i).map (eval z)) := by
  apply Matrix.ext
  rintro p (j|j) <;> rfl

theorem joint_rank36 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    Gale.rankC ((joint36 u i).map (eval z)) =
      finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map (wordSpace31 u z).mkQ)
        + finrank ℂ (wordSpace31 u z) := by
  have hinj : Function.Injective (flat28 a b) := by
    intro v w he
    funext j k
    exact congrFun he (j,k)
  let S := wordSpace31 u z
  let T := LinearMap.range (pairMap28 (z ∘ Sum.inl) i)
  have h := (Submodule.equivMapOfInjective (flat28 a b) hinj (S ⊔ T : Submodule ℂ _)).finrank_eq
  unfold Gale.rankC
  rw [joint_eval36,join_range36,word_range31,arm_range36,← Submodule.map_sup,quotient_sum31]
  exact h.symm

theorem line_ranks36 [Fintype I] [Fintype J] [Fintype U] (A B : Matrix I J ℂ)
    (T : Matrix I U ℂ) :
    ∃ t : ℂ, Gale.rankC A ≤ Gale.rankC (A+t • B) ∧
      Gale.rankC (joinCols36 (A+B) T) ≤ Gale.rankC (joinCols36 (A+t • B) T) := by
  let P : Matrix I J (MvPolynomial Unit ℂ) :=
    Matrix.of fun i j => C (A i j) + X () * C (B i j)
  let Q := joinCols36 P (T.map C)
  have he (x : Unit → ℂ) : P.map (eval x) = A+x () • B := by
    apply Matrix.ext
    intro i j
    simp [P]
  have hq (x : Unit → ℂ) : Q.map (eval x) = joinCols36 (A+x () • B) T := by
    rw [← he x]
    apply Matrix.ext
    rintro i (j|j)
    · rfl
    · simp [Q,joinCols36]
  obtain ⟨x,hP,hQ⟩ := ((max_rank28 P).and (max_rank28 Q)).nonempty
  have h₁ := hP 0
  have h₂ := hQ 1
  rw [he,he,Pi.zero_apply,zero_smul,add_zero] at h₁
  rw [hq,hq,Pi.one_apply,one_smul] at h₂
  exact ⟨x (),h₁,h₂⟩

theorem direction36 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (v : Vel28 r a b c → ℂ) (t : ℂ) (w : KernelWord31 r a b c)
    (h : eval z ∘ w = eval z ∘ u + t • v) :
    (wordMatrix31 w).map (eval z) = (wordMatrix31 u).map (eval z) + t • wordSlope32 z v := by
  apply Matrix.ext
  rintro ⟨j,k⟩ i
  cases i with
  | inl i => simp [wordSlope32,wordMatrix31]
  | inr i =>
    change sectionValue28 z (wordPoly31 w i) j k =
      sectionValue28 z (wordPoly31 u i) j k + t * component28 z i v j k
    rw [word_value31,word_value31,h,map_add,map_smul]
    rfl

def JointMax36 (r a b c J₀ : ℕ) : Prop :=
  ∀ (v : KernelWord31 r a b c) z i, WordSym31 v → WordKer31 v →
    Gale.rankC ((joint36 v i).map (eval z)) ≤ J₀

theorem joint_maximum36 (hs : Strict a b c) (hf : ¬ SpanAt a b c) :
    ∃ (u : KernelWord31 (expected a b c) a b c) (H J₀ : ℕ), WordSym31 u ∧ WordKer31 u ∧
      0 < H ∧ H < deficit a b c ∧ WordMax32 (expected a b c) a b c H ∧
      JointMax36 (expected a b c) a b c J₀ ∧ Contact.Generic (fun z =>
        finrank ℂ (wordSpace31 u z) = expected a b c + H ∧
          ∀ i, Gale.rankC ((joint36 u i).map (eval z)) = J₀) := by
  classical
  let r := expected a b c
  have hr := expected_pos_lt_product hs
  obtain ⟨u,H,hu,hk,hH,hE,hmax,hd⟩ := word_maximum32 hs hf
  let P (n : ℕ) := ∃ (v : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) (i : Fin r),
    WordSym31 v ∧ WordKer31 v ∧ Gale.rankC ((joint36 v i).map (eval z)) = n
  have hb (n) (hn : P n) : n ≤ b*a := by
    obtain ⟨v,z,i,_,_,rfl⟩ := hn
    unfold Gale.rankC
    apply (Submodule.finrank_le _).trans
    simp
  obtain ⟨x,hx⟩ := hd.nonempty
  let i₀ : Fin r := ⟨0,hr.1⟩
  have hp : P (Gale.rankC ((joint36 u i₀).map (eval x))) := ⟨u,x,i₀,hu,hk,rfl⟩
  let J := Nat.findGreatest P (b*a)
  have hn : P J := Nat.findGreatest_spec (hb _ hp) hp
  have hj : JointMax36 r a b c J := by
    intro v z i hvs hvk
    have h : P (Gale.rankC ((joint36 v i).map (eval z))) := ⟨v,z,i,hvs,hvk,rfl⟩
    exact Nat.le_findGreatest (hb _ h) h
  obtain ⟨v,y,i,hv,hvk,hy⟩ := hn
  obtain ⟨z,⟨⟨hz,hi⟩,hm⟩,hjm⟩ := (((hd.and (lift_open28
    (radial_independent28 hr.2.le))).and (max_rank28 (jac28 r a b c))).and
    (max_rank28 (joint36 v i))).nonempty
  let e := eval z ∘ v - eval z ∘ u
  have he : e ∈ jacKernel28 z := (jacKernel28 z).sub_mem (hvk z) (hk z)
  obtain ⟨t,h₁,h₂⟩ := line_ranks36 ((wordMatrix31 u).map (eval z)) (wordSlope32 z e)
    ((arm36 a b c i).map (eval z))
  obtain ⟨s,hsz,hss,hsk⟩ := orbit_kernel31 z hi hm _ ((jacKernel28 z).add_mem (hk z)
    ((jacKernel28 z).smul_mem t he))
  have hve := direction36 u z e 1 v (by rw [one_smul];unfold e;rw [add_comm,sub_add_cancel])
  rw [one_smul] at hve
  rw [← direction36 u z e t s hsz,← word_rank31,← word_rank31,hz] at h₁
  rw [← hve,← direction36 u z e t s hsz,← joint_eval36,← joint_eval36] at h₂
  have h₃ : J ≤ Gale.rankC ((joint36 s i).map (eval z)) := hy.ge.trans ((hjm y).trans h₂)
  obtain ⟨w,hw⟩ := word_uniform_cost31 s hss hr.1
  refine ⟨s,H,J,hss,hsk,hH,hE,hmax,hj,?_⟩
  apply (((max_rank28 (wordMatrix31 s)).and (max_rank28 (joint36 s i))).and hw).mono
  rintro m ⟨⟨hw₁,hj₁⟩,hm₁⟩
  have hdim : finrank ℂ (wordSpace31 s m) = r+H := by
    refine le_antisymm (hmax s m hss hsk) (h₁.trans ?_)
    rw [word_rank31,word_rank31]
    exact hw₁ z
  refine ⟨hdim,fun j => le_antisymm (hj s m j hss hsk) ?_⟩
  have hx' := h₃.trans (hj₁ z)
  rw [joint_rank36,hm₁ i] at hx'
  rw [joint_rank36,hm₁ j]
  exact hx'

#print axioms join_range36
#print axioms coord_map36
#print axioms arm_range36
#print axioms joint_rank36
#print axioms line_ranks36
#print axioms direction36
#print axioms joint_maximum36
end
end RectangularH3.FortyEight

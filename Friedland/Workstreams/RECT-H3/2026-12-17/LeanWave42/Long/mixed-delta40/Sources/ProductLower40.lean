import AxialCost40
import MixedCeiling40

/-! A cheap Hessian label has a quadratically large product record,
provided both support projections are large. This is a lower bound
*before* taking the common quotient. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r M v : ℕ}

theorem test_kernel40 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (i : Fin r) (x : Pair31 a b) (hx : hessProjection38 u z i x = 0) :
    x ∈ raised40 u z i := by
  let Q := radialSpan28 z
  let S := wordSpanQ31 u z
  have hm : Q.mkQ x ∈ (localSpace38 u z i).comap S.mkQ := by
    rw [Submodule.mem_comap]
    exact (Submodule.Quotient.mk_eq_zero (localSpace38 u z i)).mp hx
  change Q.mkQ x ∈ ((tangentQ31 z i).map S.mkQ).comap S.mkQ at hm
  rw [Submodule.comap_map_mkQ] at hm
  have h₀ : LinearMap.range (arm38 z i) =
      LinearMap.range (pairMap28 (z ∘ Sum.inl) i) := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact in_tangent30 z i (packLocal30 r c v)
    · rintro _ ⟨⟨s,t⟩,rfl⟩
      exact ⟨Sum.elim s t,rfl⟩
  have h₁ : Q ≤ raised40 u z i := le_sup_left.trans le_sup_left
  have h₂ : x ∈ ((raised40 u z i).map Q.mkQ).comap Q.mkQ := by
    rw [Submodule.mem_comap,raised40,h₀,Submodule.map_sup]
    exact hm
  rwa [Submodule.comap_map_mkQ,sup_of_le_right h₁] at h₂

theorem radical_dimension40 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (i : Fin r) :
    finrank ℂ (LinearMap.ker (localHessian38 u z i)) ≤
      finrank ℂ (radical40 (support38 u z i) (raised40 u z i)) := by
  let P := support38 u z i
  let K := LinearMap.ker (localHessian38 u z i)
  let A := radical40 P (raised40 u z i)
  have h (x : K) : x.val.val ∈ A := by
    rw [show A=radical40 P (raised40 u z i) from rfl,mem_radical40]
    refine ⟨x.val.property,fun y hy => ?_⟩
    rw [hess_sym38]
    exact test_kernel40 u z i _ (LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) ⟨y,hy⟩)
  let f := (P.subtype.comp K.subtype).codRestrict A h
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun q : A => q.val) he))
  exact LinearMap.finrank_le_finrank_of_injective hf

theorem split_projections40 (A : Submodule ℂ (Vec40 a b)) :
    finrank ℂ A ≤ finrank ℂ (LinearMap.range (first40 A)) +
      finrank ℂ (LinearMap.range (second40 A)) := by
  let T := ((first40 A).rangeRestrict).prod (second40 A).rangeRestrict
  have hT : Function.Injective T := by
    intro x y h
    apply Subtype.ext
    funext i
    cases i with
    | inl j =>
      exact congrFun (congrArg (fun p => p.1.val) h) j
    | inr j =>
      exact congrFun (congrArg (fun p => p.2.val) h) j
  have h := LinearMap.finrank_le_finrank_of_injective hT
  rwa [finrank_prod] at h

theorem mixed_rect50 {m : ℕ} (A P : Submodule ℂ (Vec40 a b))
    (hA : 2*(m+v)≤finrank ℂ A) (hP : v≤finrank ℂ (LinearMap.range (first40 P)))
    (hQ : v≤finrank ℂ (LinearMap.range (second40 P))) :
    m*v ≤ finrank ℂ (hessSpan40 A P) := by
  by_cases h : m+v ≤ finrank ℂ (LinearMap.range (first40 A))
  · apply product_rank40 (first40 A) (second40 A) (first40 P) (second40 P) h hQ
    intro x y
    have he := hess_mem40 A P x.property y.property
    rw [hess_sym38] at he
    exact he
  have h' : m+v ≤ finrank ℂ (LinearMap.range (second40 A)) := by
    have := split_projections40 A
    omega
  let S := hessSpan40 A P
  let Q := S.comap (transpose40 a b)
  have hle : finrank ℂ Q ≤ finrank ℂ S := by
    let T := ((transpose40 a b).comp Q.subtype).codRestrict S (fun q => q.property)
    have hi : Function.Injective T := by
      intro x y he
      apply Subtype.ext
      funext k j
      exact congrFun (congrFun (congrArg (fun q : S => q.val) he) j) k
    exact LinearMap.finrank_le_finrank_of_injective hi
  apply le_trans _ hle
  apply product_rank40 (second40 A) (first40 A) (second40 P) (first40 P) h' hP
  intro x y
  apply Submodule.mem_comap.mpr
  have he : transpose40 a b (fun l k => first40 P y l * second40 A x k +
      first40 A x l * second40 P y k) = hess38 y.val x.val := by
    funext j k
    exact congrArg₂ (fun u v : ℂ => u+v)
      (mul_comm (first40 P y k) (second40 A x j))
      (mul_comm (first40 A x k) (second40 P y j))
  rw [he]
  exact hess_mem40 A P x.property y.property

theorem mixed_plane_lower40 (A P : Submodule ℂ (Vec40 a b))
    (hA : 4*v≤finrank ℂ A) (hP : v≤finrank ℂ (LinearMap.range (first40 P)))
    (hQ : v≤finrank ℂ (LinearMap.range (second40 P))) :
    v*v ≤ finrank ℂ (hessSpan40 A P) := by
  exact mixed_rect50 A P (by omega) hP hQ

theorem cheap_mixed40 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (i : Fin r)
    (hm : finrank ℂ (support38 u z i) = M+2) (hv : 8*v≤M)
    (hA : v≤finrank ℂ (LinearMap.range (first40 (support38 u z i))))
    (hB : v≤finrank ℂ (LinearMap.range (second40 (support38 u z i))))
    (hd : 2*finrank ℂ (LinearMap.range (localHessian38 u z i)) < M) :
    v*v ≤ finrank ℂ (mixed40 u z i) := by
  apply mixed_plane_lower40 _ _ _ hA hB
  have h₁ := (localHessian38 u z i).finrank_range_add_finrank_ker
  have h₂ := radical_dimension40 u z i
  omega

#print axioms test_kernel40
#print axioms radical_dimension40
#print axioms split_projections40
#print axioms mixed_rect50
#print axioms mixed_plane_lower40
#print axioms cheap_mixed40
end
end RectangularH3.FortyEight


/-! The last common contradiction. One and the same maximizing word is
used in the upper mixed-record estimate and in the Hessian lower bound.
No equivariant choice of the cheap label is necessary. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c H M p v g : ℕ}

theorem joint_demand49 (hs : Strict a b c) (hf : ¬SpanAt a b c)
    (hj : JointGenuine36 a b c H M) (h : SharpWindow33 a b c H M)
    (ho : p ≤ a)
    (hr : expected a b c-p ≤ (a-p)*b) (hl : expected a b c-p ≤ (b-p)*a)
    (hseat : H+p*v < p*(M+1)) (hout : 8*p ≤ expected a b c-H) (hth : 8*v ≤ M)
    (hheight : g+(expected a b c+H+(L a b-M)) = a*b)
    (hprice : ∀ δ, δ+c*H < expected a b c*M + H*(L a b-M) →
      8*δ < 3*((expected a b c-H)*M))
    (hupper : ∀ u : KernelWord31 (expected a b c) a b c, WordSym31 u →
      ∀ i, Contact.Generic (fun z => g + finrank ℂ (raised40 u z i) = a*b) →
        Contact.Generic (fun z => finrank ℂ (mixed40 u z i)<v*v)) : False := by
  obtain ⟨u,hu,_,_,hg⟩ := true_rank_charge38 hs hf hj
  have hhigh (i : Fin (expected a b c)) :
      Contact.Generic (fun z => finrank ℂ (mixed40 u z i)<v*v) := by
    apply hupper u hu i
    apply hg.mono
    rintro z ⟨hz,_,hp,_⟩
    rw [raised_dimension40 u z i hz (hp i)]
    exact hheight
  have hR₀ := lift_open28 (c:=c) (right_test40 ho hr)
  have hL₀ := lift_open28 (c:=c) (left_test40 (ho.trans hs.ordered₁) hl)
  obtain ⟨z,⟨⟨⟨hz,_,hp,I,hI,hcharge⟩,hhi⟩,hR⟩,hL⟩ :=
    (((hg.and (Contact.generic_forall hhigh)).and hR₀).and hL₀).nonempty
  have ha := hs.first
  have h₀ : a*b*c ≤ expected a b c*(a+b+c-2) := by
    rw [show a+b+c-2=L a b+c by unfold L;omega,Nat.mul_add]
    have h₁ := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
    change expected a b c + deficit a b c = a*b at h₁
    rw [← h₁,Nat.add_mul]
    have h₂ := critical34 hs
    omega
  have hδ : outsideRank38 u z I + c*H < expected a b c*M + H*(L a b-M) := by omega
  have hm := h.1.2.2.2.2.1
  have hd : 8*outsideRank38 u z I < 3*(I.card*M) := by
    rw [hI]
    exact hprice _ hδ
  have hS (i) : finrank ℂ (support38 u z i)=M+2 :=
    (localHessian38 u z i).finrank_range_add_finrank_ker.symm.trans
      (support_dimension38 u z i hm hs.first (hp i))
  obtain ⟨i,hA,hB,hc'⟩ := good_label40 u z hz hS hR hL hseat I (by rw [hI];exact hout) hd
  exact (not_le_of_gt (hhi i)) (cheap_mixed40 u z i (hS i) hth hA hB hc')

#print axioms joint_demand49
end
end RectangularH3.FortyEight

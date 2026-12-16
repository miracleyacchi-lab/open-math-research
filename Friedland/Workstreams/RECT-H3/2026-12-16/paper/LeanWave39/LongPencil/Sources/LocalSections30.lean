import ContactPlane30

/-! Work directly with triple marks; the auxiliary third coordinates
    are not specialized before the simultaneous-rank argument. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r d : ℕ}
abbrev Eqns30 (r a b c : ℕ) :=
  (Fin b × Fin a) → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ

def localEq30 (F : Eqns30 r a b c) (i : Fin r) :
    Matrix (Fin b × Fin a) (Fin a ⊕ Fin b) (MvPolynomial (TripleMarks28 r a b c) ℂ) :=
  Matrix.of fun l => Sum.elim (fun k => ∑ j, F l j k * X (.inl (i, Sum.inr j)))
    (fun j => ∑ k, F l j k * X (.inl (i, Sum.inl k)))

theorem local_equation30 (F : Eqns30 r a b c) (i : Fin r)
    (z : TripleMarks28 r a b c → ℂ) (u : Fin a ⊕ Fin b → ℂ) :
    ((localEq30 F i).map (eval z)).mulVec u =
      sectionMap28 z F (component28 z i (packLocal30 r c u)) := by
  change _ = sectionMap28 z F
    (pairMap28 (z ∘ Sum.inl) i (u ∘ Sum.inl,u ∘ Sum.inr))
  funext l
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,localEq30,Matrix.map_apply,
    Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,map_sum,map_mul,eval_X,Finset.sum_mul,
    sectionMap28,pairMap28,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,
    mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [mul_assoc]
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

abbrev SectionList30 (r a b c d : ℕ) :=
  Fin d → Fin a ⊕ Fin b → MvPolynomial (TripleMarks28 r a b c) ℂ

def localValue30 (w : SectionList30 r a b c d) (x : TripleMarks28 r a b c → ℂ) (l : Fin d) :=
  packLocal30 r c (eval x ∘ w l)

def LocalWitness30 (i : Fin r) (w : SectionList30 r a b c d)
    (x : TripleMarks28 r a b c → ℂ) : Prop :=
  (∀ l, component28 x i (localValue30 w x l) ∈ trueSpace28 x) ∧
    LinearIndependent ℂ (fun l => (radialSpan28 x).mkQ (component28 x i (localValue30 w x l)))

theorem local_sections30 (F : Eqns30 r a b c) (i : Fin r)
    (hF : Contact.Generic (fun z => LinearMap.ker (sectionMap28 z F) = trueSpace28 z))
    (z : TripleMarks28 r a b c → ℂ)
    (hf : LinearMap.ker (sectionMap28 z F) = trueSpace28 z)
    (hm : ∀ x, Gale.rankC ((localEq30 F i).map (eval x)) ≤
      Gale.rankC ((localEq30 F i).map (eval z)))
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (h : d ≤ finrank ℂ (localPlane30 z i)) :
    ∃ w : SectionList30 r a b c d, Contact.Generic (LocalWitness30 i w) := by
  obtain ⟨u,hu,hi⟩ := (local_rank30 z i).mpr h
  let v := fun l => Sum.elim (fun k => u l (i,Sum.inl k))
    (fun j => u l (i,Sum.inr (Sum.inl j)))
  have hv (l) : ((localEq30 F i).map (eval z)).mulVec (v l) = 0 := by
    rw [local_equation30,← LinearMap.mem_ker,hf]
    exact hu l
  choose w hw hw' using fun l => section_at_max28 _ z hm _ (hv l)
  let R : Fin r → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ :=
    fun t j k => X (.inl (t,.inr j)) * X (.inl (t,.inl k))
  let Y : Fin d → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ :=
    fun l j k => X (.inl (i,.inr j)) * w l (.inl k) +
      w l (.inr j) * X (.inl (i,.inl k))
  have er (x) : (fun t => sectionValue28 x (R t)) = Radial25 (x ∘ Sum.inl) := by
    funext t j k
    simp [sectionValue28,R,Radial25]
  have ey (x) (l) : sectionValue28 x (Y l) = component28 x i (packLocal30 r c (eval x ∘ w l)) := by
    funext j k
    simp [sectionValue28,Y,component28,pairMap28,packLocal30]
  have ho := lifted_open28 Y R z (by rw [er]; exact hr) (by
    rw [er]
    simp_rw [ey,hw]
    exact hi)
  refine ⟨w,((ho.and (Contact.generic_forall hw')).and hF).mono ?_⟩
  rintro x ⟨⟨hx,hx'⟩,hfx⟩
  constructor
  · intro l
    rw [← hfx,LinearMap.mem_ker]
    exact (local_equation30 F i x _).symm.trans (hx' l)
  · rw [er] at hx
    simp_rw [ey] at hx
    exact hx

#print axioms local_equation30
#print axioms local_sections30
end
end RectangularH3.FortyEight

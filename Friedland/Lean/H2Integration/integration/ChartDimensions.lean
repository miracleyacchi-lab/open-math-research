import FullPathChart

/-! Apply the charts to the exact path sizes from §4 of the unbalanced-chain
paper. This includes the cases not needing a secondary correction. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open WeightedMoments TriangularRightChart Matrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 6500

def AtSize (A G B D : ℕ) : Prop :=
  ∃ (K I : Type) (_ : Fintype K) (_ : Fintype I) (_ : DecidableEq K) (_ : DecidableEq I)
      (l : K → ℕ) (s : I → ℕ) (t : ℕ),
    Fintype.card (Output l)=A ∧ Fintype.card (Input l)=G ∧
    Fintype.card (Output s)=B ∧ Fintype.card (Input s)=D ∧ allShared l s t

theorem ordered {K I : Type} [Fintype K] [Fintype I] [DecidableEq K] [DecidableEq I]
    (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (h : (∀ a i,l a ≤ s i) ∨ (∀ a i,s i ≤ l a)) : GoodTable l s t := by
  let C : K → K → ℕ → ℂ := 0
  let V : I → I → ℕ → ℂ := 0
  have hv : ∀ i j u,s j<u → V i j u=0 := fun _ _ _ _ => rfl
  refine ⟨C,V,hv,le_antisymm (table_upper _ _ _ _ _ hv) ?_⟩
  rcases h with h|h
  · apply le_trans (min_le_right _ _)
    have hz (a i) : l a - s i = 0 := Nat.sub_eq_zero_of_le (h a i)
    simp [hz]
  · apply le_trans (min_le_left _ _)
    have hz (a i) : s i - l a = 0 := Nat.sub_eq_zero_of_le (h a i)
    simp [hz]

theorem even_sizes (x y t : ℕ) :
    Fintype.card (Input (highS x y t))=t*(x+y)+x ∧
    Fintype.card (Output (highS x y t))=t*(x+y)+x+(x+y) := by
  obtain ⟨_,_,h1,h2⟩ := high_sizes 0 0 x y 0 t
  exact ⟨h1,h2⟩

theorem balanced_at (A G B D x y z w t u : ℕ)
    (hA : A=G+(x+y)) (hG : G=t*(x+y)+x)
    (hB : B=D+(z+w)) (hD : D=u*(z+w)+z)
    (ht : 3≤t) (hpos : G<A) (hc : 5*A+2*G-(4*B+D)≥A-G)
    (hh : t≠u ∨ x=0 ∨ z=0) : AtSize A G B D := by
  obtain ⟨hg,ha⟩ := even_sizes x y t
  obtain ⟨hd,hb⟩ := even_sizes z w u
  rw [← hG] at hg ha
  rw [← hD] at hd hb
  rw [← hA] at ha
  rw [← hB] at hb
  refine ⟨Narrow x y,Narrow z w,inferInstance,inferInstance,inferInstance,inferInstance,
    highS x y t,highS z w u,t,ha,hg,hb,hd,?_⟩
  have H : (∀ a i,highS x y t a≤highS z w u i) ∨ (∀ a i,highS z w u i≤highS x y t a) := by
    rcases lt_trichotomy t u with lt|eq|gt
    · left
      rintro (a|a) (i|i) <;> simp [highS] <;> omega
    · subst u
      rcases hh with ne|rfl|rfl
      · exact (ne rfl).elim
      · left
        rintro (a|a) (i|i) <;> first | exact Fin.elim0 a | simp [highS]
      · right
        rintro (a|a) (i|i) <;> first | exact Fin.elim0 i | simp [highS]
    · right
      rintro (a|a) (i|i) <;> simp [highS] <;> omega
  refine (ordered _ _ t H).all_shared ?_ A G B D ha hg hb hd hc hpos
  rintro (a|a) <;> simp [highS] <;> omega

def Aspect (x y z w : ℕ) : Prop :=
  (11*y<3*x ∧ 11*w<3*z) ∨ (11*x<3*y ∧ 11*z<3*w)

theorem skew_at (A G B D x y z w t : ℕ)
    (hA : A=G+(x+y)) (hG : G=t*(x+y)+x)
    (hB : B=D+(z+w)) (hD : D=t*(z+w)+z) (ht : 3≤t)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hw : 0<w)
    (hc : 5*A+2*G-(4*B+D)≥A-G) (hh : Aspect x y z w) : AtSize A G B D := by
  rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩
  · have ex : 2*(x/2)+x%2=x := by omega
    obtain ⟨hg,ha,hd,hb⟩ := high_sizes (x/2) y z w (x%2) t
    rw [ex,← hG,← hA] at ha
    rw [ex,← hG] at hg
    rw [← hD,← hB] at hb
    rw [← hD] at hd
    refine ⟨Wide (x/2) y (x%2),Narrow z w,inferInstance,inferInstance,
      inferInstance,inferInstance,_,_,t,ha,hg,hb,hd,?_⟩
    exact high_all (x/2) y z w (x%2) t (by omega) hy hw (by omega) h2 ht
      A G B D (by rw [ex,hA]) (by rw [ex,← hG]) hB hD hc
  · have ew : 2*(w/2)+w%2=w := by omega
    have ez : 2*(w/2)+w%2+z=z+w := by omega
    obtain ⟨hg,ha,hd,hb⟩ := low_sizes (w/2) z y x (w%2) t ht
    rw [Nat.add_comm y x,← hG,← hA] at ha
    rw [Nat.add_comm y x,← hG] at hg
    rw [ez,← hD,← hB] at hb
    rw [ez,← hD] at hd
    refine ⟨Narrow y x,Wide (w/2) z (w%2),inferInstance,inferInstance,
      inferInstance,inferInstance,_,_,t,ha,hg,hb,hd,?_⟩
    exact low_all (w/2) z y x (w%2) t (by omega) hz hx (by omega) h1 ht
      A G B D (by rw [Nat.add_comm y x,hA]) (by rw [Nat.add_comm y x,← hG])
      (by rw [ez,hB]) (by rw [ez,← hD]) hc

def chartCase (A G B D : ℕ) : Prop :=
  let a := A-G
  let c := B-D
  let x := G%a
  let z := D%c
  G/a≠D/c ∨ x=0 ∨ z=0 ∨ Aspect x (a-x) z (c-z)

instance (A G B D : ℕ) : Decidable (chartCase A G B D) := by
  unfold chartCase Aspect
  dsimp only
  infer_instance

theorem chart_dimensions (A G B D : ℕ) (hA : G<A) (hB : D<B)
    (h₃ : 3*(A-G)≤G) (hc : 5*A+2*G-(4*B+D)≥A-G) (hh : chartCase A G B D) :
    AtSize A G B D := by
  let a := A-G
  let c := B-D
  let t := G/a
  let u := D/c
  let x := G%a
  let z := D%c
  have hx : x<a := Nat.mod_lt _ (by unfold a;omega)
  have hz : z<c := Nat.mod_lt _ (by unfold c;omega)
  have ht : 3≤t := (Nat.le_div_iff_mul_le (by unfold a;omega)).mpr h₃
  have ax : x+(a-x)=a := by omega
  have cz : z+(c-z)=c := by omega
  have ha : A=G+(x+(a-x)) := by rw [ax]; unfold a;omega
  have hb : B=D+(z+(c-z)) := by rw [cz]; unfold c;omega
  have hg : G=t*(x+(a-x))+x := by rw [ax,mul_comm];exact (Nat.div_add_mod G a).symm
  have hd : D=u*(z+(c-z))+z := by rw [cz,mul_comm];exact (Nat.div_add_mod D c).symm
  by_cases h : t≠u ∨ x=0 ∨ z=0
  · exact balanced_at _ _ _ _ _ _ _ _ _ _ ha hg hb hd ht hA hc h
  push Not at h
  change t≠u ∨ x=0 ∨ z=0 ∨ Aspect x (a-x) z (c-z) at hh
  have H := (hh.resolve_left (not_not.mpr h.1)).resolve_left h.2.1 |>.resolve_left h.2.2
  rw [← h.1] at hd
  exact skew_at _ _ _ _ _ _ _ _ _ ha hg hb hd ht (by omega) (by omega) (by omega) (by omega) hc H
#print axioms ordered
#print axioms chart_dimensions
end
end ResearchVerification.Friedland.RectH2.Chain

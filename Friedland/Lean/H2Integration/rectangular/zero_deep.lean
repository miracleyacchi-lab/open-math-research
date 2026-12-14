import zero_strip
open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1

/- First prescribe the path lengths and the rank of the correction
table. The second implication lifts this table through the shared-label
diagonal test to the given partial tangent matrix. -/
def H1 : Prop :=
  ∀ A G B D:ℕ, G<A → D<B → 3*(A-G)≤G → 5*A+2*G-(4*B+D)≥A-G →
    ∃ (K I:Type) (_:Fintype K) (_:Fintype I) (_:DecidableEq K) (_:DecidableEq I)
      (l:K→ℕ) (s:I→ℕ) (t:ℕ),
    Fintype.card (Σ a:K, Fin (l a+1))=A ∧ Fintype.card (Σ a:K,Fin (l a))=G ∧
    Fintype.card (Σ i:I, Fin (s i+1))=B ∧ Fintype.card (Σ i:I,Fin (s i))=D ∧
    (∀ a,2≤l a) ∧
    ∃ (C:K→K→ℕ→ℂ) (V:I→I→ℕ→ℂ), (∀ i j u,s j<u → V i j u=0) ∧
      let M:Matrix (Σ b:K,Σ j:I,Fin (l b-s j)) {p:K × I // l p.1=t ∧ s p.2=t+1} ℂ :=
        fun r p => let d:=s r.2.1 + r.2.2.val
                   ∑ i ∈ Finset.range (d+1), C p.val.1 r.1 i * V p.val.2 r.2.1 (d-i)
      M.rank=min (∑ a:K,∑ i:I,(s i-l a)) (∑ a:K,∑ i:I,(l a-s i))

def H2 : Prop :=
  (∀ A G B D:ℕ, G<A → D<B → 3*(A-G)≤G → 5*A+2*G-(4*B+D)≥A-G →
    ∃ (K I:Type) (_:Fintype K) (_:Fintype I) (_:DecidableEq K) (_:DecidableEq I)
      (l:K→ℕ) (s:I→ℕ) (t:ℕ),
    Fintype.card (Σ a:K, Fin (l a+1))=A ∧ Fintype.card (Σ a:K,Fin (l a))=G ∧
    Fintype.card (Σ i:I, Fin (s i+1))=B ∧ Fintype.card (Σ i:I,Fin (s i))=D ∧
    (∀ a,2≤l a) ∧
    ∃ (C:K→K→ℕ→ℂ) (V:I→I→ℕ→ℂ), (∀ i j u,s j<u → V i j u=0) ∧
      let M:Matrix (Σ b:K,Σ j:I,Fin (l b-s j)) {p:K × I // l p.1=t ∧ s p.2=t+1} ℂ :=
        fun r p => let d:=s r.2.1 + r.2.2.val
                   ∑ i ∈ Finset.range (d+1), C p.val.1 r.1 i * V p.val.2 r.2.1 (d-i)
      M.rank=min (∑ a:K,∑ i:I,(s i-l a)) (∑ a:K,∑ i:I,(l a-s i))) →
  ∀ b T q p:ℕ, 0<T → T<p → p≤q →
    0≤(q:ℤ)*T+(p:ℤ)*((b:ℤ)+1)-3*(b:ℤ)*T →
    let U:=2*(b:ℤ)-q
    let L:=(q:ℤ)-b
    let G:=L-U-U
    let a:=U-G
    0<U → U<L → U<L-U → 0<G → 0<a → 3*a≤G → a≤(q:ℤ)-p →
    let V:=2*(T:ℤ)-p
    let R:=(p:ℤ)-T
    let J:=V-R
    let D:=J-R
    (0<R ∧ R<J ∧ 0<D ∧ D<R) →
    let I:=Fin p ⊕ Fin (q-p)
    let own:I→Bool:=Sum.elim (fun _ => true) (fun _ => false)
    ∃ x:I→Fin 3→ℂ, ∃ y:I→Fin b→ℂ, ∃ z:I→Fin T→ℂ,
      ∀ A:Fin 3→Fin b→Fin T→ℂ,
        ∃ x':I→Fin 3→ℂ, ∃ y':I→Fin b→ℂ, ∃ z':I→Fin T→ℂ,
          ∀ i j l,A i j l=∑ t,((if own t=true then x' t i*(y t j*z t l)+
            x t i*(y' t j*z t l) else 0)+x t i*(y t j*z' t l))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H3 := fun h lift => lift h
end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1
namespace ResearchVerification.Friedland.RectH2.Chain
open WeightedMoments TriangularRightChart Matrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 6500

def EarlySize (A G B D : ℕ) : Prop :=
  ∃ (K I : Type) (_ : Fintype K) (_ : Fintype I) (_ : DecidableEq K) (_ : DecidableEq I)
      (l : K → ℕ) (s : I → ℕ) (t : ℕ),
    Fintype.card (Output l)=A ∧ Fintype.card (Input l)=G ∧
    Fintype.card (Output s)=B ∧ Fintype.card (Input s)=D ∧ (∀ a,2≤l a) ∧ GoodTable l s t

theorem early_at (A G B D x y z w t u : ℕ)
    (hA : A=G+(x+y)) (hG : G=t*(x+y)+x)
    (hB : B=D+(z+w)) (hD : D=u*(z+w)+z)
    (ht : 3≤t) (_hpos : G<A) (_hc : 5*A+2*G-(4*B+D)≥A-G)
    (hh : t≠u ∨ x=0 ∨ z=0) : EarlySize A G B D := by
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
  refine ⟨?_,ordered _ _ t H⟩
  rintro (a|a) <;> simp [highS] <;> omega

theorem early_skew (A G B D x y z w t : ℕ)
    (hA : A=G+(x+y)) (hG : G=t*(x+y)+x)
    (hB : B=D+(z+w)) (hD : D=t*(z+w)+z) (ht : 3≤t)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hw : 0<w)
    (_hc : 5*A+2*G-(4*B+D)≥A-G) (hh : Aspect x y z w) : EarlySize A G B D := by
  rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩
  · have ex : 2*(x/2)+x%2=x := by omega
    obtain ⟨hg,ha,hd,hb⟩ := high_sizes (x/2) y z w (x%2) t
    rw [ex,← hG,← hA] at ha
    rw [ex,← hG] at hg
    rw [← hD,← hB] at hb
    rw [← hD] at hd
    refine ⟨Wide (x/2) y (x%2),Narrow z w,inferInstance,inferInstance,
      inferInstance,inferInstance,_,_,t,ha,hg,hb,hd,?_⟩
    refine ⟨?_, (unbalanced_tables (x/2) y z w (x%2) t (by omega) hy hw (by omega) h2 ht).1⟩
    rintro (u|u|u) <;> simp [highL] <;> omega
  · have ew : 2*(w/2)+w%2=w := by omega
    have ez : 2*(w/2)+w%2+z=z+w := by omega
    obtain ⟨hg,ha,hd,hb⟩ := low_sizes (w/2) z y x (w%2) t ht
    rw [Nat.add_comm y x,← hG,← hA] at ha
    rw [Nat.add_comm y x,← hG] at hg
    rw [ez,← hD,← hB] at hb
    rw [ez,← hD] at hd
    refine ⟨Narrow y x,Wide (w/2) z (w%2),inferInstance,inferInstance,
      inferInstance,inferInstance,_,_,t,ha,hg,hb,hd,?_⟩
    refine ⟨?_, (unbalanced_tables (w/2) z y x (w%2) t (by omega) hz hx (by omega) h1 ht).2⟩
    rintro (u|u) <;> simp [lowL] <;> omega
theorem early_positive (A G B D x y z w t : ℕ)
    (hA : A=G+(x+y)) (hG : G=t*(x+y)+x)
    (hB : B=D+(z+w)) (hD : D=t*(z+w)+z) (ht : 3≤t)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hw : 0<w)
    (hc : 5*A+2*G-(4*B+D)≥A-G) : EarlySize A G B D := by
  by_cases H : Aspect x y z w
  · exact early_skew _ _ _ _ _ _ _ _ _ hA hG hB hD ht hx hy hz hw hc H
  have h := free_table ht (balanced_four hx hy hw hz H)
  obtain ⟨hg,ha⟩ := even_sizes x y t
  obtain ⟨hd,hb⟩ := even_sizes z w t
  rw [← hG] at hg ha
  rw [← hD] at hd hb
  rw [← hA] at ha
  rw [← hB] at hb
  refine ⟨Narrow x y,Narrow z w,inferInstance,inferInstance,inferInstance,inferInstance,
    highS x y t,highS z w t,t,ha,hg,hb,hd,?_⟩
  refine ⟨?_,h⟩
  rintro (a|a) <;> simp [highS] <;> omega

theorem early_dimensions (A G B D : ℕ) (hA : G<A) (hB : D<B)
    (h₃ : 3*(A-G)≤G) (hc : 5*A+2*G-(4*B+D)≥A-G) :
    EarlySize A G B D := by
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
  · exact early_at _ _ _ _ _ _ _ _ _ _ ha hg hb hd ht hA hc h
  push Not at h
  rw [← h.1] at hd
  exact early_positive _ _ _ _ _ _ _ _ _ ha hg hb hd ht (by omega) (by omega) (by omega) (by omega) hc

theorem correction_exists : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H1 := early_dimensions
#print axioms correction_exists
end
end ResearchVerification.Friedland.RectH2.Chain
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector DirectCapacity FourierPoles Chain
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500

theorem lift_owner {I J:Type} : (leftOwner : I ⊕ J→Bool)=
    Sum.elim (fun _ => true) (fun _ => false):=by
  funext i
  cases i <;> rfl

theorem correction_lift : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H2 := by
  intro supplied b T q p ht hp hpq hs U L G a hu huL huk hg ha ha3 hf V R J D he
  have h:NarrowChart b T q p:=⟨ht,hp,hpq,hs,hu,huL,huk,hg,ha,ha3,hf⟩
  suffices hw:Witness b T q p by
    unfold Witness at hw
    rw [lift_owner] at hw
    exact hw
  apply unbalanced_witness h he
  have hu':Unbalanced T p:=he
  have ha':=h.positive_a0
  have hg':=h.positive_G
  have hf':=h.free_labels
  have h3':=h.three_a0
  unfold a0 at ha' hf' h3'
  obtain ⟨hq',_,hp',_,_⟩:=signed_identities b T q p
  have hd':=hu'.2.2.1
  have hb':=hu'.2.2.2
  have hpos:(LocalParameters.G b q).toNat < (A b q).toNat:=by omega
  have hcap:5*(A b q).toNat+2*(LocalParameters.G b q).toNat-
      (4*(B T p).toNat+(LocalParameters.D T p).toNat)≥(A b q).toNat-(LocalParameters.G b q).toNat:=by omega
  obtain ⟨K,I,fK,fI,dK,dI,l,s,t,hA,hG,hB,hD,hl,table⟩:=
    supplied (A b q).toNat (LocalParameters.G b q).toNat (B T p).toNat
      (LocalParameters.D T p).toNat hpos (by omega) (by omega) hcap
  refine ⟨K,I,fK,fI,dK,dI,l,s,t,hA,hG,hB,hD,?_⟩
  have ht':GoodTable l s t:=table
  exact ht'.all_shared hl _ _ _ _ hA hG hB hD hcap hpos
#print axioms correction_lift
end ResearchVerification.Friedland.RectH2.CommonFloor

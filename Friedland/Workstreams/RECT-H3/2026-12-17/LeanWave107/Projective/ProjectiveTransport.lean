import ProjectiveRawChart
/-! Naturality of the *actual* raw chart. Relabel the ambient columns,
all owner slots, all target rows and the allowed gauge directions coherently.
The fresh fixed-output chart may use a different partition of each owner's
indices. Nothing in the target chart depends on that partition. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K H L S C : Type*} [Field K] [Fintype H] [Fintype L] [Fintype S] [Fintype C]
  [DecidableEq H] [DecidableEq L] [DecidableEq S] [DecidableEq C]
  {U : S → Type*} {O D : C → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [∀ j, Fintype (U j)] [∀ j, Fintype (O j)]

def pulledSelection (e : S ≃ C) (es : H ↪ C) : H ↪ S := es.trans e.symm.toEmbedding

def pulledSlots (e : S ≃ C) (eo : ∀ j, U j ≃ O (e j))
    (eb : ∀ j, O j ⊕ D j ≃ Axis H L) (j : S) : U j ⊕ D (e j) ≃ Axis H L :=
  (Equiv.sumCongr (eo j) (Equiv.refl _)).trans (eb (e j))

def pulledInputs (e : S ≃ C) (p : ChartInputs H L C K D) :
    ChartInputs H L S K (fun i => D (e i)) :=
  (fun i => p.1 (e i),p.2.1.submatrix e e,fun i => p.2.2 (e i))

theorem pulledInputs_onto (e : S ≃ C) :
    Function.Surjective (pulledInputs (H:=H) (L:=L) (K:=K) (D:=D) e) := by
  rintro ⟨a,Y,b⟩
  let f := Equiv.piCongrLeft (fun j => Matrix (D j) (D j) K) e
  refine ⟨(fun j => a (e.symm j),Y.submatrix e.symm e.symm,f b),?_⟩
  unfold pulledInputs
  apply Prod.ext
  · funext i
    exact congrArg a (e.symm_apply_apply i)
  · apply Prod.ext
    · ext i k
      simp
    · exact f.symm_apply_apply b

def keptEquiv (e : S ≃ C) (es : H ↪ C) : Retained (pulledSelection e es) ≃ Retained es :=
  Equiv.subtypeEquiv e (fun i => by
    apply not_congr
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨h,(e.apply_symm_apply (es h)).symm⟩
    · rintro ⟨h,hh⟩
      exact ⟨h,(e.symm_apply_eq).mpr hh⟩)

def rimEquiv (H L : Type*) (e : S ≃ C) : Axis H L × S ≃ Axis H L × C :=
  Equiv.prodCongr (Equiv.refl _) e

def recEquiv (H L : Type*) (e : S ≃ C) : RecordDomain H L S ≃ RecordDomain H L C :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) e) (Equiv.refl _)

def dirEquiv (D : C → Type*) (L : Type*) (e : S ≃ C) (eo : ∀ j, U j ≃ O (e j))
    (es : H ↪ C) (i : S) :
    Direction (pulledSelection e es) U (fun j => D (e j)) L i ≃ Direction es O D L (e i) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.sigmaCongrLeft e))
    (Equiv.sumCongr (Equiv.prodCongr (eo i) (Equiv.refl _))
      (Equiv.sumCongr (Equiv.sigmaCongr e eo)
        (Equiv.prodCongr (Equiv.refl _) (keptEquiv e es))))

def pullDirections {I W T V I' W' T' V' : Type*}
    (c : ChartDirections K I W T V) (a : I' ≃ I) (b : W' ≃ W) (d : T' ≃ T) (v : V' ≃ V) :
    ChartDirections K I' W' T' V' :=
  ⟨c.basis.submatrix a a,c.selector.submatrix b a,c.domain.submatrix a d,
    fun x => (c.frame (v x)).submatrix b b,
    fun x => (c.owner (v x)).submatrix a a,
    fun x => (c.gauge (v x)).submatrix a a⟩

theorem pull_actual {I W T V I' W' T' V' : Type*}
    [Fintype I] [Fintype W] [Fintype I'] [Fintype W']
    (c : ChartDirections K I W T V) (a : I' ≃ I) (b : W' ≃ W) (d : T' ≃ T) (v : V' ≃ V)
    (M : Matrix I I K) (x : V') :
    actualDirection (pullDirections c a b d v) (M.submatrix a a) x =
      (actualDirection c M (v x)).submatrix b d := by
  unfold actualDirection pullDirections
  dsimp only
  simp only [submatrix_mul_equiv]
  let Q := c.selector*M
  exact submatrix_mul_equiv (c.frame (v x) * Q - Q * c.owner (v x) * M +
    Q * c.gauge (v x)) c.domain b a d

theorem pull_raw_chart (e : S ≃ C) (eo : ∀ j, U j ≃ O (e j)) (es : H ↪ C)
    (eb : ∀ j, O j ⊕ D j ≃ Axis H L) (p : ChartInputs H L C K D) :
    rawChart (pulledSelection e es) (pulledSlots e eo eb) (pulledInputs e p) =
      pullDirections (rawChart es eb p) (rimEquiv H L e) (Equiv.sigmaCongrLeft e)
        (recEquiv H L e) (Equiv.sigmaCongr e (dirEquiv D L e eo es)) := by
  classical
  unfold pullDirections rawChart pulledInputs
  congr 1
  · ext ⟨z,i⟩ ⟨w,j⟩
    simp [rimEquiv,blockDiagonal_apply]
  · ext ⟨i,d⟩ ⟨z,j⟩
    simp [chartSelector,rimEquiv,pulledSlots,Equiv.sigmaCongrLeft]
  · ext ⟨z,i⟩ t
    rcases t with ⟨h,j⟩|⟨l,h⟩ <;>
      simp [recordSection,recEquiv,rimEquiv,pulledSelection]
  · funext ⟨i,s⟩
    rcases s with ⟨d,w⟩|o|o|g
    · ext j k
      change (if j=⟨i,d⟩ ∧ k=w then (1:K) else 0) =
        (if Equiv.sigmaCongrLeft e j = Equiv.sigmaCongrLeft (β:=D) e ⟨i,d⟩ ∧
          Equiv.sigmaCongrLeft e k = Equiv.sigmaCongrLeft (β:=D) e w then 1 else 0)
      simp only [(Equiv.sigmaCongrLeft (β:=D) e).injective.eq_iff]
    all_goals ext j k; rfl
  · funext ⟨i,s⟩
    rcases s with w|⟨o,a⟩|⟨j,o⟩|g
    · ext z t; rfl
    · ext ⟨z,i'⟩ ⟨t,k⟩
      change oneSlot (eb (e i) (.inl (eo i o)),i) (axisProduct (Pi.single a (1:K)) i)
        (z,i') (t,k) =
        oneSlot (eb (e i) (.inl (eo i o)),e i) (axisProduct (Pi.single a (1:K)) (e i))
        (z,e i') (t,e k)
      simp [oneSlot,axisProduct]
    · ext ⟨z,i'⟩ ⟨t,k⟩
      let a := eb (e j) (.inl (eo j o))
      let x := (p.1 (e j)).col a
      change oneSlot (a,j) (axisProduct x i) (z,i') (t,k) =
        oneSlot (a,e j) (axisProduct x (e i)) (z,e i') (t,e k)
      simp [oneSlot,axisProduct]
    · ext z t; rfl
  · funext ⟨i,s⟩
    rcases s with w|o|o|⟨a,r⟩
    · ext z t; rfl
    · ext z t; rfl
    · ext z t; rfl
    · ext ⟨z,i'⟩ ⟨t,k⟩
      change gaugeColumn i (.inl a) (fun j => (p.2.1.submatrix e e).adjugate r.val j)
        (z,i') (t,k) =
        gaugeColumn (e i) (.inl a) (fun j => p.2.1.adjugate (e r.val) j) (z,e i') (t,e k)
      simp [gaugeColumn,adjugate_submatrix_equiv_self]


theorem transport_output (e : S ≃ C) (eo : ∀ j, U j ≃ O (e j)) (es : H ↪ C)
    (eb : ∀ j, O j ⊕ D j ≃ Axis H L) (i : S)
    (p₀ : ChartInputs H L S K (fun j => D (e j)))
    (M₀ : Matrix (Axis H L × S) (Axis H L × S) K)
    (hM₀ : (rawChart (pulledSelection e es) (pulledSlots e eo eb) p₀).basis * M₀ = 1)
    (hr : Function.Surjective (localRows
      (actualMatrix (rawChart (pulledSelection e es) (pulledSlots e eo eb) p₀) M₀) i).mulVec) :
    ∃ p : ChartInputs H L C K D,
    ∃ M : Matrix (Axis H L × C) (Axis H L × C) K,
      (rawChart es eb p).basis * M = 1 ∧
      Function.Surjective (localRows (actualMatrix (rawChart es eb p) M) (e i)).mulVec := by
  classical
  obtain ⟨p,rfl⟩ := pulledInputs_onto e p₀
  let r := rimEquiv H L e
  let s := recEquiv H L e
  let u := dirEquiv D L e eo es
  let t := Equiv.prodCongr (Equiv.refl (D (e i))) s
  let M := M₀.submatrix r.symm r.symm
  have hM : M.submatrix r r = M₀ := by
    ext j k
    simp [M]
  rw [pull_raw_chart] at hM₀ hr
  refine ⟨p,M,?_,?_⟩
  · change (rawChart es eb p).basis.submatrix r r * M₀ = 1 at hM₀
    rw [← hM,submatrix_mul_equiv] at hM₀
    ext j k
    obtain ⟨j,rfl⟩ := r.surjective j
    obtain ⟨k,rfl⟩ := r.surjective k
    simpa only [Matrix.submatrix_apply,Matrix.one_apply,r.injective.eq_iff] using
      congrFun (congrFun hM₀ j) k
  · let T := localRows (actualMatrix (rawChart es eb p) M) (e i)
    have he : Function.Surjective (T.submatrix t (u i)).mulVec := by
      rw [← hM] at hr
      have heq : localRows (actualMatrix
          (pullDirections (rawChart es eb p) r (Equiv.sigmaCongrLeft e)
            s (Equiv.sigmaCongr e u)) (M.submatrix r r)) i = T.submatrix t (u i) := by
        ext ⟨d,z⟩ v
        exact congrFun (congrFun (pull_actual (rawChart es eb p) r (Equiv.sigmaCongrLeft e)
          s (Equiv.sigmaCongr e u) M ⟨i,v⟩) ⟨i,d⟩) z
      rw [← heq]
      exact hr
    intro y
    obtain ⟨v,hv⟩ := he (y ∘ t)
    rw [submatrix_mulVec_equiv] at hv
    exact ⟨v ∘ (u i).symm,funext fun j => by
      obtain ⟨j,rfl⟩ := t.surjective j
      exact congrFun hv j⟩

#print axioms pull_raw_chart
#print axioms transport_output
end
end RectangularH3.Projective

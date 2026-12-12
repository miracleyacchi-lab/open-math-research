import ResearchVerification.Friedland.SquareH2.TripleOvermarkCoordinates
import ResearchVerification.Friedland.SquareH2.OddHeadScheduleIntegration

/-! Exact normalization of a raw overmark rank witness.
The long factors of the first m marks are made coordinate units by
two inverse basis matrices, and their first vectors are rescaled.
A polynomial-open argument forces the required generic secant
conditions in the normalized family. The unnormalized uniform
satellite rank theorem is the only remaining premise here. -/

namespace ResearchVerification.Friedland.SquareH2.TripleOvermarkNormalization

open Matrix MvPolynomial GroupedCollisionGlue TripleOwnConormal
open TripleKernelGroupAssembly TripleOvermarkCoordinates
open TripleMinrankOpen
open scoped BigOperators Classical

variable {m d E : ℕ}

noncomputable def basisMatrix (Y : Marks m d → Fin m → ℂ) :
    Matrix (Fin m) (Fin m) ℂ := fun j i => Y (.inl i) j

theorem basis_unit (Y : Marks m d → Fin m → ℂ) (i : Fin m) :
    (basisMatrix Y).mulVec (EvenBorderWitness.unit i)=Y (.inl i) := by
  funext j
  simp [basisMatrix,Matrix.mulVec,dotProduct,EvenBorderWitness.unit,mul_ite]

theorem inv_surjective (A : Matrix (Fin m) (Fin m) ℂ) (h : IsUnit A.det) :
    Function.Surjective A⁻¹.mulVec := by
  intro y
  refine ⟨A.mulVec y,?_⟩
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A h,Matrix.one_mulVec]

/-- Literal normalizing valuation: no constraints are imposed on the
extra own points. Only the first m long pairs are normalized. -/
noncomputable def normalize (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ) :
    Param m d E → ℂ
  | .inl (p,.inl l) => X (.inr p) l
  | .inl (p,.inr (.inl j)) => ((basisMatrix Y)⁻¹.mulVec (Y (.inr p))) j
  | .inl (p,.inr (.inr j)) => ((basisMatrix Z)⁻¹.mulVec (Z (.inr p))) j
  | .inr (p,.inl j) => ((basisMatrix Y)⁻¹.mulVec (fun i => v (p,.inl i))) j
  | .inr (p,.inr j) => ((basisMatrix Z)⁻¹.mulVec (fun i => v (p,.inr i))) j

noncomputable def slope (X : Marks m d → Fin 3 → ℂ) (i : Fin m) : ℂ :=
  X (.inl i) 1 / X (.inl i) 0
noncomputable def height (X : Marks m d → Fin 3 → ℂ) (i : Fin m) : ℂ :=
  X (.inl i) 2 / X (.inl i) 0

theorem normalize_rank (X : Marks m d → Fin 3 → ℂ)
    (Y Z : Marks m d → Fin m → ℂ) (v : Points m E → ℂ)
    (hY : IsUnit (basisMatrix Y).det) (hZ : IsUnit (basisMatrix Z).det)
    (hX : ∀ i : Fin m,X (.inl i) 0≠0) :
    (mixed X Y Z v).rank≤
      («partial» (slope X) (height X) (normalize X Y Z v)).rank := by
  classical
  let u := normalize X Y Z v
  let A := basisMatrix Y
  let B := basisMatrix Z
  let c : Marks m d → ℂ := fun p => match p with
    | .inl i => (X (.inl i) 0)⁻¹
    | .inr _ => 1
  have hc (p : Marks m d) : c p≠0 := by
    cases p with
    | inl i => exact inv_ne_zero (hX i)
    | inr j => exact one_ne_zero
  have hx (p : Marks m d) (l : Fin 3) :
      ownX (slope X) (height X) u p l=c p*X p l := by
    cases p with
    | inl i =>
      fin_cases l <;> simp [ownX,head,slope,height,c,hX i,div_eq_mul_inv,mul_comm]
    | inr j => simp [ownX,u,normalize,c]
  have hy (p : Marks m d) : A⁻¹.mulVec (Y p)=ownY u p := by
    cases p with
    | inl i =>
      rw [← basis_unit Y i]
      change A⁻¹.mulVec (A.mulVec (EvenBorderWitness.unit i))=EvenBorderWitness.unit i
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A hY,Matrix.one_mulVec]
    | inr j => rfl
  have hz (p : Marks m d) : B⁻¹.mulVec (Z p)=ownZ u p := by
    cases p with
    | inl i =>
      rw [← basis_unit Z i]
      change B⁻¹.mulVec (B.mulVec (EvenBorderWitness.unit i))=EvenBorderWitness.unit i
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul B hZ,Matrix.one_mulVec]
    | inr j => rfl
  rw [partial_eq]
  exact rank_le_of_transport A⁻¹ B⁻¹ (inv_surjective A hY) (inv_surjective B hZ)
    (ownX (slope X) (height X) u) X (ownY u) (ownZ u) Y Z
    (ext u) v c hc hx hy hz (fun _ => rfl) (fun _ => rfl)

/-! Common polynomial-open conditions. -/

abbrev RawParam (m d E : ℕ) := (Marks m d × Arm m) ⊕ Points m E
abbrev NormalParam (m d E : ℕ) := (Fin m × Fin 2) ⊕ Param m d E

def rawX (u : RawParam m d E → ℂ) (p : Marks m d) (l : Fin 3) : ℂ :=
  u (.inl (p,.inl l))
def rawY (u : RawParam m d E → ℂ) (p : Marks m d) (j : Fin m) : ℂ :=
  u (.inl (p,.inr (.inl j)))
def rawZ (u : RawParam m d E → ℂ) (p : Marks m d) (j : Fin m) : ℂ :=
  u (.inl (p,.inr (.inr j)))
def rawV (u : RawParam m d E → ℂ) : Points m E → ℂ := u ∘ Sum.inr

noncomputable def rawMatrix (u : RawParam m d E → ℂ) : Matrix (Cell m) (Col m d E) ℂ :=
  mixed (rawX u) (rawY u) (rawZ u) (rawV u)

/-- A generic literal mixed polynomial matrix, without invoking the
field-only tangent helper on a polynomial ring. -/
noncomputable def mixedPoly {P : Type}
    (X : Marks m d → Fin 3 → MvPolynomial P ℂ)
    (Y Z : Marks m d → Fin m → MvPolynomial P ℂ)
    (v : Points m E → MvPolynomial P ℂ) :
    Matrix (Cell m) (Col m d E) (MvPolynomial P ℂ) := by
  classical
  exact fun q c => match c with
  | .inl (p,.inl l) => if l=q.1 then Y p q.2.1*Z p q.2.2 else 0
  | .inl (p,.inr (.inl j)) => if j=q.2.1 then X p q.1*Z p q.2.2 else 0
  | .inl (p,.inr (.inr k)) => if k=q.2.2 then X p q.1*Y p q.2.1 else 0
  | .inr (p,l) => if l=q.1 then v (p,.inl q.2.1)*v (p,.inr q.2.2) else 0

theorem eval_mixedPoly {P : Type}
    (X : Marks m d → Fin 3 → MvPolynomial P ℂ)
    (Y Z : Marks m d → Fin m → MvPolynomial P ℂ)
    (v : Points m E → MvPolynomial P ℂ) (u : P → ℂ) :
    (mixedPoly X Y Z v).map (eval u)=
      mixed (fun p l => eval u (X p l)) (fun p j => eval u (Y p j))
        (fun p j => eval u (Z p j)) (fun q => eval u (v q)) := by
  classical
  ext q c
  change eval u (mixedPoly X Y Z v q c)=
    mixed (fun p l => eval u (X p l)) (fun p j => eval u (Y p j))
      (fun p j => eval u (Z p j)) (fun q => eval u (v q)) q c
  rcases c with ⟨p,l|j|k⟩|⟨p,l⟩
  · by_cases h : l=q.1 <;> simp [mixedPoly,mixed,tangent,h]
  · by_cases h : j=q.2.1 <;> simp [mixedPoly,mixed,tangent,h]
  · by_cases h : k=q.2.2 <;> simp [mixedPoly,mixed,tangent,h]
  · by_cases h : l=q.1 <;> simp [mixedPoly,mixed,h]

noncomputable def rawPoly (m d E : ℕ) :
    Matrix (Cell m) (Col m d E) (MvPolynomial (RawParam m d E) ℂ) :=
  mixedPoly (fun p l => X (.inl (p,.inl l)))
    (fun p j => X (.inl (p,.inr (.inl j))))
    (fun p j => X (.inl (p,.inr (.inr j)))) (fun q => X (.inr q))

theorem eval_rawPoly (u : RawParam m d E → ℂ) :
    (rawPoly m d E).map (eval u)=rawMatrix u := by
  unfold rawPoly
  rw [eval_mixedPoly]
  simp only [eval_X,rawMatrix,rawV,Function.comp_def]
  rfl

noncomputable def basisY (m d E : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (RawParam m d E) ℂ) :=
  fun j i => X (.inl (.inl i,.inr (.inl j)))

noncomputable def basisZ (m d E : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (RawParam m d E) ℂ) :=
  fun j i => X (.inl (.inl i,.inr (.inr j)))

noncomputable def normalizePoly (m d E : ℕ) : MvPolynomial (RawParam m d E) ℂ :=
  (basisY m d E).det*(basisZ m d E).det*
    ∏ i : Fin m,X (.inl (.inl i,.inl (0:Fin 3)))

theorem eval_normalizePoly (u : RawParam m d E → ℂ) :
    eval u (normalizePoly m d E)=
      (basisMatrix (rawY u)).det*(basisMatrix (rawZ u)).det*
        ∏ i : Fin m,rawX u (.inl i) 0 := by
  simp only [normalizePoly,map_mul,map_prod,eval_X,rawX]
  have hy : eval u (basisY m d E).det=(basisMatrix (rawY u)).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp [basisY,basisMatrix,rawY,Matrix.map_apply]
  have hz : eval u (basisZ m d E).det=(basisMatrix (rawZ u)).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp [basisZ,basisMatrix,rawZ,Matrix.map_apply]
  rw [hy,hz]

theorem normalizePoly_ne (m d E : ℕ) : normalizePoly m d E≠0 := by
  classical
  let u : RawParam m d E → ℂ := fun q => match q with
    | .inl (.inl i,.inr (.inl j)) => EvenBorderWitness.unit i j
    | .inl (.inl i,.inr (.inr j)) => EvenBorderWitness.unit i j
    | _ => 1
  have hy : basisMatrix (rawY u)=1 := by
    ext i j
    simp [basisMatrix,rawY,u,EvenBorderWitness.unit,Matrix.one_apply]
  have hz : basisMatrix (rawZ u)=1 := by
    ext i j
    simp [basisMatrix,rawZ,u,EvenBorderWitness.unit,Matrix.one_apply]
  intro h
  have he := congrArg (eval u) h
  rw [eval_normalizePoly,hy,hz] at he
  simp [rawX,u] at he

/-- First obtain a normalized witness of the same target rank.
The raw witness may be singular at the first m long factors;
we perturb through one common nonzero polynomial, not by assuming
that the supplied witness is already a basis. -/
theorem normalized_rank (N : ℕ) (h : ∃ u : RawParam m d E → ℂ,N≤(rawMatrix u).rank) :
    ∃ s t : Fin m → ℂ,∃ v : Param m d E → ℂ,N≤(«partial» s t v).rank := by
  classical
  obtain ⟨u,hu⟩ := h
  obtain ⟨P,hP,hgood⟩ := SatelliteOrderedPrefixAssembly.local_rank_open
    (rawPoly m d E) u N (by rwa [eval_rawPoly])
  have hex : ∃ w : RawParam m d E → ℂ,eval w (P*normalizePoly m d E)≠0 := by
    by_contra! H
    apply mul_ne_zero hP (normalizePoly_ne m d E)
    apply MvPolynomial.funext
    intro w
    rw [H w,map_zero]
  obtain ⟨w,hw⟩ := hex
  rw [map_mul] at hw
  have hn := right_ne_zero_of_mul hw
  rw [eval_normalizePoly] at hn
  have hY : IsUnit (basisMatrix (rawY w)).det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have hZ : IsUnit (basisMatrix (rawZ w)).det :=
    isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have hX : ∀ i : Fin m,rawX w (.inl i) 0≠0 := by
    intro i
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) i (Finset.mem_univ i)
  have hr := hgood w (left_ne_zero_of_mul hw)
  rw [eval_rawPoly] at hr
  exact ⟨slope (rawX w),height (rawX w),normalize (rawX w) (rawY w) (rawZ w) (rawV w),
    hr.trans (normalize_rank _ _ _ _ hY hZ hX)⟩

/-! The full normalized rank family, with the heads also free. -/
def normS (u : NormalParam m d E → ℂ) (i : Fin m) : ℂ := u (.inl (i,0))
def normT (u : NormalParam m d E → ℂ) (i : Fin m) : ℂ := u (.inl (i,1))
def normU (u : NormalParam m d E → ℂ) : Param m d E → ℂ := u ∘ Sum.inr

noncomputable def normPoly (m d E : ℕ) :
    Matrix (Cell m) (Col m d E) (MvPolynomial (NormalParam m d E) ℂ) :=
  mixedPoly
    (fun p l => match p with
      | .inl i => (![1,X (.inl (i,0)),X (.inl (i,1))] : Fin 3 → _) l
      | .inr j => X (.inr (.inl (j,.inl l))))
    (fun p l => match p with
      | .inl i => C (EvenBorderWitness.unit i l : ℂ)
      | .inr j => X (.inr (.inl (j,.inr (.inl l)))))
    (fun p l => match p with
      | .inl i => C (EvenBorderWitness.unit i l : ℂ)
      | .inr j => X (.inr (.inl (j,.inr (.inr l)))))
    (fun q => X (.inr (.inr q)))

theorem eval_normPoly (u : NormalParam m d E → ℂ) :
    (normPoly m d E).map (eval u)=«partial» (normS u) (normT u) (normU u) := by
  unfold normPoly
  rw [eval_mixedPoly,partial_eq]
  congr 1
  · funext p l
    cases p with
    | inl i => fin_cases l <;> simp [ownX,head,normS,normT]
    | inr j => simp [ownX,normU,Function.comp_apply]
  · funext p l
    cases p <;> simp [TripleKernelGroupAssembly.ownY,normU,Function.comp_apply]
  · funext p l
    cases p <;> simp [TripleKernelGroupAssembly.ownZ,normU,Function.comp_apply]
  · funext q
    simp [ext,normU,Function.comp_apply]

def pack (s t : Fin m → ℂ) (u : Param m d E → ℂ) : NormalParam m d E → ℂ
  | .inl (i,l) => if l=0 then s i else t i
  | .inr p => u p

theorem pack_S (s t : Fin m → ℂ) (u : Param m d E → ℂ) : normS (pack s t u)=s := by
  funext i
  simp [pack,normS]
theorem pack_T (s t : Fin m → ℂ) (u : Param m d E → ℂ) : normT (pack s t u)=t := by
  funext i
  simp [pack,normT,show (1:Fin 2)≠0 by decide]
theorem pack_U (s t : Fin m → ℂ) (u : Param m d E → ℂ) : normU (pack s t u)=u := rfl

abbrev PairIndex (m : ℕ) := {p : Fin m × Fin m // p.1≠p.2}
abbrev TripleIndex (m : ℕ) :=
  {p : Fin m × Fin m × Fin m // p.1≠p.2.1 ∧ p.1≠p.2.2 ∧ p.2.1≠p.2.2}

noncomputable def sP (i : Fin m) : MvPolynomial (NormalParam m d E) ℂ := X (.inl (i,0))
noncomputable def tP (i : Fin m) : MvPolynomial (NormalParam m d E) ℂ := X (.inl (i,1))

noncomputable def lineP (i j : Fin m) : Fin 3 → MvPolynomial (NormalParam m d E) ℂ :=
  ![sP i*tP j-sP j*tP i,tP i-tP j,sP j-sP i]
noncomputable def headP (i : Fin m) : Fin 3 → MvPolynomial (NormalParam m d E) ℂ :=
  ![1,sP i,tP i]

noncomputable def dotP {P : Type} (x y : Fin 3 → MvPolynomial P ℂ) : MvPolynomial P ℂ :=
  ∑ l,x l*y l
noncomputable def crossP {P : Type} (x y : Fin 3 → MvPolynomial P ℂ) :
    Fin 3 → MvPolynomial P ℂ :=
  ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]

noncomputable def diff (p : PairIndex m) : MvPolynomial (NormalParam m d E) ℂ :=
  sP p.val.2-sP p.val.1
noncomputable def triple (p : TripleIndex m) : MvPolynomial (NormalParam m d E) ℂ :=
  dotP (headP p.val.2.2) (lineP p.val.1 p.val.2.1)
noncomputable def six (p : Fin 6 ↪ Fin m) : MvPolynomial (NormalParam m d E) ℂ :=
  dotP (lineP (p 4) (p 5)) (crossP (lineP (p 0) (p 1)) (lineP (p 2) (p 3)))

theorem diff_eval (u : NormalParam m d E → ℂ) (p : PairIndex m) :
    eval u (diff p)=normS u p.val.2-normS u p.val.1 := by
  simp [diff,sP,normS]

theorem line_eval (u : NormalParam m d E → ℂ) (i j : Fin m) (l : Fin 3) :
    eval u (lineP i j l)=line (normS u) (normT u) i j l := by
  fin_cases l <;> simp [lineP,line,sP,tP,normS,normT]

theorem head_eval (u : NormalParam m d E → ℂ) (i : Fin m) (l : Fin 3) :
    eval u (headP i l)=head (normS u) (normT u) i l := by
  fin_cases l <;> simp [headP,head,sP,tP,normS,normT]

theorem triple_eval (u : NormalParam m d E → ℂ) (p : TripleIndex m) :
    eval u (triple p)=secantEval (normS u) (normT u)
      (head (normS u) (normT u) p.val.2.2) p.val.1 p.val.2.1 := by
  simp only [triple,dotP,map_sum,map_mul,head_eval,line_eval,secantEval]

theorem six_eval (u : NormalParam m d E → ℂ) (p : Fin 6 ↪ Fin m) :
    eval u (six p)=TripleDirectionCharts.dot (line (normS u) (normT u) (p 4) (p 5))
      (TripleDirectionCharts.cross (line (normS u) (normT u) (p 0) (p 1))
        (line (normS u) (normT u) (p 2) (p 3))) := by
  simp only [six,dotP,map_sum,map_mul,line_eval,TripleDirectionCharts.dot]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  fin_cases l <;> simp [crossP,TripleDirectionCharts.cross,line_eval]

/-- The good-secant condition is itself one nonempty polynomial open
in the SAME normalized parameter space as the rank minor. -/
noncomputable def goodPoly (m d E : ℕ) : MvPolynomial (NormalParam m d E) ℂ := by
  classical
  letI : Fintype (PairIndex m) := Fintype.ofFinite _
  letI : Fintype (TripleIndex m) := Fintype.ofFinite _
  letI : Fintype (Fin 6 ↪ Fin m) := Fintype.ofFinite _
  exact (∏ p : PairIndex m,diff p)*(∏ p : TripleIndex m,triple p)*
    (∏ p : Fin 6 ↪ Fin m,six p)

theorem good_iff (u : NormalParam m d E → ℂ) :
    eval u (goodPoly m d E)≠0 ↔ TripleUnmarkedCharts.Good (normS u) (normT u) := by
  classical
  letI : Fintype (PairIndex m) := Fintype.ofFinite _
  letI : Fintype (TripleIndex m) := Fintype.ofFinite _
  letI : Fintype (Fin 6 ↪ Fin m) := Fintype.ofFinite _
  simp only [goodPoly,map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,
    Finset.mem_univ,true_implies,diff_eval,triple_eval,six_eval]
  constructor
  · rintro ⟨⟨hd,ht⟩,hs⟩
    refine ⟨?_,?_,hs⟩
    · intro i j he
      by_contra hn
      exact hd ⟨(i,j),hn⟩ (sub_eq_zero.mpr he.symm)
    · intro i j k hij hik hjk
      exact ht ⟨(i,j,k),hij,hik,hjk⟩
  · rintro ⟨hi,ht,hs⟩
    refine ⟨⟨?_,?_⟩,hs⟩
    · intro p
      exact sub_ne_zero.mpr (fun h => p.property (hi h).symm)
    · intro p
      exact ht p.val.1 p.val.2.1 p.val.2.2 p.property.1 p.property.2.1 p.property.2.2

theorem goodPoly_ne (m d E : ℕ) : goodPoly m d E≠0 := by
  obtain ⟨s,t,hg⟩ := TripleUnmarkedCharts.exists_good m
  let w : NormalParam m d E → ℂ := pack s t (fun _ => 0)
  have h : eval w (goodPoly m d E)≠0 := (good_iff w).mpr (by
    simpa only [w,pack_S,pack_T] using hg)
  intro hz
  exact h (by rw [hz,map_zero])

/-- The raw uniform satellite rank bound implies the exact required
normalized bound AND all good secant conditions simultaneously. -/
theorem good_normalized_rank (N : ℕ)
    (h : ∃ u : RawParam m d E → ℂ,N≤(rawMatrix u).rank) :
    ∃ s t : Fin m → ℂ,TripleUnmarkedCharts.Good s t ∧
      ∃ v : Param m d E → ℂ,N≤(«partial» s t v).rank := by
  classical
  obtain ⟨s,t,v,hv⟩ := normalized_rank N h
  let w := pack s t v
  obtain ⟨P,hP,hgood⟩ := SatelliteOrderedPrefixAssembly.local_rank_open
    (normPoly m d E) w N (by rwa [eval_normPoly,show normS w=s from pack_S s t v,
      show normT w=t from pack_T s t v,show normU w=v from pack_U s t v])
  have hex : ∃ u : NormalParam m d E → ℂ,eval u (P*goodPoly m d E)≠0 := by
    by_contra! H
    apply mul_ne_zero hP (goodPoly_ne m d E)
    apply MvPolynomial.funext
    intro u
    rw [H u,map_zero]
  obtain ⟨u,hu⟩ := hex
  rw [map_mul] at hu
  refine ⟨normS u,normT u,(good_iff u).mp (right_ne_zero_of_mul hu),normU u,?_⟩
  have H := hgood u (left_ne_zero_of_mul hu)
  rwa [eval_normPoly] at H

/-- The unnormalized exact rank theorem (T) to be supplied by the
existing uniform satellite construction. This is a proposition, not
a new axiom or a claim that the remaining theorem has compiled. -/
def RawOvermark : Prop :=
  ∀ m d E : ℕ,5≤m → 2*(m+d)≤3*m-2 →
    ∃ u : RawParam m d E → ℂ,
      min (3*m*m) ((m+d)*(2*m+1)+3*E)≤(rawMatrix u).rank

theorem normalized_of_raw (h : RawOvermark) :
    OddHeadScheduleIntegration.NormalizedOvermark := by
  intro m d E hm hd
  exact good_normalized_rank _ (h m d E hm hd)

#print axioms normalize_rank
#print axioms normalized_rank
#print axioms good_iff
#print axioms normalized_of_raw

end ResearchVerification.Friedland.SquareH2.TripleOvermarkNormalization

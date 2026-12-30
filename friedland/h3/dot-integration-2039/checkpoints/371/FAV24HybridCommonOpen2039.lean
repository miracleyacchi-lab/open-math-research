import FAV24HybridReceiverPlan2039
import FAV24CommonOpenExtraPolys2039

open RectangularH3 Matrix MvPolynomial
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P H S E : Type*}
  [Fintype Q] [Fintype P] [Fintype S] [Fintype E] [DecidableEq Q] [DecidableEq H]

abbrev hybridVar2039 (r b c : ℕ) := (Fin r×Fin b)⊕(Fin r×Fin c)
def hybridY2039 (w : hybridVar2039 r b c→ℂ) : Fin r→Fin b→ℂ := fun i j=>w (.inl (i,j))
def hybridZ2039 (w : hybridVar2039 r b c→ℂ) : Fin r→Fin c→ℂ := fun i j=>w (.inr (i,j))

/-- One common true chart for the appended special singleton columns
and all ordinary cofactor columns. In addition to all actual receiver
opens, every genuine nonzero retained-minor polynomial can be required
nonzero at that same specialization. No marginal joint assumption. -/
theorem hybrid_common_open2039
    (C : PhysicalChart2039 a b c r Q P H) (dest : S→Fin a) (sl su : S→Fin r)
    {I : Fin a→Type*} (plans : ∀g,HybridReceiverPlan2039 C dest sl su g (I g))
    (p : E→MvPolynomial (hybridVar2039 r b c) ℂ) (hn : ∀e,p e≠0) :
    ∃w : hybridVar2039 r b c→ℂ,
      Function.Surjective (hybridMat2039 C dest sl su (hybridY2039 w) (hybridZ2039 w)).mulVec ∧
      ∀e,eval w (p e)≠0 := by
  classical
  let Yp : Fin r→Fin b→MvPolynomial (hybridVar2039 r b c) ℂ := fun i j=>X (.inl (i,j))
  let Zp : Fin r→Fin c→MvPolynomial (hybridVar2039 r b c) ℂ := fun i j=>X (.inr (i,j))
  let Base := physicalMatrix2039 C.owner C.next C.l C.u Yp Zp
    (fun i q p=>MvPolynomial.C (C.lead i q p)) C.source C.basis C.src C.q0 C.qs
  let Extra := specialSingletonMatrix2039 dest sl su Yp Zp
  let T := Base.fromCols Extra
  have baseSupport : ∀g j q,C.tags q≠g→Base (g,j) q=0 := by
    apply physicalMatrix_support2039
    intro i q p hi hp
    change MvPolynomial.C (C.lead i q p)=0
    rw [show C.lead i q p=0 from C.isolation i q p hi hp,map_zero]
  have support : ∀g j q,hybridTags2039 C dest q≠g→T (g,j) q=0 := by
    intro g j q h
    rcases q with q|q
    · exact baseSupport g j q h
    · exact specialSingletonSupport2039 dest sl su Yp Zp g j q h
  have baseRead (w : hybridVar2039 r b c→ℂ) : Base.map (eval w)=
      C.mat (hybridY2039 w) (hybridZ2039 w) := by
    unfold Base
    rw [physicalMatrix_map2039]
    simp [Yp,Zp,hybridY2039,hybridZ2039,PhysicalChart2039.mat]
  have extraRead (w : hybridVar2039 r b c→ℂ) : Extra.map (eval w)=
      specialSingletonMatrix2039 dest sl su (hybridY2039 w) (hybridZ2039 w) := by
    unfold Extra
    rw [specialSingletonMap2039]
    simp [Yp,Zp,hybridY2039,hybridZ2039]
  have read (w : hybridVar2039 r b c→ℂ) : T.map (eval w)=
      hybridMat2039 C dest sl su (hybridY2039 w) (hybridZ2039 w) := by
    ext i q
    rcases q with q|q
    · exact congrFun (congrFun (baseRead w) i) q
    · exact congrFun (congrFun (extraRead w) i) q
  have localFill (g : Fin a) : ∃w : hybridVar2039 r b c→ℂ,
      Function.Surjective (receiverBlock2039 (T.map (eval w)) (hybridTags2039 C dest) g).mulVec := by
    obtain ⟨Y,Z,h⟩ := (plans g).receiverFilled
    refine ⟨Sum.elim (fun z=>Y z.1 z.2) (fun z=>Z z.1 z.2),?_⟩
    rw [read]
    exact h
  obtain ⟨w,fill,nonzero⟩ := receiver_common_open_extra2039 T (hybridTags2039 C dest) support localFill p hn
  rw [read] at fill
  exact ⟨w,fill,nonzero⟩

#print axioms hybrid_common_open2039
end
end RectangularH3.FA2039S

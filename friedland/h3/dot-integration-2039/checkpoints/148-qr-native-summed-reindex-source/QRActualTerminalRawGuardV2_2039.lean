import SelectedActualStrong49Core2039

/- SOURCE ONLY: pure first/second-factor terminal raw test, independent
   of F, mx or the choice of compatible N/R0. At any later genuine
   actual label point with same physical raw u, this terminal condition
   persists automatically. No need all-pair uniform ranks. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
namespace RectangularH3.PaperPencil
open Matrix LinearMap Module Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- A genuine original polynomial guard only in the raw pair variables.
    For every actual later u satisfying that test, every injective N
    and every chosen enlarged annihilator Z, the literal T_i kernels
    have terminal t-fold intersection zero in Z. This is true for
    variable F without a new max-rank guard. -/
theorem qrActualTerminalRawGuard2039 {a b r t:ℕ}
    (hab:r≤a*b) (ht:0<t) (ta:t≤a) (tb:t≤b)
    (mass:a*b-r≤t*(a+b-2-t+1)) (rL:t+2≤a+b) :
    ∃ q:MvPolynomial (PaperPairOnly2135 a b r) ℂ,q≠0 ∧
      ∀(O:Type)(u:PaperRawPairVars1716 a b r O→ℂ),
        eval (u ∘ Sum.inl) q≠0→
        ∀(N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ) (n:ℕ)
          (R0:Matrix (Fin (a*b-r)) (Fin n) ℂ),
          Function.Injective N.mulVec→
          let T (i:Fin r):=Nᵀ*paperRawArms2135 u i
          let Z:=ker R0ᵀ.mulVecLin
          let Owner (i:Fin r):=(ker (T i)ᵀ.mulVecLin).comap Z.subtype
          ∀s:Fin t↪Fin r,(⊤ ⊓ ⨅ j,Owner (s j))=⊥ := by
  classical
  obtain ⟨q,nq,TP⟩:=paper_native_terminal_of_true_ceil_mass ht ta tb hab mass rL
  refine ⟨q,nq,?_⟩
  intro O u hq N n R0 inj T Z Owner s
  have hpair (i:Fin r):(T i)ᵀ=(rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N:=by
    simp only [T,paperRawArms2135,Matrix.transpose_mul,Matrix.transpose_transpose]
  apply eq_bot_iff.mpr
  intro z hz
  have H:(N*ᵥz.val)=0:=by
    apply TP (u ∘ Sum.inl) hq s
    intro i
    have mem:=(Submodule.mem_iInf _).mp hz.2 i
    change (T (s i))ᵀ.mulVecLin z.val=0 at mem
    rw [hpair,Matrix.mulVecLin_mul,LinearMap.comp_apply] at mem
    exact mem
  change z=0
  exact Subtype.ext (inj (by simpa using H))

#print axioms qrActualTerminalRawGuard2039
end
end RectangularH3.PaperPencil


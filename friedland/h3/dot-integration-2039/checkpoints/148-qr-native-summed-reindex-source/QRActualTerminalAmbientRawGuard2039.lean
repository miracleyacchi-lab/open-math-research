import SelectedActualStrong49Core2039

/- SOURCE ONLY. Stronger ambient-terminal version for the actual moving
   lambda chart. Raw first/second pair parameters and injective N are
   fixed; arbitrary enlarged Z is permitted, including new Z after
   moving F by the already accepted native expanded lambda reach.
   Original true terminal theorem, no new rank witness or uniformity. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
namespace RectangularH3.PaperPencil
open Matrix LinearMap Module Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Pure raw terminal guard, direct in the ambient E-coordinate space.
    The true owner subspaces Z⊓ker(T_iᵀ) have terminal intersection zero
    for EVERY Z, so the lambda chart may vary Z without an extra guard. -/
theorem qrActualTerminalAmbientRawGuard2039 {a b r t:ℕ}
    (hab:r≤a*b) (ht:0<t) (ta:t≤a) (tb:t≤b)
    (mass:a*b-r≤t*(a+b-2-t+1)) (rL:t+2≤a+b) :
    ∃ q:MvPolynomial (PaperPairOnly2135 a b r) ℂ,q≠0 ∧
      ∀(O:Type)(u:PaperRawPairVars1716 a b r O→ℂ),
        eval (u ∘ Sum.inl) q≠0→
        ∀(N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
          Function.Injective N.mulVec→
          let T (i:Fin r):=Nᵀ*paperRawArms2135 u i
          ∀(Z:Submodule ℂ (Fin (a*b-r)→ℂ)),
            ∀s:Fin t↪Fin r,
              (⊤ ⊓ ⨅ j,Z⊓ker (T (s j))ᵀ.mulVecLin)=⊥ := by
  classical
  obtain ⟨q,nq,TP⟩:=paper_native_terminal_of_true_ceil_mass ht ta tb hab mass rL
  refine ⟨q,nq,?_⟩
  intro O u hq N inj T Z s
  have hpair (i:Fin r):(T i)ᵀ=(rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N:=by
    simp only [T,paperRawArms2135,Matrix.transpose_mul,Matrix.transpose_transpose]
  apply eq_bot_iff.mpr
  intro x hx
  have H:(N*ᵥx)=0:=by
    apply TP (u ∘ Sum.inl) hq s
    intro i
    have mem:=(Submodule.mem_iInf _).mp hx.2 i
    have hmem:x∈ker (T (s i))ᵀ.mulVecLin:=mem.2
    change (T (s i))ᵀ.mulVecLin x=0 at hmem
    rw [hpair,Matrix.mulVecLin_mul,LinearMap.comp_apply] at hmem
    exact hmem
  exact inj (by simpa using H)

#print axioms qrActualTerminalAmbientRawGuard2039
end
end RectangularH3.PaperPencil

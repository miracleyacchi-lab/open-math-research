import Layer974
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 64000
theorem rank975 {E R I L:Type} [Fintype E] [Fintype R] [Fintype L]
    (R0:Matrix E R ℂ) (T:I→Matrix E L ℂ) (s:ℕ→I) (hs:Set.InjOn s (Set.Iio 10)) :
    let Z:=ker R0ᵀ.mulVecLin
    let C (i:I):=(ker (T i)ᵀ.mulVecLin).comap Z.subtype
    (∀n≤10,∀u v:Fin n↪I,finrank ℂ (⊤⊓⨅k,C (u k) : Submodule ℂ Z)=finrank ℂ (⊤⊓⨅k,C (v k) : Submodule ℂ Z)) →
    ∀i,i≠s 0→finrank ℂ (C i)-finrank ℂ (C (s 0)⊓C i : Submodule ℂ Z)=
      finrank ℂ (C (s 0))-finrank ℂ (C (s 0)⊓C (s 1) : Submodule ℂ Z) := by
  intro Z C uni i ne
  let e:Fin 0↪I:=⟨Fin.elim0,fun x=>Fin.elim0 x⟩
  have free (a:I):a∉Set.range e:=by rintro ⟨j,_⟩;exact Fin.elim0 j
  have diff:s 1≠s 0:=fun eq=>one_ne_zero (hs (show 1<10 by decide) (show 0<10 by decide) eq)
  have r:=paper_same_true_outside_row_drop_p60 ⊤ C e (free (s 0)) (free (s 1)) diff (free i) ne
    (uni _ (by decide)) (uni _ (by decide))
  let D :Submodule ℂ Z:=⊤⊓⨅j:Fin 0,C (e j)
  have empty:D=⊤:=by apply top_unique;exact le_inf le_top (le_iInf (fun j:Fin 0=>Fin.elim0 j))
  have aux (V:Submodule ℂ Z) (eq:V=⊤)
      (t:finrank ℂ (V⊓C i : Submodule ℂ Z)-finrank ℂ (V⊓C (s 0)⊓C i : Submodule ℂ Z)=
        finrank ℂ (V⊓C (s 0) : Submodule ℂ Z)-finrank ℂ (V⊓C (s 0)⊓C (s 1) : Submodule ℂ Z)):
      finrank ℂ (C i)-finrank ℂ (C (s 0)⊓C i : Submodule ℂ Z)=
        finrank ℂ (C (s 0))-finrank ℂ (C (s 0)⊓C (s 1) : Submodule ℂ Z) := by
    rw [eq,top_inf_eq,top_inf_eq] at t
    exact t
  exact aux D empty r

theorem live975 {E R I L:Type} [Fintype E] [Fintype R] [Fintype L]
    (R0:Matrix E R ℂ) (T:I→Matrix E L ℂ) (i:I)
    (t:0<finrank ℂ (range R0.mulVecLin ⊓ range (T i).mulVecLin : Submodule ℂ (E→ℂ))) :
    ∃u:range R0.mulVecLin,u≠0 ∧ u.val∈range (T i).mulVecLin := by
  have h:(range R0.mulVecLin ⊓ range (T i).mulVecLin : Submodule ℂ (E→ℂ))≠⊥:=by
    intro eq;rw [eq,finrank_bot] at t;omega
  obtain ⟨x,hx,nz⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨⟨x,hx.1⟩,fun e=>nz (congrArg Subtype.val e),hx.2⟩

theorem dim975 {E R:Type} [Fintype E] [Fintype R] (R0:Matrix E R ℂ)
    (e:Fintype.card E=1745) (p:finrank ℂ (ker R0ᵀ.mulVecLin)=1727) :
    finrank ℂ (range R0.mulVecLin)=18 ∧ finrank ℂ ((E→ℂ)⧸ker R0ᵀ.mulVecLin)=18 := by
  have f:=R0ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have g:=(ker R0ᵀ.mulVecLin).finrank_quotient_add_finrank
  change R0ᵀ.rank+finrank ℂ (ker R0ᵀ.mulVecLin)=finrank ℂ (E→ℂ) at f
  rw [Matrix.rank_transpose,Module.finrank_pi,e,p] at f
  rw [Module.finrank_pi,e,p] at g
  change R0.rank=18 ∧ _
  omega
#print axioms rank975
#print axioms dim975
end
end RectangularH3.PaperPencil

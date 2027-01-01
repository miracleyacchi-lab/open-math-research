import U2Active104
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
open MvPolynomial
variable {J:Type}

def pencil105 (A B:Mix97 prv d f) (i:Fin a):
    Matrix (Lab prv d f i) (Lab prv d f i) (MvPolynomial Unit ℂ):=
  Matrix.of fun j k=>MvPolynomial.C (A i j k)+MvPolynomial.X ()*
    MvPolynomial.C (B i j k-A i j k)

def value105 (A B:Mix97 prv d f) (u:Unit→ℂ):Mix97 prv d f:=
  fun i=>(pencil105 A B i).map (MvPolynomial.eval u)

theorem formula105 (A B:Mix97 prv d f) (u:Unit→ℂ) (i:Fin a) (j k:Lab prv d f i):
    value105 A B u i j k=A i j k+u ()*(B i j k-A i j k):=by
  simp [value105,pencil105]

theorem start105 (A B:Mix97 prv d f) :value105 A B 0=A:=by
  funext i
  ext j k
  simp [formula105]

theorem end105 (A B:Mix97 prv d f) :value105 A B 1=B:=by
  funext i
  ext j k
  rw [formula105,Pi.one_apply,one_mul,add_sub_cancel]

theorem fixed105 (A B:Mix97 prv d f) (u:Unit→ℂ) (i:Fin a) (j:Lab prv d f i) (h:A i j=B i j):
    value105 A B u i j=A i j:=by
  funext k
  rw [formula105,h,sub_self,mul_zero,add_zero]

theorem safe105 (A B:Mix97 prv d f) (hb:∀i,(B i).det≠0):
    Dense78 fun u:Unit→ℂ=>∀i,(value105 A B u i).det≠0:=by
  refine Dense78.family (r:=fun i u=>(value105 A B u i).det≠0) (fun i=>?_)
  have eq (u:Unit→ℂ) : MvPolynomial.eval u (pencil105 A B i).det=(value105 A B u i).det:=
    (det_map_eval _ _).symm
  exact (Dense78.nz (pencil105 A B i).det 1 (by rw [eq,end105];exact hb i)).imp
    fun u h=>by rwa [←eq]

def ord105 (D:ID57 d f→Fin K→ℂ) (ord:J→IBPt prv d f) (T:J→Fin l→ℂ)
    (A:Mix97 prv d f):=span ℂ (Set.range (fun j=>tensor (draw98 A D (ord j)) (T j)))

theorem rank105 [Fintype J] (A B:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ)
    (ord:J→IBPt prv d f) (T:J→Fin l→ℂ) (S:Submodule ℂ (Tx82 K l))
    (top:S ⊔ ord105 D ord T A=⊤):
    Dense78 fun u:Unit→ℂ=>S ⊔ ord105 D ord T (value105 A B u)=⊤:=by
  let g:J→Fin K→Fin l→MvPolynomial Unit ℂ:=fun j h k=>
    (∑t:Lab prv d f (ord j).1,pencil105 A B (ord j).1 (ord j).2 t *
      MvPolynomial.C (D (tag57 (prv:=prv) (ord j).1 t) h))*MvPolynomial.C (T j k)
  have eq (u:Unit→ℂ):
      span ℂ (Set.range fun j h k=>MvPolynomial.eval u (g j h k))=
      ord105 D ord T (value105 A B u):=by
    unfold ord105
    apply congrArg (span ℂ)
    apply congrArg Set.range
    funext j h k
    simp only [g,map_mul,map_sum,eval_C,tensor,draw98,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,value105,Matrix.map_apply]
  have low:finrank ℂ (Tx82 K l)≤finrank ℂ ↥(S ⊔
      span ℂ (Set.range fun j h k=>MvPolynomial.eval (0:Unit→ℂ) (g j h k))):=by
    rw [eq,start105,top,finrank_top]
  refine (extra92 S g 0 low).imp ?_
  intro u hu
  rw [eq] at hu
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hu)

theorem regular105 [Fintype J] (A B:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ)
    (ord:J→IBPt prv d f) (T:J→Fin l→ℂ) (S:Submodule ℂ (Tx82 K l))
    (top:S ⊔ ord105 D ord T A=⊤) (hb:∀i,(B i).det≠0):
    ∃C:Mix97 prv d f,(∀i,(C i).det≠0) ∧ S ⊔ ord105 D ord T C=⊤ ∧
      ∀i j,A i j=B i j→C i j=A i j:=by
  obtain ⟨u,hu,ok⟩:=((safe105 A B hb).both (rank105 A B D ord T S top)).point
  exact ⟨_,hu,ok,fixed105 A B u⟩

#print axioms regular105
end
end RectangularH3.U2Jan

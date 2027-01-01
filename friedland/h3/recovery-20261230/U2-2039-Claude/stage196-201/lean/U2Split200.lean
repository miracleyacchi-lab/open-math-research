import U2Split199
import U2Regular105
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 45000
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {J:Type}
open MvPolynomial

def pen200 (R S:Matrix ι ι ℂ):Matrix ι ι (MvPolynomial Unit ℂ):=
  Matrix.of fun j k=>MvPolynomial.C (R j k)+X ()*MvPolynomial.C (S j k-R j k)

def value200 (R S:Matrix ι ι ℂ) (u:Unit→ℂ):Matrix ι ι ℂ:=
  (pen200 R S).map (eval u)

omit [Fintype ι] [DecidableEq ι] in
theorem formula200 (R S:Matrix ι ι ℂ) (u:Unit→ℂ) (j k:ι):
    value200 R S u j k=R j k+u ()*(S j k-R j k):=by
  simp [value200,pen200]

omit [Fintype ι] [DecidableEq ι] in
theorem start200 (R S:Matrix ι ι ℂ):value200 R S 0=R:=by
  ext j k
  simp [formula200]

omit [Fintype ι] [DecidableEq ι] in
theorem end200 (R S:Matrix ι ι ℂ):value200 R S 1=S:=by
  ext j k
  simp [formula200]

omit [Fintype ι] [DecidableEq ι] in
theorem sparse200 {R S:Matrix ι ι ℂ} (hr:Sparse183 blk tag R) (hs:Sparse183 blk tag S)
    (u:Unit→ℂ):Sparse183 blk tag (value200 R S u):=by
  intro i j h
  by_contra bad
  have r:R i j=0:=not_not.mp fun v=>bad (hr i j v)
  have s:S i j=0:=not_not.mp fun v=>bad (hs i j v)
  simp [formula200,r,s] at h

def ord200 (D:ι→Fin K→ℂ) (ord:J→ι) (T:J→Fin l→ℂ) (R:Matrix ι ι ℂ):=
  span ℂ (Set.range (fun j=>tensor (move183 R D (ord j)) (T j)))

omit [DecidableEq ι] in
theorem rank200 [Fintype J] (R S:Matrix ι ι ℂ) (D:ι→Fin K→ℂ)
    (ord:J→ι) (T:J→Fin l→ℂ) (L:Submodule ℂ (Tx82 K l))
    (top:L ⊔ ord200 D ord T R=⊤):Dense78 fun u=>L ⊔ ord200 D ord T (value200 R S u)=⊤:=by
  let f:J→Fin K→Fin l→MvPolynomial Unit ℂ:=fun j h k=>
    (∑t,pen200 R S (ord j) t * MvPolynomial.C (D t h))*MvPolynomial.C (T j k)
  have eq (u:Unit→ℂ):
      span ℂ (Set.range fun j h k=>MvPolynomial.eval u (f j h k))=ord200 D ord T (value200 R S u):=by
    unfold ord200
    apply congrArg (span ℂ)
    apply congrArg Set.range
    funext j h k
    simp only [f,map_mul,map_sum,eval_C,tensor,move183,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,value200,Matrix.map_apply]
  have low:finrank ℂ (Tx82 K l)≤finrank ℂ ↥(L ⊔
      span ℂ (Set.range fun j h k=>MvPolynomial.eval (0:Unit→ℂ) (f j h k))):=by
    rw [eq,start200,top,finrank_top]
  refine (extra92 L f 0 low).imp ?_
  intro u hu
  rw [eq] at hu
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hu)

theorem regular200 [Fintype J] {R S:Matrix ι ι ℂ} (hr:Sparse183 blk tag R) (hs:Sparse183 blk tag S)
    (nz:S.det≠0) (D:ι→Fin K→ℂ) (ord:J→ι) (T:J→Fin l→ℂ) (L:Submodule ℂ (Tx82 K l))
    (top:L ⊔ ord200 D ord T R=⊤):
    ∃C:Matrix ι ι ℂ,Sparse183 blk tag C ∧ C.det≠0 ∧ L ⊔ ord200 D ord T C=⊤ ∧
      ∀i,R i=S i→C i=R i:=by
  have eq (u:Unit→ℂ) : MvPolynomial.eval u (pen200 R S).det=(value200 R S u).det:=
    (det_map_eval _ _).symm
  have safe:Dense78 fun u=>(value200 R S u).det≠0:=
    (Dense78.nz (pen200 R S).det 1 (by rw [eq,end200];exact nz)).imp fun u h=>by rwa [←eq]
  obtain ⟨u,hu,ok⟩:=(safe.both (rank200 R S D ord T L top)).point
  refine ⟨_,sparse200 hr hs u,hu,ok,fun i hi=>?_⟩
  funext j
  rw [formula200,hi,sub_self,mul_zero,add_zero]

#print axioms regular200
end
end RectangularH3.U2Jan

import U2Free94
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
open Pack77
variable {s z:ℕ}
variable {I J:Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem dense95 {S:Submodule ℂ (Tx82 K (m+2))}
    (h:Profile93 P d Q e K m s z S) (T:Finset I):
    Dense78 fun u:I × Fin K→ℂ=>
      K*(m+2)-finrank ℂ ↥(S ⊔ free94 (m+2) (fun i:T=>fun a=>u (i.val,a)))≤
      H91 P d Q e (K-T.card) (m+2) s z:=by
  classical
  obtain ⟨y,hy⟩:=witness94 h T
  rw [Fintype.card_coe] at hy
  let t:I × Fin K→ℂ:=fun p=>if hi:p.1∈T then y ⟨p.1,hi⟩ p.2 else 0
  have pick:(fun i:T=>fun a=>t (i.val,a))=y:=by
    funext i a
    simp [t,i.property]
  let g:(T × Fin (m+2))→Fin K→Fin (m+2)→MvPolynomial (I × Fin K) ℂ:=
    fun r a b=>MvPolynomial.X (r.1.val,a)*MvPolynomial.C (unit94 r.2 b)
  have eq (u:I × Fin K→ℂ):
      (fun r j k=>MvPolynomial.eval u (g r j k))=dirs94 (m+2) (fun i:T=>fun a=>u (i.val,a)):=by
    funext r j k
    simp [g,dirs94,tensor]
  let n:=K*(m+2)-H91 P d Q e (K-T.card) (m+2) s z
  have h':n≤finrank ℂ ↥(S ⊔ span ℂ (Set.range (fun r j k=>MvPolynomial.eval t (g r j k)))):=by
    rw [eq,pick]
    change n≤finrank ℂ ↥(S ⊔ free94 (m+2) y)
    unfold n
    omega
  refine (extra92 S g t h').imp ?_
  intro u hu
  rw [eq] at hu
  unfold n at hu
  unfold free94
  omega

def Sweep95 (P d Q e K m s z:ℕ) (S:Submodule ℂ (Tx82 K (m+2))) (y:I→Fin K→ℂ):Prop:=
  ∀T:Finset I,K*(m+2)-finrank ℂ ↥(S ⊔ free94 (m+2) (fun i:T=>y i.val))≤
    H91 P d Q e (K-T.card) (m+2) s z

theorem sweep95 {S:Submodule ℂ (Tx82 K (m+2))}
    (h:Profile93 P d Q e K m s z S) (I:Type) [Fintype I]:
    Dense78 fun u:I × Fin K→ℂ=>Sweep95 P d Q e K m s z S (Function.curry u):=by
  classical
  exact Dense78.family (r:=fun (T:Finset I) (u:I × Fin K→ℂ)=>
    K*(m+2)-finrank ℂ ↥(S ⊔ free94 (m+2) (fun i:T=>fun a=>u (i.val,a)))≤
      H91 P d Q e (K-T.card) (m+2) s z) (dense95 h)

variable [DecidableEq I]
def used95 (slots:J→Finset I) (T:Finset J):Finset I:=T.biUnion slots

def Cond95 (P d Q e K m s z:ℕ) (slots:J→Finset I):Prop:=
  ∀T:Finset J,H91 P d Q e (K-(used95 slots T).card) (m+2) s z ≤ Fintype.card J-T.card

omit [Fintype I] in
theorem fill95 {S:Submodule ℂ (Tx82 K (m+2))} {y:I→Fin K→ℂ}
    (h:Sweep95 P d Q e K m s z S y)
    (slots:J→Finset I) (cond:Cond95 P d Q e K m s z slots)
    (D:J→Set (Tx82 K (m+2))) (nz:∀j,(D j).Nonempty)
    (free:∀j,∀i∈slots j,∀k:Fin (m+2),tensor (y i) (unit94 k)∈span ℂ (D j)):
    ∃f:J→Tx82 K (m+2),(∀j,f j∈D j) ∧ S ⊔ span ℂ (Set.range f)=⊤:=by
  classical
  have cover:∀T:Finset J,K*(m+2)+T.card≤
      finrank ℂ ↥(S ⊔ T.sup (fun j=>span ℂ (D j)))+Fintype.card J:=by
    intro T
    let U:=used95 slots T
    have sub:free94 (m+2) (fun i:U=>y i.val)≤T.sup (fun j=>span ℂ (D j)):=by
      apply span_le.mpr
      rintro _ ⟨⟨i,k⟩,rfl⟩
      obtain ⟨j,hj,hi⟩:=Finset.mem_biUnion.mp i.property
      exact (Finset.le_sup (f:=fun j=>span ℂ (D j)) hj) (free j i hi k)
    have hw:=(h U).trans (cond T)
    have hdim:=Submodule.finrank_mono (sup_le_sup_left sub S)
    have :=T.card_le_univ
    exact (show ∀{a b c d e:ℕ}, a-b≤d-e→b≤c→e≤d→a+e≤c+d by intros;omega) hw hdim this
  obtain ⟨f,hf,h0⟩:=extend88 S D nz cover
  refine ⟨f,hf,Submodule.eq_top_of_finrank_eq ?_⟩
  have dim:finrank ℂ (Tx82 K (m+2))=K*(m+2):=by simp [Tx82,finrank_pi_fintype]
  exact le_antisymm (Submodule.finrank_le _) (dim.le.trans h0)
#print axioms sweep95
#print axioms fill95
end
end RectangularH3.U2Jan

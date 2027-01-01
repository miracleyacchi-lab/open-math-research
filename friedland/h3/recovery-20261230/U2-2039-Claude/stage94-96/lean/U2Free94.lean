import U2All93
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
variable {q:ℕ} {I:Type}

def unit94 {n:ℕ} (i:Fin n):Fin n→ℂ:=Pi.single i 1

def axis94 (l:ℕ) (f:Fin q↪Fin K) (p:Fin q × Fin l):=
  tensor (unit94 (f p.1)) (unit94 p.2)

theorem ind94 (l:ℕ) (f:Fin q↪Fin K):
    LinearIndependent ℂ (axis94 l f):=by
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  have h:=congrFun (congrFun hc (f t.1)) t.2
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
  rw [Finset.sum_eq_single t] at h
  · simpa [axis94,tensor,unit94] using h
  · intro i _ ne
    by_cases e:i.1=t.1
    · have hn:t.2≠i.2:=fun z=>ne (Prod.ext e z.symm)
      simp [axis94,tensor,unit94,Pi.single_eq_of_ne hn]
    have hn:f t.1≠f i.1:=fun z=>e (f.injective z.symm)
    simp [axis94,tensor,unit94,Pi.single_eq_of_ne hn]
  simp

def dirs94 (l:ℕ) (y:I→Fin K→ℂ) (r:I × Fin l):=tensor (y r.1) (unit94 r.2)
def free94 (l:ℕ) (y:I→Fin K→ℂ):=span ℂ (Set.range (dirs94 l y))

theorem fillAxes94 (S:Submodule ℂ (Tx82 K l)) (i:Fin x↪Fin K) (f:Fin q↪Fin K)
    (sep:∀a b,i a≠f b) (j:Fin q↪I):
    ∃y:I→Fin K→ℂ, q*l+finrank ℂ (S.map (read93 i l))≤finrank ℂ ↥(S ⊔ free94 l y):=by
  let y:=Function.extend j (fun b=>unit94 (f b)) (fun _=>0)
  let D:=span ℂ (Set.range (axis94 l f))
  have sub:D≤free94 l y:=by
    apply span_mono
    rintro _ ⟨p,rfl⟩
    refine ⟨(j p.1,p.2),?_⟩
    unfold dirs94 axis94 y
    dsimp only
    rw [j.injective.extend_apply]
  have hD:finrank ℂ D=q*l:=by
    unfold D
    rw [finrank_span_eq_card (ind94 l f),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have ker:D≤LinearMap.ker (read93 i l):=by
    apply span_le.mpr
    rintro _ ⟨p,rfl⟩
    change read93 i l (axis94 l f p)=0
    funext a k
    change unit94 (f p.1) (i a) * unit94 p.2 k=0
    rw [unit94,Pi.single_eq_of_ne (sep _ _),zero_mul]
  refine ⟨y,?_⟩
  rw [←hD]
  exact (add_ker90 S D _ ker).trans (Submodule.finrank_mono (sup_le_sup_left sub _))

theorem witness94 {S:Submodule ℂ (Tx82 K (m+2))}
    (h:Profile93 P d Q e K m s z S) (I:Type) [Fintype I]:
    ∃ y:I→Fin K→ℂ, K*(m+2)-finrank ℂ ↥(S ⊔ free94 (m+2) y)≤
      H91 P d Q e (K-Fintype.card I) (m+2) s z:=by
  let x:=K-Fintype.card I
  let q:=K-x
  have xk:x≤K:=Nat.sub_le _ _
  have add:x+q=K:=by unfold q;omega
  have qi:q≤Fintype.card I:=by unfold q x;omega
  let i:=Fin.castLEEmb xk
  let f:Fin q↪Fin K:=⟨fun b=>⟨x+b.val,by omega⟩,
    fun _ _ e=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩
  have sep:∀a b,i a≠f b:=by
    intro a b eq
    have hv:a.val=x+b.val:=congrArg Fin.val eq
    omega
  let j:Fin q↪I:=(Fin.castLEEmb qi).trans (Fintype.equivFin I).symm.toEmbedding
  obtain ⟨y,hy⟩:=fillAxes94 S i f sep j
  have hh:=h i
  refine ⟨y,?_⟩
  have eq:K*(m+2)=x*(m+2)+q*(m+2):=by rw [←Nat.add_mul,add]
  change _≤H91 P d Q e x (m+2) s z
  omega

#print axioms ind94
#print axioms witness94
end
end RectangularH3.U2Jan

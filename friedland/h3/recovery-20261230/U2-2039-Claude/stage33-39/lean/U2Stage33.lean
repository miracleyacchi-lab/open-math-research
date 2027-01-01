import U2Stage31
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Reduction980 RectangularH3.SharedSpine
open Matrix MvPolynomial
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
variable {I S K J R B : Type} {E : ℕ}

/-- A prescribed list of at least E different rows of a generic matrix spans
    the entire dual of the E-dimensional quotient. -/
theorem freeRows33 [Fintype S] (idx:S↪I) (sz:E≤Fintype.card S) :
    Contact.Generic (fun x:I×Fin E→ℂ => ∀v:Fin E→ℂ,∃f:S→ℂ,
      ∀t, (∑s,f s*x (idx s,t))=v t) := by
  classical
  let emb:Fin E↪S := (Fin.castLEEmb sz).trans (Fintype.equivFin S).symm.toEmbedding
  let loc:Fin E×Fin E→I×Fin E :=fun z=>(idx (emb z.1),z.2)
  have inj:Function.Injective loc:=by
    rintro ⟨i,j⟩ ⟨k,t⟩ e
    have fst : i=k := emb.injective (idx.injective (congrArg Prod.fst e))
    have snd : j=t:=congrArg Prod.snd e
    rw [fst,snd]
  let G:Matrix (Fin E) (Fin E) (MvPolynomial (I×Fin E) ℂ) :=
    Matrix.of fun i t=>X (loc (i,t))
  let M (x:I×Fin E→ℂ) : Matrix (Fin E) (Fin E) ℂ :=
    Matrix.of fun i t=>x (loc (i,t))
  have read (x:I×Fin E→ℂ):eval x G.det=(M x).det:=by
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    simp [G,M]
  refine ⟨G.det,?_,?_⟩
  · let v:Fin E×Fin E→ℂ:=fun p=>(1:Matrix (Fin E) (Fin E) ℂ) p.1 p.2
    let x:=Function.extend loc v (fun _=>0)
    have mt:M x=1:=by
      ext i t
      exact inj.extend_apply v (fun _=>0) (i,t)
    intro zero
    have z:=read x
    rw [zero,map_zero,mt,Matrix.det_one] at z
    exact zero_ne_one z
  intro x hx v
  rw [read] at hx
  let A:Matrix S (Fin E) ℂ:=Matrix.of fun s t=>x (idx s,t)
  let f:=v ᵥ* (M x)⁻¹
  have pay:f ᵥ* M x=v:=by
    unfold f
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx),Matrix.vecMul_one]
  let y:S→ℂ:=∑i,Pi.single (emb i) (f i)
  have hit:y ᵥ* A=v:=by
    rw [←pay]
    unfold y
    rw [Matrix.sum_vecMul,Matrix.vecMul_eq_sum f]
    simp only [Matrix.single_vecMul]
    rfl
  exact ⟨y,fun t=>congrFun hit t⟩

abbrev Arm33 (S J : Type) := S ⊕ J ⊕ J
abbrev Out33 (K S J : Type) := K × Arm33 S J ⊕ Empty
abbrev off33 (K : Type) := {x:K×K // x.1≠x.2}

def select33 (z:off33 K) (s:S⊕S) : Out33 K S J := match s with
  | .inl i=>.inl (z.val.1,.inl i)
  | .inr i=>.inl (z.val.2,.inl i)

theorem selectInj33 (z:off33 K) :
    Function.Injective (select33 (S:=S) (J:=J) z) := by
  have d:=z.property
  rintro (x|x) (y|y) h <;> simp [select33] at h ⊢ <;> grind

def pairCover33 [Fintype S] (x:Out33 K S J×Fin E→ℂ) : Prop :=
  ∀ z:off33 K,∀v:Fin E→ℂ,∃ (f g:S→ℂ),
    ∀t,(∑s,f s*x (.inl (z.val.1,.inl s),t))+
      (∑s,g s*x (.inl (z.val.2,.inl s),t))=v t

theorem pairGen33 [Fintype S] [Fintype K] (sz:E≤2*Fintype.card S) :
    Contact.Generic (pairCover33 (K:=K) (S:=S) (J:=J) (E:=E)) := by
  classical
  have one (z:off33 K):=freeRows33 (E:=E) ⟨_,selectInj33 (S:=S) (J:=J) z⟩
    (by rw [Fintype.card_sum];omega)
  apply (Contact.generic_forall one).mono
  intro x hx z v
  obtain ⟨f,hf⟩:=hx z v
  refine ⟨fun s=>f (.inl s),fun s=>f (.inr s),fun t=>?_⟩
  have h:=hf t
  rw [Fintype.sum_sum_type] at h
  exact h

theorem test33 {σ : Type} {T:(σ→ℂ)→Prop} (gen:Contact.Generic T)
    (q:MvPolynomial σ ℂ) (nq:q≠0) : ∃x,T x ∧ eval x q≠0 := by
  have v:Contact.Generic (fun x:σ→ℂ =>eval x q≠0):=⟨q,nq,fun _ h=>h⟩
  obtain ⟨p,hp,use⟩:=gen.and v
  by_contra! none
  apply hp
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  by_contra nx
  exact (use x nx).2 (none x (use x nx).1)

#print axioms freeRows33
#print axioms pairGen33
#print axioms test33
end
end RectangularH3.U2Jan

import U2Stage41
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Reduction980 RectangularH3.SharedSpine
open Matrix MvPolynomial
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
variable {K R B S:Type} {t e : ℕ}

def slots42 (i:K) (u:Fin t↪R) (s:Fin t):Rows34 K R B:=own34 i (.inr (u s))
theorem slotsInj42 (i:K) (u:Fin t↪R) :
    Function.Injective (slots42 (B:=B) i u):=by
  intro x y h
  simp [slots42,own34] at h
  exact h
theorem slotsDiff42 {i k:K} (ik:i≠k) (u:Fin t↪R) (s q:Fin t):
    slots42 (B:=B) i u s≠slots42 k u q:=by simp [slots42,own34,ik]

def supply42 (i k:K) (d:S↪B⊕R) : S⊕S→Rows34 K R B:=
  Sum.elim (fun s=>own34 i (d s)) (fun s=>own34 k (d s))
theorem ownInj42 {i k:K} {x y:B⊕R} (eq:own34 i x=own34 k y) :
    i=k ∧ x=y:=by
  cases x <;> cases y <;> simp [own34] at eq ⊢ <;> grind

theorem supplyInj42 {i k:K} (ik:i≠k) (d:S↪B⊕R) : Function.Injective (supply42 i k d):=by
  rintro (x|x) (y|y) h <;> simp only [supply42,Sum.elim_inr,Sum.elim_inl] at h <;>
    obtain ⟨eq,eq'⟩:=ownInj42 h <;> have :=d.injective eq' <;> grind

variable [Fintype K] [Fintype R] [Fintype B] [Fintype S]
    [DecidableEq K] [DecidableEq R] [DecidableEq B]

def patch42 (i:K) (u:Fin t↪R) (d:S↪B⊕R) (f:Fin t→S→ℂ):
    Matrix (Rows34 K R B) (Rows34 K R B) ℂ:=
  Matrix.of fun z=> ∑s, if z=slots42 i u s then ∑a,Pi.single (own34 i (d a)) (f s a) else 0

theorem patchRead42 (i:K) (u:Fin t↪R) (d:S↪B⊕R) (f:Fin t→S→ℂ) (s:Fin t)
    (x:Rows34 K R B→ℂ):
    (patch42 i u d f *ᵥ x) (slots42 i u s)=∑a,f s a*x (own34 i (d a)):=by
  change (∑c, if slots42 i u s=slots42 (B:=B) i u c then
    ∑a,Pi.single (own34 i (d a)) (f c a) else 0) ⬝ᵥ x=_
  rw [Finset.sum_eq_single s]
  · rw [if_pos rfl,sum_dotProduct]
    simp only [single_dotProduct]
  · intro q _ h
    rw [if_neg (fun he=>h ((slotsInj42 i u) he).symm)]
  · simp

theorem patchNone42 (i:K) (u:Fin t↪R) (d:S↪B⊕R) (f:Fin t→S→ℂ) (z:Rows34 K R B)
    (x:Rows34 K R B→ℂ) (avoid:∀s,z≠slots42 i u s) :
    (patch42 i u d f *ᵥ x) z=0:=by
  simp [Matrix.mulVec,patch42,avoid]

theorem patchOwn42 (i:K) (u:Fin t↪R) (d:S↪B⊕R) (f:Fin t→S→ℂ) (h:K) (a:B⊕R)
    (x:Rows34 K R B→ℂ) (hx:∀s,x (own34 h s)=0) :
    (patch42 i u d f *ᵥ x) (own34 h a)=0:=by
  by_cases eq:∃s,own34 h a=slots42 i u s
  · obtain ⟨s,he⟩:=eq
    have same:h=i:=(ownInj42 he).1
    subst h
    rw [he,patchRead42]
    simp [hx]
  push Not at eq
  exact patchNone42 _ _ _ _ _ _ eq

def preserves42 (M:Matrix (Rows34 K R B) (Rows34 K R B) ℂ):Prop:=
  (∀h:K,∀x:Rows34 K R B→ℂ,(∀s,x (own34 h s)=0)→∀s,(M *ᵥ x) (own34 h s)=0) ∧
  (∀x:Rows34 K R B→ℂ,∀z:off33 K,(M *ᵥ x) (share34 z)=x (share34 z))

/-- Separating repeated coordinates by modifications of private rows only. -/
theorem realize42 {i k:K} (ik:i≠k) (u:Fin t↪R) (d:S↪B⊕R)
    (avoid:∀a s,d a≠.inr (u s)) (sz:e≤2*Fintype.card S)
    (q:MvPolynomial (Rows34 K R B×Fin e) ℂ) (nq:q≠0):
    ∃(M:Matrix (Rows34 K R B) (Rows34 K R B) ℂ) (Y:Matrix (Rows34 K R B) (Fin e) ℂ),
      preserves42 M ∧ (∀s,Y (slots42 i u s)=Y (slots42 k u s)) ∧
      eval (fun z=>(M*Y) z.1 z.2) q≠0:=by
  obtain ⟨x,hx,nx⟩:=test33 (freeRows33 ⟨_,supplyInj42 ik d⟩ (by rw [Fintype.card_sum];omega)) q nq
  let F:=slots42 (B:=B) i u
  let G:=slots42 (B:=B) k u
  choose f hf using fun s=>hx (fun j=>x (F s,j)-x (G s,j))
  let A:=patch42 i u d (fun s a=>f s (.inl a))
  let D:=patch42 k u d (fun s a=>f s (.inr a))
  let M:=1+(A-D)
  let X0:Matrix (Rows34 K R B) (Fin e) ℂ:=Matrix.of fun z j=>x (z,j)
  let Y:=X0-(A-D)*X0
  have same (s:Fin t):Y (F s)=Y (G s):=by
    funext j
    let v:=fun z=>x (z,j)
    change v (F s)-((A-D) *ᵥ v) (F s)=v (G s)-((A-D) *ᵥ v) (G s)
    rw [Matrix.sub_mulVec,Pi.sub_apply,Pi.sub_apply]
    have h:=hf s j
    rw [Fintype.sum_sum_type] at h
    unfold A D F G
    rw [patchRead42,patchRead42,patchNone42 _ _ _ _ _ _ (slotsDiff42 ik u s),
        patchNone42 _ _ _ _ _ _ (slotsDiff42 ik.symm u s)]
    change (∑a,f s (.inl a)*x (own34 i (d a),j))+(∑a,f s (.inr a)*x (own34 k (d a),j))=
      x (slots42 i u s,j)-x (slots42 k u s,j) at h
    dsimp only [v]
    linear_combination -h
  have fix (h:K) (a:S) (j:Fin e) : Y (own34 h (d a)) j=x (own34 h (d a),j):=by
    let v:=fun z=>x (z,j)
    change v _-((A-D) *ᵥ v) (own34 h (d a))=_
    rw [Matrix.sub_mulVec,Pi.sub_apply]
    unfold A D
    rw [patchNone42 _ _ _ _ _ _ (fun s he=>avoid a s (ownInj42 he).2),
        patchNone42 _ _ _ _ _ _ (fun s he=>avoid a s (ownInj42 he).2),sub_zero,sub_zero]
  have read (h:K) (g:Fin t→S→ℂ) : patch42 h u d g * Y=patch42 h u d g * X0:=by
    ext z j
    change (patch42 h u d g *ᵥ fun z=>Y z j) z=(patch42 h u d g *ᵥ fun z=>X0 z j) z
    by_cases existsZ:∃s,z=slots42 h u s
    · obtain ⟨s,rfl⟩:=existsZ
      rw [patchRead42,patchRead42]
      simp only [fix,X0,Matrix.of_apply]
    push Not at existsZ
    rw [patchNone42 _ _ _ _ z _ existsZ,patchNone42 _ _ _ _ z _ existsZ]
  have hit:M*Y=X0:=by
    unfold M A D
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.sub_mul,read,read,←Matrix.sub_mul]
    exact sub_add_cancel _ _
  refine ⟨M,Y,⟨?_,?_⟩,same,?_⟩
  · intro h v hv a
    unfold M A D
    rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.sub_mulVec,Pi.add_apply,Pi.sub_apply,hv,
        patchOwn42 _ _ _ _ h _ _ hv,patchOwn42 _ _ _ _ h _ _ hv,sub_zero,add_zero]
  · intro v z
    have no (h:K) (s:Fin t):share34 (B:=B) (R:=R) z≠slots42 h u s:=by simp [share34,slots42,own34]
    unfold M A D
    rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.sub_mulVec,Pi.add_apply,Pi.sub_apply,
        patchNone42 _ _ _ _ _ _ (no i),patchNone42 _ _ _ _ _ _ (no k),sub_zero,add_zero]
  rw [hit]
  exact nx
#print axioms realize42
end
end RectangularH3.U2Jan

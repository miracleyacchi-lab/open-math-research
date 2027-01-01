import U2Extra88
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
namespace Pack77
def view {R:Type} (a:Pack77 P d K l R) (i:Fin x↪Fin K) (j:Fin m↪Fin l):Pack77 P d x m R:=
  ⟨a.s,a.v,fun h=>a.Y h ∘ i,fun h=>a.z h ∘ j,a.W⟩

def lift89 (a:Pack77 P d x m ℂ) (i:Fin x↪Fin K) (j:Fin m↪Fin l):Pack77 P d K l ℂ:=
  ⟨a.s,a.v,fun h=>Function.extend i (a.Y h) 0,fun h=>Function.extend j (a.z h) 0,a.W⟩

theorem view_lift89 (a:Pack77 P d x m ℂ) (i:Fin x↪Fin K) (j:Fin m↪Fin l):
    (a.lift89 i j).view i j=a:=by
  cases a
  simp only [lift89,view,Function.comp_def,i.injective.extend_apply,j.injective.extend_apply]

theorem JointAttain.view89 {A:Pack77 P d K l (MvPolynomial σ ℂ)} {B:Pack77 Q e K l (MvPolynomial σ ℂ)}
    (att:JointAttain A B) (i:Fin x↪Fin K) (j:Fin m↪Fin l):
    JointAttain (A.view i j) (B.view i j):=by
  intro a b
  obtain ⟨u,hu,gu⟩:=att (a.lift89 i j) (b.lift89 i j)
  exact ⟨u,(congrArg (fun c=>view c i j) hu).trans (view_lift89 _ _ _),
    (congrArg (fun c=>view c i j) gu).trans (view_lift89 _ _ _)⟩

abbrev Indices89 (K l:ℕ):=Σx:Fin (K+1),Σm:Fin (l+1),(Fin x↪Fin K) × (Fin m↪Fin l)
def All89 (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ):Prop:=
  ∀{x m:ℕ} (i:Fin x↪Fin K) (j:Fin m↪Fin l),Uniform (a.view i j) (b.view i j)

theorem dense89 (A:Pack77 P d K l (MvPolynomial σ ℂ)) (B:Pack77 Q e K l (MvPolynomial σ ℂ))
    (att:JointAttain A B) (hd:d≤P) (he:e≤Q):
    Dense78 fun u:σ→ℂ=>All89 (A.map (MvPolynomial.eval u)) (B.map (MvPolynomial.eval u)):=by
  classical
  let test:Indices89 K l→(σ→ℂ)→Prop:=fun s u=>
    Uniform ((A.view s.2.2.1 s.2.2.2).map (MvPolynomial.eval u))
      ((B.view s.2.2.1 s.2.2.2).map (MvPolynomial.eval u))
  have h:∀s,Dense78 (test s):=fun s=>general _ _ (att.view89 s.2.2.1 s.2.2.2) hd he
  refine (Dense78.family h).imp ?_
  intro u ok x m i j
  have hx:x≤K:=by simpa using Fintype.card_le_of_injective _ i.injective
  have hm:m≤l:=by simpa using Fintype.card_le_of_injective _ j.injective
  exact ok ⟨⟨x,by omega⟩,⟨m,by omega⟩,i,j⟩

theorem templates89 (P d Q e K l:ℕ) :
    let V:=Keys P d K l ⊕ Keys Q e K l
    JointAttain (templ Sum.inl:Pack77 P d K l (MvPolynomial V ℂ))
      (templ Sum.inr:Pack77 Q e K l (MvPolynomial V ℂ)):=by
  intro V a b
  refine ⟨Sum.elim a.code b.code,?_,?_⟩ <;> rw [specialize] <;> rfl

theorem all89 (hd:d≤P) (he:e≤Q) (K l:ℕ):
    ∃a:Pack77 P d K l ℂ, ∃b:Pack77 Q e K l ℂ, All89 a b:=by
  obtain ⟨u,h⟩:=(dense89 _ _ (templates89 P d Q e K l) hd he).point
  exact ⟨_,_,h⟩

def combined (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ):=a.space ⊔ b.space

theorem as_space (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ):
    dimension a b=finrank ℂ (combined a b):=by
  unfold dimension
  rw [span_union]
  rfl

def keep89 (K:ℕ) (j:Fin m↪Fin l):Tx82 K l→ₗ[ℂ]Tx82 K m :=
  column86 K (LinearMap.funLeft ℂ ℂ j)

theorem All89.kept {a:Pack77 P d K l ℂ} {b:Pack77 Q e K l ℂ} (h:All89 a b)
    (hd:d+1≤P) (he:e+1≤Q) (j:Fin m↪Fin l):
    J87 P d Q e K m≤finrank ℂ ((combined a b).map (keep89 K j)):=by
  have hr:=(h (.refl _) j).bound87 hd he le_rfl le_rfl
  rw [as_space] at hr
  unfold combined keep89
  rw [Submodule.map_sup,third_space,third_space]
  exact hr

#print axioms all89
#print axioms All89.kept
end Pack77
end
end RectangularH3.U2Jan

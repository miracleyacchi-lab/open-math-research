import U2Quota116
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {P Q:ℕ} {J U:Type} {g i j:Fin a}
variable {G:Type} [Fintype G]

def load117 (src:G→Fin a) (M:G→ℕ) (i:Fin a):=
  ∑g,if src g=i then M g else 0

theorem card117 (src:G→Fin a) (M:G→ℕ) (i:Fin a):
    Fintype.card {t:(Σg,Fin (M g)) //src t.1=i}=load117 src M i:=by
  rw [Fintype.card_subtype]
  have eq : (Finset.univ.filter (fun t:Σg,Fin (M g)=>src t.1=i)).card=∑t:Σg,Fin (M g),if src t.1=i then (1:ℕ) else 0:=by rw [←Finset.sum_filter];simp
  rw [eq]
  rw [Fintype.sum_sigma]
  unfold load117
  apply Finset.sum_congr rfl
  intro g _
  by_cases h:src g=i <;> simp [h]

theorem allocate117 (src:G→Fin a) (M:G→ℕ)
    (pay:∀i,load117 src M i≤size115 prv d f i):
    ∃e:∀g,Fin (M g)↪Lab prv d f (src g),
      Function.Injective (fun t:Σg,Fin (M g)=>seat104 (src t.1) (e t.1) t.2):=by
  let S:=fun i=>{t:(Σg,Fin (M g)) //src t.1=i}
  have h:∀i,Fintype.card (S i)≤Fintype.card (Lab prv d f i):=by
    intro i
    unfold S
    rw [card117,card115]
    exact pay i
  let y (i:Fin a):S i↪Lab prv d f i:=(Fintype.equivFin (S i)).toEmbedding.trans
    ((Fin.castLEEmb (h i)).trans (Fintype.equivFin _).symm.toEmbedding)
  let b:(Σg,Fin (M g))→Σi,S i:=fun t=>⟨src t.1,⟨t,rfl⟩⟩
  have bi:Function.Injective b:=by
    intro x z e
    exact congrArg (fun t:Σi,S i=>t.2.val) e
  let Y:(Σi,S i)→IBPt prv d f:=fun t=>⟨t.1,y t.1 t.2⟩
  have yi:Function.Injective Y:=by
    rintro ⟨k,x⟩ ⟨j,z⟩ e
    have eq:k=j:=congrArg Sigma.fst e
    subst j
    rw [show x=z from (y k).injective (eq_of_heq (Sigma.mk.inj_iff.mp e).2)]
  let e:∀g,Fin (M g)↪Lab prv d f (src g):=fun g=>
    ⟨fun r=>y (src g) ⟨⟨g,r⟩,rfl⟩,by
      intro x z eq
      have he: (⟨g,x⟩:Σg,Fin (M g))=⟨g,z⟩:=congrArg Subtype.val ((y (src g)).injective eq)
      exact eq_of_heq (Sigma.mk.inj_iff.mp he).2⟩
  exact ⟨e,yi.comp bi⟩

variable {k t:Fin a→ℕ}

theorem disjoint117 (p:Site111.Family prv nxt d f k t)
    (ne:∀g g',∀x,uses116 (p g) x→uses116 (p g') x→g=g'):
    Function.Injective (Site111.addr p):=by
  rintro ⟨(g|g),r⟩ ⟨(h|h),s⟩ eq
  · change seat104 (p g).i (p g).e r=seat104 (p h).i (p h).e s at eq
    have e:=ne g h _ (.inl ⟨r,rfl⟩) (.inl ⟨s,eq.symm⟩)
    subst h
    rw [(seat104 (p g).i (p g).e).injective eq]
  · change seat104 (p g).i (p g).e r=seat104 (p h).j (p h).e' s at eq
    have e:=ne g h _ (.inl ⟨r,rfl⟩) (.inr ⟨s,eq.symm⟩)
    subst h
    exact ((p g).ok.ij (congrArg Sigma.fst eq)).elim
  · change seat104 (p g).j (p g).e' r=seat104 (p h).i (p h).e s at eq
    have e:=ne g h _ (.inr ⟨r,rfl⟩) (.inl ⟨s,eq.symm⟩)
    subst h
    exact ((p g).ok.ij (congrArg Sigma.fst eq.symm)).elim
  change seat104 (p g).j (p g).e' r=seat104 (p h).j (p h).e' s at eq
  have e:=ne g h _ (.inr ⟨r,rfl⟩) (.inr ⟨s,eq.symm⟩)
  subst h
  rw [(seat104 (p g).j (p g).e').injective eq]
#print axioms allocate117
#print axioms disjoint117
end
end RectangularH3.U2Jan

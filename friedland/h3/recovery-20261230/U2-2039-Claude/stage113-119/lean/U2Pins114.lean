import U2Numbers113
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {P Q:ℕ} {J U:Type} {g i j:Fin a}
variable {M F:Fin a→ℕ}

def reserve114 (f F:Fin a→ℕ) (hf:∀i,F i≤f i):Fin (number113 F)↪ID57 d f where
  toFun r:=Sum.inr ⟨(enum113 F r).1,Fin.castLE (hf _) (enum113 F r).2⟩
  inj' :=by
    intro r s he
    apply (enum113 F).injective
    let b:Family113 F→Family113 f:=fun t=>⟨t.1,Fin.castLE (hf _) t.2⟩
    have inj:Function.Injective b:=by
      rintro ⟨i,u⟩ ⟨j,v⟩ h
      have h0:i=j:=congrArg Sigma.fst h
      subst j
      have eq:Fin.castLE (hf i) u=Fin.castLE (hf i) v:=eq_of_heq (Sigma.mk.inj_iff.mp h).2
      rw [show u=v from Fin.ext (congrArg (@Fin.val (f i)) eq)]
    exact inj (Sum.inr.inj he)

def Zones114 (d f:Fin a→ℕ) (F:Fin a→ℕ) (i:Fin a) (t:ID57 d f):Prop:=
  (∃k:Fin (d i),t=.inl ⟨i,k⟩) ∨
  (∃k:Fin (f i),F i≤k.val ∧ t=.inr ⟨i,k⟩)

theorem choose114 (prv:Fin a→Fin a) (hp:d i≤P) (hf:F i+(P-d i)≤f i):
    ∃L:Pins108 prv d f i P,∀r,Zones114 d f F i (name108 prv d f i (L.q r)):=by
  let φ:Fin P≃Fin (d i) ⊕ Fin (P-d i):=Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin];omega)
  let loc:Fin (P-d i)→Fin (f i):=fun r=>⟨F i+r.val,by omega⟩
  have inj:Function.Injective loc:=fun _ _ h=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  let q:Fin (d i) ⊕ Fin (P-d i)→Lab prv d f i:=Sum.elim Sum.inl (fun r=>.inr (.inr (loc r)))
  have hq:Function.Injective q:=by
    rintro (x|x) (y|y) eq
    · exact congrArg Sum.inl (Sum.inl.inj eq)
    · contradiction
    · contradiction
    exact congrArg Sum.inr (inj (Sum.inr.inj (Sum.inr.inj eq)))
  let e:Fin P↪Lab prv d f i:=⟨q ∘ φ,hq.comp φ.injective⟩
  let p:Fin (d i)↪Fin P:=⟨fun j=>φ.symm (.inl j),fun _ _ h=>Sum.inl.inj (φ.symm.injective h)⟩
  have pos:∀j,e (p j)=.inl j:=by
    intro j
    change q (φ (φ.symm (.inl j)))=_
    rw [φ.apply_symm_apply];rfl
  refine ⟨⟨e,p,pos⟩,fun r=>?_⟩
  change Zones114 d f F i (name108 prv d f i (q (φ r)))
  cases φ r with
  | inl j=>exact .inl ⟨j,rfl⟩
  | inr j=>exact .inr ⟨loc j,Nat.le_add_right _ _,rfl⟩

theorem Zones114.sep {t u:ID57 d f} (ht:Zones114 d f F i t)
    (hu:Zones114 d f F j u) (ij:i≠j):t≠u:=by
  rcases ht with ⟨k,rfl⟩|⟨k,_,rfl⟩ <;> rcases hu with ⟨r,rfl⟩|⟨r,_,rfl⟩ <;> simp [ij]

theorem Zones114.away {t:ID57 d f} (ht:Zones114 d f F i t)
    (ig:i≠g) (ip:i≠prv g) (k:Lab prv d f g):t≠name108 prv d f g k:=by
  rcases ht with ⟨r,rfl⟩|⟨r,_,rfl⟩ <;> rcases k with k|k|k <;> simp [name108,tag57,ig,ip]

theorem Zones114.free {t:ID57 d f} (ht:Zones114 d f F i t)
    (hf:∀i,F i≤f i) (r:Fin (number113 F)):reserve114 f F hf r≠t:=by
  rcases ht with ⟨k,rfl⟩|⟨k,hk,rfl⟩
  · intro eq;contradiction
  change Sum.inr (⟨(enum113 F r).1,Fin.castLE (hf _) (enum113 F r).2⟩:Family113 f)≠
    (Sum.inr ⟨i,k⟩:ID57 d f)
  generalize enum113 F r=u
  obtain ⟨j,y⟩:=u
  intro eq
  have ji:j=i:=congrArg Sigma.fst (Sum.inr.inj eq)
  subst j
  have t:Fin.castLE (hf i) y=k:=eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj eq)).2
  have hv:y.val=k.val:=congrArg Fin.val t
  omega
#print axioms choose114
#print axioms Zones114.free
end
end RectangularH3.U2Jan

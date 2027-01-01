import U2Pins114
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {P Q:ℕ} {J U:Type} {g i j:Fin a}
variable {M F:Fin a→ℕ}

def size115 (prv:Fin a→Fin a) (d f:Fin a→ℕ) (t:Fin a):=d t+d (prv t)+f t

theorem card115 (prv:Fin a→Fin a) (d f:Fin a→ℕ) (t:Fin a):
    Fintype.card (Lab prv d f t)=size115 prv d f t:=by
  simp [Lab,size115,Nat.add_assoc]

theorem apart115 {n:ℕ} {I:Type} [Fintype I] (e:Fin P↪I) (h:P+n≤Fintype.card I):
    ∃z:Fin n↪I,∀r k,z r≠e k:=by
  obtain ⟨m,φ,hφ⟩:=complement102 e
  have size:=Fintype.card_congr φ
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at size
  let u:=Fin.castLEEmb (show n≤m by omega)
  refine ⟨⟨fun r=>φ (.inr (u r)),fun _ _ eq=>u.injective (Sum.inr.inj (φ.injective eq))⟩,?_⟩
  intro r k
  rw [←hφ]
  intro eq
  exact Sum.inr_ne_inl (φ.injective eq)

theorem ord115 (e:Fin P↪Lab prv d f i) (e':Fin Q↪Lab prv d f j) (ij:i≠j)
    (room:∀t,M t≤size115 prv d f t)
    (left:P+M i≤size115 prv d f i) (right:Q+M j≤size115 prv d f j):
    ∃ord:Fin (number113 M)↪IBPt prv d f,
      (∀r,(ord r).1=owner113 M r) ∧ (∀r k,ord r≠seat104 i e k) ∧
      (∀r k,ord r≠seat104 j e' k):=by
  have each:∀t,∃z:Fin (M t)↪Lab prv d f t,∀r,
      (∀k,(⟨t,z r⟩:IBPt prv d f)≠seat104 i e k) ∧
      (∀k,(⟨t,z r⟩:IBPt prv d f)≠seat104 j e' k):=by
    intro t
    by_cases hi:t=i
    · subst t
      obtain ⟨z,hz⟩:=apart115 (n:=M i) e (by rw [card115];exact left)
      refine ⟨z,fun r=>⟨fun k eq=>hz r k (eq_of_heq (Sigma.mk.inj_iff.mp eq).2),
        fun k eq=>ij (congrArg Sigma.fst eq)⟩⟩
    by_cases hj:t=j
    · subst t
      obtain ⟨z,hz⟩:=apart115 (n:=M j) e' (by rw [card115];exact right)
      exact ⟨z,fun r=>⟨fun k eq=>hi (congrArg Sigma.fst eq),
        fun k eq=>hz r k (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)⟩⟩
    have bound:M t≤Fintype.card (Lab prv d f t):=by rw [card115];exact room t
    exact ⟨(Fin.castLEEmb bound).trans (Fintype.equivFin _).symm.toEmbedding,
      fun _=>⟨fun _ eq=>hi (congrArg Sigma.fst eq),fun _ eq=>hj (congrArg Sigma.fst eq)⟩⟩
  choose z hz using each
  let y:Family113 M→IBPt prv d f:=fun t=>⟨t.1,z t.1 t.2⟩
  have yi:Function.Injective y:=by
    rintro ⟨k,r⟩ ⟨t,s⟩ eq
    have kt:k=t:=congrArg Sigma.fst eq
    subst t
    rw [show r=s from (z k).injective (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)]
  exact ⟨(enum113 M).toEmbedding.trans ⟨y,yi⟩,fun _=>rfl,
    fun r=>(hz _ (enum113 M r).2).1,fun r=>(hz _ (enum113 M r).2).2⟩

theorem avail115 (hf:∀i,F i≤f i) (ord:Fin (number113 M)↪IBPt prv d f)
    (own:∀r,(ord r).1=owner113 M r) :
    ∀r,∀t∈slots113 M F r,∃k,reserve114 f F hf t=name108 prv d f (ord r).1 k:=by
  intro r t ht
  have he:owner113 F t=owner113 M r:=(Finset.mem_filter.mp ht).2
  rw [own,←he]
  exact ⟨.inr (.inr (Fin.castLE (hf _) (enum113 F t).2)),rfl⟩

theorem own115 (hf:∀i,F i≤f i) (zero:F g=0) (r:Fin (number113 F)) (k:Lab prv d f g):
    reserve114 f F hf r≠name108 prv d f g k:=by
  rcases k with t|t|t
  · intro eq;contradiction
  · intro eq;contradiction
  intro eq
  have eg:(enum113 F r).1=g:=congrArg Sigma.fst (Sum.inr.inj eq)
  have hr:=(enum113 F r).2.isLt
  have eq0:=(congrArg F eg).trans zero
  omega
#print axioms ord115
#print axioms avail115
#print axioms own115
end
end RectangularH3.U2Jan

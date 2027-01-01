import U2Assign103
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {P:ℕ}

def seat104 (i:Fin a) (e:Fin P↪Lab prv d f i):Fin P↪IBPt prv d f:=
  ⟨fun j=>⟨i,e j⟩,fun _ _ he=>e.injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2)⟩

theorem at104 (i:Fin a) (e:Fin P↪Lab prv d f i) (v:Fin P→ℂ) (t:Lab prv d f i):
    put102 (seat104 i e) v ⟨i,t⟩=put102 e v t:=by
  change (∑j,if (⟨i,e j⟩:IBPt prv d f)=⟨i,t⟩ then v j else 0)=(∑j,if e j=t then v j else 0)
  simp

theorem outside104 (i:Fin a) (e:Fin P↪Lab prv d f i) (v:Fin P→ℂ)
    (t:IBPt prv d f) (h:t.1≠i):put102 (seat104 i e) v t=0:=by
  change (∑j,if seat104 i e j=t then v j else 0)=0
  exact Finset.sum_eq_zero (fun j _=>if_neg (fun z=>h (congrArg Sigma.fst z.symm)))

theorem raw104 (i:Fin a) (e:Fin P↪Lab prv d f i) (nxt:Fin a→Fin a) (C:Mix97 prv d f)
    (w:Fin P→ℂ) (j:Fin (d i)) (v:Lab prv d f i)
    (hc:(C i).det≠0) (hn:(C (nxt i)).det≠0)
    (row:∀k,(∑t,w t * C i (e t) k)=if Sum.inl j=k then 1 else 0):
    put102 (seat104 i e) w∈W97 nxt C ⟨i,v⟩:=by
  have req:∀k,(∑t,put102 e w t * C i t k)=if Sum.inl j=k then 1 else 0:=by
    intro k
    rw [pair102 e w (fun t=>C i t k)]
    exact row k
  have eq:coeff97 nxt C ⟨i,v⟩ j =
      ((C (nxt i)).det*(C i).det) • (put102 (seat104 i e) w):=by
    funext t
    by_cases h:t.1=i
    · obtain ⟨k,t⟩:=t
      change k=i at h
      subst k
      simp [coeff97,at104,←adj103 (C i) (put102 e w) (.inl j) req,mul_assoc]
    simp [coeff97,h,outside104 i e w t h]
  have mem:coeff97 nxt C ⟨i,v⟩ j∈W97 nxt C ⟨i,v⟩:=subset_span ⟨j,rfl⟩
  rw [eq] at mem
  have step:=Submodule.smul_mem _ ((C (nxt i)).det*(C i).det)⁻¹ mem
  rw [inv_smul_smul₀ (mul_ne_zero hn hc)] at step
  exact step

theorem active104 (i:Fin a) (e q:Fin P↪Lab prv d f i) (p:Fin (d i)↪Fin P)
    (pos:∀j,q (p j)=.inl j)
    (nxt:Fin a→Fin a) (C:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ)
    (A:Pack77 P (d i) K l ℂ) (T:Fin P→Lab prv d f i→ℂ) (V:Fin P→Fin K→ℂ)
    (plan:Ready103 q p A.W A.Y T V)
    (hc:(C i).det≠0) (hn:(C (nxt i)).det≠0) (ct:∀r,C i (e r)=T r)
    (dv:∀j,D (tag57 (prv:=prv) i (q j))=V j):
    (∀j,draw98 C D (seat104 i e j)=A.Y j) ∧
    (∀w∈span ℂ (Set.range A.W),∀k,wext (le_refl P) (seat104 i e) w∈W97 nxt C (seat104 i e k)):=by
  constructor
  · intro j
    change (∑k,C i (e j) k • D (tag57 (prv:=prv) i k))=_
    rw [ct]
    exact plan.2.2 _ dv _
  intro w hw k
  suffices hm:span ℂ (Set.range A.W) ≤ (W97 nxt C (seat104 i e k)).comap
      (put102 (seat104 i e)) from hm hw
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply raw104 i e nxt C (A.W j) j (e k) hc hn
  intro t
  simp_rw [ct]
  rw [plan.2.1,pos]

#print axioms raw104
#print axioms active104
end
end RectangularH3.U2Jan

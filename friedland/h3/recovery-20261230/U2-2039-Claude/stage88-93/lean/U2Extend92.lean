import U2Defect91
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
theorem basis92 (S:Submodule ℂ (Tx82 x m)) :
    ∃b:Fin (finrank ℂ S)→Tx82 x m,span ℂ (Set.range b)=S:=by
  let B:=Module.finBasis ℂ S
  refine ⟨S.subtype ∘ B,?_⟩
  rw [Set.range_comp,←Submodule.map_span,B.span_eq,Submodule.map_top,Submodule.range_subtype]

theorem range92 {V I J:Type} (f:I→V) (g:J→V):
    Set.range (Sum.elim f g)=Set.range f ∪ Set.range g:=by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i=>exact .inl ⟨i,rfl⟩
    | inr i=>exact .inr ⟨i,rfl⟩
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨.inl i,rfl⟩
  exact ⟨.inr i,rfl⟩

theorem extra92 {I:Type} [Fintype I] (S:Submodule ℂ (Tx82 x m))
    (g:I→Fin x→Fin m→MvPolynomial σ ℂ) {n:ℕ} (t:σ→ℂ)
    (h:n≤finrank ℂ ↥(S ⊔ span ℂ (Set.range (fun i a b=>MvPolynomial.eval t (g i a b))))):
    Dense78 fun u:σ→ℂ=>n≤finrank ℂ ↥(S ⊔ span ℂ (Set.range (fun i a b=>MvPolynomial.eval u (g i a b)))):=by
  obtain ⟨f,hf⟩:=basis92 S
  let M:Matrix (Fin x × Fin m) (Fin (finrank ℂ S) ⊕ I) (MvPolynomial σ ℂ):=
    Matrix.of fun ab i=>Sum.elim (fun j=>MvPolynomial.C (f j ab.1 ab.2)) (fun j=>g j ab.1 ab.2) i
  have eq (u:σ→ℂ):(M.map (MvPolynomial.eval u)).rank=
      finrank ℂ ↥(S ⊔ span ℂ (Set.range (fun i a b=>MvPolynomial.eval u (g i a b)))):=by
    let v:=fun i a b=>MvPolynomial.eval u (g i a b)
    have he:M.map (MvPolynomial.eval u)=Matrix.of
        (fun (ab:Fin x × Fin m) i=>Sum.elim f v i ab.1 ab.2):=by
      ext ab i
      cases i with
      | inl i=>simp [M]
      | inr i=>rfl
    rw [he,rank_of_cols,range92,span_union,hf]
  have test:Dense78 fun u:σ→ℂ=>n≤(M.map (MvPolynomial.eval u)).rank:=
    minor_of_genericRankGE M (genericRankGE_of_point _ t (by rw [eq];exact h))
  exact test.imp fun u hu=>hu.trans (eq u).le

def unpack92 (i:Fin x↪Fin K) (u:Extra91 s z × Fin K→ℂ) : Extra91 s z→Fin x→ℂ :=
  fun t k=>u (t,i k)

theorem under92 {a:Pack77 P d x (m+2) ℂ} {b:Pack77 Q e x (m+2) ℂ}
    (h:All89 a b) (hd:d+1≤P) (he:e+1≤Q) (s z:ℕ) (i:Fin x↪Fin K):
    Dense78 fun u:Extra91 s z × Fin K→ℂ=>
      gain91 P d Q e x (m+2) s z≤finrank ℂ (added91 a b (unpack92 i u)):=by
  obtain ⟨y,hy⟩:=add91 h hd he s z
  let t:Extra91 s z × Fin K→ℂ:=fun p=>Function.extend i (y p.1) 0 p.2
  have h0:unpack92 i t=y:=by
    funext r k
    exact i.injective.extend_apply _ _ _
  let g:Extra91 s z→Fin x→Fin (m+2)→MvPolynomial (Extra91 s z × Fin K) ℂ:=
    fun r a b=>MvPolynomial.X (r,i a) * MvPolynomial.C ((Pi.single (dir91 m r) 1:Fin (m+2)→ℂ) b)
  have eq (u:Extra91 s z × Fin K→ℂ):
      (fun r j k=>MvPolynomial.eval u (g r j k))=newColumn91 m (unpack92 i u):=by
    funext r j k
    simp [g,newColumn91,lineMap90,tensor,unpack92]
  have h':gain91 P d Q e x (m+2) s z≤finrank ℂ ↥(combined a b ⊔ span ℂ
      (Set.range (fun r j k=>MvPolynomial.eval t (g r j k)))):=by
    rw [eq,h0]
    exact hy
  refine (extra92 _ g t h').imp ?_
  intro u hu
  rw [eq] at hu
  exact hu

#print axioms extra92
#print axioms under92
end
end RectangularH3.U2Jan

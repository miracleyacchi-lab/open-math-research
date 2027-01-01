import U2Pair77
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}

def Dense78 (p:(σ→ℂ)→Prop) : Prop :=
  ∃ f:MvPolynomial σ ℂ, f ≠ 0 ∧ ∀ u:σ→ℂ, MvPolynomial.eval u f≠0→p u

namespace Dense78
variable {p q:(σ→ℂ)→Prop}

theorem all (h:∀u,p u) : Dense78 p :=
  ⟨1,one_ne_zero,fun u _=>h u⟩

theorem both (a:Dense78 p) (b:Dense78 q) : Dense78 fun u=>p u ∧ q u:=by
  obtain ⟨f,hf,ap⟩:=a
  obtain ⟨g,hg,bq⟩:=b
  refine ⟨f*g,mul_ne_zero hf hg,fun u h=>?_⟩
  rw [map_mul,mul_ne_zero_iff] at h
  exact ⟨ap u h.1,bq u h.2⟩

theorem imp (a:Dense78 p) (h:∀u,p u→q u) : Dense78 q:=by
  obtain ⟨f,hf,ap⟩:=a
  exact ⟨f,hf,fun u hu=>h u (ap u hu)⟩

theorem family {ι:Type} [Fintype ι] {r:ι→(σ→ℂ)→Prop} (a:∀i,Dense78 (r i)):
    Dense78 fun u=>∀i,r i u:=by
  classical
  suffices aux:∀s:Finset ι,Dense78 fun u=>∀i∈s,r i u from
    (aux .univ).imp fun _ h i=>h i (Finset.mem_univ _)
  intro s
  induction s using Finset.induction_on with
  | empty=>exact all (by simp)
  | @insert i s _ ih=>
    exact ((a i).both ih).imp (by simp)

theorem point (a:Dense78 p) : ∃u,p u:=by
  obtain ⟨f,hf,ap⟩:=a
  obtain ⟨u,h⟩:=exists_eval_ne_zero_finset {f} (by simpa using hf)
  exact ⟨u,ap u (h f (Finset.mem_singleton_self _))⟩

theorem nz (f:MvPolynomial σ ℂ) (x:σ→ℂ) (h:MvPolynomial.eval x f≠0) :
    Dense78 fun u=>MvPolynomial.eval u f≠0:=
  ⟨f,fun z=>h (by rw [z,map_zero]),fun _ a=>a⟩

theorem inject {ι:Type} [Fintype ι] (g:ι→MvPolynomial σ ℂ) (x:σ→ℂ)
    (h:Function.Injective fun i=>MvPolynomial.eval x (g i)) :
    Dense78 fun u=>Function.Injective fun i=>MvPolynomial.eval u (g i):=by
  have step : ∀i j,Dense78 fun u:σ→ℂ=>MvPolynomial.eval u (g i)=MvPolynomial.eval u (g j)→i=j:=by
    intro i j
    by_cases e:i=j
    · exact all (fun _ _=>e)
    exact (nz (g i-g j) x (by rw [map_sub];exact sub_ne_zero.mpr (fun v=>e (h v)))).imp
      fun _ hv z=>False.elim (hv (by rw [map_sub,z,sub_self]))
  exact (family (r:=fun i u=>∀j,MvPolynomial.eval u (g i)=MvPolynomial.eval u (g j)→i=j)
    (fun i=>family (r:=fun j u=>MvPolynomial.eval u (g i)=MvPolynomial.eval u (g j)→i=j)
      (step i))).imp fun _ a _ _ h=>a _ _ h

end Dense78

namespace Pack77

theorem basis_W (W:Submodule ℂ (Fin P→ℂ)) (h:finrank ℂ W=d) :
    ∃b:Fin d→Fin P→ℂ,span ℂ (Set.range b)=W:=by
  let B:Basis (Fin d) ℂ W:=(Module.finBasis ℂ W).reindex (finCongr h)
  refine ⟨W.subtype ∘ B,?_⟩
  rw [Set.range_comp,←Submodule.map_span,B.span_eq,Submodule.map_top,Submodule.range_subtype]

def Attain (A:Pack77 P d K l (MvPolynomial σ ℂ)) :=
  ∀a:Pack77 P d K l ℂ, ∃u:σ→ℂ,A.map (MvPolynomial.eval u)=a

def Proper (A:Pack77 P d K l ℂ):Prop :=
  Function.Injective A.s ∧ LinearIndependent ℂ A.W

theorem proper (A:Pack77 P d K l (MvPolynomial σ ℂ)) (att:A.Attain) (hd:d≤P):
    Dense78 fun u=> (A.map (MvPolynomial.eval u)).Proper:=by
  let a:Pack77 P d K l ℂ:=⟨fun i=>(i.val:ℂ),0,0,0,fun i j=>if Fin.castLE hd i=j then 1 else 0⟩
  obtain ⟨x,hx⟩:=att a
  have hs:Function.Injective (A.map (MvPolynomial.eval x)).s := by
    rw [hx]
    intro i j he
    exact Fin.ext (Nat.cast_injective (R:=ℂ) he)
  have h1:Dense78 fun u=>Function.Injective (A.map (MvPolynomial.eval u)).s:=
    Dense78.inject A.s x hs
  let M:Matrix (Fin d) (Fin d) (MvPolynomial σ ℂ):=Matrix.of fun i j=>A.W i (Fin.castLE hd j)
  have mat (u:σ→ℂ) : (MvPolynomial.eval u) M.det =
      (Matrix.of fun i (j:Fin d)=>(A.map (MvPolynomial.eval u)).W i (Fin.castLE hd j)).det:=
    (det_map_eval _ _).symm
  have nz:MvPolynomial.eval x M.det≠0:=by
    rw [mat,hx]
    have eq : (Matrix.of fun i (j:Fin d)=>a.W i (Fin.castLE hd j))=1:=by
      ext i j
      simp [a,Matrix.one_apply,Fin.ext_iff]
    rw [eq,Matrix.det_one]
    exact one_ne_zero
  refine (h1.both (Dense78.nz M.det x nz)).imp fun u hh=>⟨hh.1,?_⟩
  have ne:=hh.2
  rw [mat] at ne
  let N:=Matrix.of fun i (j:Fin d)=>(A.map (MvPolynomial.eval u)).W i (Fin.castLE hd j)
  have li:=Matrix.linearIndependent_rows_of_det_ne_zero (A:=N) ne
  let pr:(Fin P→ℂ)→ₗ[ℂ](Fin d→ℂ):=LinearMap.funLeft ℂ ℂ (Fin.castLE hd)
  exact LinearIndependent.of_comp pr li

#print axioms proper
end Pack77
end
end RectangularH3.U2Jan

import U2Generic78
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}

namespace Pack77
def dimension (A:Pack77 P d K l ℂ) (B:Pack77 Q e K l ℂ) :=
  finrank ℂ (span ℂ (A.group 0 ∪ B.group 0))

def JointAttain (A:Pack77 P d K l (MvPolynomial σ ℂ)) (B:Pack77 Q e K l (MvPolynomial σ ℂ)) :=
  ∀(a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ), ∃u:σ→ℂ,
    A.map (MvPolynomial.eval u)=a ∧ B.map (MvPolynomial.eval u)=b

def Achieved (P d Q e x m n:ℕ):Prop :=
  ∃ (a:Pack77 P d x m ℂ) (b:Pack77 Q e x m ℂ),
     Function.Injective a.s ∧ Function.Injective b.s ∧ n ≤ dimension a b

theorem bound {n:ℕ} (h:Achieved P d Q e x m n) : n ≤ x*m:=by
  obtain ⟨a,b,_,_,hn⟩:=h
  have hle:=Submodule.finrank_le (span ℂ (a.group 0 ∪ b.group 0))
  exact hn.trans (by simpa [dimension,finrank_pi_fintype] using hle)

theorem realize {n:ℕ} (A:Pack77 P d K l (MvPolynomial σ ℂ)) (B:Pack77 Q e K l (MvPolynomial σ ℂ))
    (att:JointAttain A B) (hx:x≤K) (hm:m≤l) (h:Achieved P d Q e x m n) :
    Dense78 fun u:σ→ℂ=>n≤((joint (A.cut hx hm) (B.cut hx hm)).map (MvPolynomial.eval u)).rank:=by
  obtain ⟨a,b,sa,sb,ab⟩:=h
  obtain ⟨u,hu,gu⟩:=att (a.pad K l) (b.pad K l)
  have fa : (A.cut hx hm).map (MvPolynomial.eval u)=a :=
    congrArg (cut hx hm) hu |>.trans (cut_pad hx hm a)
  have fb : (B.cut hx hm).map (MvPolynomial.eval u)=b :=
    congrArg (cut hx hm) gu |>.trans (cut_pad hx hm b)
  apply minor_of_genericRankGE
  apply genericRankGE_of_point _ u
  rw [rank_eval _ _ u (by rw [fa];exact sa) (by rw [fb];exact sb) 0 0,fa,fb]
  exact ab

def Uniform (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ):Prop :=
  a.Proper ∧ b.Proper ∧
  ∀{x m n:ℕ} (hx:x≤K) (hm:m≤l), Achieved P d Q e x m n →
    n≤dimension (a.cut hx hm) (b.cut hx hm)

abbrev Test (K l:ℕ):=Fin (K+1) × Fin (l+1) × Fin (K*l+1)

def Passed (A:Pack77 P d K l (MvPolynomial σ ℂ)) (B:Pack77 Q e K l (MvPolynomial σ ℂ))
    (t:Test K l) (u:σ→ℂ):Prop :=
  Achieved P d Q e t.1 t.2.1 t.2.2 →
    t.2.2.val ≤ ((joint (A.cut (Nat.le_of_lt_succ t.1.isLt) (Nat.le_of_lt_succ t.2.1.isLt))
      (B.cut (Nat.le_of_lt_succ t.1.isLt) (Nat.le_of_lt_succ t.2.1.isLt))).map (MvPolynomial.eval u)).rank

theorem general (A:Pack77 P d K l (MvPolynomial σ ℂ)) (B:Pack77 Q e K l (MvPolynomial σ ℂ))
    (att:JointAttain A B) (hd:d≤P) (he:e≤Q):
    Dense78 fun u:σ→ℂ=>Uniform (A.map (MvPolynomial.eval u)) (B.map (MvPolynomial.eval u)):=by
  have hA : A.Attain:=by
    intro a
    obtain ⟨u,hu,_⟩:=att a ⟨0,0,0,0,0⟩
    exact ⟨u,hu⟩
  have hB : B.Attain:=by
    intro b
    obtain ⟨u,_,hu⟩:=att ⟨0,0,0,0,0⟩ b
    exact ⟨u,hu⟩
  have h:∀t:Test K l,Dense78 (Passed A B t):=by
    intro t
    by_cases h:Achieved P d Q e t.1 t.2.1 t.2.2
    · exact (realize A B att (Nat.le_of_lt_succ t.1.isLt) (Nat.le_of_lt_succ t.2.1.isLt)
        h).imp fun _ hh _=>hh
    exact Dense78.all fun _ hh=>(h hh).elim
  refine (((proper A hA hd).both (proper B hB he)).both (Dense78.family h)).imp ?_
  intro u h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro x m n hx hm hn
  have hn':n≤K*l:=(bound hn).trans (Nat.mul_le_mul hx hm)
  let t:Test K l:= (⟨x,by omega⟩,⟨m,by omega⟩,⟨n,by omega⟩)
  have f:n≤((joint (A.cut hx hm) (B.cut hx hm)).map (MvPolynomial.eval u)).rank:=h.2 t hn
  rw [rank_eval (A.cut hx hm) (B.cut hx hm) u h.1.1.1 h.1.2.1 0 0] at f
  exact f

theorem simultaneous (hd:d≤P) (he:e≤Q) (K l:ℕ) :
    ∃ (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ), Uniform a b:=by
  let V:=Keys P d K l ⊕ Keys Q e K l
  let A:Pack77 P d K l (MvPolynomial V ℂ):=templ Sum.inl
  let B:Pack77 Q e K l (MvPolynomial V ℂ):=templ Sum.inr
  have att:JointAttain A B:=by
    intro a b
    refine ⟨Sum.elim a.code b.code,?_,?_⟩
    · rw [show A=templ Sum.inl from rfl,specialize]
      rfl
    rw [show B=templ Sum.inr from rfl,specialize]
    rfl
  obtain ⟨u,h⟩:=(general A B att hd he).point
  exact ⟨_,_,h⟩

#print axioms general
#print axioms simultaneous
end Pack77
end
end RectangularH3.U2Jan

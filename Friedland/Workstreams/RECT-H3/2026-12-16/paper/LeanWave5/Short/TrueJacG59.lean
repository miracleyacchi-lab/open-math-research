import ActualGlobalG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {a b c r : ℕ}
abbrev FullPar (a b c r : ℕ) := (Fin r × Fin a) ⊕ Par a b c r
abbrev Deriv (a b c r : ℕ) := Lbl r a × (Fin a ⊕ (ExtendedB b ⊕ ExtendedC c))
abbrev FullIdx (a b c : ℕ) := Fin a × ExtendedB b × ExtendedC c

def fullX : Lbl r a → Fin a → MvPolynomial (FullPar a b c r) ℂ
  | .inl t,i => X (.inl (t,i))
  | .inr j,i => if j=i then 1 else 0
def fullY : Lbl r a → ExtendedB b → MvPolynomial (FullPar a b c r) ℂ
  | t,.inl j => X (.inr (t,.inl j))
  | .inl _,.inr _ => 0
  | .inr t,.inr f => C (addVec (slope t) f)
def fullZ : Lbl r a → ExtendedC c → MvPolynomial (FullPar a b c r) ℂ
  | t,.inl l => X (.inr (t,.inr l))
  | .inl _,.inr _ => 0
  | .inr t,.inr f => C (addVec (slope t) f)

def trueJac : Matrix (FullIdx a b c) (Deriv a b c r)
    (MvPolynomial (FullPar a b c r) ℂ) :=
  fun (i,j,l) (t,k) => match k with
    | .inl i' => if i'=i then fullY t j * fullZ t l else 0
    | .inr (.inl j') => if j'=j then fullX t i * fullZ t l else 0
    | .inr (.inr l') => if l'=l then fullX t i * fullY t j else 0

def polyFrame {d : ℕ} (i : Fin a)
    (f : Fin d ⊕ Bool → MvPolynomial (FullPar a b c r) ℂ) :
    Fin d ⊕ Bool → MvPolynomial (FullPar a b c r) ℂ
  | .inl j => f (.inl j)
  | .inr e => if e then f (.inr true) - C (slope i)*f (.inr false) else f (.inr false)
def polyQ : Matrix (Fin a × CornerRow b c) (Deriv a b c r)
    (MvPolynomial (FullPar a b c r) ℂ) :=
  fun (i,q) t =>
    let f j l := polyFrame i (fun u => polyFrame i (fun v => trueJac (i,u,v) t) l) j
    match q with
    | .inl (j,l) => f (.inr j) (.inr l)
    | .inr (.inl (j,l)) => f (.inl j) (.inr l)
    | .inr (.inr (j,l)) => f (.inr j) (.inl l)

theorem polyFrame_ev (i : Fin a) (p : FullPar a b c r → ℂ) {d : ℕ}
    (f : Fin d ⊕ Bool → MvPolynomial (FullPar a b c r) ℂ) (j : Fin d ⊕ Bool) :
    eval p (polyFrame i f j) = frame i (fun k => eval p (f k)) j := by
  cases j with
  | inl => rfl
  | inr e => cases e <;> simp [polyFrame,frame,transverse]

theorem polyQ_ev (p : FullPar a b c r → ℂ) (t : Deriv a b c r) (i : Fin a) (q : CornerRow b c) :
    eval p (polyQ (i,q) t) = quotientRows (fun h j l => eval p (trueJac (h,j,l) t)) i q := by
  rcases q with ⟨j,l⟩ | ⟨j,l⟩ | ⟨j,l⟩ <;>
    simp [polyQ,polyFrame_ev,quotientRows,rowFrame,withoutCore]

#print axioms polyQ_ev
end
end RectangularH3.G59

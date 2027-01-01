import U2Central58
import U2Cycle59
import U2Drop62
open RectangularH3.DuetU2 Submodule Module
open scoped Classical
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

abbrev Point63 (a b r:ℕ):= IBPt (@prev59 a) (shared59 b r) (spare59 b r)
abbrev Row63 (b r:ℕ) (i:Fin a):= Lab prev59 (shared59 b r) (spare59 b r) i
def D63 (b r:ℕ) (g:Fin a):Set (Point63 a b r):={t|t.1=g ∨ next59 t.1=g}

theorem row63 (ha:3≤a) (lo:a*b≤2*r) (up:3*r≤a*(2*b)) (i:Fin a):
    Fintype.card (Row63 b r i)=count59 r i:=by
  simp only [Row63,Lab,Fintype.card_sum,Fintype.card_fin]
  have := (sizes59 ha lo up i).1
  omega

theorem dropped63 (ha:3≤a) (lo:a*b≤2*r) (up:3*r≤a*(2*b)) (g:Fin a):
    Fintype.card (D63 b r g)=count59 r g+count59 r (prev59 g):=by
  let f:Row63 b r g ⊕ Row63 b r (prev59 g) → D63 b r g :=
    Sum.elim (fun j=>⟨⟨g,j⟩,.inl rfl⟩) (fun j=>⟨⟨prev59 g,j⟩,.inr (cycle59 ha g).2.1⟩)
  have ne:= (cycle59 ha g).2.2.1
  have inj:Function.Injective f:=by
    rintro (x|x) (y|y) h <;> have hh:=congrArg Subtype.val h <;> simp [f,ne,Ne.symm ne] at hh ⊢ <;> exact hh
  have sur:Function.Surjective f:=by
    rintro ⟨⟨i,j⟩,h⟩
    change i=g ∨ next59 i=g at h
    rcases h with h|h
    · subst i;exact ⟨.inl j,rfl⟩
    have e:i=prev59 g:=by rw [←h,(cycle59 ha i).1]
    subst i;exact ⟨.inr j,rfl⟩
  rw [←Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩), Fintype.card_sum,
    row63 ha lo up,row63 ha lo up]

def K63 (b r:ℕ) (g:Fin a):ℕ:=b-count59 r g
def ell63 (c r:ℕ) (g:Fin a):ℕ:=c-(count59 r g+count59 r (prev59 g))

theorem P63 (ha:3≤a) (lo:a*b≤2*r) (up:3*r≤a*(2*b)) (g:Fin a)
    (y:Point63 a b r → Fin b→ℂ) (X:∀i:Fin a,Fin (shared59 b r i)→Fin b→ℂ)
    (bl:BlockOK y X):
    ∃ P:Matrix (Fin (K63 b r g)) (Fin b) ℂ,Function.Surjective P.mulVec ∧
      ∀ v,P.mulVec v=0 ↔ v∈Ublk y g:=by
  apply proj62
  unfold Ublk
  rw [finrank_span_eq_card (bl g).1,row63 ha lo up]
  have sx:=sizes59 ha lo up g
  unfold K63
  omega

theorem Q63 (ha:3≤a) (lo:a*b≤2*r) (up:3*r≤a*(2*b)) (g:Fin a)
    (fit:count59 r g+count59 r (prev59 g)≤c)
    (ζ:Point63 a b r→Fin (ell63 c r g)→ℂ) (zero:∀i,i∈D63 b r g→ζ i=0):
    ∃ (z:Point63 a b r→Fin c→ℂ) (Q:Matrix (Fin (ell63 c r g)) (Fin c) ℂ),
      Function.Surjective Q.mulVec ∧ (∀ v,Q.mulVec v=0 → v∈span ℂ (z '' D63 b r g)) ∧
      ∀i,Q.mulVec (z i)=ζ i:=by
  exact drop62 (D63 b r g) (by rw [dropped63 ha lo up];unfold ell63;omega) ζ zero

#print axioms dropped63
#print axioms P63
#print axioms Q63
end
end RectangularH3.U2Jan

import EvenDivisorGenericFibre1442
import EvenDivisorNormalSpan1442
import EvenDivisorThirdGP1442
import EvenDivisorNormalPrefix1442
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

abbrev FullNormalRaw1442 (n l B k:ℕ):=PCoords1302 B k⊕NormalRaw1442 n l B

def normalSpanEmbed1442 {d n l B k:ℕ} (e:Fin d↪Fin n):
    SpanRaw1442 d B k ↪ FullNormalRaw1442 n l B k where
  toFun
  | .inl z=>.inl z
  | .inr (i,j)=>.inr (.inr (e i,j))
  inj' := by
    intro x y h
    cases x with
    | inl x => cases y <;> simp_all
    | inr x =>
      rcases x with ⟨i,j⟩
      cases y with
      | inl y => simp at h
      | inr y =>
        rcases y with ⟨u,v⟩
        simp only [Sum.inr.injEq,Prod.mk.injEq] at h
        rw [e.injective h.1,h.2]

def normalThirdEmbed1442 {d n l B k:ℕ} (e:Fin d↪Fin n):
    (Fin d×Fin l)↪FullNormalRaw1442 n l B k where
  toFun z:=.inr (.inl (e z.1,z.2))
  inj' := by
    intro x y h
    have hp:e x.1=e y.1 ∧ x.2=y.2:=by simpa using h
    exact Prod.ext (e.injective hp.1) hp.2

/-- All ordinary-prefix span and general-position conditions live on
one polynomial open in the actual quotient and all point coordinates.
The fibre theorem is used so the quotient can be selected before
choosing the points. No arbitrary independent choice of prefix points. -/
theorem generic_prefix_guard1442 {m N l B k:ℕ} (hb:k<B) :
    Generic (fun z:PCoords1302 B k→ℂ=>Generic (fun p:NormalRaw1442 (m+N) l B→ℂ=>
      ∀ j:Fin (N+1),
      (∀ T:Finset (Fin (m+j.val)),T.card=(k+1)/2→
        ∀ θ:Fin k→ℂ,(∀ i∈T,
          dotProduct θ (evenPencilBlock1442 (rawP1302 z) 0*ᵥnormalRawY1442 p (Fin.castLE (by omega : m+j.val≤m+N) i))=0 ∧
          dotProduct θ (evenPencilBlock1442 (rawP1302 z) 1*ᵥnormalRawY1442 p (Fin.castLE (by omega : m+j.val≤m+N) i))=0)→θ=0) ∧
      (∀ T:Finset (Fin (m+j.val)),T.card≤l→
        LinearIndependent ℂ (fun i:T=>normalRawZ1442 p (Fin.castLE (by omega : m+j.val≤m+N) i.val))))) := by
  classical
  apply generic_fibre1442
  let e (j:Fin (N+1)):Fin (m+j.val)↪Fin (m+N):=Fin.castLEEmb (by omega)
  have hS (j:Fin (N+1)):=generic_rename_pull1442
    (normalSpanEmbed1442 (l:=l) (B:=B) (k:=k) (e j))
    (generic_all_normal_spans1442 (n:=m+j.val) hb)
  have hG (j:Fin (N+1)):=generic_rename_pull1442
    (normalThirdEmbed1442 (l:=l) (B:=B) (k:=k) (e j))
    (generic_all_third_gp1442 (n:=m+j.val) (l:=l))
  apply (generic_forall (fun j=>(hS j).and (hG j))).mono
  intro z hz j
  have hh:=hz j
  constructor
  · intro T hT θ hθ
    apply hh.1 T hT θ
    intro i hi
    exact hθ i hi
  · intro T hT
    exact hh.2 T hT

#print axioms generic_prefix_guard1442
end
end RectangularH3.EvenDivisor

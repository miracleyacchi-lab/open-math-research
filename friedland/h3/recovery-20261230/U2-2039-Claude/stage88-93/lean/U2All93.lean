import U2Extend92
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

def read93 (i:Fin x↪Fin K) (m:ℕ):Tx82 K m→ₗ[ℂ]Tx82 x m :=
  LinearMap.funLeft ℂ (Fin m→ℂ) i

theorem read_added93 (a:Pack77 P d K (m+2) ℂ) (b:Pack77 Q e K (m+2) ℂ)
    (y:Extra91 s z→Fin K→ℂ) (i:Fin x↪Fin K):
    (added91 a b y).map (read93 i (m+2))=
      added91 (a.view i (.refl _)) (b.view i (.refl _)) (fun r=>y r ∘ i):=by
  let f:=LinearMap.funLeft ℂ ℂ (i:Fin x→Fin K)
  have eq:read93 i (m+2)=rowMap f:=rfl
  unfold added91 combined
  rw [eq,Submodule.map_sup,Submodule.map_sup,row_space,row_space,
    Submodule.map_span,←Set.range_comp]
  rfl

theorem Pack77.All89.view93 {a:Pack77 P d K l ℂ} {b:Pack77 Q e K l ℂ} (h:All89 a b)
    (i:Fin x↪Fin K) (j:Fin m↪Fin l):All89 (a.view i j) (b.view i j):=by
  intro _ _ f g
  exact h (f.trans i) (g.trans j)

abbrev Tests93 (K:ℕ):=Σx:Fin (K+1),Fin x↪Fin K

def Profile93 (P d Q e K m s z:ℕ) (S:Submodule ℂ (Tx82 K (m+2))):Prop:=
  ∀{x:ℕ} (i:Fin x↪Fin K),
    x*(m+2)-finrank ℂ (S.map (read93 i (m+2)))≤H91 P d Q e x (m+2) s z

theorem dense93 {a:Pack77 P d K (m+2) ℂ} {b:Pack77 Q e K (m+2) ℂ}
    (h:All89 a b) (hd:d+1≤P) (he:e+1≤Q) (s z:ℕ):
    Dense78 fun u:Extra91 s z × Fin K→ℂ=>
      Profile93 P d Q e K m s z (added91 a b (Function.curry u)):=by
  classical
  let test:Tests93 K→(Extra91 s z × Fin K→ℂ)→Prop:=fun t u=>
    gain91 P d Q e t.1 (m+2) s z≤
      finrank ℂ ((added91 a b (Function.curry u)).map (read93 t.2 (m+2)))
  have ok:∀t,Dense78 (test t):=by
    intro t
    refine (under92 (h.view93 t.2 (.refl _)) hd he s z t.2).imp ?_
    intro u hu
    unfold test
    rw [read_added93]
    exact hu
  refine (Dense78.family ok).imp ?_
  intro u hu x i
  have hx:x≤K:=by simpa using Fintype.card_le_of_injective _ i.injective
  exact Nat.sub_le_sub_left (hu ⟨⟨x,by omega⟩,i⟩) _

theorem eq83_93 (hd:d+1≤P) (he:e+1≤Q) (K m s z:ℕ):
    ∃(a:Pack77 P d K (m+2) ℂ) (b:Pack77 Q e K (m+2) ℂ) (y:Extra91 s z→Fin K→ℂ),
      a.Proper ∧ b.Proper ∧ All89 a b ∧ Profile93 P d Q e K m s z (added91 a b y):=by
  obtain ⟨a,b,h⟩:=all89 (show d≤P by omega) (show e≤Q by omega) K (m+2)
  obtain ⟨u,hu⟩:=(dense93 h hd he s z).point
  have hs:=h (.refl _) (.refl _)
  exact ⟨a,b,Function.curry u,hs.1,hs.2.1,h,hu⟩

#print axioms read_added93
#print axioms dense93
#print axioms eq83_93
end
end RectangularH3.U2Jan

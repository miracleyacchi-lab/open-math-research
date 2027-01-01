import U2Plan111
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
open Finset Pack77
variable {P Q h h':ℕ}
abbrev Family113 (M:Fin a→ℕ):=Σi,Fin (M i)
def number113 (M:Fin a→ℕ):=∑i,M i
def enum113 (M:Fin a→ℕ):Fin (number113 M) ≃ Family113 M :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin];simp [Family113,number113,Fintype.card_sigma])
def owner113 (M:Fin a→ℕ) (r:Fin (number113 M)):Fin a:=(enum113 M r).1
def supply113 (F:Fin a→ℕ) (i:Fin a):Finset (Fin (number113 F)):=
  univ.filter fun r=>owner113 F r=i
def slots113 (M F:Fin a→ℕ) (r:Fin (number113 M)):=supply113 F (owner113 M r)

theorem count113 (M:Fin a→ℕ) (T:Finset (Fin a)):
    (univ.filter (fun j=>owner113 M j∈T)).card=∑i∈T,M i:=by
  have e:=Equiv.sum_comp (enum113 M) (fun u:Family113 M=>if u.1∈T then (1:ℕ) else 0)
  rw [Fintype.sum_sigma] at e
  calc
    _=∑r:Fin (number113 M),if owner113 M r∈T then (1:ℕ) else 0:=by
      rw [←Finset.sum_filter];simp
    _=∑i:Fin a,∑_j:Fin (M i),if i∈T then (1:ℕ) else 0:=e
    _=∑i∈T,M i:=by
      rw [←show univ.filter (fun i=>i∈T)=T by ext;simp,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi:i∈T <;>simp [hi]

theorem total113 (F:Fin a→ℕ) (T:Finset (Fin a)):
    (T.biUnion (supply113 F)).card=∑i∈T,F i:=by
  rw [←count113]
  apply congrArg Finset.card
  ext r
  simp [supply113]

def Inequality113 (P h Q h' K l:ℕ) (M F:Fin a→ℕ):Prop:=
  ∀T:Finset (Fin a),H91 P h Q h' (K-∑i∈T,F i) l 0 0≤(∑i,M i)-∑i∈T,M i

theorem convert113 (M F:Fin a→ℕ) (hl:2≤l) (h0:Inequality113 P h Q h' K l M F):
    Cond95 P h Q h' K (l-2) 0 0 (slots113 M F):=by
  apply grouped96 (owner113 M) (supply113 F)
  intro T
  rw [count113,total113,Fintype.card_fin,Nat.sub_add_cancel hl]
  exact h0 T

#print axioms convert113
end
end RectangularH3.U2Jan

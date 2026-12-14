import FillLabels
namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments Function
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {B L N S : Type} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
  [Fintype N] [Fintype S]
abbrev Locations (B L : Type) := (B × Fin 5) ⊕ (L × Fin 2)
def xOf (w : Locations B L → ℂ) (b : B) (j : Fin 5) := w (.inl (b,j))
def zOf (w : Locations B L → ℂ) (l : L) (j : Fin 2) := w (.inr (l,j))
variable {J : B → Type} [∀ b,Fintype (J b)]

def CanSet (idx : ∀ b,J b → Fin 5) (x : B → Fin 5 → ℂ) (z : L → Fin 2 → ℂ)
    (lam : Fin 2 → ℂ) : Prop :=
    ∃ beta : B → L → Fin 2 → ℂ, ∃ V : Matrix (Nodes B L) (Nodes B L) ℂ,
      V*chart x z beta=1 ∧
      ∀ target : L → ∀ b,Fin 2 ⊕ J b → ℂ,
        ∃ F : Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ,
          (∀ o i,F o (colIndex lengths 1 i)=0) ∧
          (∀ o i,F o (oneIndex lengths 1 i)=0) ∧
          (∀ o i,F o (rowIndex lengths 1 (low lengths i))=
            (if o=low lengths i then 1 else 0)) ∧
          (∀ o i,F o (rowIndex lengths 1 (high lengths i))=
            (if o=high lengths i then 1 else 0)) ∧
          (∀ l b j,(F.mulVec (jointColumn x z beta V lam idx b j)) ⟨.inr l,0⟩=target l b j)

def Fits (idx : ∀ b,J b → Fin 5) (r : S ↪ N) (right : N → ℂ)
    (u : Fin 2 ⊕ Sigma J → ℂ) : Prop :=
  ∃ (w : Locations B L → ℂ) (share : S ↪ Locations B L),
    Injective w ∧ (∀ x,w x ≠ 0) ∧ (∀ x i,w x ≠ u (.inl i)) ∧
    (∀ b j,xOf w b (idx b j) = u (.inr ⟨b,j⟩)) ∧
    (∀ x n,w x=right n ↔ ∃ s,share s=x ∧ r s=n) ∧
    CanSet idx (xOf w) (zOf w) (fun i => u (.inl i))

theorem fit_left (idx : ∀ b,J b ↪ Fin 5) (r : S ↪ N)
    (slots : Fintype.card B + (∑ b,Fintype.card (J b)) ≤ Fintype.card L*2)
    (cap : (∑ b,Fintype.card (J b)) + Fintype.card S ≤
        Fintype.card B*5 + Fintype.card L*2)
    (right : N → ℂ) (hr : Injective right) (hr0 : ∀ n,right n≠0)
    (u : Fin 2 ⊕ Sigma J → ℂ) (hu : Injective u) (hu0 : ∀ i,u i ≠ 0)
    (avoid : ∀ n i,right n ≠ u i) :
    Fits (L:=L) (fun b => idx b) r right u := by
  let sel : Sigma J ↪ Locations B L :=
    ⟨fun p => .inl (p.1,idx p.1 p.2),by
      rintro ⟨b,i⟩ ⟨c,j⟩ h
      have hb : b=c := congrArg Prod.fst (Sum.inl.inj h)
      subst c
      have he : i=j := (idx b).injective (congrArg Prod.snd (Sum.inl.inj h))
      rw [he]⟩
  have lim : Fintype.card (Sigma J) + Fintype.card S ≤ Fintype.card (Locations B L) := by
    simpa [Locations,Fintype.card_sigma,Fintype.card_sum,Fintype.card_prod] using cap
  obtain ⟨w,s,hw,h0,hp,hd,hs⟩ := fill_labels sel r lim right hr hr0 u hu hu0 avoid
  have hd' (b : B) (j : J b) : xOf w b (idx b j) = u (.inr ⟨b,j⟩) := hd ⟨b,j⟩
  refine ⟨w,s,hw,h0,hp,hd',hs,?_⟩
  have hx (b : B) : Injective (xOf w b) :=
    fun _ _ h => congrArg Prod.snd (Sum.inl.inj (hw h))
  have hz : Injective (fun p : L × Fin 2 => zOf w p.1 p.2) := fun _ _ h => Sum.inr.inj (hw h)
  apply two_plus_donors slots _ _ hx hz (fun _ _ => h0 _) (fun _ _ => h0 _)
    (fun _ _ _ _ => hw.ne (by simp)) _ (fun _ => hu0 _) (fun _ _ _ => hp _ _)
    (fun _ _ _ => hp _ _) _
  intro b
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (Sum.inl.inj (hu h))
  · exact (hp _ _ h.symm).elim
  · exact (hp _ _ h).elim
  · exact congrArg Sum.inr ((idx b).injective (hx b h))
#print axioms fit_left
end
end ResearchVerification.Friedland.RectH2.TriangularLeftChart

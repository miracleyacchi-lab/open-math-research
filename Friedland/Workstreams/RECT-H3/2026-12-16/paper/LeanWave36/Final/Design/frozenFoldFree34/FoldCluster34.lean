import FoldExternal34
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
open Double
variable {n g h f m : ℕ}

def ReserveAll (n g h f m : ℕ) := ∀ (j : Double.Col n g h f) (i : A n) (k : B n),
  Pack m (fun S : T n g h f => Active S → Reserved S j i k)

theorem cluster (H : ReserveAll n g h f m)
    (a : Bool ↪ A n) (b : Bool ↪ B n) {K : Type} [Fintype K]
    (j : K → Double.Col n g h f) (p : K ↪ Hue) :
    Pack (Fintype.card K*(m+1)+1) (fun S : T n g h f => Active S → ∀ i, Ready S (j i)) := by
  have prep := fun k : K => (H (j k) (a (p k).1) (b (p k).2)).zip (link a b (p k) (j k))
  have P := Pack.each prep
  have G := tags (frame (g:=g) (h:=h) a b) j p (aMark (g:=g) (h:=h) a)
    (bMark b) (fun u v => code_inj.ne (neAB _ _ _))
  apply (P.zip G).map
  rintro S ⟨l,r⟩ H i
  have B (k) := (l k).2 H ((l k).1 H)
  exact (B i).2.2 (r (fun k => (B k).1) (fun k => (B k).2.1) i)

theorem cluster_all (H : ReserveAll n g h f m) :
    Pack (f*(m+1)+(f+3)/4) (fun S : T n g h f => Active S →
      ∀ j, Ready S (.inr j)) := by
  obtain ⟨a⟩ : Nonempty (Bool ↪ A n) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_bool];unfold A;rw [Fintype.card_fin];omega)
  obtain ⟨b⟩ : Nonempty (Bool ↪ B n) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_bool];unfold B;rw [Fintype.card_fin];omega)
  have hc : Fintype.card Hue=4 := by unfold Hue;rw [Fintype.card_prod,Fintype.card_bool]
  let E : (Fin (f/4) × Hue ⊕ Fin (f%4)) ≃ Fin f := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hc,Fintype.card_fin]
    omega)
  let U (k : Fin (f/4)) (i : Hue) : Double.Col n g h f := .inr (E (.inl (k,i)))
  let V (k : Fin (f%4)) : Double.Col n g h f := .inr (E (.inr k))
  have P := Pack.each (fun k : Fin (f/4) => cluster H a b (U k) (Function.Embedding.refl _))
  rw [Fintype.card_fin,hc] at P
  let u := if f%4=0 then 0 else 1
  have K : Pack (f%4*(m+1)+u) (fun S : T n g h f => Active S → ∀ i, Ready S (V i)) := by
    by_cases hz : f%4=0
    · refine ⟨fun _ => 0,fun _ => 0,fun _ _ _ i => ?_⟩
      have := i.isLt
      omega
    obtain ⟨q⟩ : Nonempty (Fin (f%4) ↪ Hue) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,hc];omega)
    have W := cluster H a b V q
    rw [Fintype.card_fin] at W
    unfold u
    rwa [if_neg hz]
  have price : f/4*(4*(m+1)+1)+(f%4*(m+1)+u)=f*(m+1)+(f+3)/4 := by
    calc
      _ = (f/4*4+f%4)*(m+1)+(f/4+u) := by ring
      _ = _ := by rw [show f/4*4+f%4=f by omega,show f/4+u=(f+3)/4 by unfold u;split <;> omega]
  apply ((P.zip K).with_count price).map
  rintro S ⟨l,r⟩ h i
  obtain ⟨⟨k,x⟩|x,rfl⟩ := E.surjective i
  · exact l k h x
  exact r h x

#print axioms cluster
#print axioms cluster_all
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold

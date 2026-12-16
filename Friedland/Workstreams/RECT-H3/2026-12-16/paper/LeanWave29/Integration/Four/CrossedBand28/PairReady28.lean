import PairHit28
import PairRoute28

/-! The common coordinate type is Fin b. The two templates can have
different Euclidean divisions and tail embeddings. -/
namespace RectangularH3.OneSided.Many.Pair
open _root_.RectangularH3.OneSided.Many.Symmetric
noncomputable section
set_option linter.unusedSectionVars false
variable {m n d t e b : ℕ} [NeZero m] {T : Type*}

theorem onto (g : Pad m n T → Fin m) (hg : g ∘ Sum.inl=group)
    (tag : Tags m (Pad m n T)) (ht : ∀ k i, tag (.inl (.inl (k,i)))=k) (hw : m≤2*n) :
    Function.Surjective g ∧ Function.Surjective tag := by
  let i : Fin n := ⟨0,by have := NeZero.pos m; omega⟩
  constructor
  · intro j
    exact ⟨.inl (.inr ((rot i).symm j),i),
      (congrFun hg _).trans ((rot i).apply_symm_apply j)⟩
  · intro k
    exact ⟨.inl (.inl (k,i)),ht k i⟩

theorem ready_small (hw : m≤2*n) (ht : t≤d) (hb : b=(m+2)*n+t) : Ready m d (Fin b) := by
  let g : Pad m n (Fin t) → Fin m := Sum.elim group (fun _ => 0)
  let tag : Tags m (Pad m n (Fin t)) :=
    Sum.elim (Sum.elim Prod.fst (fun _ => .inl 0)) Sum.inr
  have hc : Fintype.card (Pad m n (Fin t))=b := by
    simp only [Pad,Lot,Bucket,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,add_comm 2 m,hb]
  apply move_ready (Fintype.equivFinOfCardEq hc)
  obtain ⟨ha,hb'⟩ := onto g rfl tag (fun _ _ => rfl) hw
  refine ⟨g,tag,ha,hb',t,ht,⟨Sum.inr,Sum.inr_injective⟩,?_⟩
  exact fun k => short_local g tag rfl (fun _ _ => rfl) k hw

theorem ready_big (hw : m≤2*n) (hm : m≤d+e) (ht : 2≤d+e) (he : e≤2)
    (hb : b=(m+2)*n+(d+e)) : Ready m d (Fin b) := by
  let T := Fin d ⊕ Fin e
  have hc : Fintype.card (Full m n d e)=b := by
    simp only [Full,Pad,Lot,Bucket,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,add_comm 2 m,hb]
  apply move_ready (Fintype.equivFinOfCardEq hc)
  let E : T ≃ Fin (d+e) := Fintype.equivFinOfCardEq (by simp [T])
  let a := (Fin.castLEEmb hm).trans E.symm.toEmbedding
  let a' := (Fin.castLEEmb ht).trans E.symm.toEmbedding
  let g : Full m n d e → Fin m := tint a
  let tag : Tags m (Full m n d e) := stamp a'
  obtain ⟨ha,hb'⟩ := onto g rfl tag (fun _ _ => rfl) hw
  refine ⟨g,tag,ha,hb',d,le_rfl,keep,?_⟩
  intro k
  obtain ⟨u,j,hu,hx⟩ := both (n:=n) a a' k
  exact hit_local g tag rfl (fun _ _ => rfl) k hw he u j hu hx

theorem ready (hd : 0<d) (hm : m≤d+1) (hw : m≤2*(b/(m+2))) :
    Ready m d (Fin b) := by
  let n := b/(m+2)
  let t := b%(m+2)
  have ht : t<m+2 := Nat.mod_lt b (by omega)
  have hb : b=(m+2)*n+t := by
    dsimp [n,t]
    rw [add_comm,Nat.mod_add_div]
  by_cases h : t≤d
  · exact ready_small hw h hb
  · exact ready_big (n:=n) (e:=t-d) hw (by omega) (by omega) (by omega)
      (by rw [show d+(t-d)=t by omega];exact hb)

#print axioms ready_small
#print axioms ready_big
#print axioms ready
end
end RectangularH3.OneSided.Many.Pair

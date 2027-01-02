import U2Anchor
namespace RectangularH3.U2Jan.Relay.Plan
open Interpolate Compact Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
variable {a b c k l r : ℕ} (u : Relay.Plan a) (g i : Fin a)

def cell (k : ℕ) : Prop :=
  ∃ (L : Matrix u.Link u.Point ℂ) (W : Matrix u.Point u.Link ℂ)
    (Y : Matrix u.Point (Fin k) ℂ) (S : Matrix (Fin k) u.Point ℂ),
    (∀ h x, u.blk x≠u.target h → L h x=u.sources h x) ∧ L * W=1 ∧
    (∀ x, u.blk x=g → ∀ h, W x h=0) ∧ L * Y=0 ∧
    (∀ x, u.blk x=g → ∀ j, Y x j=0) ∧ (i≠g → S*Y=1) ∧
    (∀ x, u.blk x≠i → ∀ j, S j x=0)

theorem combine (h : ∀i,u.cell g i k) : u.Anchor g k := by
  unfold cell at h
  choose L W Y S hs hi he hz hf hr hq using h
  obtain ⟨P,Q,D,U,orig,res⟩ :=
    RowMove.together g u.blk u.target u.sources L W Y S hs hi he hz hf hr hq
  have eq : u.pencil P=P := by
    ext h i
    change (if u.blk i=u.target h then P h i else u.sources h i)=_
    split
    · rfl
    next ne => exact (orig h i ne).symm
  refine ⟨P,Q,D,U,?_⟩
  rw [eq]
  exact res

theorem untouched (h : u.Link) (x : u.Point) (e : u.blk x≠u.target h) :
    u.eqns g h x = u.sources h x := by
  rcases h with ⟨i,j,_|_⟩
  · change u.blk x≠next59 i at e
    have ne : x≠u.F (next59 i) j := fun z => e (congrArg u.blk z)
    change positive (u.L i j) (u.R i j) x - Interpolate.unit (u.F (next59 i) j) x = _
    rw [Interpolate.unit,Pi.single_eq_of_ne ne,sub_zero]
    rfl
  change u.blk x≠(if j.val<u.v i then A i else B i) at e
  change negative (u.L i j) (u.R i j) x - u.minusOut g i j x = _
  have z : u.minusOut g i j x=0 := by
    unfold minusOut
    split
    · split
      next y =>
        rw [if_pos y] at e
        have l : x≠u.L (A i) (u.relay i j y) := fun t => e (congrArg u.blk t)
        have r : x≠u.R (A i) (u.relay i j y) := fun t => e (congrArg u.blk t)
        simp [positive,Interpolate.unit,l,r]
      next y =>
        rw [if_neg y] at e
        have nf : x≠u.F (B i) j := fun t => e (congrArg u.blk t)
        simp [Interpolate.unit,nf]
    rfl
  rw [z,sub_zero]
  rfl

theorem self_cell : u.cell g g k :=
  ⟨_,_,0,0,u.untouched (prev59 g),u.right (prev59 g),u.away g,Matrix.mul_zero _,fun _ _ _ => rfl,
   fun h => (h rfl).elim,fun _ _ _ => rfl⟩

/-- Finite row criterion for a single ordered pair. -/
def Free (k : ℕ) : Prop :=
  ∃ (L : Matrix u.Link u.Point ℂ) (W : Matrix u.Point u.Link ℂ) (f : Fin k ↪ u.Point),
    (∀ h x, u.blk x≠u.target h → L h x=u.sources h x) ∧ L*W=1 ∧
    (∀ x, u.blk x=g → ∀ h, W x h=0) ∧ (∀ j, u.blk (f j)=i) ∧ (∀ j h, W (f j) h=0)

theorem cell_of_free (ne : i≠g) (h : u.Free g i k) : u.cell g i k := by
  obtain ⟨L,W,f,src,inv,off,atI,zero⟩ := h
  let X : Matrix u.Point (Fin k) ℂ := Matrix.of fun x j => if f j=x then 1 else 0
  let S : Matrix (Fin k) u.Point ℂ := Matrix.of fun j x => if f j=x then 1 else 0
  let Y := X-W*(L*X)
  refine ⟨L,W,Y,S,src,inv,off,?_,?_,?_,?_⟩
  · unfold Y
    rw [Matrix.mul_sub,←Matrix.mul_assoc,inv,Matrix.one_mul,sub_self]
  · intro x e j
    have no : f j ≠ x := fun r => ne ((atI j).symm.trans ((congrArg u.blk r).trans e))
    simp [Y,X,Matrix.mul_apply,no,off x e]
  · intro _
    ext j l
    have z : Y (f j) l=if j=l then 1 else 0 := by
      simp [Y,X,Matrix.mul_apply,zero,eq_comm]
    rw [Matrix.mul_apply,Matrix.one_apply,←z]
    simp [S,ite_mul]
  intro x e j
  have no : f j≠x := fun r => e (r ▸ atI j)
  simp [S,no]

theorem before (size : k+u.h i≤u.M i) : u.Free (next59 i) i k := by
  let S := (univ : Finset (u.Row i)) \ (univ.image (fun j : Fin (u.h i) => Sum.inl (j,false)))
  have cap : k≤S.card := by
    let T := univ.image (fun j : Fin (u.h i) => (Sum.inl (j,false) : u.Row i))
    have bound : T.card≤u.h i := card_image_le.trans (by simp)
    have num := card_sdiff_add_card_eq_card (subset_univ T)
    rw [card_univ,u.row] at num
    change k≤(univ \ T).card
    omega
  let f : Fin k → u.Point := fun j => ⟨i,(S.equivFin.symm (Fin.castLE cap j)).val⟩
  have inj : Function.Injective f := by
    intro j l eq
    have e : (S.equivFin.symm (Fin.castLE cap j)).val = (S.equivFin.symm (Fin.castLE cap l)).val := by
      simpa [f] using eq
    exact Fin.castLE_injective cap (S.equivFin.symm.injective (Subtype.ext e))
  have off (x : u.Point) (e : u.blk x=next59 i) (h : u.Link) : u.inverse i x h=0 := by
    rcases x with ⟨b,t⟩
    change b=next59 i at e
    subst b
    exact u.vanishNext i (Pi.single h 1) t
  refine ⟨_,_,⟨f,inj⟩,u.untouched i,u.right i,off,fun _ => rfl,?_⟩
  intro j h
  apply u.vanish i (Pi.single h 1) (f j) (.inl rfl)
  intro hit
  obtain ⟨l,_,eq⟩ := mem_image.mp hit
  apply (mem_sdiff.mp (S.equivFin.symm (Fin.castLE cap j)).property).2
  exact mem_image.mpr ⟨l,mem_univ _,by simpa [L,f] using eq⟩

#print axioms combine
#print axioms cell_of_free
#print axioms before
end
end RectangularH3.U2Jan.Relay.Plan

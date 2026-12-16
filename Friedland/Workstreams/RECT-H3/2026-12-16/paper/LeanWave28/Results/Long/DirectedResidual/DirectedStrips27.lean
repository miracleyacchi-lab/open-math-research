import DirectedHead27
import SkolemLocal27
namespace RectangularH3.ShortPencil.Steiner.Directed
noncomputable section

def expandedProductX {s m d f i j : ℕ} (D : Bundle (3*s+1) m) :
    ExpandedExt s m d f i j → ExpandedAxis s d i → ℂ
  | .inl (i,_) => e (.inr i)
  | .inr (.inl (ℓ,b)) => xHead D Sum.inl (ℓ,b)
  | .inr (.inr (.inl j)) => expandedX j
  | .inr (.inr (.inr i)) => expandedY i

def expandedProductY {s m d f i j : ℕ} (D : Bundle (3*s+1) m) :
    ExpandedExt s m d f i j → ExpandedAxis s f j → ℂ
  | .inl (_,j) => e (.inr j)
  | .inr (.inl (ℓ,b)) => yHead D Sum.inl (ℓ,b)
  | .inr (.inr (.inl j)) => expandedY j
  | .inr (.inr (.inr i)) => expandedX i

theorem expanded_cells {s m d f p q : ℕ} (hs : 0<s) (D : Bundle (3*s+1) m) (S : Submodule ℂ (ExpandedAxis s d p × ExpandedAxis s f q × Fin 3 → ℂ))
    (ownL : ∀ u j, cell (.inl u) j (moment u) ∈ S)
    (ownR : ∀ i v, cell i (.inl v) (moment v) ∈ S)
    (ownD : ∀ u w, cell (.inl u) (.inl u) w ∈ S)
    (outside : ∀ i w, ten (expandedProductX D i) (expandedProductY D i) w ∈ S) :
    ∀ i j w, cell i j w ∈ S := by
  have hh := full_head D S Sum.inl Sum.inl ownL ownR ownD
    (fun ⟨l,b⟩ w => outside (.inr (.inl (l,b))) w)
  have right := expanded_strip hs S Sum.inl (fun j => .inr j) (fun _ _ => ownL _ _)
    (fun j q b w => outside (.inr (.inr (.inl (.inl (j,q,b))))) w)
    (fun j b w => outside (.inr (.inr (.inl (.inr (.inl (j,b)))))) w)
    (fun j w => outside (.inr (.inr (.inl (.inr (.inr j))))) w)
  have left : ∀ j i w, cell (.inr i) (.inl j) w ∈ S := by
    let T := S.comap Tri.flip
    have L := expanded_strip hs T (Sum.inl : Fin (3*s+1) → ExpandedAxis s f q) (fun i : Outside d p => (Sum.inr i : ExpandedAxis s d p))
    have H : ∀ (j : Fin (3*s+1)) (i : Outside d p) (w : Fin 3 → ℂ),
        cell (Sum.inl j) (Sum.inr i) w ∈ T := by
      apply L
      · intro j i; simpa [T,cell] using ownR (.inr i) j
      · intro j q b w
        simpa [T,expandedProductX,expandedProductY,expandedX,expandedY] using outside (.inr (.inr (.inr (.inl (j,q,b))))) w
      · intro j b w
        simpa [T,expandedProductX,expandedProductY,expandedX,expandedY] using outside (.inr (.inr (.inr (.inr (.inl (j,b)))))) w
      · intro j w
        simpa [T,cell,expandedProductX,expandedProductY,expandedX,expandedY] using
          outside (.inr (.inr (.inr (.inr (.inr j))))) w
    intro j i w
    simpa only [T,Submodule.mem_comap,cell,Tri.flip_ten] using H j i w
  rintro (i|i) (j|j) w
  · exact hh _ _ w
  · exact right _ _ w
  · exact left _ _ w
  · exact outside (.inl (i,j)) w

def coupledX {s m d f q : ℕ} (D : Bundle (3*s+1) m) (_hq : 0<q) :
    CoupledExt s m d f q → ExpandedAxis s d 2 → ℂ
  | .inl (i,_) => e (.inr i)
  | .inr (.inl (l,b)) => xHead D Sum.inl (l,b)
  | .inr (.inr (.inl (.inl j))) => flexibleX colTurn j
  | .inr (.inr (.inl (.inr i))) => flexibleY i
  | .inr (.inr (.inr (.inl false))) => two (.inr (.inr 0)) (.inr (.inr 1))
  | .inr (.inr (.inr (.inl true))) => two (.inr (.inr 1)) (.inl (skip s 2))
  | .inr (.inr (.inr (.inr _))) => e (.inl (skip s 0))

def coupledY {s m d f q : ℕ} (D : Bundle (3*s+1) m) (hq : 0<q) :
    CoupledExt s m d f q → ExpandedAxis s f q → ℂ
  | .inl (_,j) => e (.inr j)
  | .inr (.inl (l,b)) => yHead D Sum.inl (l,b)
  | .inr (.inr (.inl (.inl j))) => flexibleY j
  | .inr (.inr (.inl (.inr i))) => flexibleX rowTurn i
  | .inr (.inr (.inr (.inl false))) => two (.inl (skip s 0)) (.inl (skip s 1))
  | .inr (.inr (.inr (.inl true))) => two (.inl (skip s 1)) (.inr (.inr (firstCol hq)))
  | .inr (.inr (.inr (.inr j))) => e (.inr (.inr (tailCol j)))

/-- Fill the two omitted row cells and one omitted column cell jointly
with two actual products, rather than spending three labels. -/
theorem coupled_cells {s m d f q : ℕ} (hs : 0<s) (D : Bundle (3*s+1) m) (hq : 0<q)
    (S : Submodule ℂ (ExpandedAxis s d 2 × ExpandedAxis s f q × Fin 3 → ℂ))
    (ownL : ∀ u j, cell (.inl u) j (moment u) ∈ S)
    (ownR : ∀ i v, cell i (.inl v) (moment v) ∈ S)
    (ownD : ∀ u w, cell (.inl u) (.inl u) w ∈ S)
    (outside : ∀ i w, ten (coupledX D hq i) (coupledY D hq i) w ∈ S) :
    ∀ i j w, cell i j w ∈ S := by
  have hh := full_head D S Sum.inl Sum.inl ownL ownR ownD
    (fun ⟨l,b⟩ w => outside (.inr (.inl (l,b))) w)
  have right := flexible_strip hs S Sum.inl (fun j => .inr j) colTurn (fun _ _ => ownL _ _)
    (fun j u b w => outside (.inr (.inr (.inl (.inl (.inl (j,u,b)))))) w)
    (fun j b w => outside (.inr (.inr (.inl (.inl (.inr (j,b)))))) w)
  have left :
      (∀ j i w, j≠skip s (selectTurn rowTurn i) → cell (.inr i) (.inl j) w ∈ S) ∧
      (∀ j i k w, cell (.inr (.inl (i,k))) (.inl j) w ∈ S) := by
    let T := S.comap Tri.flip
    have H := flexible_strip hs T (Sum.inl : Fin (3*s+1) → ExpandedAxis s f q)
      (fun i : Outside d 2 => (Sum.inr i : ExpandedAxis s d 2)) rowTurn
      (fun j i => by simpa [T,cell] using ownR (.inr i) j)
      (fun i u b w => by
        simpa [T,coupledX,coupledY,flexibleX,flexibleY] using
          outside (.inr (.inr (.inl (.inr (.inl (i,u,b)))))) w)
      (fun i b w => by
        simpa [T,coupledX,coupledY,flexibleX,flexibleY] using
          outside (.inr (.inr (.inl (.inr (.inr (i,b)))))) w)
    exact ⟨fun j i w h => by simpa only [T,Submodule.mem_comap,cell,Tri.flip_ten] using H.1 j i w h,
      fun j i k w => by simpa only [T,Submodule.mem_comap,cell,Tri.flip_ten] using H.2 j i k w⟩
  have h01 := skip_ne hs 0 1 (by decide)
  have h02 := skip_ne hs 0 2 (by decide)
  have h12 := skip_ne hs 1 2 (by decide)
  have ext (i : Outside d 2) (j : Outside f q) (w : Fin 3 → ℂ) :
      cell (.inr i) (.inr j) w ∈ S := outside (.inl (i,j)) w
  have pairA (w : Fin 3 → ℂ) :
      cell (.inr (.inr 0)) (.inl (skip s 0)) w +
      cell (.inr (.inr 1)) (.inl (skip s 1)) w ∈ S := by
    have H := S.add_mem (left.1 (skip s 1) (.inr 0) w h01.symm)
      (left.1 (skip s 0) (.inr 1) w h01)
    apply (S.add_mem_iff_left H).mp
    convert outside (.inr (.inr (.inr (.inl false)))) w using 1
    funext p; simp only [coupledX,coupledY,two,cell,ten,Pi.add_apply]; ring
  have pairB (w : Fin 3 → ℂ) :
      cell (.inr (.inr 1)) (.inl (skip s 1)) w +
      cell (.inl (skip s 2)) (.inr (.inr (firstCol hq))) w ∈ S := by
    have H := S.add_mem (ext (.inr 1) (.inr (firstCol hq)) w) (hh (skip s 2) (skip s 1) w)
    apply (S.add_mem_iff_left H).mp
    convert outside (.inr (.inr (.inr (.inl true)))) w using 1
    funext p; simp only [coupledX,coupledY,two,cell,ten,Pi.add_apply]; ring
  have ends (w : Fin 3 → ℂ) :=
    chain S (.inr (.inr 0)) (.inr (.inr 1)) (.inl (skip s 2))
      (.inl (skip s 0)) (.inl (skip s 1)) (.inr (.inr (firstCol hq))) h01 h02 h12
      (ownR _ _) (ownR _ _) (ownL _ _) pairA pairB w
  rintro (i|i) (j|j) w
  · exact hh i j w
  · rcases j with (⟨j,m⟩|j)
    · exact right.2 i j m w
    · by_cases hi : i=skip s (colTurn j)
      · subst i
        by_cases hj : j.val=0
        · have hj' : j=firstCol hq := Fin.ext hj
          subst j
          exact (ends w).2.2
        · have hj' : ∃ k : Fin (q-1), tailCol k=j := by
            refine ⟨⟨j.val-1,by have := j.isLt; omega⟩,Fin.ext ?_⟩
            change j.val-1+1=j.val
            omega
          obtain ⟨k,rfl⟩ := hj'
          simpa [colTurn,hj,cell,coupledX,coupledY] using outside (.inr (.inr (.inr (.inr k)))) w
      · exact right.1 i (.inr j) w hi
  · rcases i with (⟨i,m⟩|i)
    · exact left.2 j i m w
    · by_cases hj : j=skip s (rowTurn i)
      · subst j
        fin_cases i
        · exact (ends w).1
        · exact (ends w).2.1
      · exact left.1 j (.inr i) w hj
  · exact ext i j w

theorem expanded_card {s m : ℕ} (D : Bundle (3*s+1) m) (d f p q : ℕ) :
    3*(Fintype.card (ExpandedExt s m d f p q)+(3*s+1))+
      (3*s+1)*L (3*s+1+3*d+p) (3*s+1+3*f+q) =
      3*((3*s+1+3*d+p)*(3*s+1+3*f+q))+(p+q) := by
  have hL : L (3*s+1+3*d+p) (3*s+1+3*f+q)=6*s+(3*d+p)+(3*f+q) := by
    unfold L
    omega
  have hb := D.budget
  rw [show 3*s+1-1=3*s by omega] at hb
  rw [hL]
  calc
    _ = 3*((3*d+p)*(3*f+q)+2*s*((3*d+p)+(3*f+q))+2*(d+f)+p+q+(3*s+1))
        +3*(2*m)+(3*s+1)*(6*s+(3*d+p)+(3*f+q)) := by
      simp only [ExpandedExt,ExpandedStrip,Outside,Out,Fintype.card_sum,Fintype.card_prod,
        Fintype.card_bool,Fintype.card_fin]
      ring
    _ = _ := by rw [hb]; ring

theorem coupled_card {s m : ℕ} (D : Bundle (3*s+1) m) (d f q : ℕ) (hq : 0<q) :
    3*(Fintype.card (CoupledExt s m d f q)+(3*s+1))+
      (3*s+1)*L (3*s+1+3*d+2) (3*s+1+3*f+q) =
      3*((3*s+1+3*d+2)*(3*s+1+3*f+q))+(q-1) := by
  have h :
      Fintype.card (CoupledExt s m d f q)+1 = Fintype.card (ExpandedExt s m d f 2 q) := by
    simp only [CoupledExt,FlexibleStripe,ExpandedExt,ExpandedStrip,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  have hb := expanded_card D d f 2 q
  rw [←h] at hb
  omega

#print axioms expanded_cells
#print axioms coupled_cells
#print axioms coupled_card

end
end RectangularH3.ShortPencil.Steiner.Directed

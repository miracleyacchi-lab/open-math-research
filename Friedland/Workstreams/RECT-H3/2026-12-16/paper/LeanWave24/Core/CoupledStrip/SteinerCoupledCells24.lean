import SteinerCoupledStrip24
import PencilSteinerExpandedAssembly

namespace RectangularH3.ShortPencil.Steiner

noncomputable section

abbrev FlexibleStripe (s d p : ℕ) := (Outside d p × Fin s × Bool) ⊕ (Fin d × Bool)
abbrev CoupledExt (s m d f q : ℕ) :=
  (Outside d 2 × Outside f q) ⊕ (Fin m × Bool) ⊕
  ((FlexibleStripe s f q ⊕ FlexibleStripe s d 2) ⊕ (Bool ⊕ Fin (q-1)))

def flexibleX {s d f p q : ℕ} (v : Fin q → Fin 3) :
    FlexibleStripe s f q → ExpandedAxis s d p → ℂ
  | .inl (j,u,b) => two (.inl (cut s (selectTurn v j) u (lo b)))
      (.inl (cut s (selectTurn v j) u (hi b)))
  | .inr (_,b) => two (.inl (skip s (lo b))) (.inl (skip s (hi b)))

def flexibleY {s f q : ℕ} : FlexibleStripe s f q → ExpandedAxis s f q → ℂ
  | .inl (j,_,_) => e (.inr j)
  | .inr (k,b) => two (.inr (.inl (k,lo b))) (.inr (.inl (k,hi b)))

def rowTurn (i : Fin 2) : Fin 3 := ⟨i.val,by have := i.isLt; omega⟩

def colTurn {q : ℕ} (j : Fin q) : Fin 3 := if j.val=0 then 2 else 0

def firstCol {q : ℕ} (h : 0<q) : Fin q := ⟨0,h⟩

def tailCol {q : ℕ} (j : Fin (q-1)) : Fin q := ⟨j.val+1,by have := j.isLt; omega⟩

def coupledX {s m d f q : ℕ} (D : Design (3*s+1) m) (_hq : 0<q) :
    CoupledExt s m d f q → ExpandedAxis s d 2 → ℂ
  | .inl (i,_) => e (.inr i)
  | .inr (.inl (l,b)) => lineX D Sum.inl l b
  | .inr (.inr (.inl (.inl j))) => flexibleX colTurn j
  | .inr (.inr (.inl (.inr i))) => flexibleY i
  | .inr (.inr (.inr (.inl false))) => two (.inr (.inr 0)) (.inr (.inr 1))
  | .inr (.inr (.inr (.inl true))) => two (.inr (.inr 1)) (.inl (skip s 2))
  | .inr (.inr (.inr (.inr _))) => e (.inl (skip s 0))

def coupledY {s m d f q : ℕ} (D : Design (3*s+1) m) (hq : 0<q) :
    CoupledExt s m d f q → ExpandedAxis s f q → ℂ
  | .inl (_,j) => e (.inr j)
  | .inr (.inl (l,_)) => lineY D Sum.inl l
  | .inr (.inr (.inl (.inl j))) => flexibleY j
  | .inr (.inr (.inl (.inr i))) => flexibleX rowTurn i
  | .inr (.inr (.inr (.inl false))) => two (.inl (skip s 0)) (.inl (skip s 1))
  | .inr (.inr (.inr (.inl true))) => two (.inl (skip s 1)) (.inr (.inr (firstCol hq)))
  | .inr (.inr (.inr (.inr j))) => e (.inr (.inr (tailCol j)))

/-- Fill the two omitted row cells and one omitted column cell jointly
with two actual products, rather than spending three labels. -/
theorem coupled_cells {s m d f q : ℕ} (hs : 0<s) (D : Design (3*s+1) m) (hq : 0<q)
    (S : Submodule ℂ (ExpandedAxis s d 2 × ExpandedAxis s f q × Fin 3 → ℂ))
    (ownL : ∀ u j, cell (.inl u) j (moment u) ∈ S)
    (ownR : ∀ i v, cell i (.inl v) (moment v) ∈ S)
    (ownD : ∀ u w, cell (.inl u) (.inl u) w ∈ S)
    (outside : ∀ i w, ten (coupledX D hq i) (coupledY D hq i) w ∈ S) :
    ∀ i j w, cell i j w ∈ S := by
  have hh := full_head D S Sum.inl Sum.inl ownL ownR ownD
    (fun l b w => outside (.inr (.inl (l,b))) w)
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

#print axioms coupled_cells
end
end RectangularH3.ShortPencil.Steiner

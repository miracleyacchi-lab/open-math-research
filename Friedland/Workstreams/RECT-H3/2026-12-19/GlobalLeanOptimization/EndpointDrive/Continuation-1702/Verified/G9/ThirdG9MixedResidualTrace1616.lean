import ThirdG9StepBWholeTrace1012
import ThirdG9StepBOddCandidates1012
import ThirdG9StepBOddGlobal1012

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- Spend the actual remainder as ordered full normal bins followed by
one half+bridge bin. The trace keeps disjoint physical supports and
does not recycle either the first-bin reserve or the special stock. -/
theorem g9_mixed_residual_trace1616 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 4≤t)
    (pay : Fin v → ℕ) (hpay : ∀ d, pay d<t) (d₀ : Fin v)
    (N H : ℕ) (carry : Finset (Fin R)) (tail : List (Finset (Fin R)))
    (hTag : ∀ b∈tail, b=∅ ∨ ∃ d, d≠d₀ ∧
      g9NativeDonorStock0922 hR (by omega) d (pay d)=b)
    (hPair : tail.Pairwise Disjoint)
    (hFull : ∀ b∈tail, G9CompleteStarSums0857 (g9NativeTwoSizeWeight0945 hR hc) b)
    (hCap : ∀ b∈tail, ∑ i∈b,g9NativeTwoSizeWeight0945 hR hc i≤t*(t-1)/2)
    (hCarry : (∑ i∈carry,g9NativeTwoSizeWeight0945 hR hc i)≤t*(t-1)/2)
    (hD : Disjoint carry (g9DonorUnion0922 tail))
    (hNormalCap : 5*(t*(t-1)/2)≤H+H+1) (hMixed : 2*(t*(t-1)/2)<H+1)
    (hTotal : N*(H+H+1)+(H+1)≤∑ i∈carry∪g9DonorUnion0922 tail,g9NativeTwoSizeWeight0945 hR hc i) :
    let wt := g9NativeTwoSizeWeight0945 hR hc
    let B := fun d => g9NativeDonorStock0922 hR (by omega) d (pay d)
    ∃ bin : Fin N → Finset (Fin R), ∃ l r : Finset (Fin R),
      ∃ whole : List (Finset (Fin R)),
      let mixed := l∪(g9DonorUnion0922 whole∪r)
      Pairwise (fun i j => Disjoint (bin i) (bin j)) ∧
      (∀ i, Disjoint (bin i) mixed) ∧
      (∀ i, bin i⊆carry∪g9DonorUnion0922 tail) ∧ mixed⊆carry∪g9DonorUnion0922 tail ∧
      (∀ i, (∑ j∈bin i,wt j)=H+H+1) ∧
      (∀ i, ∃ D : Finset (Fin v), 2≤D.card ∧ ∀ d∈D, B d⊆bin i) ∧
      (∑ j∈mixed,wt j)=H+1 ∧
      (∀ b∈whole, b=∅ ∨ ∃ d, d≠d₀ ∧ B d=b) ∧
      (∑ i∈l,wt i)≤t*(t-1)/2 ∧ (∑ i∈r,wt i)≤t*(t-1)/2 := by
  classical
  dsimp only
  let wt := g9NativeTwoSizeWeight0945 hR hc
  let T := t*(t-1)/2
  let B := fun d => g9NativeDonorStock0922 hR (by omega) d (pay d)
  let want := List.replicate N (H+H+1) ++ [H+1]
  have hw : ∀ n∈want,T≤n := by
    intro n hn
    change n∈List.replicate N (H+H+1) ++ [H+1] at hn
    rcases List.mem_append.mp hn with hl|hr
    · rw [List.eq_of_mem_replicate hl]
      dsimp [T]
      omega
    · rw [List.mem_singleton.mp hr]
      dsimp [T]
      omega
  have hSum : want.sum≤∑ i∈carry∪g9DonorUnion0922 tail,wt i := by
    simpa [want,List.sum_replicate,Nat.nsmul_eq_mul] using hTotal
  obtain ⟨tr,hSep,hMass,hUnion,hTrace⟩ :=
    g9_ordered_whole_trace1012 wt T want hw carry tail hPair hFull hCap hCarry hD hSum
  have hLen : tr.length=N+1 := by simpa [want] using congrArg List.length hMass
  let ix (i : Fin N) : Fin tr.length := ⟨i.val,by rw [hLen]; omega⟩
  let mx : Fin tr.length := ⟨N,by rw [hLen]; omega⟩
  let bin (i : Fin N) := (tr.get (ix i)).1
  let p := tr.get mx
  have hi (i : Fin N) : i.val<tr.length := (ix i).isLt
  have hix (i : Fin N) : (tr.get (ix i)).1=bin i := rfl
  have hDis (i j : Fin N) (hne : i≠j) : Disjoint (bin i) (bin j) := by
    rcases lt_or_gt_of_ne hne with hj|hj
    · have h := List.pairwise_iff_getElem.mp hSep i.val j.val
        (by simpa using hi i) (by simpa using hi j) hj
      simpa [bin,ix] using h
    · have h := List.pairwise_iff_getElem.mp hSep j.val i.val
        (by simpa using hi j) (by simpa using hi i) hj
      simpa [bin,ix] using h.symm
  have hRowSub (p : Finset (Fin R) × List (Finset (Fin R))) (hp : p∈tr) :
      p.1⊆carry∪g9DonorUnion0922 tail := fun j hj =>
    hUnion (g9_donor_mem_union0922 j p.1 _ hj (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have hNormal (j : Fin N) : (∑ i∈bin j,wt i)=H+H+1 := by
    have hh := congrArg (fun l : List ℕ => l[j.val]?) hMass
    have hj : j.val<(List.replicate N (H+H+1)).length := by simp [j.isLt]
    change (tr.map (fun p => ∑ i∈p.1,wt i))[j.val]?=
      (List.replicate N (H+H+1) ++ [H+1])[j.val]? at hh
    rw [List.getElem?_append_left hj] at hh
    simpa [bin,ix,List.getElem?_eq_getElem (hi j),j.isLt] using hh
  have hLast : (∑ i∈p.1,wt i)=H+1 := by
    have hh := congrArg (fun l : List ℕ => l[N]?) hMass
    have hj : (List.replicate N (H+H+1)).length≤N := by simp
    change (tr.map (fun p => ∑ i∈p.1,wt i))[N]?=
      (List.replicate N (H+H+1) ++ [H+1])[N]? at hh
    rw [List.getElem?_append_right hj] at hh
    simpa [p,mx,List.getElem?_eq_getElem mx.isLt] using hh
  have hBind (j : Fin N) : Disjoint (bin j) p.1 := by
    have hh := List.pairwise_iff_getElem.mp hSep j.val N
      (by simpa using hi j) (show N<(tr.map Prod.fst).length by rw [List.length_map]; exact mx.isLt) j.isLt
    simpa [bin,ix,p,mx] using hh
  have hTc (d : Fin v) : (∑ i∈B d,wt i)≤T :=
    Nat.le.intro (g9_native_stock_two_size_exact_mass0945 hR hc (by omega) d (pay d) (hpay d))
  have hTpos : 0<T := by
    have hh := Nat.mul_le_mul_right (t-1) (show 2≤t by omega)
    exact Nat.div_pos (show 2≤t*(t-1) by omega) (by decide)
  have hCandidates (j : Fin N) : ∃ D : Finset (Fin v), 2≤D.card ∧ ∀ d∈D, B d⊆bin j := by
    let z := tr.get (ix j)
    obtain ⟨_,hWhole,l,r,he,hl,hr⟩ := hTrace z (List.get_mem _ _)
    have hG (b : Finset (Fin R)) (hb : b∈z.2) : b=∅ ∨ b=∅ ∨ ∃ d,B d=b := by
      rcases hTag b (hWhole b hb) with h|⟨d,_,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨d,h⟩)
    have hMass' : (2+3)*T≤∑ i∈l∪(g9DonorUnion0922 z.2∪r),wt i := by
      rw [←he,hix j,hNormal]
      exact hNormalCap
    obtain ⟨D,hD,hA⟩ :=
      g9_whole_trace_candidates1012 wt T 2 hTpos B ∅ l r z.2
        (fun _ _ h => g9_native_stock_disjoint0922 hR hc (by omega) _ _ h _ _)
        hTc (by simp) hl hr hG hMass'
    refine ⟨D,hD,?_⟩
    intro d hd
    rw [←hix j,he]
    exact hA d hd
  obtain ⟨_,hWt,l,r,hp,hl,hr⟩ := hTrace p (List.get_mem _ _)
  refine ⟨bin,l,r,p.2,hDis,?_,fun j => hRowSub _ (List.get_mem _ _),?_,
    hNormal,hCandidates,?_,fun b hb => hTag b (hWt b hb),hl,hr⟩
  · intro j
    rw [←hp]
    exact hBind j
  · rw [←hp]
    exact hRowSub p (List.get_mem _ _)
  · rwa [←hp]

end
end RectangularH3.ThirdG9

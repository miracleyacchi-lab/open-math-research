import ArcPalette27
import FanGrid26
import A4ManyRank

namespace RectangularH3.OneSided.Many.Fan.Uniform.Arc
noncomputable section
set_option linter.unusedSectionVars false
variable {m d s u n : ℕ} [NeZero m]

open Classical in
def routes (C : Plan m d s u) (h : m≤2*n) (π ρ : Equiv.Perm (Fin m))
    (hπ : ∀ i x, π (ownerColor C i x)=paint C n i (colIndex C x))
    (hρ : ∀ i, ρ (pureSlot C i)=anchor C n i) : ∀ k,
    TailActual.Route k (tone (n:=n) C π) (stamp C π ρ) ⊕
      Route k (tone (n:=n) C π) (stamp C π ρ)
  | .inl i => by
      let e := get_ord C i
      have ht := congrArg (relabel ρ) e.choose_spec
      change relabel ρ (ord C e.choose)=.inl i at ht
      rw [←ht]
      exact Sum.inl (ordinary C h π ρ e.choose)
  | .inr j => by
      by_cases e : (ρ.symm j).val<d
      · let t : Fin d := ⟨_,e⟩
        have ht : anchor C n t = j := by
          rw [←hρ]
          exact ρ.apply_symm_apply j
        rw [←ht]
        exact Sum.inr (dependent C h π ρ hπ hρ t)
      · let eq := get_dep C (ρ.symm j) (by omega)
        have ht := congrArg (relabel ρ) eq.choose_spec
        change relabel ρ (ord C eq.choose)=.inr (ρ (ρ.symm j)) at ht
        rw [Equiv.apply_symm_apply] at ht
        rw [←ht]
        exact Sum.inl (ordinary C h π ρ eq.choose)

omit [NeZero m] in
theorem actual (C : Plan m d s u) (hm : 0<m) (h : m≤2*n) :
    let b := (m+2)*n+(2*s+u)
    GridSpan 4 b (b+m+2) (2*b+m) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨π,hπ⟩ := mkpaint C n
  obtain ⟨ρ,hρ⟩ := mkslot C n
  have hres := slices (by omega : 0<n) (tone C π) (stamp C π ρ) (fun _ _ => rfl)
    (routes C h π ρ hπ hρ)
  have hcard : Fintype.card (B s)=s-1 := Fintype.card_fin _
  rw [hcard,Fintype.card_fin] at hres
  have he : (m+2)*n+2+(s-1)*2+u=(m+2)*n+(2*s+u) := by have := C.pairs;omega
  rw [he] at hres
  exact hres

omit [NeZero m] in
theorem room (b m : ℕ) (hr : b%(m+2)<m) (hc : m*(m+4)<2*b+m+4) :
    m≤2*(b/(m+2)) := by
  have he := Nat.mod_add_div b (m+2)
  by_contra! h
  have hh : 2*(b/(m+2))+1≤m := h
  nlinarith [Nat.mul_le_mul_left (m+2) hh]

omit [NeZero m] in
theorem critical (C : Plan m d s u) (b : ℕ) (hd : 3≤d)
    (hr : b%(m+2)=2*s+u) (hc : m*(m+4)<2*b+m+4) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  have := C.width
  have := C.pairs
  have hroom := room b m (by omega) hc
  have he := Nat.mod_add_div b (m+2)
  rw [hr,add_comm] at he
  have hp : 0<b/(m+2) := by omega
  have hb : 4≤b := by nlinarith [Nat.mul_le_mul_left (m+2) hp]
  rw [(long_rank_iff b m hb).mpr hc,←he]
  exact actual C (by omega) hroom

omit [NeZero m] in
theorem third_top (b m : ℕ) (hm : 3≤m) (hr : b%(m+2)=m-1)
    (hs : m%3≠2) (hc : m*(m+4)<2*b+m+4) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  have h : Plan m 3 (m/3) (m-1-2*(m/3)) := by constructor <;> omega
  exact critical h b (by omega) (by omega) hc

#print axioms routes
#print axioms actual
#print axioms critical
#print axioms third_top
end
end RectangularH3.OneSided.Many.Fan.Uniform.Arc

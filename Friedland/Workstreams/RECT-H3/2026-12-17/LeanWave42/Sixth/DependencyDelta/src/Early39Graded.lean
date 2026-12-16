import Early39Boundary

/-! Restrict both axes of an actual sparse Gale chart. The last
period does not require any new label pool or any further cost:
keep the complete pivot intervals contained in the row prefix,
drop all later private labels, then the unretained Gale rows are
identically zero. This is a restriction of a genuine full block,
not a count of nominal capacities. -/
namespace RectangularH3.AxisGraph.Many
open Nodal Gale Split
noncomputable section
variable {S : Type} [Fintype S] {a b j q d s h u v R : ℕ}

theorem row_prefix {w : Fin h → S → Fin R} {p : Fin u → Fin R}
    {M : Fin h → Fin u → ℂ}
    (hi : Function.Injective (tag w p)) (hf : Feasible a b p M w)
    (hj : j≤ h) (hv : v≤ u)
    (hz : ∀ (i : Fin h) (t : Fin u), j≤ i.val → t.val< v → M i t=0) :
    Block a b R (j*Fintype.card S+v) j := by
  classical
  obtain ⟨x,y,hxy⟩ := hf
  let incl : Pos (Fin j) S (Fin v) ↪ Pos (Fin h) S (Fin u) :=
    ⟨Sum.elim (fun l => Sum.inl (Fin.castLE hj l.1,l.2)) (fun t => Sum.inr (Fin.castLE hv t)),
      by
        rintro (⟨i,x⟩|t) (⟨k,y⟩|e) he
        · have hh : (Fin.castLE hj i,x)=(Fin.castLE hj k,y) := Sum.inl.inj he
          have hie : i.val=k.val := congrArg (fun z : Fin h × S => z.1.val) hh
          have hxy : x=y := congrArg (fun z : Fin h × S => z.2) hh
          exact congrArg Sum.inl (Prod.ext (Fin.ext hie) hxy)
        · cases he
        · cases he
        · have hf : Fin.castLE hv t=Fin.castLE hv e := Sum.inr.inj he
          have hte : t.val=e.val := congrArg (fun z : Fin u => z.val) hf
          exact congrArg Sum.inr (Fin.ext hte)⟩
  let e : Pos (Fin h) S (Fin u) ↪ Fin R := ⟨tag w p,hi⟩
  let T (i : Fin j) (l : Pos (Fin j) S (Fin v)) := wt M (Fin.castLE hj i) (incl l)
  have ht : GaleDirect (incl.trans e) T x y := by
    intro F hF hsum k
    apply restrict_direct (i:=incl) (e:=e) (M:=wt M) hxy F hF _ k
    intro i l r
    by_cases hl : i.val< j
    · exact hsum ⟨_,hl⟩ l r
    apply Finset.sum_eq_zero
    intro t _
    rcases t with ⟨i',z⟩|z
    · change (if Fin.castLE hj i'=i then (1:ℂ) else 0)*_=0
      rw [if_neg (by intro hc;have he : i'.val=i.val := congrArg Fin.val hc;omega),zero_mul]
    · change M i (Fin.castLE hv z)*_=0
      rw [hz _ _ (by omega) z.isLt,zero_mul]
  let idx : Fin (j*Fintype.card S+v) ≃ Pos (Fin j) S (Fin v) :=
    Fintype.equivOfCardEq (by simp [Pos])
  intro m
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair m (incl.trans e ∘ idx)
    m.injective ((incl.trans e).injective.comp idx.injective)
  have hmark : σ.symm ∘ (incl.trans e ∘ idx) = m :=
    funext fun i => σ.symm_apply_eq.mpr (hσ i).symm
  have H := gale_relabel (Equiv.refl _) (Equiv.refl _) σ (gale_reindex idx ht)
  rw [hmark] at H
  exact ⟨_,_,_,H⟩

theorem restrict_side (ha : 4 ≤ a) (hb : a ≤ b) (hR : a*b=R+(L a b+d))
    (hE : L a b+d=Fintype.card S*d+s) {p : Fin u → Fin R} {M : Fin h → Fin u → ℂ}
    {g : Fin h → S → Fin R} (hp : Function.Injective p) (hf : Good a b p M g)
    (hoff : Seamed M)
    (hsize : h*Fintype.card S+u+toll (h*s-(u-1)*d) ≤ R+1)
    (hj : j≤ h) (hv : v≤ u)
    (hz : ∀ (i : Fin h) (t : Fin u), j≤ i.val → t.val< v → M i t=0) :
    Block a b R (j*Fintype.card S+v) j := by
  have ex : Exchanges a b (toll (h*s-(u-1)*d)) p M S := by
    intro U f T ht X Y hxy hx hy hc
    exact switch_side ha hb hR hE p M f T ht X Y hxy hx hy
      (by simpa only [Fintype.card_fin] using hc)
  obtain ⟨w,hi,hw⟩ := disjointize_side hp hf hoff ex (by simpa only [Fintype.card_fin] using hsize)
  exact row_prefix hi hw hj hv hz

theorem prefix_support (hs : 0< s)
    (m : Fin d → Fin u ↪ Fin h) (hm : ∀ g t, (m g t).val=(g.val+d*t.val)/s)
    (M : Fin h → Fin u → ℂ) (hM : ∀ i t, (∀ g, m g t≠i) → M i t=0)
    (hc : d*v≤ j*s) :
    ∀ (i : Fin h) (t : Fin u), j≤ i.val → t.val< v → M i t=0 := by
  intro i t hi ht
  apply hM
  intro g he
  have h1 := Nat.mul_le_mul_left d (Nat.succ_le_of_lt ht)
  rw [Nat.mul_succ] at h1
  have h2 : (m g t).val< j := by
    rw [hm,Nat.div_lt_iff_lt_mul hs]
    omega
  rw [he] at h2
  omega

theorem seam_prefix (ha : 4≤ a) (hb : a≤ b) (hd : 3≤ d)
    (hs : 2≤ s) (hsd : s≤ d) (hq : 3≤ q) (hqs : s≤ q+1) (huq : u≤ q)
    (hl : L a b=d*q+s) (hR : a*b=R+(L a b+d))
    (hu : 0< u) (hle : u≤ s) (hdeal : d*u≤ h*s)
    (hsize : h*(q+1)+u+toll (h*s-(u-1)*d) ≤ R+1)
    (hj : j≤ h) (hv : v≤ u) (hc : d*v≤ j*s) :
    Block a b R (j*(q+1)+v) j := by
  obtain ⟨e,x,hx,hpos⟩ := straight (by omega : 0< s) hsd hdeal
  obtain ⟨π,M,hm,g,hg⟩ := overlap_by_incidence ha hb hd hs hq hqs huq hl hR hu hle e x hx
  have hsup := cuttable (by omega : 0< s) (by omega : 0< d) x hpos M hm
  have he : L a b+d=Fintype.card (Fin (q+1))*d+s := by rw [Fintype.card_fin,hl];ring
  simpa only [Fintype.card_fin] using restrict_side ha hb hR he π.injective hg hsup
    (by simpa only [Fintype.card_fin] using hsize) hj hv
    (prefix_support (by omega : 0< s) x hpos M hm hc)

#print axioms row_prefix
#print axioms restrict_side
#print axioms prefix_support
#print axioms seam_prefix
end
end RectangularH3.AxisGraph.Many

import KitTilt57
import SeamExit54

/-! Both relaxed prices are realized in the same physical three-plane
configuration. No compatibility condition is left in the statement. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam
noncomputable section
open RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
variable {b c m K D l k d n j s t : ℕ}

/-- The extra j+1 unmarked sublist is not needed when the second
transfer is empty; if t>0, the j+t+s bound already supplies it. -/
structure Relaxed (b c m K D l k d n j s t : ℕ) : Prop where
  hD : 1≤D
  hK : d+2≤K
  hk : D+3≤k
  hb : b=K+D
  hb' : b=k+d
  hm : m=b+D
  hn : n=b+d
  hc : c=m+l
  hc' : c=n+j
  hd : D≤d
  hd' : d≤D+1
  ha : D+1≤l-t
  hq : d+1≤j-s
  hm' : l≤m
  bs : s≤b
  bt : t≤b
  tailB : j+t+s≤m+1
  lenA : l+t≤m+1
  topB : k*s+(j-s)≤2*b+s*(D+1)
  topA : K*t+(l-t)≤2*b+t*d
  cutB : (D+2)*m<k*(j-s)
  cutA : (D+3)*(m+1)<K*(l-t)
  cutH : (d+2)*n<(K-1)*(l-1)
  payB : k*j≤(D+2)*m+2*(b+(D+1))+s*(D+1)
  payA : K*l+(D+1)*s≤(D+3)*(m+1)+2*(b+d)+t*d
  payH : (K-1)*(l-1)-(d+2)*n+d*t≤2*m

theorem relax (P : Terms b c m K D l k d n j s t) :
    Relaxed b c m K D l k d n j s t := by
  obtain ⟨hD,hK,hk,hb,hb',hm,hn,hc,hc',hd,hd',ha,hq,hm',hs,ht,htB,_,hlA,
    htopB,htopA,hcutB,hcutA,hcutH,hpayB,hpayA,hpayH⟩ := P
  exact ⟨hD,hK,hk,hb,hb',hm,hn,hc,hc',hd,hd',ha,hq,hm',hs,ht,htB,hlA,
    htopB,htopA,hcutB,hcutA,hcutH,hpayB,hpayA,hpayH⟩

theorem draft (P : Relaxed b c m K D l k d n j s t) :
    ∃ q : Scheme m n (m+1), Raw q b l j s t := by
  obtain ⟨hD,hK,hk,hb,hb',hm,hn,hc,hc',hd,hd',ha,hq,hm',hs,ht,htB,hlA,
    htopB,htopA,hcutB,hcutA,hcutH,hpayB,hpayA,hpayH⟩ := P
  let ρ : Fin (D+1) ⊕ Fin s ⊕ Fin (b-s) ≃ Fin (m+1) :=
    Fintype.equivOfCardEq (by simp;omega)
  let τ : Fin d ⊕ Fin t ⊕ Fin (b-t) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp;omega)
  obtain ⟨t₀,hi,_⟩ := (nodes_open n).nonempty
  have he : k*j+D*(∅ : Finset (Fin m)).card≤(D+2)*m+2*(b+(D+1))+s*(D+1) := by
    simpa only [Finset.card_empty,mul_zero,add_zero] using hpayB
  have ht₀ : Regular (fun _ : Vec m => True) :=
    fun _ _ _ => ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨tA,uA,hiA,_,hB⟩ := spare_treasury ∅ ρ t₀ hi (by omega : 0<d)
    hb' hn hm (by omega) hq (by omega) hs (by omega) (le_refl _) htopB hcutB he
    (by omega) _ ht₀ ⟨0,trivial⟩
  have hmute : muted tA uA ∅=cuts tA uA := by funext i j;simp [muted,cuts]
  rw [hmute] at hB
  let R := fun x => Present b j t₀ (cuts tA uA) (marked ρ) (pulses x)
  have he' : K*l+(D+1)*(marked ρ).card≤((D+1)+2)*(m+1)+2*(b+d)+t*d := by
    rw [marked_card];exact hpayA
  have heq : m+1=b+(D+1) := by omega
  obtain ⟨tH,uH,hiH,hB₀,hA⟩ := spare_treasury (marked ρ) τ tA hiA hD hb hm heq
    (by omega) ha (by omega) ht hK (le_refl _) htopA hcutA he' (by omega)
    R (pulse_open _ _ _) ⟨spikes ρ,hB⟩
  obtain ⟨hX,hY⟩ := both_roles (l:=l) (j':=j) tA (muted tH uH (marked ρ))
    (marked τ) (cuts tA uA) (marked ρ) (pulses tH) ⟨spikes τ,hA⟩ ⟨t₀,hB₀⟩
  obtain ⟨tB,uB,z,y,Y,B,Z,hiB,⟨hA',hB'⟩,hH⟩ := cut_available (marked τ) tH
    (by omega : 0<l-1) (by omega : l-1≤n) (by omega : 0<D+1)
    (by omega : b=K-1+(D+1)) heq hn (by omega) hcutH (by omega : l-1≤m)
    (by rw [marked_card];exact hpayH) _ hY hX hiH
  exact ⟨⟨tA,tB,tH,uA,uB,uH,marked ρ,marked τ,hiA,hiB,hiH⟩,
    ⟨marked_card ρ,marked_card τ,hA',hB',y,Y,B,z,Z,from_cut _ _ _ _ _ _ hH⟩⟩

theorem relaxed_grid (P : Relaxed b c m K D l k d n j s t) :
    GridSpan 6 b c (m+(n+(m+1))) := by
  obtain ⟨q,hq⟩ := draft P
  obtain ⟨hD,_,_,_,_,hm,hn,hc,hc',hd,hd',ha,_,hl,_,_,htB,_,_,_,_,_,_,_,_,_⟩ := P
  obtain ⟨ρ⟩ := surplus_if q.S q.T (l:=j) (by rw [hq.sizeH,hq.sizeB];omega)
    (by omega) (by
      intro ht
      have hp := Finset.card_pos.mpr ht
      rw [hq.sizeB] at hp
      rw [hq.sizeH]
      omega)
  have h₀ : c=m+1+(l-1) := by omega
  let e : Fin m ⊕ Fin l ≃ Fin c := Fintype.equivOfCardEq (by simp [hc])
  let g : Fin n ⊕ Fin j ≃ Fin c := Fintype.equivOfCardEq (by simp [hc'])
  let i : Fin l ↪ Fin n := Fin.castLEEmb (by omega)
  let v : Fin j ↪ Fin m := Fin.castLEEmb (by omega)
  obtain ⟨p,y,Z,hA,hB,hH⟩ := ((front_A q ρ (raise_A hq e i (by omega) ρ)).and
    ((front_B q ρ (raise_B hq g v ρ)).and (front_H q (raise_H hq h₀)))).witness
  exact Kit57.discharge q ρ p y Z (by omega) (by omega) (by omega) hA hB hH

theorem terms_grid (P : Terms b c m K D l k d n j s t) :
    GridSpan 6 b c (m+(n+(m+1))) := relaxed_grid (relax P)

#print axioms relax
#print axioms draft
#print axioms relaxed_grid
#print axioms terms_grid
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam


/-! Signed six-axis window, including the full b≥27 SIX_ONE lemma
and all nine levels E=2b,…,2L from b=34 onwards. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam
variable {b c : ℕ} {j : ℤ}

theorem kit_to_grid (hk : Kit b c) : GridSpan 6 b c (expected 6 b c) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,P,hR⟩ := hk
  rw [hR]
  exact terms_grid P

#print axioms kit_to_grid

theorem signed_grid (hs : Strict 6 b c) (hw : Width b j)
    (he : (deficit 6 b c : ℤ)=2*b+j) :
    GridSpan 6 b c (expected 6 b c) := by
  exact (signed_exit hs hw he).elim id kit_to_grid

theorem six_one (hs : Strict 6 b c) (hb : 27≤b) (he : deficit 6 b c=2*b+1) :
    GridSpan 6 b c (expected 6 b c) :=
  signed_grid (j:=1) hs ⟨.inr ⟨hb,rfl⟩,by omega,by omega⟩ (by omega)

theorem six_seam (hs : Strict 6 b c) (hb : 34≤b)
    (h₀ : 2*b≤deficit 6 b c) (h₁ : deficit 6 b c≤2*L 6 b) :
    GridSpan 6 b c (expected 6 b c) := by
  by_cases he : deficit 6 b c=2*L 6 b
  · exact Boundary.Matching.grid_of_equal_budget (t:=2) hs (by decide) he
  let j := (deficit 6 b c : ℤ)-2*b
  have h : 0≤j ∧ j≤7 := by unfold L at h₁ he;unfold j;omega
  have hi := mul_le_mul_of_nonneg_right h.2 h.1
  exact signed_grid (j:=j) hs ⟨.inl hb,by omega,by omega⟩ (by unfold j;omega)

#print axioms signed_grid
#print axioms six_one
#print axioms six_seam
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam

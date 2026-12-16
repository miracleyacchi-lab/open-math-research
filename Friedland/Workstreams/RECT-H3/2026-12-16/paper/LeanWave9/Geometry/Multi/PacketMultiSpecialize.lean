import PacketMultiLabels
import PacketStarSpecialize

/-!
# Simultaneous full and partial rank on one explicit raw open

No genericity of a moving coefficient kernel is assumed. For each fixed
target the source and full and partial labels are disjoint, and chosen
at one raw witness where all full stacks have right inverses.
-/
namespace RectangularH3.Packet.Multi
open Matrix Bin RectangularH3.Packet.Star

noncomputable section
variable {m d r n b c k e N : ℕ}

theorem local_open (G : Family m d r) (hg : Function.Injective G.all)
    (E : Fin m ⊕ Fin k ≃ Fin b) (C : Fin (m+d*m) ⊕ Fin e ≃ Fin c)
    (P : Profile m n k e N) (hk : 0<k) (hcap : d*(k-1)+n≤m)
    (hr : m+d*m+m+(k*e-N)≤r) :
    Chart (fun w : Raw r b c → ℂ => Open G P.t P.L.u P.B (rawY w) (rawZ w)) := by
  let ρ : Option (Fin (k-1)) ≃ Fin k := Fintype.equivOfCardEq
    (by simp only [Fintype.card_option,Fintype.card_fin]; omega)
  obtain ⟨U,hU,hU',hu⟩ := common_stack P.L P.M
    (show d*(k-1)+P.B≤m by have := P.le; omega)
  obtain ⟨y,z,hsrc,hpart,hfull,hZ,hI,hX⟩ := get_labels G hg E C P (image ρ U) hr
  choose W hW hW' using pile_seed G y E ρ U hsrc hfull P.L P.M hu
  apply make_open G P.t P.L.u W y z (pile_surj G y E ρ U hsrc hfull hU hU') hW
  let A := rawMat G P.t P.L.u W y z
  let S := LinearMap.range A.mulVecLin
  have hs (j : Token m d r P.B b c) : available G P.t P.L.u W y z j ∈ S := by
    unfold S
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j,rfl⟩
  have hy (i : Fin m) (w : Coords c) : pair (graph E P.Y i) w ∈ S := by
    rw [← hpart]
    exact all_axis S (pairR (y (G.part i))) (fun j => hs (.inr (.inl (i,j)))) w
  have hz (i : Fin (m+d*m)) (v : Coords b) : pair v (axis (C (.inl i))) ∈ S := by
    obtain ⟨i,rfl⟩ := (headEquiv m d).surjective i
    rw [← hI]
    exact all_axis S (pairL (z (G.head i))) (fun j => hs (.inr (.inr (.inl (i,j))))) v
  let V (j : Fin P.B) (i : Fin m) (p : Fin b) :=
    test P.L P.M j i (fun l => y (G.src l) p)
  have hv (j : Fin P.B) (i : Fin m) (p : Fin k) :
      projection E P.Y (V j i) p = test P.L P.M j i (fun l => P.Y l p) := by
    unfold V
    rw [test_map _ _ _ (fun l => y (G.src l))]
    simp_rw [hsrc,project_donor]
  have hpair (j : Fin P.B) (i : Fin m) : pair (V j i) (z (G.src i)) ∈ S := by
    by_cases hj : j=P.L.ord
    · have he : V j i = y (G.src i) := by funext p; simp [V,test,hj]
      rw [he]
      exact hs (.inl _)
    have he : V j i = output G P.t P.L.u W y j i := by
      funext p
      simp only [V,test,if_neg hj,Markers.read,output,hW',mark]
    rw [he]
    exact hs (.inr (.inr (.inr (j,i))))
  have hext (q : Fin (k*e)) (hq : q ∉ Set.range P.idx) :
      pair (tailLabel E (axis q.divNat)) (tailLabel C (axis q.modNat)) ∈ S := by
    obtain ⟨l,hl,hl'⟩ := hX q hq
    rw [← hl,← hl']
    exact hs (.inl l)
  have hall := all_pair S (fill_cells P E C S hy hz V (fun i => z (G.src i)) hv hZ hpair hext)
  exact LinearMap.range_eq_top.mp hall

end
#print axioms local_open
end RectangularH3.Packet.Multi

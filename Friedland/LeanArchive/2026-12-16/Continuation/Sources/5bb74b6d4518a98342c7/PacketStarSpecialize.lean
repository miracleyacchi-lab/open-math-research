import PacketStarLabels
import PacketBinInstall

/-!
# Local witnesses give actual common-open conditions at every target

The source chart is evaluated on the explicit graph labels. The full
middle stack is surjective there, so all coupled derivative relations
may be corrected polynomially before the chart is intersected.
-/
namespace RectangularH3.Packet.Star
open Matrix Bin

noncomputable section
variable {m r n b c k e N : ℕ} {t : Fin m → ℂ}

theorem all_pair (S : Submodule ℂ (Flat b c))
    (h : ∀ v w, pair v w ∈ S) : S = ⊤ := by
  apply top_unique
  intro T _
  have he : T = ∑ i, pair (axis i) (fun j => T (i,j)) := by
    funext p
    simp [Finset.sum_apply,pair,axis,ite_mul]
  rw [he]
  exact S.sum_mem fun i _ => h _ _

theorem all_axis {d : ℕ} (S : Submodule ℂ (Flat b c)) (P : Coords d →ₗ[ℂ] Flat b c)
    (hp : ∀ i, P (axis i) ∈ S) (v : Coords d) : P v ∈ S := by
  rw [← sum_axis v,map_sum]
  simp_rw [map_smul]
  exact S.sum_mem fun i _ => S.smul_mem _ (hp i)

theorem specialize (G : Groups m r) (hg : Function.Injective G.triple)
    (E : Fin m ⊕ Fin k ≃ Fin b) (C : Fin (m+m) ⊕ Fin e ≃ Fin c)
    (L : Bin.Layout m n) (M : Markers t) (z₀ : Fin m → ℂ) (cols : ℕ → Fin m → ℂ)
    (hk : 0<k) (hcap : k+(n-1) ≤ m) (hN : N ≤ k*e) (hr : m+m+m+(k*e-N)≤r)
    (hi : Function.Injective (localMatrix L M N e z₀ cols).mulVec) :
    Chart (fun w : Raw r b c → ℂ => Ready G t L.u n (rawY w) (rawZ w)) := by
  obtain ⟨H,hH,hK⟩ := donor_matrix L M hk hcap
  let Y (l : Fin m) (p : Fin k) := cols p.val l
  obtain ⟨y,z,hsrc,hpart,hfull,hZ,hI,hX⟩ := labels G hg E C Y H.row z₀ hr
  apply star_chart G t L.u (seed L M) y z
    (pile_onto E H _ _ _ hsrc hfull hH) (pile_kills E H _ _ _ L M hsrc hfull hK)
  let A := starMat G t L.u (seed L M) y z
  let S := LinearMap.range A.mulVecLin
  have hs (j : Key m r n b c) : rows G t L.u (seed L M) y z j ∈ S := by
    unfold S
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j,rfl⟩
  have hy (i : Fin m) (w : Coords c) : pair (graph E Y i) w ∈ S := by
    rw [← hpart]
    exact all_axis S (pairR (y (G.part i))) (fun j => hs (.inr (.inl (i,j)))) w
  have hz (i : Fin (m+m)) (v : Coords b) : pair v (axis (C (.inl i))) ∈ S := by
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    rw [← hI]
    exact all_axis S (pairL (z (Sum.elim G.part G.full i))) (fun j => hs (.inr (.inr (.inl (i,j))))) v
  let V (j : Fin n) (i : Fin m) (p : Fin b) :=
    test L M j i (fun l => y (G.src l) p)
  have hv (j : Fin n) (i : Fin m) (p : Fin k) :
      projection E Y (V j i) p = test L M j i (cols p.val) := by
    unfold V
    rw [test_map _ _ _ (fun l => y (G.src l))]
    simp_rw [hsrc,project_donor]
    rfl
  have hpair (j : Fin n) (i : Fin m) : pair (V j i) (z (G.src i)) ∈ S := by
    by_cases hj : j=L.ord
    · have he : V j i = y (G.src i) := by funext p; simp [V,test,hj]
      rw [he]
      exact hs (.inl _)
    have he : V j i = signal G t L.u (seed L M) y j i := by
      funext p
      simp only [V,test,if_neg hj,Markers.read,signal,seed,Matrix.of_apply,Sum.elim_inl,mark]
    rw [he]
    exact hs (.inr (.inr (.inr (j,i))))
  have hext (q : Fin (k*e)) (hq : N≤q.val) :
      pair (tailLabel E (axis q.divNat)) (tailLabel C (axis q.modNat)) ∈ S := by
    obtain ⟨l,hl,hl'⟩ := hX q hq
    rw [← hl,← hl']
    exact hs (.inl l)
  have hall := all_pair S (fill E C Y S hy hz L M z₀ cols hN hi V
    (fun i => z (G.src i)) hv hZ hpair hext)
  exact LinearMap.range_eq_top.mp hall

end
#print axioms specialize
end RectangularH3.Packet.Star

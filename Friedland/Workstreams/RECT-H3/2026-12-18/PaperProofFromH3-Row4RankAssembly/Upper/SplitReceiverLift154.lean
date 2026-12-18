import SplitAddress153
import PacketStarQuot

/-! Exact assembly of a paired receiver from the full projected row
span and the actual head kernels.  The lift uses existing raw rows,
not new freely chosen middle vectors as substitutes for combinations. -/
namespace RectangularH3.SmallWide.Split154
open RectangularH3.Packet RectangularH3.Packet.Star Matrix
noncomputable section

variable {a b c k e : ℕ}

def liftReceiver (u : Coords a) (L : Matrix (Fin k) (Fin b) ℂ)
    (H : Matrix (Fin e) (Fin c) ℂ) : Flat k e →ₗ[ℂ] Ambient a b c where
  toFun v := ∑ i : Fin k, ∑ j : Fin e, v (i,j) • box u (L i) (H j)
  map_add' v w := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z v := by simp only [Pi.smul_apply,RingHom.id_apply, Finset.smul_sum,smul_smul,smul_eq_mul]

theorem liftReceiver_pair (u : Coords a) (L : Matrix (Fin k) (Fin b) ℂ)
    (H : Matrix (Fin e) (Fin c) ℂ) (v : Coords k) (w : Coords e) :
    liftReceiver u L H (pair v w) = box u (vecMul v L) (vecMul w H) := by
  change (∑ i : Fin k, ∑ j : Fin e, (v i*w j) • box u (L i) (H j)) = _
  calc
    _ = ∑ i : Fin k, v i • (∑ j : Fin e, w j • box u (L i) (H j)) := by
      simp only [Finset.smul_sum,smul_smul]
    _ = ∑ i : Fin k, v i • box u (L i) (vecMul w H) := by
      refine Finset.sum_congr rfl fun i _ => congrArg (fun M => v i • M) ?_
      change (∑ j : Fin e, w j • thirdBox u (L i) (H j)) =
        thirdBox u (L i) (vecMul w H)
      rw [expand_rows H w,map_sum]
      simp only [map_smul]
    _ = _ := by
      change (∑ i : Fin k, v i • middleBox u (vecMul w H) (L i)) =
        middleBox u (vecMul w H) (vecMul v L)
      rw [expand_rows L v,map_sum]
      simp only [map_smul]

/-- The raw difference from the canonical double-quotient lift is in
the span of existing middle or third head rows. -/
theorem head_difference (S : Submodule ℂ (Ambient a b c)) (u : Coords a)
    (F : Matrix (Fin b) (Fin k) ℂ) (G : Matrix (Fin c) (Fin e) ℂ)
    (L : Matrix (Fin k) (Fin b) ℂ) (H : Matrix (Fin e) (Fin c) ℂ)
    (hL : L*F=1) (hH : H*G=1)
    (hF : ∀ v, vecMul v F=0 → ∀ w, box u v w ∈ S)
    (hG : ∀ w, vecMul w G=0 → ∀ v, box u v w ∈ S)
    (v : Coords b) (w : Coords c) :
    box u v w - liftReceiver u L H (pair (vecMul v F) (vecMul w G)) ∈ S := by
  let vp := vecMul (vecMul v F) L
  let wp := vecMul (vecMul w G) H
  have hVp : vecMul (v-vp) F=0 := by
    dsimp [vp]
    rw [sub_vecMul,vecMul_vecMul,hL,vecMul_one,sub_self]
  have hWp : vecMul (w-wp) G=0 := by
    dsimp [wp]
    rw [sub_vecMul,vecMul_vecMul,hH,vecMul_one,sub_self]
  have hm := hF (v-vp) hVp w
  change middleBox u w (v-vp) ∈ S at hm
  rw [map_sub] at hm
  have ht := hG (w-wp) hWp vp
  change thirdBox u vp (w-wp) ∈ S at ht
  rw [map_sub] at ht
  have hd := S.add_mem hm ht
  change (box u v w - box u vp w) + (box u vp w - box u vp wp) ∈ S at hd
  rw [sub_add_sub_cancel] at hd
  rwa [liftReceiver_pair]

/-- Full projected receiver span, together with the two actual head
kernels, gives every raw tensor on the receiver axis. -/
theorem receiver_of_full_projection {T : Type*}
    (S : Submodule ℂ (Ambient a b c)) (u : Coords a)
    (F : Matrix (Fin b) (Fin k) ℂ) (G : Matrix (Fin c) (Fin e) ℂ)
    (hF : ∀ v, vecMul v F=0 → ∀ w, box u v w ∈ S)
    (hG : ∀ w, vecMul w G=0 → ∀ v, box u v w ∈ S)
    (lf : ∃ L : Matrix (Fin k) (Fin b) ℂ, L*F=1)
    (lg : ∃ H : Matrix (Fin e) (Fin c) ℂ, H*G=1)
    (Y : T → Coords b) (Z : T → Coords c)
    (hrow : ∀ j, box u (Y j) (Z j) ∈ S)
    (hspan : Submodule.span ℂ (Set.range (fun j => pair (vecMul (Y j) F) (vecMul (Z j) G)))=⊤) :
    ∀ v w, box u v w ∈ S := by
  obtain ⟨L,hL⟩ := lf
  obtain ⟨H,hH⟩ := lg
  let D := liftReceiver u L H
  have hle : Submodule.span ℂ (Set.range (fun j => pair (vecMul (Y j) F) (vecMul (Z j) G))) ≤
      S.comap D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hk := head_difference S u F G L H hL hH hF hG (Y j) (Z j)
    change D (pair (vecMul (Y j) F) (vecMul (Z j) G)) ∈ S
    simpa only [D,sub_sub_cancel] using S.sub_mem (hrow j) hk
  intro v w
  have hk : D (pair (vecMul v F) (vecMul w G)) ∈ S :=
    hle (by rw [hspan]; exact Submodule.mem_top)
  have h := S.add_mem (head_difference S u F G L H hL hH hF hG v w) hk
  simpa only [D,sub_add_cancel] using h

#print axioms receiver_of_full_projection
end
end RectangularH3.SmallWide.Split154

import X2NativePolyReceiver0245

namespace RectangularH3.X2
open MvPolynomial RectangularH3.Contact
noncomputable section

variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G→Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [Fintype I₀] [Fintype J₀] [Fintype G]

def nativeSepPoly0245 : NativeRing0245 K G I₀ J₀ B Q T W WP WC := by
  classical
  exact Finset.univ.prod fun u : G =>
    ((Finset.univ.prod fun l : Site0203 B Q T u =>
      (Finset.univ.erase l).prod (fun m => X (.slope u l) - X (.slope u m))) *
    (Finset.univ.prod fun l : B u => X (.slope u (.inl l)) - X (.anchor u))) *
    (Finset.univ.prod fun l : T u => X (.slope u (.inr (.inr l))) - X (.anchor u))

def NativeSlopeGuard0245 (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) : Prop :=
  (∀ u,Function.Injective (A.donor u).slope) ∧
  (∀ u (l : B u),(A.donor u).slope (.inl l)≠A.anchor u) ∧
  (∀ u (l : T u),(A.donor u).slope (.inr (.inr l))≠A.anchor u)

omit [Fintype I₀] [Fintype J₀] in
theorem native_sep_eval_iff0245 (x : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K) :
    eval x nativeSepPoly0245 ≠ 0 ↔ NativeSlopeGuard0245 (decodeNative0203 x) := by
  classical
  simp only [nativeSepPoly0245,map_prod,map_mul,map_sub,eval_X, Finset.prod_ne_zero_iff,
    Finset.mem_univ,true_implies,Finset.mem_erase,and_true,mul_ne_zero_iff,
    NativeSlopeGuard0245,decodeNative0203,Function.Injective]
  constructor
  · intro h
    refine ⟨?_,fun u l => sub_ne_zero.mp ((h u).1.2 l),
      fun u l => sub_ne_zero.mp ((h u).2 l)⟩
    intro u l m hl
    by_contra hm
    exact (h u).1.1 m l hm (sub_eq_zero.mpr hl.symm)
  · rintro ⟨h,hb,ht⟩ u
    exact ⟨⟨fun l m hl => sub_ne_zero.mpr (fun e => hl (h u e).symm),
      fun l => sub_ne_zero.mpr (hb u l)⟩, fun l => sub_ne_zero.mpr (ht u l)⟩

def nativeSimpleGuardPoly0245 (g p : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J) : NativeRing0245 K G I₀ J₀ B Q T W WP WC :=
  nativeYDen0245 g SY * nativeZDen0245 g p SZ * nativeSepPoly0245

private theorem top_det_iff0245 {σ X N R : Type*} [Fintype X] [Fintype N] [DecidableEq N]
    (S : (X→K) ≃ₗ[K] (N→K) × (R→K))
    (Y : N→X→Poly0203 σ K) (x : σ→K) :
    eval x (rawGraphTop0245 S Y).det ≠ 0 ↔
      Function.Bijective (frameTop0203 S (evalFrame0245 Y x)) := by
  rw [pivot_det_eval0203, ← raw_graph_top_eval0245]
  constructor
  · exact pivot_mulVecLin_bijective0203 _
  · intro h
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp h.injective))

omit [Fintype J₀] [Fintype G] in
theorem native_y_det_iff0245 (x : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K)
    (g : G) (SY : YTopSplit0203 K B Q T g I₀ I) :
    eval x (nativeYDen0245 g SY) ≠ 0 ↔
      Function.Bijective (frameTop0203 SY (nativeYMarked0203 (decodeNative0203 x) g)) := by
  classical
  unfold nativeYDen0245
  rw [top_det_iff0245, native_y_frame_poly0245]

omit [Fintype I₀] [Fintype G] in
theorem native_z_det_iff0245 (x : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K)
    (g p : G) (SZ : ZTopSplit0203 K B Q T g p J₀ J) :
    eval x (nativeZDen0245 g p SZ) ≠ 0 ↔
      Function.Bijective (frameTop0203 SZ (nativeZUsed0203 (decodeNative0203 x) g p)) := by
  classical
  unfold nativeZDen0245
  rw [top_det_iff0245,native_z_frame_poly0245]

theorem native_simple_guard_iff0245 (x : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K)
    (g p : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J) :
    eval x (nativeSimpleGuardPoly0245 g p SY SZ)≠0 ↔
      NativePivotGuard0203 (decodeNative0203 x) g p SY SZ := by
  simp only [nativeSimpleGuardPoly0245,map_mul,mul_ne_zero_iff,native_y_det_iff0245,
    native_z_det_iff0245,native_sep_eval_iff0245,NativeSlopeGuard0245]
  constructor
  · rintro ⟨⟨hy,hz⟩,hs,hb,ht⟩
    exact ⟨hy,hz,hs,hb,ht⟩
  · intro h
    exact ⟨⟨h.yTop,h.zTop⟩,h.slopeDistinct,h.anchorOffBasic,h.anchorOffStar⟩

/-- An open condition on the genuine physical top blocks and slope
separations alone. No claim that independent W entries satisfy incidence. -/
theorem native_simple_guard_generic0245 [Infinite K] (g p : G) (hg : g≠p)
    (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J) :
    Generic (fun x : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K =>
      NativePivotGuard0203 (decodeNative0203 x) g p SY SZ) := by
  rcases native_pivot_guard_witness0203 (W:=W) (WP:=WP) (WC:=WC) g p hg SY SZ with ⟨A,hA⟩
  let x := encodeNative0245 A
  have hx : eval x (nativeSimpleGuardPoly0245 g p SY SZ) ≠ 0 :=
    (native_simple_guard_iff0245 x g p SY SZ).mpr (by simpa [x,decode_encode_native0245] using hA)
  refine ⟨nativeSimpleGuardPoly0245 g p SY SZ, ?_, fun y => (native_simple_guard_iff0245 y g p SY SZ).mp⟩
  intro he
  exact hx (by rw [he,map_zero])

#print axioms native_sep_eval_iff0245
#print axioms native_simple_guard_iff0245
#print axioms native_simple_guard_generic0245
end
end RectangularH3.X2

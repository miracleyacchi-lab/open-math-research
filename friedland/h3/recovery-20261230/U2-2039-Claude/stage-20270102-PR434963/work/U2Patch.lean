import U2Projected
namespace RectangularH3.U2Jan.Interpolate
open Module Submodule Matrix Finset RectangularH3.DuetU2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9500000
set_option maxRecDepth 30000
variable {I H K : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {a b c r m k l : ℕ} {blk : I → Fin a} {nxt A B : Fin a → Fin a} {tag : I → Fin 3}
    {pt p q : K → I} {toG : K → Fin a}
variable {s : Shape H blk nxt A B tag pt p q toG} {w : Scheme s}
    (d : Slots w) (g : Fin a)

omit [Fintype I] [DecidableEq I] in
theorem enough_rows (P : Matrix I (Fin m) ℂ) (Y : Matrix I (Fin k) ℂ)
    (f : Fin m ↪ I) (hf : ∀ j, blk (f j)=g) (vals : ∀ j, P (f j)=Pi.single j 1)
    (zero : ∀ j, Y (f j)=0) :
    Enough192 (block190 blk (fun i => (P i,Y i)) g)
      (LinearMap.snd ℂ (Fin m → ℂ) (Fin k → ℂ)) m := by
  let U := block190 blk (fun i => (P i,Y i)) g
  refine ⟨LinearMap.fst ℂ _ _, fun v => ⟨(v,0),?_,rfl,rfl⟩⟩
  have std (j : Fin m) : (Pi.single j (1:ℂ), (0:Fin k → ℂ)) ∈ U := by
    rw [←vals j,←zero j]
    exact subset_span ⟨f j,hf j,rfl⟩
  have total : (∑ j, v j • (Pi.single j (1:ℂ),(0:Fin k → ℂ))) = (v,0) := by
    apply Prod.ext
    · funext t; simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
    simp [Prod.snd_sum]
  rw [←total]
  exact U.sum_mem (fun j _ => U.smul_mem _ (std j))

/-- The test is entirely on the projected coordinates. L and Y vary with
    g. Only the source and target combinatorics are shared. -/
def Patch (b c : ℕ) :=
  ∃ (m k l : ℕ) (f : Fin m ↪ I) (L : Matrix H I ℂ) (Y : Matrix I (Fin k) ℂ)
    (T : Matrix I I ℂ) (Z : I → Fin l → ℂ) (u v : I → ℂ),
    b=m+k ∧ c=Nat.card (zset193 blk nxt g)+l ∧
    (∀ j, blk (f j)=g) ∧ (∀ j, Y (f j)=0) ∧
    (∀ h i, blk i≠w.target h → L h i=w.mark h i) ∧
    (∀ h j, L h (d.dest j) = if h=j then -1 else 0) ∧ L*Y=0 ∧
    Sparse183 blk tag T ∧ T.det ≠ 0 ∧ (∀ i, i∈zset193 blk nxt g → Z i=0) ∧
    Glue.Distinct blk tag u ∧ short191 blk tag A B u v pt p q toG g (move183 T Y) Z T=⊤

theorem lift_patch (cross : ∀ h, d.src h ≠ w.target h) (h : Patch d g b c) :
    Often (fun x : I ⊕ I → ℂ =>
      ∃ (m : Model s b) (T : Matrix I I ℂ) (z : I → Fin c → ℂ), Sparse183 blk tag T ∧
      hit187 blk nxt A B tag (Glue.U x) (Glue.V x) pt p q toG g m.D T z) := by
  classical
  obtain ⟨m,k,l,f,L,Y,T,Z,u,v,sz,ht,hf,zero,matchOff,pivot,ly,sp,nz,z0,dist,full⟩ := h
  obtain ⟨fits,W,inv,off⟩ := inverse_away d g L matchOff pivot cross
  obtain ⟨P,lp,vals⟩ := add_rows g L W inv off f hf
  let Y' : Model s k := ⟨L,W,Y,fits,inv,ly⟩
  have good := Glue.generic_short blk nxt A B tag pt p q toG Y'.Dv g
    (move183 T Y) Z T Y'.valid (Sum.elim u v) dist full
  rw [Nat.card_eq_fintype_card] at ht
  refine good.mono (fun x hx => ?_)
  let D : I → Aux m k := fun i => (P i,Y i)
  let ψ := LinearMap.snd ℂ (Fin m → ℂ) (Fin k → ℂ)
  obtain ⟨φ,z,hit⟩ := reduce193 blk nxt A B tag (Glue.U x) (Glue.V x) pt p q toG g D
    ψ T Z sz ht sp nz (enough_rows g P Y f hf vals zero) z0 hx
  exact ⟨⟨L,W,Matrix.of (φ ∘ D),fits,inv,mapped_zero L P Y lp ly φ⟩,T,z,sp,hit⟩

theorem all_patches [Fintype K] (ha : 0<a) (cnt : Fintype.card I=r)
    (count : ∀ u, b+(both d u).card ≤ (zone blk nxt u).card)
    (cross : ∀ h, d.src h ≠ w.target h)
    (h : ∀ g, Patch d g b c) : GridSpan a b c r := by
  have all := Often.all (fun g => lift_patch d g cross (h g))
  obtain ⟨x,hx,hy⟩ := ((Glue.distinct blk tag).both all).get
  exact grid s ha cnt (Glue.U x) (Glue.V x) hx (fun u => adjacent d u (count u)) hy

#print axioms enough_rows
#print axioms lift_patch
#print axioms all_patches
end
end RectangularH3.U2Jan.Interpolate

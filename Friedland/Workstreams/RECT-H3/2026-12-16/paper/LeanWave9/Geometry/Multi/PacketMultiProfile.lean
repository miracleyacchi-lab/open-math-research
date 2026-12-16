import PacketBinUniform

/-!
# One interpolation profile on both sides of the third-axis threshold

For e>m and n≤k, keep m third coordinates in each column, not the
first km scalar addresses. Flatten with stride e after this restriction.
This avoids a second interpolation proof for the long tail.
-/
namespace RectangularH3.Packet.Multi
open Matrix Bin

noncomputable section
variable {m k e n N q : ℕ}

def stride (hq : q≤e) : Fin (k*q) ↪ Fin (k*e) :=
  ⟨fun i => finProdFinEquiv (i.divNat,Fin.castLE hq i.modNat),by
    intro i j he
    have hu := finProdFinEquiv.injective he
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (Prod.mk.inj hu).1 (Fin.ext (congrArg (fun x : Fin e => x.val) (Prod.mk.inj hu).2))⟩

theorem stride_left (hq : q≤e) (i : Fin (k*q)) :
    (stride hq i).divNat = i.divNat :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i.divNat,Fin.castLE hq i.modNat))

theorem stride_right (hq : q≤e) (i : Fin (k*q)) :
    (stride hq i).modNat = Fin.castLE hq i.modNat :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i.divNat,Fin.castLE hq i.modNat))

structure Profile (m n k e N : ℕ) where
  B : ℕ
  le : B ≤ n
  L : Bin.Layout m B
  t : Fin m → ℂ
  inj : Function.Injective t
  M : Markers t
  Y : Fin m → Fin k → ℂ
  Z : Fin m → Fin e → ℂ
  idx : Fin N ↪ Fin (k*e)
  rank : Function.Injective (Matrix.of (fun (r : Fin B × Fin m) (j : Fin N) =>
    test L M r.1 r.2 (fun l => Y l (idx j).divNat) * Z r.2 (idx j).modNat)).mulVec

theorem profile (hm : 0<m) (hk : 0<k) (he : 0<e) (hn : 0<n)
    (hcap : k+(n-1)≤m) (hs : e≤m ∨ n≤k) :
    Nonempty (Profile m n k e (min (n*m) (k*e))) := by
  let q := min e m
  have hq : 0<q := lt_min he hm
  have hqm : q≤m := min_le_right _ _
  have hqe : q≤e := min_le_left _ _
  have heq : min (n*m) (k*e) = min (n*m) (k*q) := by
    unfold q
    rcases hs with h|h
    · rw [min_eq_left h]
    rcases le_total e m with h₁|h₁
    · rw [min_eq_left h₁]
    rw [min_eq_right h₁]
    have := Nat.mul_le_mul_right m h
    have := Nat.mul_le_mul_left k h₁
    omega
  rw [heq]
  let S := min (n*m) (k*q)
  obtain ⟨d,hd,hdn,hlo,hhi⟩ := trim hm hq hk hn
  obtain ⟨w,hw,hws,hfit⟩ := widths hq hd hlo
  obtain ⟨L,_,hl⟩ := Bin.pack ⟨0,hd⟩ w hw (show ∑ j, w j ≤ m by omega)
  have hN : S≤k*q := min_le_right _ _
  have hw' : fits L S q := by
    intro j l h
    rw [hl]
    exact hfit j _ (l.isLt.trans_le hN) h
  obtain ⟨t,z,M,Y,ht,_,hi⟩ := lift_local L hq hqm hhi hw'
  let v : Fin S ↪ Fin (k*q) := ⟨Fin.castLE hN,fun _ _ h => Fin.ext (congrArg (fun x : Fin (k*q) => x.val) h)⟩
  let ρ := v.trans (stride hqe)
  refine ⟨⟨d,hdn,L,t,ht,M,fun l p => Y p.val l,fun i j => z i ^ j.val,ρ,?_⟩⟩
  have hr (l : Fin S) : ρ l = stride hqe (v l) := rfl
  simp_rw [hr,stride_left,stride_right]
  exact hi

end
#print axioms profile
end RectangularH3.Packet.Multi

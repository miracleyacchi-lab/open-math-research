import SplitAddress153
import PacketReceiver
import Mathlib.Data.Fintype.EquivFin

namespace RectangularH3.SmallWide.Split158
open RectangularH3.Packet RectangularH3.SmallWide.Split153

/-- The order used by the computational finite-seat roster: consecutive
owner intervals, never the arbitrary choice of a cardinal equivalence. -/
noncomputable def intervalRoster {a r : ℕ} (M P : Fin a → ℕ)
    (hend : ∀ i, P i+M i≤r)
    (hdisj : ∀ i j,i<j → P i+M i≤P j)
    (htot : ∑ i,M i=r) : (Σ i,Fin (M i)) ≃ Fin r := by
  let flat (i : Σ i,Fin (M i)) : Fin r := ⟨P i.1+i.2.val,by
    have := i.2.isLt
    have := hend i.1
    omega⟩
  refine Equiv.ofBijective flat ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    have hval : P i+u.val=P j+v.val := congrArg Fin.val h
    have hx := u.isLt
    have hy := v.isLt
    rcases lt_trichotomy i j with hij|rfl|hji
    · have := hdisj i j hij
      omega
    · exact congrArg (Sigma.mk i) (Fin.ext (by omega))
    · have := hdisj j i hji
      omega
  · rw [Fintype.card_sigma,Fintype.card_fin]
    simpa only [Fintype.card_fin] using htot

@[simp] theorem intervalRoster_val {a r : ℕ} (M P : Fin a → ℕ)
    (hend : ∀ i, P i+M i≤r) (hdisj : ∀ i j,i<j → P i+M i≤P j)
    (htot : ∑ i,M i=r) (i : Fin a) (l : Fin (M i)) :
    (intervalRoster M P hend hdisj htot ⟨i,l⟩).val = P i+l.val := rfl

private theorem sigma_fin_ext {a : ℕ} {M : Fin a → ℕ}
    {u v : Σ i,Fin (M i)} (h : u.1=v.1) (hv : u.2.val=v.2.val) : u=v := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  dsimp at h hv
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hv)

/-- Every owner has a core+tail packet and an optional separate plain packet.
Only the global roster assigns physical labels. -/
def withSplitAddress {a r : ℕ} {M : Fin a → ℕ}
    (R : (Σ i,Fin (M i)) ≃ Fin r)
    (w q : Fin a → ℕ) (paint : ∀ i,Fin (M i) → Fin a) : SplitAddress a r := by
  let loc := R.symm
  let packet (u : Fin r) : ℕ :=
    2*(loc u).1.val + if (loc u).2.val < w (loc u).1+q (loc u).1 then 0 else 1
  let width (p : ℕ) : ℕ :=
    if p%2=0 then if h : p/2<a then q ⟨p/2,h⟩ else 0 else 0
  let tail (u : Fin r) : Option ℕ :=
    if w (loc u).1 ≤ (loc u).2.val ∧ (loc u).2.val<w (loc u).1+q (loc u).1
    then some ((loc u).2.val-w (loc u).1+1) else none
  have own (u : Fin r) : packet u/2=(loc u).1.val := by
    unfold packet
    split <;> omega
  have tailCore (u : Fin r) (h : ℕ) (ht : tail u=some h) :
      w (loc u).1 ≤ (loc u).2.val ∧
      (loc u).2.val<w (loc u).1+q (loc u).1 ∧
      h=(loc u).2.val-w (loc u).1+1 := by
    dsimp [tail] at ht
    split at ht
    · rename_i hh
      exact ⟨hh.1,hh.2,(Option.some.inj ht).symm⟩
    · contradiction
  refine ⟨packet,tail,Fin.val,fun u => axis (paint (loc u).1 (loc u).2),
    width,fun p => width p+1,fun p => Nat.lt_succ_self _,Fin.val_injective,?_,?_⟩
  · intro u h hh
    obtain ⟨hl,hr,hv⟩ := tailCore u h hh
    have he : packet u=2*(loc u).1.val := by simp [packet,hr]
    have hquot : (2*(loc u).1.val)/2=(loc u).1.val := by omega
    have hmod : (2*(loc u).1.val)%2=0 := by omega
    have hs : width (packet u)=q (loc u).1 := by
      simp [width,he,hquot,hmod,(loc u).1.isLt]
    rw [hs]
    omega
  · intro u v h hp hu hv
    have hv0 : (loc u).1=(loc v).1 := Fin.ext (by rw [← own u,← own v,hp])
    obtain ⟨hul,_,hun⟩ := tailCore u h hu
    obtain ⟨hvl,_,hvn⟩ := tailCore v h hv
    have eqW : w (loc u).1=w (loc v).1 := congrArg w hv0
    have he : (loc u).2.val=(loc v).2.val := by omega
    apply R.symm.injective
    exact sigma_fin_ext hv0 he

@[simp] theorem withSplitAddress_order {a r : ℕ} {M : Fin a → ℕ}
    (R : (Σ i,Fin (M i)) ≃ Fin r) (w q) (paint) (u : Fin r) :
    (withSplitAddress R w q paint).order u = u.val := rfl

#print axioms intervalRoster
#print axioms withSplitAddress
end RectangularH3.SmallWide.Split158

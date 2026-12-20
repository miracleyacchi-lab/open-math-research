import G29FullPair1011ProjectedRows

namespace RectangularH3.External.G29.FullPair1011
open RectangularH3.Packet
noncomputable section
set_option maxHeartbeats 1500000

def sideOf (p : Phys) : Fin 2 :=
  ⟨p.2.2.val.val-10,by
    have h := congrArg Fin.val p.2.2.property
    change p.2.2.val.val/2=5 at h
    omega⟩

theorem sideOf_third (p : Phys) : axisOfSide (sideOf p)=p.2.2.val := by
  apply Fin.ext
  have h := congrArg Fin.val p.2.2.property
  change p.2.2.val.val/2=5 at h
  change p.2.2.val.val-10+10=p.2.2.val.val
  omega

def invPhysAxis (s : Fin 2) (n : Nat) : Nat :=
  if s=1 ∧ n<9 then n else n-9

theorem invPhysAxis_apply {s : Fin 2} {n : Nat} (h : keep s n) :
    physAxis s (invPhysAxis s n)=n := by
  have hs := s.isLt
  unfold keep at h
  unfold invPhysAxis
  by_cases hr : s=1 ∧ n<9
  · rw [if_pos hr,physAxis,if_pos hr]
  · rw [if_neg hr,physAxis]
    have hn : ¬ (s=1 ∧ n-9<9) := by
      rintro ⟨hs',hn⟩
      have hv : s.val=1 := congrArg Fin.val hs'
      omega
    rw [if_neg hn]
    have hs' : s.val=0 ∨ s.val=1 := by omega
    have h₀ : 9≤n := by
      by_contra! hn'
      have he : s = 1 := Fin.ext (by omega)
      exact hr ⟨he,hn'⟩
    omega

theorem inverse_bound {s : Fin 2} {n d : Nat} (hd : 18≤d) (hn : n<d) :
    invPhysAxis s n<d-9 := by
  unfold invPhysAxis
  split <;> omega

theorem physicalOf_surj_keep (p : Phys) (hx : keep (sideOf p) p.1.val)
    (hy : keep (sideOf p) p.2.1.val) :
    ∃ q : Retained, physicalOf q=p := by
  let s := sideOf p
  let u := invPhysAxis s p.1.val
  let v := invPhysAxis s p.2.1.val
  have hu : u<16 := inverse_bound (by decide : 18≤25) p.1.isLt
  have hv : v<38 := inverse_bound (by decide : 18≤47) p.2.1.isLt
  let c : Fin 608 := ⟨u*38+v,by omega⟩
  obtain ⟨q,hq,hc⟩ : ∃ q : Retained, keySide q=s ∧ keyCell q=c.val := by
    by_cases h : c.val=missingLocal s
    · exact ⟨.inr s,rfl,h.symm⟩
    · obtain ⟨i,hi⟩ := skipCell_exists s c h
      exact ⟨.inl (s,i),rfl,hi⟩
  have hc₁ : c.val/38=u := by dsimp [c]; omega
  have hc₂ : c.val%38=v := by dsimp [c]; omega
  refine ⟨q, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · apply Fin.ext
    change physAxis (keySide q) (keyCell q/38)=p.1.val
    rw [hq,hc,hc₁]
    exact invPhysAxis_apply hx
  · apply Fin.ext
    change physAxis (keySide q) (keyCell q%38)=p.2.1.val
    rw [hq,hc,hc₂]
    exact invPhysAxis_apply hy
  · apply Subtype.ext
    change axisOfSide (keySide q)=p.2.2.val
    rw [hq]
    exact sideOf_third p

#print axioms physicalOf_surj_keep
end
end RectangularH3.External.G29.FullPair1011

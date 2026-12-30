import Repeat

open RectangularH3 RectangularH3.Gale RectangularH3.Nodal
namespace FACombo
noncomputable section
variable {a b r r' n n' k d : ℕ}

/-- Preserve the very same owner arms and row relations when the
radial-mark list is extended.  Extra actual radial conditions are ignored. -/
theorem partMonoR2039 (h : r≤r') (p : Part a b r n k) : Part a b r' n k := by
  classical
  obtain ⟨e,G,x,y,good⟩ := p
  let i : Fin r ↪ Fin r' := Fin.castLEEmb h
  let X : Fin r' → Fin a → ℂ := Function.extend i x (fun _ => 0)
  let Y : Fin r' → Fin b → ℂ := Function.extend i y (fun _ => 0)
  have hx (u : Fin r) : X (i u) = x u := i.injective.extend_apply _ _ _
  have hy (u : Fin r) : Y (i u) = y u := i.injective.extend_apply _ _ _
  have he (u : Fin n) : (e.trans i) u = i (e u) := rfl
  refine ⟨e.trans i,G,X,Y,?_⟩
  intro F hF hs
  apply good F ?_ hs
  intro t
  obtain ⟨rad,armA,armB⟩ := hF t
  refine ⟨?_,?_,?_⟩
  · intro u
    simpa only [hx,hy] using rad (i u)
  · intro j
    simpa only [he,hy] using armA j
  · intro j
    simpa only [he,hx] using armB j

/-- Delete owner columns with exactly the previously checked genuine
Gale subset lemma.  No independence of new geometry is assumed. -/
theorem partMonoN2039 (h : n'≤n) (p : Part a b r n k) : Part a b r n' k := by
  obtain ⟨e,G,x,y,good⟩ := p
  let f : Fin n' ↪ Fin n := Fin.castLEEmb h
  exact ⟨f.trans e,fun j t => G j (f t),x,y,gale_subset2258 good f⟩

/-- Add actual unused owner labels paired with independent identity
rows.  Their forms are forced zero, so no new geometric assumption is used. -/
theorem partPadOwners2039 (h : n+d≤r) (p : Part a b r n k) :
    Part a b r (n+d) (k+d) := by
  classical
  obtain ⟨e,G,x,y,good⟩ := p
  let base : Fin n ↪ Fin r := Fin.castLEEmb (by omega)
  obtain ⟨X,Y,old⟩ := move_gale_witness2258 e base good
  let es : Fin n ⊕ Fin d ↪ Fin r := finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let H : (Fin k ⊕ Fin d) → (Fin n ⊕ Fin d) → ℂ :=
    fun u v => match u,v with
      | .inl i,.inl t => G i t
      | .inr i,.inr t => if i=t then 1 else 0
      | _,_ => 0
  have he (u : Fin n) : es (.inl u) = base u := rfl
  have now : GaleDirect es H X Y := by
    intro F hf hr t
    rcases t with t|t
    · have ann (u : Fin n) : Ann X Y (base u) (F (.inl u)) := by
        simpa only [he] using hf (.inl u)
      have rel (i : Fin k) (j : Fin b) (u : Fin a) :
          (∑ t : Fin n, G i t * F (.inl t) j u) = 0 := by
        simpa [H,Fintype.sum_sum_type] using hr (.inl i) j u
      exact old (fun t => F (.inl t)) ann rel t
    · funext j u
      have er := hr (.inr t) j u
      simpa [H,Fintype.sum_sum_type,Finset.sum_ite_eq] using er
  let f : Fin (n+d) ↪ Fin n ⊕ Fin d := finSumFinEquiv.symm.toEmbedding
  let g : Fin (k+d) ≃ Fin k ⊕ Fin d := finSumFinEquiv.symm
  have small := gale_subset2258 now f
  refine ⟨f.trans es,fun i t => H (g i) (f t),X,Y,?_⟩
  intro F hf hr
  apply small F hf
  intro z j u
  simpa only [Equiv.apply_symm_apply] using hr (g.symm z) j u

/-- Unified dominance: keep a smaller genuine q, increase k by
identity rows, and enlarge the actual radial mark set. -/
theorem partDominates2039 {q q' k k' : ℕ} (hr : r≤r') (hq : q'≤q) (hk : k≤k')
    (room : q'+k'≤r') (p : Part a b r (q+k) k) : Part a b r' (q'+k') k' := by
  have x := partMonoR2039 hr p
  have y : Part a b r' (q'+k) k := partMonoN2039 (by omega) x
  have z := partPadOwners2039 (d:=k'-k) (show (q'+k)+(k'-k)≤r' by omega) y
  have e1 : (q'+k)+(k'-k)=q'+k' := by omega
  have e2 : k+(k'-k)=k' := by omega
  rwa [e1,e2] at z

#print axioms partMonoR2039
#print axioms partMonoN2039
#print axioms partPadOwners2039
#print axioms partDominates2039
end
end FACombo

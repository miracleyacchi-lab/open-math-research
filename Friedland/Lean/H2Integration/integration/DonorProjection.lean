import BlockKernel
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments ActualPathBlocks CanonicalMatrix Module LinearMap FourierMatching
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {s : I → ℕ} {l : K → ℕ} {t : ℕ} {a : K} {i : I}

def place (ha : l a=t) (hi : s i=t+1) (u : In t (t+1)) : Output l × Input s :=
  (⟨a,⟨u.1.val,by omega⟩⟩,⟨i,⟨u.2.val,by omega⟩⟩)

def emitDonor (ha : l a=t) (hi : s i=t+1) (x : ℂ) : Output l × Input s → ℂ :=
  ∑ u : In t (t+1),Pi.single (place ha hi u) ((gapOne t x).val u)

theorem emit_apply (ha : l a=t) (hi : s i=t+1) (x : ℂ)
    (A : Matrix (Input l × Output s) (Output l × Input s) ℂ) (q : Input l × Output s) :
    (A *ᵥ emitDonor ha hi x) q =
    ∑ u : In t (t+1), A q (place ha hi u) * (gapOne t x).val u := by
  simp only [Matrix.mulVec,dotProduct,emitDonor,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  exact dotProduct_single _ _ _

theorem emit_ker (ha : l a=t) (hi : s i=t+1) (x : ℂ) :
    emitDonor ha hi x ∈ ker (pathBase l s).mulVecLin := by
  rw [mem_ker]
  funext q
  change (pathBase l s *ᵥ emitDonor ha hi x) q=0
  rw [emit_apply]
  rcases q with ⟨⟨b,y⟩,⟨j,z⟩⟩
  by_cases hb : b=a
  · subst b
    by_cases hj : j=i
    · subst j
      let r : Out t (t+1) := (⟨y.val,by omega⟩,⟨z.val,by omega⟩)
      have hz : pair t (t+1) *ᵥ (gapOne t x).val = 0 := (gapOne t x).property
      refine Eq.trans ?_ (congrFun hz r)
      simp only [Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro p _
      apply congrArg (fun z : ℂ => z * (gapOne t x).val p)
      simp [pathBase,place,selector,low,high,CanonicalMatrix.pair,Fin.ext_iff,r]
      split_ifs <;> first | ring1 | (exfalso;omega)
    · exact Finset.sum_eq_zero fun p _ => by
        simp [pathBase,place,selector,low,high,hj]
  · exact Finset.sum_eq_zero fun p _ => by
      simp [pathBase,place,selector,low,high,Ne.symm hb]

def changeMatrix (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) :=
  endpointCorrection (signedColumns l t C) (s:=s) (fun m n r => V m n r.val) t

theorem actual_anti (ha : l a=t) (hi : s i=t+1) (x : ℂ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ)
    (b : K) (j : I) (d : ℕ) (hl : d<l b) (hv : ∀ u,s j<u → V i j u=0) :
    readDiag (l b) (s j) d (outBlock l s b j
      (changeMatrix l s t C V *ᵥ emitDonor ha hi x)) = anti d (C a b) (V i j) * x := by
  refine Eq.trans ?_ (projected_delta hl t (C a b) (V i j) hv x)
  apply congrArg (readDiag (l b) (s j) d)
  funext q
  change (changeMatrix l s t C V *ᵥ emitDonor ha hi x) (⟨b,q.1⟩,⟨j,q.2⟩) = _
  rw [emit_apply]
  exact donor_action t a i ha hi C V b j x q
#print axioms emit_ker
#print axioms actual_anti
end
end ResearchVerification.Friedland.RectH2.Chain

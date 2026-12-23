import EvenDivisorTailJoin1442
import EvenDivisorPrefixGuard1442
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

def normalRawMerge1442 {m N l B:ℕ} :
    NormalRaw1442 m l B ⊕ NormalRaw1442 N l B → NormalRaw1442 (m+N) l B
  | .inl (.inl (i,a))=>.inl (Fin.castAdd N i,a)
  | .inl (.inr (i,a))=>.inr (Fin.castAdd N i,a)
  | .inr (.inl (i,a))=>.inl (Fin.natAdd m i,a)
  | .inr (.inr (i,a))=>.inr (Fin.natAdd m i,a)

def normalRawSplit1442 {m N l B:ℕ} :
    NormalRaw1442 (m+N) l B ↪ NormalRaw1442 m l B ⊕ NormalRaw1442 N l B where
  toFun
  | .inl (i,a) => Fin.addCases (fun v:Fin m=>.inl (.inl (v,a)))
      (fun v:Fin N=>.inr (.inl (v,a))) i
  | .inr (i,a) => Fin.addCases (fun v:Fin m=>.inl (.inr (v,a)))
      (fun v:Fin N=>.inr (.inr (v,a))) i
  inj' := by
    have h (x:NormalRaw1442 (m+N) l B) :
        normalRawMerge1442 (match x with
          | .inl (i,a)=>Fin.addCases (fun v:Fin m=>.inl (.inl (v,a))) (fun v:Fin N=>.inr (.inl (v,a))) i
          | .inr (i,a)=>Fin.addCases (fun v:Fin m=>.inl (.inr (v,a))) (fun v:Fin N=>.inr (.inr (v,a))) i)=x := by
      cases x with
      | inl x =>
        rcases x with ⟨i,a⟩
        refine Fin.addCases ?_ ?_ i <;> intro v <;> simp [normalRawMerge1442]
      | inr x =>
        rcases x with ⟨i,a⟩
        refine Fin.addCases ?_ ?_ i <;> intro v <;> simp [normalRawMerge1442]
    intro x y hxy
    exact (h x).symm.trans ((congrArg normalRawMerge1442 hxy).trans (h y))

theorem normalRawSplit_z1442 {m N l B:ℕ}
    (p0:NormalRaw1442 m l B→ℂ) (p:NormalRaw1442 N l B→ℂ)
    (j:ℕ) (hj:j≤N) (i:Fin (m+j)) :
    normalRawZ1442 (Sum.elim p0 p ∘ normalRawSplit1442) (Fin.castLE (by omega : m+j≤m+N) i)=
      tailJoin1442 (normalRawZ1442 p0) (normalRawZ1442 p) j i := by
  refine Fin.addCases ?_ ?_ i
  · intro v
    rw [tailJoin_left1442 _ _ _ hj]
    funext a
    have hh:Fin.castLE (by omega : m+j≤m+N) (Fin.castAdd j v)=Fin.castAdd N v:=Fin.ext rfl
    rw [hh]
    change Sum.elim p0 p (Fin.addCases
      (fun w:Fin m=>Sum.inl (Sum.inl (w,a)))
      (fun w:Fin N=>Sum.inr (Sum.inl (w,a))) (Fin.castAdd N v))=_
    rw [Fin.addCases_left]
    rfl
  · intro v
    rw [tailJoin_right1442 _ _ _ hj]
    funext a
    have hh:Fin.castLE (by omega : m+j≤m+N) (Fin.natAdd m v)=Fin.natAdd m (Fin.castLE hj v):=Fin.ext rfl
    rw [hh]
    change Sum.elim p0 p (Fin.addCases
      (fun w:Fin m=>Sum.inl (Sum.inl (w,a)))
      (fun w:Fin N=>Sum.inr (Sum.inl (w,a))) (Fin.natAdd m (Fin.castLE hj v)))=_
    rw [Fin.addCases_right]
    rfl

theorem normalRawSplit_y1442 {m N l B:ℕ}
    (p0:NormalRaw1442 m l B→ℂ) (p:NormalRaw1442 N l B→ℂ)
    (j:ℕ) (hj:j≤N) (i:Fin (m+j)) :
    normalRawY1442 (Sum.elim p0 p ∘ normalRawSplit1442) (Fin.castLE (by omega : m+j≤m+N) i)=
      tailJoin1442 (normalRawY1442 p0) (normalRawY1442 p) j i := by
  refine Fin.addCases ?_ ?_ i
  · intro v
    rw [tailJoin_left1442 _ _ _ hj]
    funext a
    have hh:Fin.castLE (by omega : m+j≤m+N) (Fin.castAdd j v)=Fin.castAdd N v:=Fin.ext rfl
    rw [hh]
    change Sum.elim p0 p (Fin.addCases
      (fun w:Fin m=>Sum.inl (Sum.inr (w,a)))
      (fun w:Fin N=>Sum.inr (Sum.inr (w,a))) (Fin.castAdd N v))=_
    rw [Fin.addCases_left]
    rfl
  · intro v
    rw [tailJoin_right1442 _ _ _ hj]
    funext a
    have hh:Fin.castLE (by omega : m+j≤m+N) (Fin.natAdd m v)=Fin.natAdd m (Fin.castLE hj v):=Fin.ext rfl
    rw [hh]
    change Sum.elim p0 p (Fin.addCases
      (fun w:Fin m=>Sum.inl (Sum.inr (w,a)))
      (fun w:Fin N=>Sum.inr (Sum.inr (w,a))) (Fin.natAdd m (Fin.castLE hj v)))=_
    rw [Fin.addCases_right]
    rfl

/-- Generic marked prefix before constructing its residual solution
space; generic ordinary extras after that space is fixed. All
third-factor GP and normal-span conditions are on the same raw. -/
theorem generic_fixed_prefix_guard1442 {m N l B k:ℕ} (hb:k<B) :
    Generic (fun z:PCoords1302 B k→ℂ=>
      Generic (fun p0:NormalRaw1442 m l B→ℂ=>
        Generic (fun p:NormalRaw1442 N l B→ℂ=>∀ j≤N,
          (∀ T:Finset (Fin (m+j)),T.card=(k+1)/2→∀ θ:Fin k→ℂ,
            (∀ i∈T,
              dotProduct θ (evenPencilBlock1442 (rawP1302 z) 0*ᵥtailJoin1442 (normalRawY1442 p0) (normalRawY1442 p) j i)=0 ∧
              dotProduct θ (evenPencilBlock1442 (rawP1302 z) 1*ᵥtailJoin1442 (normalRawY1442 p0) (normalRawY1442 p) j i)=0)→θ=0) ∧
          (∀ T:Finset (Fin (m+j)),T.card≤l→
            LinearIndependent ℂ (fun i:T=>tailJoin1442 (normalRawZ1442 p0) (normalRawZ1442 p) j i.val))))) := by
  apply (generic_prefix_guard1442 (m:=m) (N:=N) (l:=l) hb).mono
  intro z hz
  apply generic_fibre1442
  apply (generic_rename_pull1442 normalRawSplit1442 hz).mono
  intro p hp j hj
  have h:=hp ⟨j,by omega⟩
  have hη:Sum.elim (p∘Sum.inl) (p∘Sum.inr)=p:=by funext i;cases i <;> rfl
  constructor
  · intro T hT θ ht
    apply h.1 T hT θ
    intro i hi
    have hy:=normalRawSplit_y1442 (p∘Sum.inl) (p∘Sum.inr) j hj i
    rw [hη] at hy
    simpa only [hy] using ht i hi
  · intro T hT
    have hh:=h.2 T hT
    have he : (fun i:T=>normalRawZ1442 (p∘normalRawSplit1442)
      (Fin.castLE (by omega : m+j≤m+N) i.val))=
        fun i:T=>tailJoin1442 (normalRawZ1442 (p∘Sum.inl)) (normalRawZ1442 (p∘Sum.inr)) j i.val:=by
      funext i
      have hq:=normalRawSplit_z1442 (p∘Sum.inl) (p∘Sum.inr) j hj i.val
      rwa [hη] at hq
    rwa [he] at hh

#print axioms generic_fixed_prefix_guard1442
end
end RectangularH3.EvenDivisor

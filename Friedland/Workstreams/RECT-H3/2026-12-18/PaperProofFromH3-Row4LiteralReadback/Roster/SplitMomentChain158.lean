import SplitMomentStep158

namespace RectangularH3.SmallWide.Split158
open Matrix Module Submodule RectangularH3.SmallWide.SplitReverse153
open scoped BigOperators
noncomputable section

/-- Full reverse traversal of physical owners with a fixed receiver quotient.
The given coefficient lists refer only to the fixed literal moment kernel
for each predecessor. Every selected physical owner realizes that exact
projected kernel, and each seat sees the sum of all prescribed increments. -/
theorem reverse_moment_chain
    {F : Type*} [Field F] [Infinite F] {m k : ℕ} {G : Type*} [Fintype G]
    (width : ℕ → ℕ) {J : ℕ → G → Type*} [∀ i g,Fintype (J i g)]
    (B : Matrix (Fin k) (Fin m) F) (H₀ : Matrix (Fin m) (Fin (width 0)) F)
    (hH₀ : Function.Injective H₀.mulVec) (hBH₀ : Function.Surjective (B*H₀).mulVec)
    (S₀ : G → Submodule F (Fin k→F))
    (x : ∀ i,Fin (width (i+1)) → F) (hx : ∀ i,Function.Injective (x i))
    (hsrc : ∀ i,m-width i≤width (i+1)) (hdim : ∀ i,width (i+1)≤m)
    (hrcv : ∀ i,k≤width (i+1))
    (C : ∀ i g,Matrix (Fin (width (i+1))) (J i g) F)
    (hC : ∀ i g,Function.Injective (C i g).mulVec)
    (n : ℕ)
    (cap : ∀ i<n,∀ g,(finrank F (S₀ g)+∑ j ∈ Finset.range (i+1), Fintype.card (J j g))≤k) :
    ∃ Y : ∀ i,Matrix (Fin m) (Fin (width i)) F, ∃ S : ℕ → G → Submodule F (Fin k→F),
      Y 0=H₀ ∧ S 0=S₀ ∧
      (∀ i≤n,Function.Injective (Y i).mulVec ∧ Function.Surjective (B*Y i).mulVec) ∧
      (∀ i<n,∃ A : Matrix (Fin (m-width i)) (Fin m) F,
        Function.Surjective A.mulVec ∧ A*Y i=0 ∧ A*Y (i+1)=momentSeed (x i)) ∧
      (∀ i<n,∀ g,S (i+1) g=S i g ⊔ ((B*Y (i+1))*C i g).mulVecLin.range) ∧
      ∀ i≤n,∀ g,finrank F (S i g)=finrank F (S₀ g)+∑ j ∈ Finset.range i,Fintype.card (J j g) := by
  exact reverse_owner_chain (I:=fun i => Fin (width i)) (T:=fun i => Fin (m-width i)) B H₀ hH₀ hBH₀ S₀
    (fun i => momentSeed (k:=m-width i) (x i)) (fun i => momentSeed_onto _ (hx i) (hsrc i))
    (fun i => by simpa using hdim i)
    (fun i => momentSeed (x i)) (fun i => momentSeed_onto _ (hx i) (hrcv i))
    C hC
    (fun _ H hH => quotient_of_raw_owner H hH)
    n (fun i hi g => by simpa using cap i hi g)

#print axioms reverse_moment_chain
end
end RectangularH3.SmallWide.Split158

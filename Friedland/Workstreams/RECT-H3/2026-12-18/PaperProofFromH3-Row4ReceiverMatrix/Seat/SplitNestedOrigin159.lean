import SplitReadback158

namespace RectangularH3.SmallWide.Split159
open RectangularH3.Packet RectangularH3.EarlyTransport46 Centered.AmbientCharge
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open Matrix MvPolynomial
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] {m k d h n b : ℕ}

/-- The literal full raw middle row, before applying any recipient quotient. -/
def nestedPhysical (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin b) R) (H : Matrix (Fin b) (Fin k) R)
    (core : Fin m → Bool) (earlier : Fin h → Fin m)
    (T : Fin h ⊕ Fin n ≃ Fin d) (want : Fin n → R) : Fin b → R :=
  vecMul (nestedDonor E (Y*H) earlier T want) (coreRows Y core)

theorem map_nestedPhysical (φ : R →+* S) (E : Fin k ⊕ Fin d ≃ Fin m)
    (Y : Matrix (Fin m) (Fin b) R) (H : Matrix (Fin b) (Fin k) R)
    (core : Fin m → Bool) (earlier : Fin h → Fin m)
    (T : Fin h ⊕ Fin n ≃ Fin d) (want : Fin n → R) :
    φ ∘ nestedPhysical E Y H core earlier T want =
      nestedPhysical E (Y.map φ) (H.map φ) core earlier T (φ ∘ want) := by
  rw [nestedPhysical,map_vecMul_cleared,map_nestedDonor,map_coreRows,Matrix.map_mul]
  rfl

variable {a c r : ℕ} {M : Fin a → ℕ} {V : Type*}

/-- Read a computed nested polynomial row as the actual raw middle and
third factors, before projection, in the one common split family. -/
theorem origin_of_polynomial_nested {h0 t : ℕ} (roster : (Σ g,Fin (M g)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (D : SplitAddress a r)
    (y : Fin r → Fin b → MvPolynomial V ℂ) (z : Fin r → Fin c → MvPolynomial V ℂ)
    (p : V → ℂ) (i : Fin a) (v : Fin (M i))
    (Hp : Matrix (Fin b) (Fin (b-M (next i))) (MvPolynomial V ℂ))
    (hH : QuotientSplit
      (labels (fun j l => eval p (y j l)) (lab roster (next i))) (Hp.map (eval p)))
    (E : Fin (b-M (next i)) ⊕ Fin d ≃ Fin (M i))
    (earlier : Fin h0 → Fin (M i)) (T : Fin h0 ⊕ Fin t ≃ Fin d) (want : Fin t → MvPolynomial V ℂ)
    (h : ℕ) (hi : D.tail (lab roster i v)=some h)
    (cover : ∀ l n U, tailRoleFrom roster D i v l=.tail n U → n<h → ∃ p, earlier p=l) :
    box (D.ink (lab roster i v))
      (fun l => eval p (nestedPhysical E (labelRows y (lab roster i)) Hp
        (fun a => isCore (tailRoleFrom roster D i v a)) earlier T want l))
      (fun l => eval p (z (lab roster i v) l)) ∈
      sameRaw roster next D (fun j l => eval p (y j l)) (fun j l => eval p (z j l)) := by
  let y₀ : ListOf r b := fun j l => eval p (y j l)
  let z₀ : ListOf r c := fun j l => eval p (z j l)
  let core := fun a => isCore (tailRoleFrom roster D i v a)
  obtain ⟨Y,hY,hp⟩ := literal_nested_core roster next D y₀ z₀ i v (Hp.map (eval p))
    hH E earlier T (eval p ∘ want) h hi cover (1 : Matrix (Fin b) (Fin b) ℂ)
  rw [Matrix.vecMul_one,projectedNested,Matrix.mul_one] at hp
  have hrow : (fun l => eval p (nestedPhysical E (labelRows y (lab roster i)) Hp core earlier T want l)) = Y := by
    rw [hp]
    change eval p ∘ nestedPhysical E (labelRows y (lab roster i)) Hp core earlier T want = _
    rw [map_nestedPhysical]
    rfl
  change box (D.ink (lab roster i v))
    (fun l => eval p (nestedPhysical E (labelRows y (lab roster i)) Hp core earlier T want l))
    (z₀ (lab roster i v)) ∈ sameRaw roster next D y₀ z₀
  rw [hrow]
  exact hY

#print axioms origin_of_polynomial_nested
end
end RectangularH3.SmallWide.Split159

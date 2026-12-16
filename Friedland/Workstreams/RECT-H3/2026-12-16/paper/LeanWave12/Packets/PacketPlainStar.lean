import PacketPlainNearest
import PacketReceiverPatterns

namespace RectangularH3.Packet
open Matrix
noncomputable section
variable {a b c m r s D p : ℕ}

theorem plainStep_le (i j : Fin (p+2)) (h : j ≠ i) :
    VariableReceiver.plainStep i ≤ j := by
  by_cases hi : i.val=0
  · have hd : j.val ≠ i.val := fun hz => h (Fin.ext hz)
    change (VariableReceiver.plainStep i).val ≤ j.val
    simp [VariableReceiver.plainStep,hi]
    omega
  · simp [VariableReceiver.plainStep,hi]

/-- Every edge in the selected plain-star derivative pattern is now an
actual leading tangent row for arbitrary varying packet size. -/
theorem plain_star
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (d : Fin r → ℂ) (h : Fin r → ℕ) (E : ListOf r a)
    (hh : Function.Injective h) (j : Fin m → Fin r) (hj : Function.Injective j)
    (u : Fin s → Fin r) (A : Matrix (Fin b) (Fin (b-s)) ℂ)
    (hA : Spark (labels y j * A)) (hq : QuotientSplit (labels y u) A)
    (hD : 0<D) (hsum : b-s+D=m)
    (cat : Fin (p+2) ↪ Fin m) (g : Coords a)
    (howner : ∀ l i, x (j l)=x (j (cat i)))
    (hfull : ∀ l i, f (j l)=f (j (cat i)))
    (hu : ∀ l i, x (u l)=f (j (cat i)))
    (hcluster : ∀ i k, d (j (cat i)) = d (j (cat k)))
    (hsame : ∀ l i, d (j l)=d (j (cat i)) → l ∈ Set.range cat)
    (horder : StrictMono (fun i => h (j (cat i))))
    (hdir : ∀ i, E (j (cat i))=g) (i : Fin (p+2)) :
    box g (y (j (cat (VariableReceiver.plainStep i)))) (z (j (cat i))) ∈
      coreSpace x y z f d h E := by
  let i₀ := j (cat i)
  let q := cat (VariableReceiver.plainStep i)
  have hineq : j q ≠ i₀ :=
    (hj.comp cat.injective).ne (VariableReceiver.plainStep_ne i)
  have hmin (l : Fin m) (hneq : j l ≠ i₀) (hd : d (j l)=d i₀)
      (hle : h (j l) ≤ h (j q)) : l=q := by
    obtain ⟨l,rfl⟩ := hsame l i hd
    have hl : l≠i := by intro h; subst l; exact hneq rfl
    have hm₁ : l≤VariableReceiver.plainStep i := horder.le_iff_le.mp hle
    have hm₂ := plainStep_le i l hl
    exact congrArg cat (le_antisymm hm₁ hm₂)
  have hab := plain_nearest x y z f d h E hh i₀ j u (fun l => howner l i)
    (fun l => hfull l i) (fun l => hu l i) A hq hA hD hsum q hineq
    (hcluster (VariableReceiver.plainStep i) i) hmin
  simpa [output,i₀,q,hdir] using hab

#print axioms plain_star
end
end RectangularH3.Packet

import ExactG59
namespace RectangularH3.G59
noncomputable section
variable {b c : ℕ}

theorem row_top (S : Submodule ℂ (CornerRow b c → ℂ))
    (hown : ∀ u v, ownStrip u v ∈ S)
    (hstrip : ∀ u v, strip u v ∈ S)
    (ε dt ds : ℂ) (ht : dt ≠ 0) (hs : ds ≠ 0)
    (u₀ u : Fin b → ℂ) (v₀ v : Fin c → ℂ)
    (hr : radial ε dt ds u v ∈ S) (h0 : radial ε 0 0 u₀ v₀ ∈ S)
    (hy : pivotY ε v₀ ∈ S) (hz : pivotZ ε u₀ ∈ S) : S = ⊤ := by
  apply top_unique
  intro T _
  let w := T (.inl (true,true))/(dt*ds)
  let A := w • radial ε dt ds u v +
    (T (.inl (false,false))-w) • radial ε 0 0 u₀ v₀ +
    (T (.inl (true,false))-w*dt) • pivotY (b:=b) ε v₀ +
    (T (.inl (false,true))-w*ds) • pivotZ (c:=c) ε u₀
  have hA : A ∈ S := S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ hr) (S.smul_mem _ h0))
    (S.smul_mem _ hy)) (S.smul_mem _ hz)
  have hc (e f) : A (.inl (e,f)) = T (.inl (e,f)) := by
    cases e <;> cases f <;>
      simp [A,radial,pivotY,pivotZ,addVec, ← mul_assoc, w]
    field_simp
  let D := T-A
  have hh := S.add_mem hA (S.add_mem
    (hown (fun j => D (.inr (.inl (j,false)))) (fun l => D (.inr (.inr (false,l)))))
    (hstrip (fun j => D (.inr (.inl (j,true)))) (fun l => D (.inr (.inr (true,l))))))
  convert hh using 1
  funext q
  rcases q with ⟨e,f⟩ | ⟨j,f⟩ | ⟨e,l⟩
  · simpa [ownStrip,strip] using (hc e f).symm
  · cases f <;> simp [ownStrip,strip,D]
  · cases e <;> simp [ownStrip,strip,D]

#print axioms row_top
end
end RectangularH3.G59

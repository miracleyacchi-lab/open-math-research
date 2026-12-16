import PacketTarget

/-!
# Ordinary lifts of charged coefficients (PACKETS31 §1)

The relation is witnessed in actual tangent rows, without postulating a
choice of complement or using an equality of integer budgets.
-/
namespace RectangularH3.Packet

noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]
variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (s : Fin r → ℂ) (p : Plan J x f s)

def middleBox (v : Coords a) (w : Coords c) : Coords b →ₗ[ℂ] Ambient a b c where
  toFun m := box v m w
  map_add' := by
    intro m n
    funext k
    simp only [box,Pi.add_apply,add_mul,mul_add]
  map_smul' := by
    intro t m
    funext k
    simp only [box,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

def ownerSpan (v : Coords a) : Submodule ℂ (Coords b) :=
  Submodule.span ℂ {m | ∃ i, x i = v ∧ m = y i}

theorem owner_rows (v : Coords a) (w : Coords c) :
    ownerSpan x y v ≤ (tangentRows x y z).comap (middleBox v w) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl,rfl⟩
  exact last_mem x y z i w

/-- A fixed-evaluation kernel vector gives a genuine ordinary relation. -/
theorem kernel_charge (i : Fin r) (u : J → ℂ)
    (hs : ∀ q, u q ≠ 0 → p.eval q = i)
    (hw : (∑ q, u q • y (p.mid q)) ∈ ownerSpan x y (f i)) :
    u ∈ charges x y z f s p := by
  have hh := owner_rows x y z (f i) (z i) hw
  rw [Submodule.mem_comap,map_sum] at hh
  change (∑ q, u q • pivot y z f (p.eval q) (p.mid q)) ∈ tangentRows x y z
  convert hh using 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul]
  by_cases h : u q = 0
  · simp [h]
  rw [hs q h]
  rfl

/-- An exterior ordinary label supplies the individual pivot modulo
the full recipient's own middle span. -/
theorem exterior_row (i j α : Fin r) (hz : z α = z i)
    (hy : y j - y α ∈ ownerSpan x y (f i)) :
    pivot y z f i j ∈ tangentRows x y z := by
  have h := owner_rows x y z (f i) (z i) hy
  rw [Submodule.mem_comap,map_sub] at h
  have hα := first_mem x y z α (f i)
  rw [hz] at hα
  exact (tangentRows x y z).sub_mem_iff_left hα |>.mp h

theorem unit_charge [DecidableEq J] (q : J) (α : Fin r)
    (hz : z α = z (p.eval q))
    (hy : y (p.mid q) - y α ∈ ownerSpan x y (f (p.eval q))) :
    (fun j => if q = j then (1 : ℂ) else 0) ∈ charges x y z f s p := by
  change (∑ j, (if q = j then (1 : ℂ) else 0) •
    pivot y z f (p.eval j) (p.mid j)) ∈ tangentRows x y z
  simpa [ite_smul] using exterior_row x y z f (p.eval q) (p.mid q) α hz hy

/-- Omit the coordinates in D. Kernel lifts on D plus ordinary lifts
of all remaining coordinate vectors span the full coefficient space,
before applying any joint receiving map. -/
theorem coefficient_cover [DecidableEq J] (U : Submodule ℂ (J → ℂ)) (D : Set J)
    (hker : ∀ v : J → ℂ, ∃ u ∈ U, ∀ i ∈ D, u i = v i)
    (hext : ∀ j ∉ D, (fun i => if j = i then (1 : ℂ) else 0) ∈ U) :
    U = ⊤ := by
  classical
  apply top_unique
  intro v _
  obtain ⟨u,hu,he⟩ := hker v
  have hd : (∑ j, (v j - u j) • (fun i => if j = i then (1 : ℂ) else 0)) ∈ U := by
    refine U.sum_mem fun j _ => ?_
    by_cases h : j ∈ D
    · rw [he j h,sub_self,zero_smul]
      exact U.zero_mem
    exact U.smul_mem _ (hext j h)
  have hsub : v-u ∈ U := by
    convert hd using 1
    funext i
    simp [Finset.sum_apply]
  exact (U.sub_mem_iff_left hu).mp hsub

end

#print axioms kernel_charge
#print axioms unit_charge
#print axioms coefficient_cover

end RectangularH3.Packet

import MidMaskRows
import MidMaskFeed

/-! A middle-interval mask in a proper packet, under the full donor
kernel. No replacement kernel of dimension m-p is used. -/
namespace RectangularH3.Packet.Split
open Duo Mask
noncomputable section
variable {a b c d m p r M h t : ℕ}

theorem chosen {L : Layout a r}
    (j : Fin M → Fin r) (u : Fin p → Fin r) (F : Fin m ↪ Fin M)
    (hp : p ≤ b) (hj : Function.Injective (Sum.elim u j))
    (ho : ∀ v l, L.owner (j l) = L.owner (j v))
    (hf : ∀ v l, L.dest (j l) = L.dest (j v))
    (hu : ∀ v l, L.owner (u l) = L.dest (j v))
    (hm : M = (b-p)+d) (hd : d<m)
    (he : ∀ v l, (∃ x, F x = l) ↔ L.center (j l) = L.center (j (F v)))
    (hl : StrictMono (L.level ∘ j ∘ F)) (color : ℕ → Fin a)
    (hc : ∀ l, L.color (j (F l)) = color l.val) (v : Fin m) (k : Fin d) :
    ProductRow L b c (color (min k.val v.val)) (j (F (other hd v k))) (j (F v)) := by
  let S := Finset.univ.image (F ∘ other hd v)
  have hS : S.card=d := by
    simp only [S,Finset.card_image_of_injective _ (F.injective.comp (other_inj hd v)),
      Finset.card_univ,Fintype.card_fin]
  obtain ⟨e,hh⟩ := order_parts S hS hm
  obtain ⟨q,hq⟩ := (hh (F (other hd v k))).mpr (Finset.mem_image.mpr
    ⟨k,Finset.mem_univ _,rfl⟩)
  have hj' := (Sum.elim_injective.mp hj).2.1
  have hsel : ∀ l, j l ≠ j (F v) → L.center (j l) = L.center (j (F v)) →
      L.level (j l) ≤ L.level (j (outPart e q)) → ∃ t', outPart e t'=l := by
    intro l hne hcl hle
    obtain ⟨x,rfl⟩ := (he _ _).mpr hcl
    rw [hq] at hle
    obtain ⟨k',h'⟩ := other_initial hd v k x
      (fun h => hne (congrArg (j ∘ F) h)) (hl.le_iff_le.mp hle)
    exact (hh _).mpr (Finset.mem_image.mpr ⟨k',Finset.mem_univ _,congrArg F h'⟩)
  have hx := Allowed.plain (L:=L) (b:=b) (c:=c) (j (F v)) j u hp hj
    (ho _) (hf _) (hu _) e q
    (by rw [hq]; exact hj'.ne (F.injective.ne (other_ne hd v k)))
    ((he _ _).mp ⟨_,hq.symm⟩) hsel
  have hlt : L.level (j (F v))<L.level (j (F (other hd v k))) ↔ v<other hd v k := hl.lt_iff_lt
  rw [hq,hc,hc] at hx
  by_cases hkv : k.val<v.val
  · have hh' : (other hd v k).val=k.val := if_pos hkv
    rw [if_neg (mt hlt.mp (show ¬v<other hd v k by omega)),hh'] at hx
    rwa [min_eq_left hkv.le]
  rw [if_pos (hlt.mpr (show v<other hd v k by change v.val<(other hd v k).val; simp only [other,if_neg hkv];omega))] at hx
  rwa [min_eq_right (by omega : v.val≤k.val)]

theorem supply {L : Layout a r} (j : Fin M → Fin r) (u : Fin p → Fin r)
    (F : Fin m ↪ Fin M) (hp : p ≤ b) (hj : Function.Injective (Sum.elim u j))
    (ho : ∀ v l, L.owner (j l) = L.owner (j v))
    (hf : ∀ v l, L.dest (j l) = L.dest (j v))
    (hu : ∀ v l, L.owner (u l) = L.dest (j v))
    (hm : M = (b-p) + d) (hd : d<m) (ht : h+t≤d)
    (he : ∀ v l, (∃ x, F x = l) ↔ L.center (j l) = L.center (j (F v)))
    (hl : StrictMono (L.level ∘ j ∘ F)) (g : Bool → Fin a)
    (hc : ∀ l, L.color (j (F l)) = g (redAt h t l.val)) :
    Supply L b c h t d g (j ∘ F) := by
  constructor
  intro v s
  let N := quota h t d v.val s
  let ρ : Fin (N+1) ≃ Option (Fin N) := Fintype.equivOfCardEq (by simp)
  let f : Option (Fin N) → Fin m
    | none => v
    | some i => other hd v (order ht v.val s i)
  have hi : Function.Injective f := by
    rintro (_|i) (_|j) hf'
    · rfl
    · exact absurd hf'.symm (other_ne hd v _)
    · exact absurd hf' (other_ne hd v _)
    exact congrArg some ((order ht v.val s).injective (other_inj hd v hf'))
  refine ⟨⟨f ∘ ρ,hi.comp ρ.injective⟩,fun i => ?_⟩
  change ProductRow L b c (g s) (j (F (f (ρ i)))) (j (F v))
  cases ρ i with
  | none => exact Allowed.ordinary _ _
  | some k =>
    have hx := chosen (c:=c) (L:=L) j u F hp hj ho hf hu hm hd he hl
      (fun l => g (redAt h t l)) hc v (order ht v.val s k)
    have hm' : redAt h t (min (order ht v.val s k).val v.val) = s := (map_bounds ht v.val s k.val k.isLt).2
    rw [hm'] at hx
    exact hx

end
#print axioms supply
end RectangularH3.Packet.Split

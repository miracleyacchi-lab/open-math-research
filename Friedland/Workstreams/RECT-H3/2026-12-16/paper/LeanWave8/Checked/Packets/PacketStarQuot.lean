import PacketBinGraphs
import PacketReceiver

/-!
# Two-coordinate quotient and the exact middle and third kernel rows

A matrix belongs to the available raw span iff its compressed restriction
does, provided the two actual owner kernels are present. For use below we
only need this on a decomposable row.
-/
namespace RectangularH3.Packet.Star
open Bin

noncomputable section
variable {m k e h b c : ℕ}

abbrev Flat (b c : ℕ) := Fin b × Fin c → ℂ

def pair (y : Coords b) (z : Coords c) : Flat b c := fun p => y p.1 * z p.2

def pairL (z : Coords c) : Coords b →ₗ[ℂ] Flat b c where
  toFun y := pair y z
  map_add' x y := by funext p; simp only [pair,Pi.add_apply,add_mul]
  map_smul' t y := by
    funext p; simp only [pair,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc]

def pairR (y : Coords b) : Coords c →ₗ[ℂ] Flat b c where
  toFun z := pair y z
  map_add' u v := by funext p; simp only [pair,Pi.add_apply,mul_add]
  map_smul' t z := by
    funext p; simp only [pair,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ac_rfl

theorem sum_axis {b : ℕ} (w : Coords b) : ∑ i, w i • axis i = w := by
  funext p
  simp [Finset.sum_apply,axis]

variable (E : Fin m ⊕ Fin k ≃ Fin b) (G : Fin h ⊕ Fin e ≃ Fin c)
    (Y : Fin m → Coords k)

def embed : Coords (k*e) →ₗ[ℂ] Flat b c where
  toFun w p := Sum.elim (fun _ => 0) (fun u =>
    Sum.elim (fun _ => 0) (fun v => w (finProdFinEquiv (u,v))) (G.symm p.2)) (E.symm p.1)
  map_add' x y := by
    funext p
    rw [Pi.add_apply]
    cases E.symm p.1 <;> cases G.symm p.2 <;> simp
  map_smul' t x := by
    funext p
    rw [Pi.smul_apply]
    cases E.symm p.1 <;> cases G.symm p.2 <;> simp

def slice (v : Coords b) (w : Coords c) : Coords (k*e) :=
  fun q => projection E Y v q.divNat * w (G (.inr q.modNat))

theorem embed_slice (v : Coords b) (w : Coords c) :
    embed E G (slice E G Y v w) =
      pair (tailLabel E (projection E Y v)) (tailLabel G (fun j => w (G (.inr j)))) := by
  funext p
  simp only [embed,LinearMap.coe_mk,AddHom.coe_mk,pair,tailLabel,slice]
  cases E.symm p.1 with
  | inl i => simp
  | inr i =>
    cases G.symm p.2 with
    | inl j => simp
    | inr j =>
      have h := finProdFinEquiv.symm_apply_apply (i,j)
      have hl : (finProdFinEquiv (i,j)).divNat = i := congrArg Prod.fst h
      have hr : (finProdFinEquiv (i,j)).modNat = j := congrArg Prod.snd h
      simp [hl,hr]

theorem head_recover (w : Coords c) :
    ∑ i, w (G (.inl i)) • axis (G (.inl i)) =
      w - tailLabel G (fun j => w (G (.inr j))) := by
  funext p
  obtain ⟨p,rfl⟩ := G.surjective p
  cases p <;> simp [tailLabel,axis,Finset.sum_apply,G.injective.eq_iff]

theorem quotient_row (S : Submodule ℂ (Flat b c))
    (hy : ∀ i w, pair (graph E Y i) w ∈ S)
    (hz : ∀ i v, pair v (axis (G (.inl i))) ∈ S)
    (v : Coords b) (w : Coords c) :
    pair v w ∈ S ↔ slice E G Y v w ∈ S.comap (embed E G) := by
  let v' := tailLabel E (projection E Y v)
  let w' := tailLabel G (fun j => w (G (.inr j)))
  have hk : projection E Y (v-v') = 0 := by rw [map_sub,project_tail,sub_self]
  have hm : pair v w - pair v' w ∈ S := by
    change pairL w v - pairL w v' ∈ S
    rw [← map_sub,← graph_recover E Y _ hk,map_sum]
    simp_rw [map_smul]
    exact S.sum_mem fun i _ => S.smul_mem _ (hy i w)
  have ht : pair v' w - pair v' w' ∈ S := by
    change pairR v' w - pairR v' w' ∈ S
    rw [← map_sub,← head_recover G w,map_sum]
    simp_rw [map_smul]
    exact S.sum_mem fun i _ => S.smul_mem _ (hz i v')
  have hd := S.add_mem hm ht
  rw [sub_add_sub_cancel] at hd
  rw [Submodule.mem_comap,embed_slice]
  change pair v w ∈ S ↔ pair v' w' ∈ S
  exact ⟨fun h => by simpa only [sub_sub_cancel] using S.sub_mem h hd,
    fun h => by simpa only [sub_add_cancel] using S.add_mem hd h⟩

end
#print axioms quotient_row
end RectangularH3.Packet.Star

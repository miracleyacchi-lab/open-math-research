import PacketBinInstall
import PacketBinUniform

/-!
# A raw star witness for all normalized ranks

This is a single-source statement, not the assertion that these star
specializations all hold at the same point. The neighbouring raw
third coordinates are left arbitrary. The middle labels of the full
and partial recipients are independent bases of their specified kernels.
-/
namespace RectangularH3.Packet.Bin
open Matrix Module

noncomputable section
variable {m n e k a b c r : ℕ} {D : Type*} [Fintype D]

def middleCoord (he : 0<e) (q : Fin (k*e)) : Fin k :=
  ⟨q.val/e,(Nat.div_lt_iff_lt_mul he).mpr q.isLt⟩

def thirdCoord (he : 0<e) (hc : e≤c) (q : Fin (k*e)) : Fin c :=
  ⟨q.val%e,(Nat.mod_lt _ he).trans_le hc⟩

/-- The source, then the partial recipient and all full recipients. -/
abbrev Star (D : Type*) (m : ℕ) := Option (Option D) × Fin m

def atStar {T : Type*} [Zero T] (ι : Star D m ↪ Fin r)
    (base : Fin m → T) (partialRow : Fin m → T) (fullRows : D → Fin m → T) :
    Fin r → T :=
  Function.extend ι (fun h => h.1.elim (base h.2)
    (fun d => d.elim (partialRow h.2) (fun l => fullRows l h.2))) 0

omit [Fintype D] in
theorem star_read {T : Type*} [Zero T] (ι : Star D m ↪ Fin r)
    (B P : Fin m → T) (F : D → Fin m → T) (tag : Option (Option D)) (i : Fin m) :
    atStar ι B P F (ι (tag,i)) = tag.elim (B i)
      (fun d => d.elim (P i) (fun l => F l i)) :=
  ι.injective.extend_apply _ _ (tag,i)

theorem raw_star (he : 0<e) (hm : e≤m) (hc : e≤c) (hk : 0<k) (hn : 0<n)
    (hcap : k+(n-1)≤m) (E : Fin m ⊕ Fin k ≃ Fin b) (ι : Star D m ↪ Fin r)
    (owner g : Coords a) (v : D → Coords a)
    (H : D → (Option (Fin (m-n)) → ℂ) →ₗ[ℂ] Coords k)
    (Z : Option D → Fin m → Coords c) :
    ∃ B, 0<B ∧ B≤n ∧ ∃ (U : Matrix (Fin m) (Option (Fin (m-n))) ℂ)
        (Y : Fin m → Coords k) (z₀ : Fin m → Coords c) (t : Fin m → ℂ) (u : ℕ)
        (A : Matrix (Fin B × Fin m) (Fin (k*e)) ℂ),
      (∀ i, U i none = 1) ∧ Function.Injective U.mulVec ∧
      Function.Injective t ∧ (∀ i, t i ≠ 0) ∧
      finrank ℂ (LinearMap.range A.mulVecLin) = min (n*m) (k*e) ∧
      let x := atStar ι (fun _ => owner) (fun _ => g) (fun d _ => v d)
      let y := atStar ι (donor E) (graph E Y) (fun d => graph E (fun l => H d (U l)))
      let z := atStar ι z₀ (Z none) (fun d => Z (some d))
      let f := atStar ι (fun _ => ∑ d, v d) 0 0
      let s := atStar ι t 0 0
      let V := atStar ι (fun i => (t i)^u • g) 0 0
      ∀ j i, ∃ W : Coords b,
        box g W (z (ι (none,i))) ∈ transfer x y z f s V ∧
        ∀ q, A (j,i) q =
          projection E Y W (middleCoord he q) * z (ι (none,i)) (thirdCoord he hc q) := by
  obtain ⟨B,hB,hBn,L,t,z,M,Y,hi,ht,_,_,hr⟩ := normalized_rank he hm hk hn hcap
  obtain ⟨U,hu,hu',hwu⟩ := full_stack L M (show m-n+B≤m by omega)
  let Y₀ (l : Fin m) (p : Fin k) := Y p.val l
  let Z₀ (i : Fin m) (p : Fin c) := z i ^ p.val
  refine ⟨B,hB,hBn,U,Y₀,Z₀,t,L.u,localMatrix L M (k*e) e z Y,
      hu,hu',hi,ht,hr,?_⟩
  intro x y z' f s V j i
  let lab (l : Fin m) := ι (none,l)
  let own (d : D) (l : Fin m) := ι (some (some d),l)
  have hd (l : Fin m) : y (lab l) = donor E l := by
    unfold y lab
    rw [star_read]; rfl
  obtain ⟨W,hw,hW⟩ := install L M E x y z' f s V lab g own hi
    (by intro l; unfold s lab; rw [star_read]; rfl)
    (by intro l; unfold V lab; rw [star_read]; rfl)
    (by intro l i; unfold x lab; rw [star_read,star_read])
    U hwu v H
    (by intro l; unfold f lab; rw [star_read]; rfl)
    (by intro d l; unfold x own; rw [star_read]; rfl)
    (by intro d l; unfold y own; rw [star_read]; rfl) hd Y₀ j i
  refine ⟨W,hw,?_⟩
  intro q
  rw [hW]
  unfold z'
  rw [star_read]
  rfl

end
#print axioms raw_star
end RectangularH3.Packet.Bin

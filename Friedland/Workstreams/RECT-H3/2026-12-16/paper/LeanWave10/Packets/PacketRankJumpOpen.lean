import PacketCharts
import Target

namespace RectangularH3.Packet.RankJump
open Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

abbrev J (a b c r : ℕ) := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
def pack (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) : J a b c r → ℂ :=
  fun (t,s) => s.elim (x t) (Sum.elim (y t) (z t))

def jac : Matrix (Fin a × Fin b × Fin c) (J a b c r) (MvPolynomial (J a b c r) ℂ) :=
  fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v=i then X (t,.inr (.inl j)) * X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then X (t,.inl i) * X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then X (t,.inl i) * X (t,.inr (.inl j)) else 0

theorem action (p q : J a b c r → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
    (jac.map (eval p)).mulVec q (i,j,k) = ∑ t : Fin r,
      (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
       p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
       p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
  change (∑ s : J a b c r, eval p (jac (i,j,k) s)*q s) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [jac,apply_ite,ite_mul,Finset.sum_ite_eq']
  ring

theorem jac_chart (h : ComplexSpan a b c r) :
    Chart (fun p : J a b c r → ℂ => Function.Surjective (jac.map (eval p)).mulVec) := by
  obtain ⟨x,y,z,hs⟩ := h
  apply chart_surjective jac (pack x y z)
  intro T
  obtain ⟨u,v,w,hu⟩ := hs fun i j k => T (i,j,k)
  refine ⟨pack u v w,?_⟩
  funext ⟨i,j,k⟩
  rw [action]
  exact (hu i j k).symm

def bottom (k : ℕ) : Matrix (Fin a × Fin b) (Fin r) (MvPolynomial (J (k+a) (k+b) c r) ℂ) :=
  fun (i,j) t => X (t,.inl (i.natAdd k)) * X (t,.inr (.inl (j.natAdd k)))

theorem bottom_chart (k : ℕ) (h : a*b ≤ r) :
    Chart (fun p : J (k+a) (k+b) c r → ℂ => Function.Surjective ((bottom k).map (eval p)).mulVec) := by
  classical
  let E : Fin a × Fin b ↪ Fin r := (finProdFinEquiv.toEmbedding).trans (Fin.castLEEmb h)
  by_cases ha : a=0
  · subst a
    apply chart_surjective (bottom k) (fun _ => 0)
    intro T
    exact ⟨0, by funext i; exact Fin.elim0 i.1⟩
  by_cases hb : b=0
  · subst b
    apply chart_surjective (bottom k) (fun _ => 0)
    intro T
    exact ⟨0, by funext i; exact Fin.elim0 i.2⟩
  let x (t : Fin r) (i : Fin (k+a)) : ℂ := if ∃ ij, E ij = t ∧ ij.1.natAdd k=i then 1 else 0
  let y (t : Fin r) (j : Fin (k+b)) : ℂ := if ∃ ij, E ij = t ∧ ij.2.natAdd k=j then 1 else 0
  apply chart_surjective (bottom k) (pack x y (fun _ _ => 0))
  intro T
  let q (t : Fin r) : ℂ := if h : ∃ ij, E ij = t then T h.choose else 0
  have hq (ij : Fin a × Fin b) : q (E ij) = T ij := by
    have hv : ∃ uv, E uv = E ij := ⟨ij,rfl⟩
    simp only [q,dif_pos hv,E.injective hv.choose_spec]
  refine ⟨q,?_⟩
  funext ⟨i,j⟩
  rw [Matrix.mulVec_apply_eq_sum]
  change (∑ t, eval (pack x y (fun _ _ => 0)) (bottom k (i,j) t) * q t) = _
  rw [Finset.sum_eq_single (E (i,j))]
  · simp only [bottom,map_mul,eval_X,pack,Sum.elim_inl,Sum.elim_inr,x,y]
    rw [if_pos ⟨(i,j),rfl,rfl⟩,if_pos ⟨(i,j),rfl,rfl⟩,one_mul,one_mul,hq]
  · intro t _ ht
    simp only [bottom,map_mul,eval_X,pack,Sum.elim_inl,Sum.elim_inr,x,y]
    split_ifs with hx hy <;> try simp
    obtain ⟨v,hv,hvi⟩ := hx
    obtain ⟨w,hw,hwj⟩ := hy
    have he : v = w := E.injective (hv.trans hw.symm)
    subst w
    have hvi' : v.1 = i := Fin.ext (by have h := congrArg Fin.val hvi; simp only [Fin.val_natAdd] at h; omega)
    have hvj' : v.2 = j := Fin.ext (by have h := congrArg Fin.val hwj; simp only [Fin.val_natAdd] at h; omega)
    have hpair : v = (i,j) := Prod.ext hvi' hvj'
    exact (ht (hv.symm.trans (congrArg E hpair))).elim
  · simp

#print axioms bottom_chart
end
end RectangularH3.Packet.RankJump

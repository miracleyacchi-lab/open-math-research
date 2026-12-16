import PacketBinLift
import PacketBinOpen

/-!
# From a packed layout to the genuine completed divided-difference matrix

There is a *single* projected middle matrix Y. Cell q uses its column
q/e and a common third-vector coordinate zᵢ^(q%e). The limiting bin
rows are obtained by scaling the rows, not the individual entries.
-/
namespace RectangularH3.Packet.Bin
open Filter Topology Matrix

noncomputable section
variable {m n e N : ℕ} {t : Fin m → ℂ} (L : Layout m n) (M : Markers t)

def fits (N e : ℕ) : Prop :=
  ∀ j : Fin n, ∀ q : Fin N, touches m e j.val q.val →
    q.val/e-j.val*m/e < L.w j

def localMatrix (N e : ℕ) (z : Fin m → ℂ) (Y : ℕ → Fin m → ℂ) :
    Matrix (Fin n × Fin m) (Fin N) ℂ :=
  Matrix.of fun r q => test L M r.1 r.2 (Y (q.val/e)) * (z r.2)^(q.val%e)

def rescale {I J : Type*} (c : I → ℂ) (A : Matrix I J ℂ) :=
  Matrix.of fun i j => c i * A i j

theorem inj_unscale {I J : Type*} [Fintype J] (c : I → ℂ)
    (A : Matrix I J ℂ) (h : Function.Injective (rescale c A).mulVec) :
    Function.Injective A.mulVec := by
  have he (x : J → ℂ) (i : I) : (rescale c A).mulVec x i = c i * A.mulVec x i := by
    simp only [rescale,Matrix.mulVec_apply_eq_sum,Matrix.of_apply,Finset.mul_sum,mul_assoc]
  intro x y hxy
  apply h
  funext i
  rw [he,he,hxy]

theorem lift_local (he : 0 < e) (hm : e ≤ m) (hN : N ≤ n*m) (hw : fits L N e) :
    ∃ (t z : Fin m → ℂ) (M : Markers t) (Y : ℕ → Fin m → ℂ),
      Function.Injective t ∧ (∀ i, t i ≠ 0) ∧
      Function.Injective (localMatrix L M N e z Y).mulVec := by
  obtain ⟨t,z,hi,ht,h⟩ := distinct_rank (he.trans_le hm) he hm hN
  obtain ⟨M⟩ := marker_exists hi
  let Y : ℂ → ℕ → Fin m → ℂ := fun η p =>
    column L M (fun j => touches m e j.val (p*e)) (fun j => p-j.val*m/e) η
  let c (η : ℂ) (r : Fin n × Fin m) :=
    ((t r.2)^L.shift r.1)⁻¹ * (η^L.p r.1)⁻¹
  let A (η : ℂ) := rescale (c η) (localMatrix L M N e z (Y η))
  have hl (r : Fin n × Fin m) (q : Fin N) :
      Tendsto (fun η => A η r q) (𝓝[≠] 0) (𝓝 (evalMatrix N e n t z r q)) := by
    have htch (j : Fin n) : touches m e j.val (q.val/e*e) ↔ touches m e j.val q.val := by
      simp only [touches,Nat.mul_div_cancel _ he]
    have hh := column_limit L M (fun j => touches m e j.val (q.val/e*e))
      (fun j => q.val/e-j.val*m/e) (fun j hj => hw j q ((htch j).mp hj)) ht r.1 r.2
    have hc : Tendsto (fun _ : ℂ => (z r.2)^(q.val%e)) (𝓝[≠] 0)
        (𝓝 ((z r.2)^(q.val%e))) := tendsto_const_nhds
    simpa only [A,c,rescale,localMatrix,Y,evalMatrix,Matrix.of_apply,row,
      htch,ite_mul,zero_mul,mul_assoc] using hh.mul hc
  obtain ⟨η,hη⟩ := (limit_inj A _ hl h).exists
  exact ⟨t,z,M,Y η,hi,ht,inj_unscale (c η) _ hη⟩

end
#print axioms lift_local
end RectangularH3.Packet.Bin

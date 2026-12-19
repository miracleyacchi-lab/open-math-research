import CenteredOverlapReceiptAudit
namespace RectangularH3.Centered.Histogram
def cachedAgreement {m : Nat} (w v : Fin m → Nat) : Prop :=
  List.ofFn w = List.ofFn v
instance {m : Nat} (w v : Fin m → Nat) : Decidable (cachedAgreement w v) := by
  unfold cachedAgreement
  infer_instance
theorem eq_of_cachedAgreement {m : Nat} (w v : Fin m → Nat)
    (h : cachedAgreement w v) : w = v := by
  funext i
  have hh := congrArg (fun (xs : List Nat) => xs[i.val]?) h
  simpa [List.getElem?_ofFn, i.isLt] using hh
theorem checkedCache {m n e K : Nat}
    (w v : Fin m → Nat) (z u : Fin n → Nat)
    (p pinv : Fin m → Fin m) (q qinv : Fin n → Fin n)
    (hw : cachedAgreement w v) (hz : cachedAgreement z u)
    (ok : overlapReceiptCheck v u p pinv q qinv e K = true) :
    ∀ t ≤ K+1, paddedCount e w t + paddedCount e z (K+1-t) ≤ e := by
  rw [eq_of_cachedAgreement w v hw, eq_of_cachedAgreement z u hz]
  exact paddedCount_of_overlapReceiptCheck v u p pinv q qinv ok
#print axioms checkedCache
end RectangularH3.Centered.Histogram

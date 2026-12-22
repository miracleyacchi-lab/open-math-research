import X2PaperOriginalLabels2159
namespace RectangularH3.X2
open RectangularH3.EarlyTransport46

theorem x2_short_native_floor_dims0258 {a b R : ℕ} (ha : 0<a) (G : Equiv.Perm (Fin a))
    (i j g : Fin a) (hjN : finRotate a j=i) (hjO : (G.trans (finRotate a)) j=g) :
    let M:=balancedOwner100 a R
    let d:=fun u=>M u+M (finRotate a u)-b
    let out:=G.trans (finRotate a)
    let m:=M i+M (out i)-b
    let K:=b-M g
    (∀u,2≤d u) → (∀u,d u<b-M (out u)) →
      d i≤M (finRotate a i) ∧ m≤M (out i) ∧
      M (finRotate a i)=d i+(b-M i) ∧ M (out i)=m+(b-M i) ∧
      d j+1≤K ∧ K≤M j ∧ d j=M j+M i-b := by
  intro M d out m K hD hDout
  obtain ⟨hM,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hDout
  have hb := hM i
  have hN := hPair i (finRotate a i)
  have hO := hPair i (out i)
  have hJ := hPair j g
  have hJout := hDout j
  change d j < b - M ((G.trans (finRotate a)) j) at hJout
  rw [hjO] at hJout
  have hdj : d j=M j+M i-b := by change M j+M (finRotate a j)-b=_; rw [hjN]
  dsimp only [d,m,K,M,out] at *
  omega
#print axioms x2_short_native_floor_dims0258
end RectangularH3.X2

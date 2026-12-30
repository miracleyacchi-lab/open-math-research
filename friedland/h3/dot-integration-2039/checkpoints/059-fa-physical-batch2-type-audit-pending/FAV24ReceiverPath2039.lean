import FAV24RawSeatChain2039
import FAV24ReceiverRank2039

open RectangularH3 Matrix
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r t k ell : ℕ} {J : Type*} [Fintype J]

/-- The exact final actual receiver from a filled reverse-owner path.
Every row must be an actual box at its real mark, but the rank is not an
extra hypothesis: it is the already verified rawSeatChain state rank.
The path properties are propagated through the actual stack row order. -/
theorem receiver_of_actual_path2039
    (T : Matrix (TensorIndex a b c) J ℂ) (tag : J→Fin a) (g : Fin a)
    (support : ∀i j col,tag col≠i→T (i,j) col=0)
    (P : Matrix (Fin b) (Fin k) ℂ) (Q : Matrix (Fin c) (Fin ell) ℂ)
    (Z : Fin r→Fin c→ℂ)
    (killY : ∀v,Matrix.vecMul v P=0→∀w,Packet.box (Packet.axis g) v w∈T.mulVecLin.range)
    (killZ : ∀w,Matrix.vecMul w Q=0→∀v,Packet.box (Packet.axis g) v w∈T.mulVecLin.range)
    (split : ∃L : Matrix (Fin ell) (Fin c) ℂ,L*Q=1)
    (m : Fin (t+1)→ℕ) (p : Fin (t+1)→Fin ell→ℕ) (n : Fin t→Fin ell→ℕ)
    (X : ∀i,RawSeatState2039 (m i) b k r (p i) P)
    (new : ∀i:Fin t,∀j,Matrix (Fin (n i j)) (Fin b) ℂ)
    (ev : ∀i:Fin t,∀j,Fin (n i j)→Fin r)
    (count : ∀i:Fin t,∀j,p i.castSucc j+n i j=p i.succ j)
    (rawNext : ∀i j,(X i.succ).raw j=
        (Packet.stackRows ((X i.castSucc).raw j) (new i j)).submatrix
          (fun u=>finSumFinEquiv.symm (Fin.cast (count i j).symm u)) id)
    (markNext : ∀i j,(X i.succ).mark j=fun u=>
      Sum.elim ((X i.castSucc).mark j) (ev i j)
        (finSumFinEquiv.symm (Fin.cast (count i j).symm u)))
    (init : ∀j,p 0 j=0)
    (final : ∀j,p (Fin.last t) j=k)
    (actual : ∀i j u,Packet.box (Packet.axis g) (new i j u) (Z (ev i j u))∈T.mulVecLin.range)
    (seat : ∀i j u,Matrix.vecMul (Z (ev i j u)) Q=(1:Matrix (Fin ell) (Fin ell) ℂ) j) :
    Function.Surjective (receiverBlock2039 T tag g).mulVec := by
  classical
  let Good (i : Fin ell) (v : Fin b→ℂ) (mark : Fin r) :=
    Packet.box (Packet.axis g) v (Z mark)∈T.mulVecLin.range ∧
      Matrix.vecMul (Z mark) Q=(1:Matrix (Fin ell) (Fin ell) ℂ) i
  have hinit (j : Fin ell) (u : Fin (p 0 j)) :
      Good j ((X 0).raw j u) ((X 0).mark j u) := by
    have hu : u.val<0 := by simpa [init j] using u.isLt
    exact False.elim (Nat.not_lt_zero _ hu)
  have hrow := rawSeat_path_property2039 m p n P X new ev count rawNext markNext
    Good hinit (fun i j u=>⟨actual i j u,seat i j u⟩)
  let Yseat (j : Fin ell) : Matrix (Fin k) (Fin b) ℂ :=
    ((X (Fin.last t)).raw j).submatrix (Fin.cast (final j).symm) id
  let Zseat (j : Fin ell) : Matrix (Fin k) (Fin c) ℂ :=
    fun v=>Z ((X (Fin.last t)).mark j (Fin.cast (final j).symm v))
  have rank (j : Fin ell) : Function.Surjective (Yseat j*P).mulVec := by
    intro f
    obtain ⟨w,hw⟩ := (X (Fin.last t)).slots j (fun u=>f (Fin.cast (final j) u))
    refine ⟨w,?_⟩
    ext u
    have h := congrFun hw (Fin.cast (final j).symm u)
    simpa [Yseat,Matrix.mulVec,Matrix.mul_apply] using h
  apply receiver_of_true_seats2039 T tag g support P Q killY killZ split Yseat Zseat
    (fun j v=>(hrow (Fin.last t) j (Fin.cast (final j).symm v)).2) rank
  exact fun j v=>(hrow (Fin.last t) j (Fin.cast (final j).symm v)).1

#print axioms receiver_of_actual_path2039
end
end RectangularH3.FA2039S

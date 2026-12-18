import LiteralQuotient154
import PacketReceiver
import CenteredProjectionMatrix78

namespace RectangularH3.SmallWide.Split159
open RectangularH3.Packet RectangularH3.SmallWide.Split154 Matrix Centered.AmbientCharge
noncomputable section

variable {r c d : ℕ}

/-- One receiver's seat test fixes its head labels at the first axes
and the assigned exterior labels at the complementary axes. All uses
of the same physical exterior label receive the identical factor. -/
theorem specialize_third_seats {J : Type*} (head : Fin d ↪ Fin r) (outside : J ↪ Fin r)
    (hdisj : ∀ i j, head i ≠ outside j) (hd : d≤c) (slot : J → Fin (c-d)) :
    ∃ (z : ListOf r c) (G : Matrix (Fin c) (Fin (c-d)) ℂ),
      QuotientSplit (labelRows z head) G ∧ ∀ j, vecMul (z (outside j)) G=axis (slot j) := by
  classical
  let E : Fin d ⊕ Fin (c-d) ≃ Fin c := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))
  let G : Matrix (Fin c) (Fin (c-d)) ℂ :=
    fun i j => if i=E (.inr j) then 1 else 0
  let z : ListOf r c := fun j => if h : ∃ i, head i=j then axis (E (.inl (Classical.choose h)))
    else if h' : ∃ i, outside i=j then axis (E (.inr (slot (Classical.choose h')))) else 0
  have hhead (i : Fin d) : z (head i)=axis (E (.inl i)) := by
    have h : ∃ t,head t=head i := ⟨i,rfl⟩
    have he : Classical.choose h=i := head.injective (Classical.choose_spec h)
    simp only [z,dif_pos h,he]
  have hext (j : J) : z (outside j)=axis (E (.inr (slot j))) := by
    have hn : ¬∃ i,head i=outside j := fun ⟨i,hi⟩ => hdisj i j hi
    have h : ∃ t,outside t=outside j := ⟨j,rfl⟩
    have he : Classical.choose h=j := outside.injective (Classical.choose_spec h)
    simp only [z,dif_neg hn,dif_pos h,he]
  have hG (j : Fin (c-d)) : G (E (.inr j))=axis j := by
    funext k
    change (if E (.inr j)=E (.inr k) then (1:ℂ) else 0)=axis j k
    simp [axis,E.injective.eq_iff]
  have rowG (i : Fin c) : vecMul (axis i) G=G i := by
    funext j
    unfold Matrix.vecMul dotProduct
    simp [axis,ite_mul]
  let U : Matrix (Fin d) (Fin c) ℂ := labelRows z head
  have hU (i : Fin d) : U i=axis (E (.inl i)) := hhead i
  have hUG : U*G=0 := by
    ext i j
    change vecMul (U i) G j = 0
    rw [hU,rowG]
    have hx : E (.inl i) ≠ E (.inr j) := fun hh => nomatch E.injective hh
    simp [G,hx]
  have hUs : Function.Surjective U.mulVec := by
    intro v
    let u : Fin c → ℂ := fun z => match E.symm z with
      | .inl i => v i
      | .inr _ => 0
    refine ⟨u,funext fun i => ?_⟩
    change (∑ j, U i j * u j)=v i
    simp only [hU,axis,ite_mul,one_mul,zero_mul]
    simp [u]
  have hGi : Function.Injective G.mulVec := by
    intro v w he
    funext i
    have h := congrFun he (E (.inr i))
    change (∑ j, G (E (.inr i)) j*v j)=(∑ j,G (E (.inr i)) j*w j) at h
    simpa [hG,axis,ite_mul] using h
  exact ⟨z,G,quotientSplit_of_annihilator U G hUG hUs hGi,fun j => by rw [hext,rowG,hG]⟩

#print axioms specialize_third_seats
end
end RectangularH3.SmallWide.Split159

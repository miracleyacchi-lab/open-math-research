import FAV24IncidenceMomentDetV3_2039
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
variable {k n:Nat}

def incColorLoad (color:Fin n→Fin k) (α:Fin k⊕Fin n→ℂ) (p:Fin k):ℂ:=
 ∑q:Fin n,if color q=p then α (.inr q) else 0

def incColorBasis (B:Fin k⊕Fin n→V) (color:Fin n→Fin k) : Fin k⊕Fin n→V
| .inl p=>B (.inl p)
| .inr q=>B (.inr q)+B (.inl (color q))

theorem incColorLoad_sum (B:Fin k⊕Fin n→V) (color:Fin n→Fin k) (α:Fin k⊕Fin n→ℂ) :
 (∑p:Fin k,incColorLoad color α p • B (.inl p))=
 (∑q:Fin n,α (.inr q) • B (.inl (color q))) := by
 classical
 unfold incColorLoad
 simp only [Finset.sum_smul]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro q _
 rw [Finset.sum_eq_single (color q)]
 · simp
 · intro p _ hp
   simp [Ne.symm hp]
 · simp

def incColorChange (color:Fin n→Fin k) (α:Fin k⊕Fin n→ℂ) : Fin k⊕Fin n→ℂ
| .inl p=>α (.inl p)+incColorLoad color α p
| .inr q=>α (.inr q)

def incColorUnchange (color:Fin n→Fin k) (α:Fin k⊕Fin n→ℂ) : Fin k⊕Fin n→ℂ
| .inl p=>α (.inl p)-incColorLoad color α p
| .inr q=>α (.inr q)

theorem incColorChange_inv (color:Fin n→Fin k) (α:Fin k⊕Fin n→ℂ) :
 incColorChange color (incColorUnchange color α)=α := by
 funext x
 rcases x with p|q
 · change α (.inl p)-incColorLoad color α p+
      incColorLoad color (incColorUnchange color α) p=α (.inl p)
   have hx:incColorLoad color (incColorUnchange color α) p=incColorLoad color α p:=rfl
   rw [hx,sub_add_cancel]
 · rfl

theorem incColorChange_zero (color:Fin n→Fin k) (α:Fin k⊕Fin n→ℂ)
 (h:incColorChange color α=0):α=0 := by
 have hr:∀q:Fin n,α (.inr q)=0:=fun q=>congrFun h (.inr q)
 funext x
 rcases x with p|q
 · have hp:=congrFun h (.inl p)
   change α (.inl p)+incColorLoad color α p=0 at hp
   have hz:incColorLoad color α p=0:=by simp [incColorLoad,hr]
   simpa [hz] using hp
 · exact hr q

theorem incColorBasis_change (B:Fin k⊕Fin n→V) (color:Fin n→Fin k) (α:Fin k⊕Fin n→ℂ) :
 (∑x:Fin k⊕Fin n,α x • incColorBasis B color x)=
 ∑x:Fin k⊕Fin n,incColorChange color α x • B x := by
 classical
 simp only [Fintype.sum_sum_type,incColorBasis,incColorChange,smul_add,add_smul,Finset.sum_add_distrib]
 rw [incColorLoad_sum]
 abel

theorem incColorBasis_lift (B:Fin k⊕Fin n→V) (color:Fin n→Fin k) (α:Fin k⊕Fin n→ℂ) :
 (∑x:Fin k⊕Fin n,incColorUnchange color α x • incColorBasis B color x)=
 ∑x:Fin k⊕Fin n,α x • B x := by
 rw [incColorBasis_change,incColorChange_inv]

theorem incColorBasis_independent (B:Fin k⊕Fin n→V) (color:Fin n→Fin k)
 (ind:∀α:Fin k⊕Fin n→ℂ,(∑x,α x • B x)=0→α=0)
 (α:Fin k⊕Fin n→ℂ) (h:(∑x,α x • incColorBasis B color x)=0) : α=0 := by
 rw [incColorBasis_change] at h
 exact incColorChange_zero color α (ind _ h)

#print axioms incColorBasis_change
#print axioms incColorBasis_lift
#print axioms incColorBasis_independent
end
end RectangularH3.FA2039S

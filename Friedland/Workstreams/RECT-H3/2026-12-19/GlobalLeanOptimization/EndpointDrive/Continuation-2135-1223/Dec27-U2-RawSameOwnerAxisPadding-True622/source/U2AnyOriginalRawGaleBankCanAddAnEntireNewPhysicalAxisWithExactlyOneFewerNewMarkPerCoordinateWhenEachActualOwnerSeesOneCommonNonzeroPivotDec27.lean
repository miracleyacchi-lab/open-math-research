import PhysicalGaleRaw2135
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
namespace RectangularH3.Gale.TrueOneShortAxisEnlargementDec27
open scoped BigOperators
variable {A B R S J D F:Type*}
noncomputable section
/-- Marks are old points plus all newly appended coordinate rows paired with
each old basis axis *except* the common owner pivot. -/
abbrev EnlargedMarks (A R D:Type*) (a₀:A):=R⊕(D×{a:A//a≠a₀})
def paddedX [Zero F][One F][DecidableEq A] (a₀:A)(x:R→A→F):
 EnlargedMarks A R D a₀→A→F
 | .inl r=>x r
 | .inr (_,a)=>fun i=>if i=a.val then 1 else 0
def paddedY [Zero F][One F][DecidableEq D] (a₀:A)(y:R→B→F):
 EnlargedMarks A R D a₀→(B⊕D)→F
 | .inl r=>Sum.elim (y r) (fun _=>0)
 | .inr (d,_)=>Sum.elim (fun _=>0) (fun w=>if w=d then 1 else 0)

/-- Zero-padding the old pairs and appending precisely a−1 literal unit
pairs per new B coordinate preserves the original raw bank, without a
genericity, quotient, maximal-minor, or subsequent prime assumption. -/
theorem one_fewer_new_standard_mark_per_added_row_preserves_the_unchanged_original_raw_Gale_equation_on_every_old_selected_owner_whose_first_pivot_is_nonzero_dec27
 [Field F][Fintype A][Fintype B][Fintype D][Fintype S][DecidableEq A][DecidableEq D]
 (a₀:A)(e:S→R)(G:J→S→F)(x:R→A→F)(y:R→B→F)
 (nz:∀s,x (e s) a₀≠0)(old:RawFieldDirect2135 e G x y):
 RawFieldDirect2135 (fun s=>Sum.inl (e s):S→EnlargedMarks A R D a₀) G
  (paddedX a₀ x) (paddedY a₀ y):=by
 classical
 intro z total right left gale
 let w:S→B→A→F:=fun s b a=>z s (.inl b) a
 have west:∀s,w s=0:=by
  apply old w
  · intro s t
    simpa only [paddedX,paddedY,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero,w] using total s (.inl t)
  · intro s a
    simpa only [paddedY,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero,w] using right s a
  · intro s b
    exact left s (.inl b)
  · intro j b a
    exact gale j (.inl b) a
 have axes(s:S)(d:D)(a:A)(h:a≠a₀):z s (.inr d) a=0:=by
  have t:=total s (Sum.inr (d,⟨a,h⟩))
  simpa [paddedX,paddedY,Fintype.sum_sum_type,ite_mul] using t
 have pivot(s:S)(d:D):z s (.inr d) a₀=0:=by
  have l:=left s (.inr d)
  change ∑a:A,x (e s) a*z s (.inr d) a=0 at l
  rw [Finset.sum_eq_single a₀] at l
  · exact (mul_eq_zero.mp l).resolve_left (nz s)
  · intro a _ neq
    rw [axes s d a neq,mul_zero]
  · simp
 intro s
 funext b a
 cases b with
 | inl b=>exact congrFun (congrFun (west s) b) a
 | inr d=>
   by_cases h:a=a₀
   · subst a;exact pivot s d
   · exact axes s d a h

/-- Transposition preserves the very same mark, label and coefficient lists
and every genuine raw equation, so the padding works on the A axis too. -/
theorem transposing_both_native_axes_preserves_the_original_same_Gale_bank_dec27
 [CommRing F][Fintype A][Fintype B][Fintype S]
 (e:S→R)(G:J→S→F)(x:R→A→F)(y:R→B→F)(r:RawFieldDirect2135 e G x y):
 RawFieldDirect2135 e G y x:=by
 classical
 intro z total right left gale
 let w:S→B→A→F:=fun s b a=>z s a b
 have w0:∀s,w s=0:=by
  apply r w
  · intro s t
    dsimp only [w]
    calc ∑b,y t b*∑a,x t a*z s a b=∑b,∑a,y t b*(x t a*z s a b):=by simp only [Finset.mul_sum]
         _=∑a,∑b,y t b*(x t a*z s a b):=Finset.sum_comm
         _=∑a,x t a*∑b,y t b*z s a b:=by simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _;ring
         _=0:=total s t
  · intro s a;exact left s a
  · intro s b;exact right s b
  · intro j b a;exact gale j a b
 intro s;funext a b;exact congrFun (congrFun (w0 s) b) a

/-- Rank charge for u new axes is exactly u(a−1), not ua. -/
theorem the_required_new_mark_count_for_any_number_of_added_physical_coordinates_is_exactly_the_cardinality_of_the_omitted_pivot_complement_times_the_number_of_new_coordinates_dec27
 [Fintype A][Fintype R][Fintype D][DecidableEq A](a₀:A):
 Fintype.card (EnlargedMarks A R D a₀)=Fintype.card R+Fintype.card D*(Fintype.card A-1):=by
 classical
 have cmp:Fintype.card {a:A//a≠a₀}=Fintype.card A-1:=by
  rw [Fintype.card_subtype_compl (fun a:A=>a=a₀)]
  simp
 simp only [EnlargedMarks,Fintype.card_sum,Fintype.card_prod,cmp]
end
end RectangularH3.Gale.TrueOneShortAxisEnlargementDec27

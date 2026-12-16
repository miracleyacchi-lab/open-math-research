import EchoForestHeat39
import EchoForestRepeat39

/-! Reconstruction on an inserted vertex divides the old value by its
owner character. Thus all old edges are unchanged, and every extra
cross sum vanishes by a nontrivial character, before taking any rank. -/
namespace RectangularH3.Wide29.Forest39
open Echo37
noncomputable section
variable {R E K Y F : Type} {q Q T : ℕ} [NeZero q] [NeZero Q] [NeZero T] [Cyclic T]
    [Fintype E] [Fintype K] [Fintype F]

def Frame.signal (B : Frame R E K q) (g : E → K → ℂ) : Row R E → K → ℂ :=
  Sum.elim (fun z k =>
    (if z.2 then -B.heat g z.1 (B.C k)
     else B.heat g z.1 (B.C k)-∑ e, B.grain g z.1 e k) /
       B.value z.1 (.inl z) k) g

variable {B : Frame R E K q} {A : Frame R E (Expanded K F T) Q}
    {holes : Y → E × K} {c : K} {touch : F → K} {index : R → ZMod T}
    {g : E → Expanded K F T → ℂ}
    (I : Insert B A holes c touch index) (M : Blocked holes g)
include I M

theorem Insert.old_signal (i : Row R E) (k : K) :
    A.signal g i (.inl k)=B.signal (restrict g) i k := by
  rcases i with ⟨r,z⟩|e
  · simp only [Frame.signal,Sum.elim_inl,I.observe M r (I.keep k),
      I.grain_old M,I.paired]
  rfl

theorem Insert.new_signal (r : R) (t : Bool) (f : F) (z : ZMod T) :
    A.signal g (.inl (r,t)) (.inr (f,z))=
    B.signal (restrict g) (.inl (r,t)) (touch f)/ph (index r) z := by
  have seam (e : E) : B.grain (restrict g) r e (touch f)=0 := by
    simp only [Frame.grain,M.at_old (I.clean f e),zero_mul]
  simp only [Frame.signal,Sum.elim_inl,I.observe M r (I.repeatAt f z),I.phase,
    grain_new A M,seam,div_div]

theorem Insert.cross_real (r m : R) (ne : m≠r) (t : Bool) :
    ∑ k, A.signal g (.inl (r,t)) k*A.value m (.inl (r,t)) k =
    ∑ k, B.signal (restrict g) (.inl (r,t)) k*B.value m (.inl (r,t)) k := by
  exact copy_sum (index r) (index m) (fun e => ne (I.privateRun e))
    _ _ touch _ _ (I.old_signal M _) (I.paired _ _) (I.new_signal M r t) (I.phase _ _)

#print axioms Insert.old_signal
#print axioms Insert.new_signal
#print axioms Insert.cross_real
end
end RectangularH3.Wide29.Forest39

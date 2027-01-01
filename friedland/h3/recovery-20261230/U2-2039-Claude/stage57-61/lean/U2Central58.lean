import U2Central57
import DuetU2.IntBasisVec
open RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
variable {a b c:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}

/-- A single family of vectors works for all adjacent blocks at once.
    Symbols for the intersection of blocks i and nxt i are counted once. -/
theorem source58 (ne:∀i,prv i≠i) (ji:∀i,nxt i≠i) (jp:∀i,nxt i≠prv i)
    (sz:∀i,d i+d (prv i)+f i+d (nxt i)+f (nxt i)=b):
    ∃ (y:IBPt prv d f→Fin b→ℂ) (X:(i:Fin a)→Fin (d i)→Fin b→ℂ),
      BlockOK y X ∧ ∀i,Ublk y i ⊔ Ublk y (nxt i)=⊤:=by
  let y:IBPt prv d f→Fin b→ℂ:=fun t=>rows57 (d:=d) (f:=f) (prv:=prv) b t.1 t.2
  let X:∀i,Fin (d i)→Fin b→ℂ:=fun i r=>curve57 (A:=ID57 d f) b (.inl ⟨i,r⟩)
  refine ⟨y,X,?_,fun i=>adjacent57 i (nxt i) (ne i) (ji i) (jp i) (sz i)⟩
  intro i
  have hli:LinearIndependent ℂ (fun k:Lab prv d f i=>y ⟨i,k⟩):=by
    apply system57 (tag57 (prv:=prv) (d:=d) (f:=f) i) (tagInj57 i (ne i))
    simp only [Lab57,Fintype.card_sum,Fintype.card_fin]
    have :=sz i
    omega
  let sub:Fin (d i) ⊕ Fin (d (prv i))→Lab prv d f i:=
    Sum.elim Sum.inl (fun x=>.inr (.inl x))
  have inj:Function.Injective sub:=by
    rintro (x|x) (z|z) h <;> simp [sub] at h ⊢ <;> exact h
  have eq:Sum.elim (X i) (X (prv i))=(fun k:Lab prv d f i=>y ⟨i,k⟩) ∘ sub:=by
    funext k;cases k <;> rfl
  refine ⟨hli,by rw [eq]; exact hli.comp _ inj,?_,?_⟩
  · intro r
    exact Submodule.subset_span ⟨.inl r,rfl⟩
  intro r
  exact Submodule.subset_span ⟨.inr (.inl r),rfl⟩

/-- Only the receiver spans are needed once the dimensions are fixed. -/
theorem send58 (hc:0<c) (hpn:∀ i,prv (nxt i)=i)
    (ne:∀i,prv i≠i) (ji:∀i,nxt i≠i) (jp:∀i,nxt i≠prv i)
    (sz:∀i,d i+d (prv i)+f i+d (nxt i)+f (nxt i)=b)
    (lc uo vsc : IBPt prv d f → ℂ) (dst : IBPt prv d f → Fin a)
    (hdist : ∀ j u : IBPt prv d f, j ≠ u → j.1 = u.1 → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u : IBPt prv d f, j.1 = u.1 → lc j = lc u → dst j = dst u)
    {κ3 : Type} [Fintype κ3] (t3i : κ3 → IBPt prv d f) (g3 : κ3 → Fin a)
    (hcv : ∀ g, ∃ (y : IBPt prv d f → Fin b → ℂ) (X : (i : Fin a) → Fin (d i) → Fin b → ℂ)
      (z : IBPt prv d f → Fin c → ℂ), BlockOK y X ∧
      span ℂ (recvSet Sigma.fst nxt lc uo vsc dst y z (fun u => WspC y (X u.1) u.1) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card (IBPt prv d f)):=by
  obtain ⟨y,X,hB,all⟩:=source58 ne ji jp sz
  exact intbasis_vectors (le_refl 2) hc hpn lc uo vsc dst hdist hdst t3i g3
    (fun u=>⟨y,X,hB,all u.1⟩) hcv
#print axioms source58
#print axioms send58
end
end RectangularH3.U2Jan

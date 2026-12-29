import Stage920
import Blend915
namespace RectangularH3.Join914.Packet
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside.Batch
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 96000
variable {a b c r s v p:ℕ} (P:Packet a b c r s v p)

def startP (h:Fin v) : Fin c:=⟨h.val,by have:=P.fr.2.2.1;omega⟩
def endP (h:Fin v) : Fin c:=⟨h.val+v,by have:=P.fr.2.2.1;omega⟩
def sl (h:Fin (c-2*v)) : Fin c:=⟨2*v+h.val,by have:=P.fr.2.2.1;omega⟩
def site : Sites v (c-2*v) → Fin c
  | ⟨.inl h,j⟩=> if j.val=0 then P.startP h else P.endP h
  | ⟨.inr h,_⟩=> P.sl h
theorem siteInj : Function.Injective P.site:=by
  rintro ⟨h|i,j⟩ ⟨g|t,l⟩ e <;> have eq:=congrArg Fin.val e
  · have J:j.val<2:=j.isLt
    have L:l.val<2:=l.isLt
    simp only [site] at eq
    have he:h=g:=by
      apply Fin.ext
      split_ifs at eq <;> simp only [startP,endP] at eq <;> omega
    subst g
    have jl:j=l:=by
      apply Fin.ext
      split_ifs at eq <;> simp only [startP,endP] at eq <;> omega
    subst l
    rfl
  · simp only [site] at eq
    split_ifs at eq <;> simp only [sl,startP,endP] at eq <;> omega
  · simp only [site] at eq
    split_ifs at eq <;> simp only [sl,startP,endP] at eq <;> omega
  simp only [site,sl] at eq
  have he:i=t:=Fin.ext (by omega)
  subst t
  have jl:j=l:=Subsingleton.elim (α:=Fin 1) j l
  subst l
  rfl

def base : Sites v (c-2*v) ≃ Fin c :=
  Equiv.ofBijective P.site (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨P.siteInj,?_⟩
    unfold Sites
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    simp [Zone,Fintype.sum_sum_type,width]
    have:=P.fr.2.2.1
    omega)
theorem sk (d:Fin c):s≤P.G.K d:=by rw [P.sizes];split <;> omega
def rawLabel: Labels c s v → (Σ d,Fin (P.G.K d))
  | .inl (d,i)=>⟨d,Fin.castLE (P.sk d) i⟩
  | .inr h=>⟨P.endP h,⟨s,by rw [P.sizes]; rw [if_pos (by simp only [endP];omega)];omega⟩⟩
theorem labelInj : Function.Injective P.rawLabel:=by
  rintro (⟨d,i⟩|h) (⟨e,j⟩|t) eq <;>
    have fst:=congrArg Sigma.fst eq <;>
    have snd:=congrArg (fun y:Σ d,Fin (P.G.K d)=>y.2.val) eq <;>
    simp only [rawLabel,Fin.val_castLE] at fst snd
  · have ij:i=j:=Fin.ext snd
    rw [ij,fst]
  · omega
  · omega
  have u:=congrArg Fin.val fst
  simp only [endP] at u
  rw [show h=t from Fin.ext (by omega)]
def idx : Labels c s v ≃ Fin r:=
  Equiv.ofBijective (fun x=>P.G.mark (P.rawLabel x)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨P.G.mark.injective.comp P.labelInj,?_⟩
    simpa [Labels] using P.fr.2.2.2.2.2.1)
#print axioms idx
#print axioms base
#check Fin.sum_univ_eq_sum_range
end
end RectangularH3.Join914.Packet

import FBV4GlobalMarkBlockBasicV3_2039

/- One genuine coordinate seed for the FULL global true radial matrix.
   In each original block reserve its actual fixed marked product (if
   marked) and choose the other ordinary products as distinct actual
   Cartesian cells.  No rank computation is used. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
local notation "MK" => Fin 6

def v4BlockCellCount (c:Fin 3) (z:V4BlockIndex c):Nat:=
  v4a c*(v4block c z).width

theorem v4BlockCellCount_pos (c:Fin 3) (z:V4BlockIndex c):0<v4BlockCellCount c z:=by
  fin_cases c <;> fin_cases z <;> decide +kernel

def v4BlockOrdEmbed (c:Fin 3) (z:V4BlockIndex c):Fin (v4ordinary c z)↪Fin (v4BlockCellCount c z):=
  Fin.castLEEmb (by dsimp [v4ordinary,v4BlockCellCount];omega)

theorem v4BlockOrd_lt (c:Fin 3) (z:V4BlockIndex c) (marked:(v4block c z).marked=1) (o:Fin (v4ordinary c z)):
    o.val<v4BlockCellCount c z-1:=by
  have h:=o.isLt
  dsimp only [v4ordinary,v4BlockCellCount] at *
  omega

noncomputable def v4BlockCellEquiv (c:Fin 3) (z:V4BlockIndex c):
    Fin (v4BlockCellCount c z)≃V4A c×Fin ((v4block c z).width):=
  Fintype.equivOfCardEq (by simp [v4BlockCellCount,Fintype.card_prod])

def v4BlockMarkCell (c:Fin 3) (z:V4BlockIndex c) (hm:(v4block c z).marked=1):
    V4A c×Fin ((v4block c z).width):=
  (v4axisA c (.inl (v4MarkOfBlock c z hm)),⟨0,by simp [v4block]⟩)

noncomputable def v4BlockOrdPerm (c:Fin 3) (z:V4BlockIndex c):Fin (v4BlockCellCount c z)≃Fin (v4BlockCellCount c z):=
  if hm:(v4block c z).marked=1 then
    Equiv.swap ⟨v4BlockCellCount c z-1,by have h:=v4BlockCellCount_pos c z;omega⟩
      ((v4BlockCellEquiv c z).symm (v4BlockMarkCell c z hm))
  else Equiv.refl _

noncomputable def v4BlockOrdCell (c:Fin 3) (z:V4BlockIndex c):
    Fin (v4ordinary c z)↪(V4A c×Fin ((v4block c z).width)):=
  (v4BlockOrdEmbed c z).trans ((v4BlockOrdPerm c z).trans (v4BlockCellEquiv c z)).toEmbedding

theorem v4BlockOrd_avoids_mark (c:Fin 3) (z:V4BlockIndex c) (hm:(v4block c z).marked=1)
    (o:Fin (v4ordinary c z)):v4BlockOrdCell c z o≠v4BlockMarkCell c z hm:=by
  intro eq
  have h:=congrArg (v4BlockCellEquiv c z).symm eq
  have hh:(v4BlockOrdPerm c z) (v4BlockOrdEmbed c z o)=(v4BlockCellEquiv c z).symm (v4BlockMarkCell c z hm):=by
    simpa [v4BlockOrdCell] using h
  let last:Fin (v4BlockCellCount c z):=⟨v4BlockCellCount c z-1,by have h:=v4BlockCellCount_pos c z;omega⟩
  have e:(v4BlockOrdPerm c z) last=(v4BlockCellEquiv c z).symm (v4BlockMarkCell c z hm):=by
    simp [v4BlockOrdPerm,hm,last]
  have same:= (v4BlockOrdPerm c z).injective (hh.trans e.symm)
  have val:=congrArg Fin.val same
  have lt:=v4BlockOrd_lt c z hm o
  change o.val=v4BlockCellCount c z-1 at val
  omega

noncomputable def v4OrdRadialCell (c:Fin 3) (o:V4Ordinary c):V4A c×V4B c:=
  ((v4BlockOrdCell c o.1 o.2).1,v4BEquiv c ⟨o.1,(v4BlockOrdCell c o.1 o.2).2⟩)

theorem v4OrdRadialCell_injective (c:Fin 3):Function.Injective (v4OrdRadialCell c):=by
  rintro ⟨z,o⟩ ⟨z',o'⟩ h
  have hb: (⟨z,(v4BlockOrdCell c z o).2⟩:V4BCells c)=⟨z',(v4BlockOrdCell c z' o').2⟩:=
    (v4BEquiv c).injective (congrArg Prod.snd h)
  have hz:=congrArg Sigma.fst hb
  subst z'
  have ha:=congrArg Prod.fst h
  have hc:=congrArg (fun x:V4BCells c=>x.2.val) hb
  have same:v4BlockOrdCell c z o=v4BlockOrdCell c z o':=Prod.ext ha (Fin.ext hc)
  rw [(v4BlockOrdCell c z).injective same]

theorem v4OrdRadialCell_avoids_mark (c:Fin 3) (o:V4Ordinary c) (k:MK):
    v4OrdRadialCell c o≠physicalFixedCell (v4axisA c) (v4axisB c) k:=by
  rintro h
  rcases o with ⟨z,o⟩
  have hb: (⟨z,(v4BlockOrdCell c z o).2⟩:V4BCells c)=v4markB c k:=
    (v4BEquiv c).injective ((congrArg Prod.snd h).trans (v4BCell_mark_read c k).symm)
  have hz:z=v4markBlock c k:=congrArg Sigma.fst hb
  subst z
  have hm:(v4block c (v4markBlock c k)).marked=1:=(v4mark_of_block c _).mpr ⟨k,rfl⟩
  have ha:=congrArg Prod.fst h
  have hc:=congrArg (fun x:V4BCells c=>x.2.val) hb
  have markEq:v4MarkOfBlock c (v4markBlock c k) hm=k:=Fin.ext rfl
  apply v4BlockOrd_avoids_mark c _ hm o
  apply Prod.ext
  · simpa [v4BlockMarkCell,markEq,physicalFixedCell,physicalCellEquiv,physicalCellCore] using ha
  · exact Fin.ext hc

noncomputable def v4RadialSampleCell (c:Fin 3):V4Rad c→V4A c×V4B c:=
  Sum.elim (physicalFixedCell (v4axisA c) (v4axisB c)) (v4OrdRadialCell c) ∘ (v4labelEquiv c).symm

theorem v4RadialSampleCell_injective (c:Fin 3):Function.Injective (v4RadialSampleCell c):=by
  intro l l' eq
  apply (v4labelEquiv c).symm.injective
  rcases h:(v4labelEquiv c).symm l with s|o <;> rcases h':(v4labelEquiv c).symm l' with s'|o'
  · have hh:physicalFixedCell (v4axisA c) (v4axisB c) s=physicalFixedCell (v4axisA c) (v4axisB c) s':=by
      simpa [v4RadialSampleCell,h,h'] using eq
    exact congrArg Sum.inl (Sum.inl.inj ((physicalCellEquiv (v4axisA c) (v4axisB c)).injective hh))
  · exfalso
    apply v4OrdRadialCell_avoids_mark c o' s
    simpa [v4RadialSampleCell,h,h'] using eq.symm
  · exfalso
    apply v4OrdRadialCell_avoids_mark c o s'
    simpa [v4RadialSampleCell,h,h'] using eq
  · have hh:v4OrdRadialCell c o=v4OrdRadialCell c o':=by simpa [v4RadialSampleCell,h,h'] using eq
    exact congrArg Sum.inr (v4OrdRadialCell_injective c hh)

noncomputable def v4RadialSample (c:Fin 3):V4Vars c→ℂ:=
  Sum.elim (fun oa=>if oa.2=(v4OrdRadialCell c oa.1).1 then 1 else 0)
    (fun ob=>if ob.2=(v4OrdRadialCell c ob.1).2 then 1 else 0)

theorem v4RadialSample_read (c:Fin 3) (l:V4Rad c) (t:V4A c×V4B c):
    ((v4TrueRadialMatrix c).map (MvPolynomial.eval (v4RadialSample c))) l t=
      if v4RadialSampleCell c l=t then 1 else 0:=by
  classical
  rcases h:(v4labelEquiv c).symm l with k|o
  · by_cases ha:t.1=v4axisA c (.inl k) <;> by_cases hb:t.2=v4axisB c (.inl k) <;>
      simp [v4TrueRadialMatrix,ambientRadial,v4Xr,v4Yr,h,v4RadialSampleCell,
        physicalFixedCell,physicalCellEquiv,physicalCellCore,Prod.ext_iff,ha,hb,eq_comm]
  · have supp:v4blockB c (v4OrdRadialCell c o).2=v4blockO c o:=by
      simp [v4OrdRadialCell,v4blockB,v4blockO]
    by_cases ha:t.1=(v4OrdRadialCell c o).1 <;> by_cases hb:t.2=(v4OrdRadialCell c o).2
    · have hs:v4blockB c t.2=v4blockO c o:=hb ▸ supp
      simp [v4TrueRadialMatrix,ambientRadial,v4Xr,v4Yr,h,v4X,v4Y,blockXPoly,blockYPoly,
        v4RadialSample,v4RadialSampleCell,ha,hb,hs,Prod.ext_iff,eq_comm]
    · simp [v4TrueRadialMatrix,ambientRadial,v4Xr,v4Yr,h,v4X,v4Y,blockXPoly,blockYPoly,
        v4RadialSample,v4RadialSampleCell,ha,hb,Prod.ext_iff,eq_comm]
    · simp [v4TrueRadialMatrix,ambientRadial,v4Xr,v4Yr,h,v4X,v4Y,blockXPoly,blockYPoly,
        v4RadialSample,v4RadialSampleCell,ha,hb,Prod.ext_iff,eq_comm]
    · simp [v4TrueRadialMatrix,ambientRadial,v4Xr,v4Yr,h,v4X,v4Y,blockXPoly,blockYPoly,
        v4RadialSample,v4RadialSampleCell,ha,hb,Prod.ext_iff,eq_comm]

/-- Exact full true global radial onto at actual pure coordinate marks. -/
theorem v4_true_radial_sample_onto (c:Fin 3):
    ∃u:V4Vars c→ℂ,Function.Surjective ((v4TrueRadialMatrix c).map (MvPolynomial.eval u)).mulVec :=by
  let e:V4Rad c↪(V4A c×V4B c):=⟨v4RadialSampleCell c,v4RadialSampleCell_injective c⟩
  refine ⟨v4RadialSample c,?_⟩
  have he:(v4TrueRadialMatrix c).map (MvPolynomial.eval (v4RadialSample c))=receiverSelect (K:=ℂ) e:=by
    ext l t
    exact v4RadialSample_read c l t
  rw [he]
  exact receiverSelect_onto e

#print axioms v4BlockOrd_avoids_mark
#print axioms v4OrdRadialCell_injective
#print axioms v4OrdRadialCell_avoids_mark
#print axioms v4RadialSample_read
#print axioms v4_true_radial_sample_onto
end
end RectangularH3.FBOriginalV24

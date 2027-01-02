import U2Routed86
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
open CentralRate Submission
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
variable {a b c t n s m D z:ℕ} {T:Table}


def readGroup (u:Idx T a ↪ Fin n) (s:Fin n → ℂ) (i:Fin a) : C (T.M i.val) :=
  fun j=>s (u ⟨i,j⟩)

theorem same_slopes {U:Fin a → Submodule ℂ (C b)}
    (h:∀i, Here T z U i) (u:Idx T a ↪ Fin n) (s:Fin n → ℂ)
    (inj:Function.Injective s) :
    ∃ D:Assembly T a b z U, (∀ i,(D.S i).s=readGroup u s i) ∧
      (∀ i j,(D.S i).x=(D.S j).x ∧ (D.S i).y=(D.S j).y) ∧ D.Restore := by
  obtain ⟨x,hx⟩ := (Set.finite_range s).exists_notMem
  obtain ⟨y,hy⟩ := ((Set.finite_range s).insert x).exists_notMem
  have sl (i:Fin a) : Slopes (readGroup u s i) x y := by
    refine ⟨?_,fun j e=>hx ⟨u ⟨i,j⟩,e⟩,fun j e=>hy (.inr ⟨u ⟨i,j⟩,e⟩),fun e=>hy (.inl e.symm)⟩
    intro j k e
    have eq : (⟨i,j⟩:Idx T a)=⟨i,k⟩ := u.injective (inj e)
    exact eq_of_heq (Sigma.mk.inj eq).2
  let S := fun i:Fin a =>
    (⟨p T z i.val,decide (e T z i.val=1),readGroup u s i,x,y,sl i⟩ : Slope54 (T.M i.val))
  choose f hf using fun i => made (S:=S i) (h i _ _ _ (sl i))
  let D : Assembly T a b z U := ⟨S,fun _ => ⟨rfl,rfl⟩,f,hf⟩
  exact ⟨D,fun _=>rfl,fun _ _=>⟨rfl,rfl⟩,D.restore⟩

/-- Receiver coordinates in (86) and the assembly in (77) use the same
    physical points, for both the first slope and the velocity. -/
theorem same_rows {i:Fin a} {u:Idx T a ↪ Fin n} (slots:SlotsOf T a n u)
    {U:Fin a → Submodule ℂ (C b)} (G:Assembly T a b z U) (V:Data n b c ℂ)
    (shared:∀ i,(G.S i).s=readGroup u V.s i)
    (E:Net T a b c n z i.val) (place:Layout T a b c n z i.val E)
    (A:Local ℂ (site T z i.val))
    (hp:(site T z i.val).P≤T.M i.val) :
    ∀ j, (E.wired V A).M.s j=(G.S i).s (Fin.castLE hp j) ∧
      (E.wired V A).M.v j=readGroup u V.v i (Fin.castLE hp j) := by
  obtain ⟨w,o,ho,ep⟩:=place.1
  intro j
  have eq:E.key j=u ⟨i,Fin.castLE hp j⟩ := by
    apply Fin.ext
    rw [Physical.Circuit.key,E.pair.same,ep,(addresses w o ho).2.2.2.1,slots]
    simp [addr]
  rw [shared]
  exact ⟨congrArg V.s eq,congrArg V.v eq⟩

def Aligned (T:Table) (a b c n z:ℕ) :=
  ∃ (V:Data n b c ℂ) (x:Coord → ℂ),
    Regular V.A ∧ Regular V.Z ∧ Function.Injective V.s ∧
    (∃ u : Idx T a ↪ Fin n, SlotsOf T a n u ∧
      ∃ D : Assembly T a b z (blocks u V.A), (∀ i,(D.S i).s=readGroup u V.s i) ∧
        (∀ i j,(D.S i).x=(D.S j).x ∧ (D.S i).y=(D.S j).y) ∧ D.Restore) ∧ Applied a z T V x

theorem aligned (env : CentralCycle.Params a b c t n s m D)
    (test : ChecksRep (tab a b c t n s m D) a z) (rt : Rate (tab a b c t n s m D) a b z) :
    Aligned (tab a b c t n s m D) a b c n z := by
  let R:=tab a b c t n s m D
  let h := fun i:Fin a => tab_ok env test i.isLt
  obtain ⟨x,hx⟩:=(together86 env test).get
  have obtainE (i:Fin a) : ∃ E:Net R a b c n z i.val, Layout R a b c n z i.val E :=
    layout (fit env test i.isLt) rfl (h i)
  choose E f using obtainE
  have run (i:Fin a) := (E i).run_open (h i) ((own R a z i.val).ev x)
    (atU (spareY R a z i.val) x) (hx i)

  have lo:=env.lo
  obtain ⟨u,hu⟩ := label (T:=R) (n:=n) (by omega : 0<a) (fun _ => rfl)
  have flags := wired_open lo env.up rt u c
  have common := all_open (n:=n) (b:=b) (c:=c) (fun j:Fin 0 => Fin.elim0 j)
  obtain ⟨y,⟨d,e,k,_⟩,g,r⟩:=(common.both (flags.both (Often.all run))).get
  let V:=Physical.read y (Physical.universal n b c)
  obtain ⟨F,f1,f2,fr⟩ := same_slopes g u V.s k
  refine ⟨V,x,d,e,k,⟨u,hu,F,f1,f2,fr⟩,?_⟩
  intro i
  have det:=(r i).1
  exact ⟨h i,E i,f i,det,(E i).independent_basic V.A det,(E i).geometric V.A det,
    (E i).pair.projected _ _ _ _ (r i).2⟩


def AlignedBand (a b t : ℕ) : Prop :=
  let T := instanceTable a b t
  let c := a+b-2+t
  let n := expected a b c
  ∃ z, z≤120 ∧ z%15=0 ∧ ChecksRep T a z ∧ LocalGate.High86 T a z ∧ Aligned T a b c n z

theorem aligned_high (co : Core a b t) (hi : High a b t) : AlignedBand a b t := by
  obtain ⟨lo,up,hb,ht,hu,_,_⟩ := co
  obtain ⟨_,z,small,dv,test,local86⟩ := hi
  let L := a+b-2
  let c := L+t
  let r0 := (a*b*c+(2*L+t-1))/(2*L+t)
  let m := r0/a
  let D := 2*m-b
  let s := r0*(L+c)-a*b*c
  have hl : L+2=a+b := by unfold L;omega
  have rt : t≤b := by omega
  have rr : r0=(a*b*c+(L+c-1))/(L+c) := by
    rw [show L+c=2*L+t by omega]
  obtain ⟨deficit,bd,ss⟩ := CentralRounding.rounded lo hb hl rr rfl (show s=_ from rfl)
  obtain ⟨pos,_,_,dt⟩ := removeFloors lo hb hl up ht rt rfl (show m=_ from rfl)
  have dl : b+D=2*m := by unfold D;omega
  have env : CentralCycle.Params a b c t r0 s m D :=
    ⟨lo,up,hb,rfl,dl,by omega,rt,dt,ss,by omega,deficit,by unfold L at *;omega⟩

  have he : expected a b (a+b-2+t)=r0 := (LowLayout.expect lo).symm
  unfold AlignedBand
  dsimp only
  rw [he]
  exact ⟨z,small,dv,test,local86,aligned env test (rate lo test)⟩
theorem aligned_upper (co : Core a b t) (edge : ¬Edge a b t) (frac : 43*b<100*t) :
    AlignedBand a b t := by
  apply aligned_high co
  exact (cases_of_left co edge).resolve_left (fun low => Nat.not_le.mpr frac low.1)


theorem aligned8 : AlignedBand 8 20000 13337 := by
  obtain ⟨co,edge,_,high⟩ := high_nonempty
  exact aligned_upper co edge high.1

#print axioms same_slopes
#print axioms same_rows
#print axioms aligned
#print axioms aligned_upper
#print axioms aligned8
end
end RectangularH3.U2Jan.High77

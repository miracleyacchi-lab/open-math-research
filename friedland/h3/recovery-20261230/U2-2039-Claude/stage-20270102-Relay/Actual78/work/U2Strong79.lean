import U2Max79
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



theorem uniform_slopes {U:Fin a → Submodule ℂ (C b)}
    (h:∀i, Here79 T z U i) (u:Idx T a ↪ Fin n) (s:Fin n → ℂ)
    (inj:Function.Injective s) :
    ∃ D:Assembly T a b z U, (∀ i,(D.S i).s=readGroup u s i) ∧
      (∀ i j,(D.S i).x=(D.S j).x ∧ (D.S i).y=(D.S j).y) ∧ D.Restore ∧ D.Large ∧ D.Flexible := by
  obtain ⟨x,hx⟩ := (Set.finite_range s).exists_notMem
  obtain ⟨y,hy⟩ := ((Set.finite_range s).insert x).exists_notMem
  have sl (i:Fin a) : Slopes (readGroup u s i) x y := by
    refine ⟨?_,fun j e=>hx ⟨u ⟨i,j⟩,e⟩,fun j e=>hy (.inr ⟨u ⟨i,j⟩,e⟩),fun e=>hy (.inl e.symm)⟩
    intro j k e
    have eq : (⟨i,j⟩:Idx T a)=⟨i,k⟩ := u.injective (inj e)
    exact eq_of_heq (Sigma.mk.inj eq).2
  let S := fun i:Fin a =>
    (⟨p T z i.val,decide (e T z i.val=1),readGroup u s i,x,y,sl i⟩ : Slope54 (T.M i.val))
  choose f hf using fun i => made79 (S:=S i) (h i _ _ _ (sl i))
  let D : Assembly T a b z U := ⟨S,fun _ => ⟨rfl,rfl⟩,f,fun i=>(hf i).1⟩
  exact ⟨D,fun _=>rfl,fun _ _=>⟨rfl,rfl⟩,D.restore,(fun i=>(hf i).2.1),fun i=>(hf i).2.2⟩

def Strong79 (T:Table) (a b c n z:ℕ) :=
  ∃ (V:Data n b c ℂ) (x:Coord → ℂ),
    Regular V.A ∧ Regular V.Z ∧ Function.Injective V.s ∧
    (∃ u : Idx T a ↪ Fin n, SlotsOf T a n u ∧
      ∃ D : Assembly T a b z (blocks u V.A), (∀ i,(D.S i).s=readGroup u V.s i) ∧
        (∀ i j,(D.S i).x=(D.S j).x ∧ (D.S i).y=(D.S j).y) ∧ D.Restore ∧ D.Large ∧ D.Flexible) ∧ Applied a z T V x

theorem strong79 (room:Room78 (tab a b c t n s m D) a b z)
    (env : CentralCycle.Params a b c t n s m D)
    (test : ChecksRep (tab a b c t n s m D) a z) (rt : Rate (tab a b c t n s m D) a b z) :
    Strong79 (tab a b c t n s m D) a b c n z := by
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
  have flags := wired_open79 room lo env.up rt u c
  have common := all_open (n:=n) (b:=b) (c:=c) (fun j:Fin 0 => Fin.elim0 j)
  obtain ⟨y,⟨d,e,k,_⟩,g,r⟩:=(common.both (flags.both (Often.all run))).get
  let V:=Physical.read y (Physical.universal n b c)
  obtain ⟨F,f1,f2,fr,hh⟩ := uniform_slopes g u V.s k
  refine ⟨V,x,d,e,k,⟨u,hu,F,f1,f2,fr,hh⟩,?_⟩
  intro i
  have det:=(r i).1
  exact ⟨h i,E i,f i,det,(E i).independent_basic V.A det,(E i).geometric V.A det,
    (E i).pair.projected _ _ _ _ (r i).2⟩


def Strong79Band (a b t : ℕ) : Prop :=
  let T := instanceTable a b t
  let c := a+b-2+t
  let n := expected a b c
  ∃ z, z≤120 ∧ z%15=0 ∧ ChecksRep T a z ∧ LocalGate.High86 T a z ∧ Strong79 T a b c n z

theorem strong79_high (co : Core a b t) (hi : High a b t) : Strong79Band a b t := by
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
  unfold Strong79Band
  dsimp only
  rw [he]
  exact ⟨z,small,dv,test,local86,strong79 (enough78 lo test) env test (rate lo test)⟩
theorem strong79_upper (co : Core a b t) (edge : ¬Edge a b t) (frac : 43*b<100*t) :
    Strong79Band a b t := by
  apply strong79_high co
  exact (cases_of_left co edge).resolve_left (fun low => Nat.not_le.mpr frac low.1)


theorem strong79_example : Strong79Band 8 20000 13337 := by
  obtain ⟨co,edge,_,high⟩ := high_nonempty
  exact strong79_upper co edge high.1

#print axioms uniform_slopes
#print axioms strong79
#print axioms strong79_upper
#print axioms strong79_example
end
end RectangularH3.U2Jan.High77


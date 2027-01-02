import U2Reproject77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 19000000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

theorem pivot_regular {J:Type} {k:ℕ} (C:Chart (Fin n) J b k)
    {Y:Matrix (Fin n) (Fin b) ℂ} (reg:Regular Y) : (C.pivot Y).det≠0 := by
  have hj:Function.Injective C.front := by
    intro x y e
    exact Sum.inl.inj (C.col.injective e)
  have hk:Function.Injective C.kill := by
    intro x y e
    exact Sum.inl.inj (C.row.injective e)
  have h:=Fintype.card_le_of_injective _ hj
  simp only [Fintype.card_fin] at h
  exact reg ⟨C.d,by omega⟩ ⟨C.kill,hk⟩ ⟨C.front,hj⟩

def Transfer {U:Fin a → Submodule ℂ (C b)} (u:Idx T a ↪ Fin n) (D:Assembly T a b z U)
    (V:Data n b c ℂ) (Y:Matrix (Fin n) (Fin b) ℂ) (x:Coord → ℂ) :=
  ∀ i:Fin a, ∃ (h:(site T z i.val).Ok) (E:Net T a b c n z i.val)
      (hp:(site T z i.val).P≤T.M i.val),
    let A:=E.wired V ((own T a z i.val).ev x)
    Layout T a b c n z i.val E ∧
    (∀ j, A.M.s j=(D.S i).s (Fin.castLE hp j) ∧
      A.M.v j=readGroup u V.v i (Fin.castLE hp j)) ∧
    E.pair.Projected h A V.A V.Z ∧
    (E.pair.left.pivot V.A).det≠0 ∧ (E.pair.left.pivot Y).det≠0 ∧
    E.pair.left.IsQuotient Y ∧
    (∀ w, (E.pair.left.pivot V.A).det • E.pair.left.projection Y w=
          (E.pair.left.pivot Y).det • E.pair.left.projection V.A w) ∧
    (∀ C:Local ℂ (site T z i.val), E.pair.Projected h C Y V.Z ↔
      Ranked h C (fun j => E.pair.left.projection Y (Y (E.pair.right.keep j)))
        (fun j => E.pair.right.projection V.Z (V.Z (E.pair.right.keep j))))

theorem transfer {u:Idx T a ↪ Fin n} (slots:SlotsOf T a n u) (V:Data n b c ℂ)
    (reg:Regular V.A) (D:Assembly T a b z (blocks u V.A))
    (shared:∀ i,(D.S i).s=readGroup u V.s i) (x:Coord → ℂ)
    (ap:Applied a z T V x) : Transfer u D V (D.rebase u V.A) x := by
  intro i
  obtain ⟨h,E,p0,_,_,_,proj⟩:=ap i
  have hp:(site T z i.val).P≤T.M i.val := by
    obtain ⟨w,_⟩:=p0.1
    have e:=w.split i.val i.isLt
    change p T z i.val + CentralPlan.e T z i.val≤T.M i.val
    omega
  have ok:=pivot_regular E.pair.left reg
  have eq:E.pair.left.dropped (D.rebase u V.A)=E.pair.left.dropped V.A := by
    unfold Chart.dropped
    rw [kill_block u slots E.pair p0.1,kill_block u slots E.pair p0.1,D.blocks_eq]
  obtain ⟨v,q,g⟩:=Chart.reproject ok eq
  exact ⟨h,E,hp,p0,same_rows slots D V shared E p0 _ hp,proj,ok,v,q,g,
    fun _=>⟨fun t=>t.2.2,fun t=>⟨q,proj.2.1,t⟩⟩⟩

def SharedBasis (T:Table) (a b c n z:ℕ) :=
  ∃ (V:Data n b c ℂ) (x:Coord → ℂ) (u:Idx T a ↪ Fin n)
    (D:Assembly T a b z (blocks u V.A)) (Y:Matrix (Fin n) (Fin b) ℂ),
    Regular V.A ∧ Regular V.Z ∧ Function.Injective V.s ∧ SlotsOf T a n u ∧
    (∀ i,(D.S i).s=readGroup u V.s i) ∧ D.Restore ∧ Applied a z T V x ∧
    Y=D.rebase u V.A ∧ blocks u Y=blocks u V.A ∧
    (∀ i w, weighted u Y i w=(D.f i).φ w) ∧
    (∀ i w, w∈(D.f i).W ↔ weighted u Y i w∈blocks u Y (next59 i)) ∧
    Transfer u D V Y x

theorem of_aligned (h:Aligned T a b c n z) : SharedBasis T a b c n z := by
  obtain ⟨V,x,hA,hZ,hv,⟨u,slots,D,ss,_,fr⟩,ap⟩:=h
  exact ⟨V,x,u,D,D.rebase u V.A,hA,hZ,hv,slots,ss,fr,ap,rfl,D.blocks_eq _ _,
    D.weighted_eq _ _,D.exact_intersection _ _,transfer slots V hA D ss x ap⟩

def SharedBand (a b t:ℕ) :=
  let T := instanceTable a b t
  let c := a+b-2+t
  let n := expected a b c
  ∃ z, z≤120 ∧ z%15=0 ∧ ChecksRep T a z ∧ LocalGate.High86 T a z ∧ SharedBasis T a b c n z

theorem shared_upper (co:Core a b t) (edge:¬Edge a b t) (frac:43*b<100*t) :
    SharedBand a b t := by
  obtain ⟨z,l,r,check,h,good⟩:=aligned_upper co edge frac
  exact ⟨z,l,r,check,h,of_aligned good⟩

theorem shared8 : SharedBand 8 20000 13337 := by
  obtain ⟨z,l,r,check,h,good⟩:=aligned8
  exact ⟨z,l,r,check,h,of_aligned good⟩

#print axioms pivot_regular
#print axioms transfer
#print axioms shared_upper
#print axioms shared8
#print axioms obstruction_realized
end
end RectangularH3.U2Jan.High77

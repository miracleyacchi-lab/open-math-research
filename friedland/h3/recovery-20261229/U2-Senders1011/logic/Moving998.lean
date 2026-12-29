import Lift997
open Module
noncomputable section
namespace RectangularH3.U2Sector40
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {V P X Y : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [Fintype P]

def line998 (A B:X→ₗ[ℂ]Y) : (ℂ × ℂ)→ₗ[ℂ] X→ₗ[ℂ]Y where
  toFun c:=c.1 • A+c.2 • B
  map_add' c d:=by simp only [Prod.fst_add,Prod.snd_add,add_smul];abel
  map_smul' c d:=by simp only [Prod.smul_fst,Prod.smul_snd,smul_add,
    RingHom.id_apply,smul_eq_mul,mul_smul]

theorem combine998 [FiniteDimensional ℂ X] {M N:Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ M]
    (A B:X→ₗ[ℂ]Y) (C D:M→ₗ[ℂ]N)
    (ok:Function.Injective A) (test:Function.Injective D) :
    ∃ c:ℂ × ℂ,Function.Injective (c.1 • A + c.2 • B) ∧ Function.Injective (c.1 • C+c.2 • D) := by
  apply jointMaps49 (line998 A B) (line998 C D)
  · exact ⟨(1,0),by simpa [line998] using ok⟩
  · exact ⟨(0,1),by simpa [line998] using test⟩

def sum998 (B:P→Submodule ℂ V) (H:P→V→ₗ[ℂ]V) :
    (Submodule.pi Set.univ B)→ₗ[ℂ]V where
  toFun f:=∑i,H i (f.val i)
  map_add' f g:=by simp [Finset.sum_add_distrib]
  map_smul' c f:=by simp [Finset.smul_sum]

variable [FiniteDimensional ℂ V]
/-- Vary columns while keeping a fixed space of source relations. A second
injectivity condition can be imposed at the same time by an open pencil. -/
theorem moving998 {M N:Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] (B:P→Submodule ℂ V) (U:Submodule ℂ (P→V))
    (src:∀f,f∈U ↔ (∀i,f i∈B i) ∧ (∑i,f i)=0)
    (H:P→V→ₗ[ℂ]V) (sum:∀u:U,(∑i,H i (u.val i))=0)
    (C D:M→ₗ[ℂ]N) (test:Function.Injective D) :
    ∃ c:ℂ × ℂ, Function.Injective (c.1 • C+c.2 • D) ∧
     ∀f:P→V,(∀i,f i∈B i) → (∑i,(c.1 • f i+c.2 • H i (f i)))=0 → f∈U := by
  let S:=Submodule.pi Set.univ B
  have sub:U≤S:=fun f h i _=>((src f).mp h).1 i
  obtain ⟨p,left⟩:=LinearMap.exists_leftInverse_of_injective U.subtype
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  have pin (u:U):p u.val=u:=DFunLike.congr_fun left u
  let A: S→ₗ[ℂ] V×U := (sum998 B (fun _=>LinearMap.id)).prod (p.comp S.subtype)
  let L: S→ₗ[ℂ] V×U := (sum998 B H).prod 0
  have one (f:S):A f=(∑i,f.val i,p f.val):=rfl
  have two (f:S):L f=(∑i,H i (f.val i),0):=rfl
  have ok:Function.Injective A:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f zero
    rw[one] at zero
    have hf:f.val∈U:=(src _).mpr ⟨fun i=>f.property i (Set.mem_univ _),congrArg Prod.fst zero⟩
    have h:(⟨f.val,hf⟩:U)=0:=(pin ⟨f.val,hf⟩).symm.trans (congrArg Prod.snd zero)
    exact Subtype.ext (congrArg (fun z:U=>z.val) h)
  obtain ⟨c,ci,ct⟩:=combine998 A L C D ok test
  refine ⟨c,ct,?_⟩
  intro f mem zero
  let x:S:=⟨f,fun i _=>mem i⟩
  let u:U:=p f
  let y:S:=⟨u.val,sub u.property⟩
  have eq:x=y:=by
    apply ci
    rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,LinearMap.smul_apply,one,one,two,two]
    apply Prod.ext
    · change c.1 • (∑i,f i)+c.2 • (∑i,H i (f i))=
        c.1 • (∑i,u.val i)+c.2 • (∑i,H i (u.val i))
      rw [((src _).mp u.property).2,sum u,smul_zero,smul_zero,add_zero,
        Finset.smul_sum,Finset.smul_sum,←Finset.sum_add_distrib]
      exact zero
    change c.1 • p f+c.2 • (0:U)=c.1 • p u.val + c.2 • (0:U)
    rw [pin]
  have val:f=u.val:=congrArg Subtype.val eq
  rw [val]; exact u.property

#print axioms moving998
end RectangularH3.U2Sector40

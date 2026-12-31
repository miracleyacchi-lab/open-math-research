import FAV24PacketIndices2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

structure IncGraph (b k:Nat) where
 sel : Fin k↪Fin b
 extra : Fin k→Option (Fin b)
 extraOutside : ∀i u,extra i=some u→u∉Set.range sel
 extraInjective : ∀i j u,extra i=some u→extra j=some u→i=j

variable {b k:Nat} (G:IncGraph b k)
abbrev IncGraphFree := {u:Fin b//u∉Set.range G.sel}

def incGraphQ : Matrix (Fin b) (Fin k) ℂ:=fun u i=>
 (if u=G.sel i then 1 else 0)-(if G.extra i=some u then 1 else 0)

theorem incGraphQ_read (v:Fin b→ℂ) (i:Fin k) :
 Matrix.vecMul v (incGraphQ G) i =
 v (G.sel i)-(match G.extra i with | none=>0 | some u=>v u) := by
 classical
 change (∑u:Fin b,v u*((if u=G.sel i then 1 else 0)-(if G.extra i=some u then 1 else 0)))=_
 simp only [mul_sub,Finset.sum_sub_distrib]
 have hsel : (∑u:Fin b,v u*(if u=G.sel i then 1 else 0))=v (G.sel i) := by
   rw [Finset.sum_eq_single (G.sel i)]
   · simp
   · intro u _ hn; simp [hn]
   · simp
 rw [hsel]
 cases he:G.extra i with
 | none => simp
 | some u =>
   have hx : (∑w:Fin b,v w*(if G.extra i=some w then 1 else 0))=v u := by
     rw [Finset.sum_eq_single u]
     · simp [he]
     · intro w _ hn
       have hs:G.extra i≠some w:=fun h=>hn ((Option.some.inj (he.symm.trans h)).symm)
       simp [hs]
     · simp
   rw [he] at hx
   rw [hx]

def incGraphBasis (w:IncGraphFree G) : Fin b→ℂ :=
 Function.extend G.sel (fun i=>if G.extra i=some w.val then 1 else 0)
   (fun u=>if u=w.val then 1 else 0)

theorem incGraphBasis_sel (w:IncGraphFree G) (i:Fin k) :
 incGraphBasis G w (G.sel i)=if G.extra i=some w.val then 1 else 0 := by
 unfold incGraphBasis
 rw [G.sel.injective.extend_apply]

theorem incGraphBasis_free (w u:IncGraphFree G) :
 incGraphBasis G w u.val=if u.val=w.val then 1 else 0 := by
 unfold incGraphBasis
 rw [Function.extend_apply' _ _ _ u.property]

theorem incGraphBasis_kill (w:IncGraphFree G) :
 Matrix.vecMul (incGraphBasis G w) (incGraphQ G)=0 := by
 classical
 funext i
 change Matrix.vecMul (incGraphBasis G w) (incGraphQ G) i=0
 rw [incGraphQ_read,incGraphBasis_sel]
 cases he:G.extra i with
 | none => simp
 | some u =>
   have hu:u∉Set.range G.sel:=G.extraOutside i u he
   change (if some u=some w.val then 1 else 0)-incGraphBasis G w u=0
   rw [show incGraphBasis G w u=(if u=w.val then 1 else 0) from
     incGraphBasis_free G w ⟨u,hu⟩]
   by_cases hh:u=w.val <;> simp [hh]

theorem incGraphBasis_expand (v:Fin b→ℂ)
 (hv:Matrix.vecMul v (incGraphQ G)=0) :
 v=∑w:IncGraphFree G,v w.val • incGraphBasis G w := by
 classical
 funext u
 simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
 by_cases hu:u∈Set.range G.sel
 · obtain ⟨i,rfl⟩:=hu
   have hz:=congrFun hv i
   change Matrix.vecMul v (incGraphQ G) i=0 at hz
   rw [incGraphQ_read] at hz
   simp only [incGraphBasis_sel]
   cases he:G.extra i with
   | none =>
     have hz':v (G.sel i)=0 := by simpa [he] using hz
     simp [hz']
   | some u =>
     have hfree:u∉Set.range G.sel:=G.extraOutside i u he
     let w0:IncGraphFree G:=⟨u,hfree⟩
     have hsum:(∑w:IncGraphFree G,v w.val*(if G.extra i=some w.val then 1 else 0))=v u := by
       rw [Finset.sum_eq_single w0]
       · simp [w0,he]
       · intro w _ hn
         have hs:G.extra i≠some w.val := by
           intro eq
           apply hn
           apply Subtype.ext
           exact (Option.some.inj (he.symm.trans eq)).symm
         simp [hs]
       · simp
     rw [he] at hsum
     rw [hsum]
     have hz':v (G.sel i)-v u=0 := by simpa only [he] using hz
     exact sub_eq_zero.mp hz'
 · let u0:IncGraphFree G:=⟨u,hu⟩
   have read(w:IncGraphFree G):incGraphBasis G w u=(if u=w.val then 1 else 0) :=
     incGraphBasis_free G w u0
   simp only [read]
   rw [Finset.sum_eq_single u0]
   · simp [u0]
   · intro w _ hn
     have hne:u≠w.val := fun he=>hn (Subtype.ext he.symm)
     simp [hne]
   · simp

theorem incGraphBasis_independent (x:IncGraphFree G→ℂ)
 (hx:(∑w:IncGraphFree G,x w • incGraphBasis G w)=0) : x=0 := by
 classical
 funext u
 have he:=congrFun hx u.val
 simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,incGraphBasis_free,Pi.zero_apply] at he
 rw [Finset.sum_eq_single u] at he
 · simpa using he
 · intro w _ hn
   have hne:u.val≠w.val:=fun h=>hn (Subtype.ext h.symm)
   simp [hne]
 · simp

#print axioms incGraphQ_read
#print axioms incGraphBasis_kill
#print axioms incGraphBasis_expand
#print axioms incGraphBasis_independent
end
end RectangularH3.FA2039S

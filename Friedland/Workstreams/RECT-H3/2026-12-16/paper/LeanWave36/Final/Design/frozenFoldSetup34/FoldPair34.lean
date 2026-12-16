import FoldChart34

namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
open Double
variable {n g h f : ℕ} {S : T n g h f}

def Paid (S : T n g h f) (i : B n) (u : Owner n g h) :=
  ∀ w, cell (xB i) (y u) w ∈ S
def Away (i : B n) (u v : Owner n g h) := u≠v ∧ (∀ b, β i b≠u) ∧ (∀ b, β i b≠v)
def line (i : B n) (u v : Owner n g h) (w : Fin 4 → ℂ) :=
  cell (xB (g:=g) (h:=h) i) (y (f:=f) u) w + cell (xB (g:=g) (h:=h) i) (y (f:=f) v) w

theorem Active.pair (H : Active S) {i : B n} {u v : Owner n g h} (N : Away i u v)
    (sum : ∀ w, line (f:=f) i u v w ∈ S) : Paid S i u ∧ Paid S i v := by
  unfold line at sum
  have neq : β (g:=g) (h:=h) i false≠β i true := neB (by simp)
  have c := four_cell S (xB i) (y u) (code_inj.ne neq)
    (code_inj.ne (N.2.1 false)) (code_inj.ne (N.2.2 false))
    (code_inj.ne (N.2.1 true)) (code_inj.ne (N.2.2 true)) (code_inj.ne N.1)
    (H.b i false _) (H.b i true _) (H.right _ u)
    ((S.add_mem_iff_left (H.right _ v)).mp (sum _))
  exact ⟨c,fun w => (S.add_mem_iff_right (c w)).mp (sum w)⟩

theorem Active.separate_lines (H : Active S) {i j : B n} (ne : i≠j)
    {u v u' v' : Owner n g h}
    (p : ∀ w, line (f:=f) i u v w + line (f:=f) j u' v' w ∈ S) :
    (∀ w, line (f:=f) i u v w ∈ S) ∧ (∀ w, line (f:=f) j u' v' w ∈ S) := by
  have fa (b) : line (f:=f) i u v (dir (β i b)) ∈ S :=
    S.add_mem (H.b i b _) (H.b i b _)
  have fb (b) : line (f:=f) j u' v' (dir (β j b)) ∈ S :=
    S.add_mem (H.b j b _) (H.b j b _)
  have alt (b) := (S.add_mem_iff_left (fb b)).mp (p _)
  have e (s t) : code (β (g:=g) (h:=h) i s)≠code (β j t) :=
    code_inj.ne (neB (fun z => ne (congrArg Prod.fst z)))
  have a (k : B n) : code (β (g:=g) (h:=h) k false)≠code (β k true) :=
    code_inj.ne (neB (by simp))
  have hi (w) : line (f:=f) i u v w ∈ S := by
    obtain ⟨x,y,z,t,rfl⟩ := four_dirs (a i) (e false false) (e false true)
      (e true false) (e true true) (a j) w
    convert S.add_mem (S.add_mem (S.add_mem (S.smul_mem x (fa false))
      (S.smul_mem y (fa true))) (S.smul_mem z (alt false))) (S.smul_mem t (alt true)) using 1
    funext p
    simp only [line,dir,cell,ten,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  exact ⟨hi,fun w => (S.add_mem_iff_right (hi w)).mp (p w)⟩

theorem communal {i j : B n} (ne : i≠j) {u v : Owner n g h}
    (U : Away i u v) (V : Away j u v) :
    Pack 1 (fun S : T n g h f => Active S →
      (Paid S i u ∧ Paid S i v) ∧ (Paid S j u ∧ Paid S j v)) := by
  refine Pack.one (two (xB i) (xB j)) (two (y u) (y v)) ?_
  intro S h H
  have hp := H.separate_lines ne (u:=u) (v:=v) (u':=u) (v':=v) (by
    intro w
    convert h w using 1
    funext p
    simp only [cell,ten,line,two,Pi.add_apply]
    ring)
  exact ⟨H.pair U hp.1,H.pair V hp.2⟩

theorem exchange {i j : B n} (ne : i≠j) {u v u' v' : Owner n g h}
    (U : Away i u v) (V : Away j u' v') :
    Pack 1 (fun S : T n g h f => Active S → Paid S i u' → Paid S i v' →
      Paid S j u → Paid S j v → (Paid S i u ∧ Paid S i v) ∧ (Paid S j u' ∧ Paid S j v')) := by
  refine Pack.one (two (xB i) (xB j)) (two (y u) (y v)+two (y u') (y v')) ?_
  intro S h H iu iv ju jv
  have hp := H.separate_lines ne (u:=u) (v:=v) (u':=u') (v':=v') (by
    intro w
    apply (S.add_mem_iff_left (S.add_mem (S.add_mem (iu w) (iv w)) (S.add_mem (ju w) (jv w)))).mp
    convert h w using 1
    funext p
    simp only [cell,ten,line,two,Pi.add_apply]
    ring)
  exact ⟨H.pair U hp.1,H.pair V hp.2⟩

#print axioms communal
#print axioms exchange
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold

import U2Split172
import U2Split174
open Finset Polynomial Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

theorem routed175 {K ℓ:Fin a→ℕ} (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (z:ι→Fin c→ℂ)
    (P:∀g,Matrix (Fin (K g)) (Fin b) ℂ) (Q:∀g,Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ:∀g,Function.Surjective (Q g).mulVec)
    (hYg:∀g y',(P g).mulVec y'=0→y'∈span ℂ (y '' {t|blk t=g}))
    (hZg:∀g z',(Q g).mulVec z'=0→z'∈span ℂ (z '' {t|blk t=g}) ⊔
      span ℂ (z '' {u|nxt (blk u)=g}))
    (hdist:∀j u,j≠u→blk j=blk u→(lc j≠lc u ∨ uo j≠uo u))
    (hdst:∀j u,blk j=blk u→lc j=lc u→dst j=dst u)
    (hF:∀u,span ℂ (y '' {j|blk j=blk u}) ⊔ span ℂ (y '' {t|blk t=nxt (blk u)})=⊤)
    {κ:Type*} [Fintype κ] (pt:κ→ι) (toG:κ→Fin a) (w:κ→ι→ℂ)
    (inB:∀k j,w k j≠0→blk j=blk (pt k))
    (off:∀k j,w k j≠0→v j=0)
    (same:∀k j,w k j≠0→lc j=lc (pt k)→v (pt k)=0)
    (cross:∀k,∑ j,w k j • y j ∈ span ℂ (y '' {t|blk t=nxt (blk (pt k))}))
    (kill:∀k g,g≠toG k→(P g).mulVec (route174 lc uo vsc dst v y (pt k) (w k) g)=0)
    (full:∀g,span ℂ ({x|∃t,x=tens ((P g).mulVec (y t)) ((Q g).mulVec (z t))} ∪
      {x|∃k,toG k=g ∧ x=tens ((P g).mulVec (route174 lc uo vsc dst v y (pt k) (w k) g))
        ((Q g).mulVec (z (pt k)))})=⊤):
    ComplexSpanD a b c (Fintype.card ι):=by
  classical
  have ex:∀k,∃cf:ι→ℂ,(∀t,cf t≠0→blk t=nxt (blk (pt k))) ∧
      ∑j,w k j • y j=∑t,cf t • y t:=by
    intro k
    have hm:=cross k
    rw [Fintype.mem_span_image_iff_exists_fun] at hm
    obtain ⟨c0,hc0⟩:=hm
    refine ⟨fun t=>if h:blk t=nxt (blk (pt k)) then c0 ⟨t,h⟩ else 0,?_,?_⟩
    · intro t ht;by_contra h;exact ht (dif_neg h)
    rw [←hc0]
    symm
    rw [←sum_filter_add_sum_filter_not univ (fun t=>blk t=nxt (blk (pt k)))]
    rw [show ∑t∈univ.filter (fun t=>¬blk t=nxt (blk (pt k))),
        (if h:blk t=nxt (blk (pt k)) then c0 ⟨t,h⟩ else 0) • y t=0 from
      sum_eq_zero (fun t ht=>by simp only [mem_filter] at ht;simp [ht.2]),add_zero]
    rw [Finset.sum_subtype (univ.filter fun t=>blk t=nxt (blk (pt k)))
      (p:=fun t=>blk t=nxt (blk (pt k))) (by simp)]
    exact sum_congr rfl (fun (t:{t // blk t=nxt (blk (pt k))}) _=>by simp only [dif_pos t.2];rfl)
  choose cf bcf ecf using ex
  let vel:=fun t=>vsc t • ev (dst t)
  refine split172 (le_refl 2) blk nxt lc uo v vel y z P Q hQ hYg hZg (fun u=>?_)
    (Prod.fst:ι×Fin a→ι) (fun k=>ev k.2) (fun k=>wmJ (pt k) (w k)) ?_ ?_
    (fun _=>0) (fun k t m=> -(cf k t*z (pt k) m)) (fun _=>0)
    (fun k=>relOK_wmJ blk nxt y z (pt k) (w k) (inB k) (cf k) (bcf k) (ecf k)) ?_
  · rw [eq_top_iff,←hF u]
    refine sup_le_sup_right (span_mono (Set.image_mono ?_)) _
    intro j hj
    by_cases h:j=u
    · exact Or.inl h
    exact Or.inr ⟨hj,hdist j u h hj⟩
  · intro k u j hu eq
    unfold wmJ at hu
    split_ifs at hu with h
    · subst u
      exact (off k j hu).trans (same k j hu eq).symm
    exact (hu rfl).elim
  · intro k u j ne hu
    unfold wmJ at hu
    split_ifs at hu with h
    · subst u
      exact ⟨inB k j hu,hdist _ _ ne (inB k j hu)⟩
    exact (hu rfl).elim
  apply span_top_of_quot (PiQ P Q) _ _ le_rfl
  let F:(ι×Fin a) ⊕ κ→(g:Fin a)→Fin (K g)→Fin (ℓ g)→ℂ:=Sum.elim
    (fun k=>PiQ P Q (t3 k.2 (y k.1) (z k.1)))
    (fun k=>PiQ P Q (limit171 lc uo v vel y z (wmJ (pt k) (w k))))
  rw [Set.image_union,←Set.range_comp,←Set.range_comp,←Set.Sum.elim_range]
  change span ℂ (Set.range F)=⊤
  have eq (k:κ) (g:Fin a):F (.inr k) g=
      tens ((P g).mulVec (route174 lc uo vsc dst v y (pt k) (w k) g)) ((Q g).mulVec (z (pt k))):=
    routePi174 blk lc uo vsc dst v y z hdst (pt k) (w k) (inB k) (off k) P Q g
  refine span_top_of_components F (Sum.elim Prod.snd toG) ?_ ?_
  · intro k g hg
    rcases k with k|k
    · exact (PiQ_t3 P Q _ _ _ _).trans (if_neg hg)
    rw [eq,kill k g hg]
    funext i j
    simp [tens]
  intro g
  rw [eq_top_iff,←full g,span_le]
  rintro x (⟨t,rfl⟩|⟨k,h,rfl⟩)
  · apply subset_span
    refine ⟨.inl (t,g),rfl,?_⟩
    simp only [F,Sum.elim_inl,PiQ_t3,if_true]
  apply subset_span
  exact ⟨.inr k,h,eq k g⟩

#print axioms routed175
end
end RectangularH3.U2Jan

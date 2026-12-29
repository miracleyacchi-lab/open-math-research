import Thin70
import Triple333
/- Use the prefix construction of Thin70 for the ordinary pairs.
The indices carrying one odd condition are matched independently. -/
section OddPlan61
open RectangularH3.Backwards107
open RectangularH3.Backwards107.U1AllOwner RectangularH3.Backwards107.U1AllOwner.Pair61
namespace RectangularH3.V24Central.Paired70
open scoped BigOperators Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 20500000
set_option maxRecDepth 60000
structure Mixed912 (a b c r:ℕ) where
  single : Fin c → Prop
  K : Fin c → ℕ
  rt : Fin c → ℕ → Fin c
  crew : Fin c → Finset (Fin c)
  tag : Fin c → Fin c
  paired : Fin c → ℕ
  binary : ∀ i, paired i=0 ∨ paired i=1
  mate : Fin c → Fin c
  invol : Function.Involutive mate
  solo : ∀ i, paired i=1 → paired (mate i)=0
  apart : ∀ q, q∉crew q ∧ N q∉crew q ∧ N q≠q ∧ tag q∈crew q
  far : ∀ q,paired (mate q)=1 → ∀ i, i=q ∨ i∈crew q →
     i≠mate q ∧ i≠tag (mate q) ∧ i≠N (mate q)
  source : ∀ d j, j<K d → d∈crew (rt d j)
  one : ∀ q,paired q=1 → rt (tag q) 1=q
  enough : 5≤c
  mass : (∑ i,K i)=r
  cap : ∀ i,5≤K i
  fit : ∀ i,single i → K i+(∑ d∈crew i,K d)+3≤b
  width : ∀ i j,K i+K j≤a
  ab : a≤b
  bill : ∀ q,single q → (a-K q)*(b-K q)+paired q≤r-K q+
    (∑ d∈crew q,∑ j∈(Finset.range (K d)).filter (fun j=>rt d j=q),2*j)+paired (mate q)

variable {a b c r:ℕ}

namespace Mixed912
variable (G:Mixed912 a b c r)
def pre (q d:Fin c):ℕ:=if d∈G.crew q then G.K d else 0
lemma preBound (q d:Fin c):G.pre q d≤G.K d:=by unfold pre;split <;> omega
lemma self (q:Fin c):G.pre q q=0:=by rw [pre,if_neg (G.apart q).1]
lemma tagAway (q:Fin c):G.tag q≠q ∧ G.tag q≠N q := by
  obtain ⟨h,k,_,i⟩:=G.apart q
  exact ⟨fun e=>h (by simpa only [e] using (show G.tag q∈G.crew q from i)),fun e=>k (by rw [←e];exact i)⟩
abbrev D (q:Fin c):=PrefixBank (G.pre q)
abbrev A (q:Fin c):=PrefixPair (G.pre q) G.rt q
def mark:=fullLabelMap G.K G.mass
def bank (q:Fin c):Fin (G.K q)⊕G.D q ↪ Fin r:=
  allPrefixLabels G.mark (G.preBound q) q (G.self q)
def t0 (q:Fin c):Fin r:=
  G.mark ⟨q,⟨0,by have:=G.cap q;omega⟩⟩
def t1 (q:Fin c):Fin r:=
  G.mark ⟨q,⟨1,by have:=G.cap q;omega⟩⟩
def u (q:Fin c):Fin r:=G.t0 (G.tag (G.mate q))
def v (q:Fin c):Fin r:=G.t1 (G.tag (G.mate q))
def extra (q:Fin c):Fin r:=G.t0 (G.mate q)
def origin (s:Fin r):Fin c:=fullBase G.mark s
def index (s:Fin r):ℕ:=(G.mark.symm s).2.val
def grade (s:Fin r):Fin c:=G.rt (G.origin s) (G.index s)
def chart : Chart r c (PointPair G.K) where
  o:=G.origin
  l:=fullLeft G.mark
  m:=fullRight G.mark
  e:=fullRank G.mark
  active:=fun s q=>G.grade s=q ∨
    ((G.index s=1 ∧ G.origin s=G.tag (G.grade s)) ∧ G.paired (G.grade s)=1 ∧ G.mate (G.grade s)=q)
  eq:=full_common G.mark
  diff:=full_different G.mark
  pos:=full_positive G.mark

def direct (p:PointPair G.K):Fin c:=G.grade (G.chart.chosen p)
def pay (q:Fin c) (x y:Fin r):Prop:=
  (∃p:PointPair G.K,G.chart.m p=x ∧ G.chart.l p=y ∧ G.direct p=q) ∨
  (G.paired (G.mate q)=1 ∧ (x=G.u q ∨ x=G.extra q) ∧ y=G.v q)
def inactive (q:Fin c):Finset (Fin r):=
   if G.paired q=1 then {G.t0 (N q)}
   else if G.paired (G.mate q)=1 then {G.t0 (N (G.mate q))} else ∅
lemma countD (q:Fin c):Fintype.card (G.D q)=∑ d∈G.crew q,G.K d:=by
  unfold D PrefixBank
  rw [Fintype.card_sigma]
  have h: (∑ d,Fintype.card (Fin (G.pre q d)))=∑ d,G.pre q d:=
    Finset.sum_congr rfl (fun d _=>Fintype.card_fin _)
  rw [h]
  simp [pre]
lemma countA (q:Fin c) (ok:G.single q):(a-G.K q)*(b-G.K q)+G.paired q≤
    r-G.K q+Fintype.card (G.A q)+G.paired (G.mate q):=by
  let M (d:Fin c):=∑j∈(Finset.range (G.pre q d)).filter (fun j=>G.rt d j=q),2*j
  have size:Fintype.card (G.A q)=∑d,M d:=by
    simp only [A,PrefixPair,Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin]
    apply Finset.sum_congr rfl;intro d _
    let F:Finset ℕ :=(Finset.range (G.pre q d)).filter (fun j=>G.rt d j=q)
    change (∑j:F,(j.val+j.val))=∑j∈F,2*j
    calc
      _=∑j∈F,(j+j) :=(Finset.sum_subtype F (fun _=>Iff.rfl) (fun j:ℕ=>j+j)).symm
      _=∑j∈F,2*j :=Finset.sum_congr rfl (fun j _=>(two_mul j).symm)
  have cover : (∑ d∈G.crew q,∑ j∈(Finset.range (G.K d)).filter (fun j=>G.rt d j=q),2*j) ≤ ∑ d,M d:=by
    apply le_trans _ (Finset.sum_le_univ_sum_of_nonneg (s:=G.crew q) (f:=M) (fun _=>Nat.zero_le _))
    exact le_of_eq (Finset.sum_congr rfl (fun d hd=>by simp only [M,pre,if_pos hd]))
  have z:=G.bill q ok
  omega

lemma code (x y:Fin r) (h:G.origin x=G.origin y) (d:G.index x=G.index y):x=y:=by
  apply G.mark.symm.injective
  change (G.mark.symm x).1=(G.mark.symm y).1 at h
  unfold index at d
  generalize G.mark.symm x=i at h d ⊢
  generalize G.mark.symm y=j at h d ⊢
  obtain ⟨q,u⟩:=i
  obtain ⟨q',v⟩:=j
  change q=q' at h
  subst q'
  rw [show u=v from Fin.ext d]

@[simp] lemma origin0 (q:Fin c):G.origin (G.t0 q)=q:=by simp [origin,fullBase,t0]
@[simp] lemma origin1 (q:Fin c):G.origin (G.t1 q)=q:=by simp [origin,fullBase,t1]
@[simp] lemma index0 (q:Fin c):G.index (G.t0 q)=0:=by
  let v:Fin (G.K q):=⟨0,by have:=G.cap q;omega⟩
  exact congrArg (fun u:Σt,Fin (G.K t)=>u.2.val) (G.mark.symm_apply_apply ⟨q,v⟩)
@[simp] lemma index1 (q:Fin c):G.index (G.t1 q)=1:=by
  let v:Fin (G.K q):=⟨1,by have:=G.cap q;omega⟩
  exact congrArg (fun u:Σt,Fin (G.K t)=>u.2.val) (G.mark.symm_apply_apply ⟨q,v⟩)
lemma owned (q:Fin c) (x:Fin (G.K q)):G.origin (G.bank q (.inl x))=q:=by
  change G.origin (G.mark ⟨q,x⟩)=q
  simp [origin,fullBase]
lemma donors (q:Fin c) (x:G.D q):
    G.origin (G.bank q (.inr x))∈G.crew q:=by
  have h:x.1∈G.crew q:=by
    by_contra d
    have small:x.2.val<G.pre q x.1:=x.2.isLt
    have he:G.pre q x.1=0:=by simp only [pre,if_neg d]
    exact (Nat.not_lt_zero _) (small.trans_le he.le)
  change G.origin (G.mark ⟨x.1,Fin.castLE (G.preBound q x.1) x.2⟩)∈G.crew q
  simpa only [origin,fullBase,Equiv.symm_apply_apply] using h

lemma low (q:Fin c) (g:G.paired (G.mate q)=1) : G.paired q=0 := by
  have h:=G.solo _ g
  rwa [G.invol q] at h

lemma away (q:Fin c) (x:G.D q):G.bank q (.inr x)∉G.inactive q:=by
  have:=G.apart q
  have hx:=G.donors q x
  intro u
  unfold inactive at u
  split_ifs at u
  · have eq:=congrArg G.origin (Finset.mem_singleton.mp u)
    rw [G.origin0] at eq
    exact (G.apart q).2.1 (eq ▸ hx)
  · next _ h =>
      have eq:=congrArg G.origin (Finset.mem_singleton.mp u)
      rw [G.origin0] at eq
      exact (G.far q h _ (.inr hx)).2.2 eq
  exact Finset.notMem_empty _ u

lemma original (q:Fin c) (p:G.A q):
    ∃d:PointPair G.K,
      G.chart.m d=G.bank q (.inr (prefixEnds p).1) ∧
      G.chart.l d=G.bank q (.inr (prefixEnds p).2) ∧ G.direct d=q:=by
  exact ⟨allPrefixIndex (G.preBound q) p,rfl,rfl,
    full_prefix_dest G.mark G.rt q (G.preBound q) p⟩

lemma ordered (p:PointPair G.K):G.origin (G.chart.m p)=G.origin (G.chart.l p) ∧
    G.index (G.chart.m p)≠G.index (G.chart.l p) ∧
    G.index (G.chart.chosen p)=max (G.index (G.chart.m p)) (G.index (G.chart.l p)) ∧
    G.origin (G.chart.chosen p)=G.origin (G.chart.m p):=by
  have eq:=G.chart.eq p
  have d:=G.chart.diff p
  change G.origin (G.chart.l p)=G.origin (G.chart.m p) at eq
  change G.K (G.origin (G.chart.l p))-G.index (G.chart.l p)≠
    G.K (G.origin (G.chart.m p))-G.index (G.chart.m p) at d
  rw [eq] at d
  refine ⟨eq.symm,by omega,?_⟩
  unfold Chart.chosen
  simp only [show G.chart.e (G.chart.l p)=G.K (G.origin (G.chart.l p))-G.index (G.chart.l p) from rfl,
    show G.chart.e (G.chart.m p)=G.K (G.origin (G.chart.m p))-G.index (G.chart.m p) from rfl,eq]
  split <;> constructor <;> first | exact eq | rfl | omega

lemma genuine (q:Fin c) (p:PointPair G.K) (d:G.direct p=q):
    G.origin (G.chart.m p)∈G.crew q:=by
  have z:=(G.ordered p).2.2.2
  have v: G.index (G.chart.chosen p)<G.K (G.origin (G.chart.chosen p)):=(G.mark.symm (G.chart.chosen p)).2.isLt
  rw [←z,←d]
  exact G.source _ _ v
lemma chargeOne (q:Fin c) (h:G.paired (G.mate q)=1):
    G.rt (G.tag (G.mate q)) 1=G.mate q:=G.one _ h

def extern (q : Fin c) : Option Bool → Fin r
  | none => G.v q
  | some false => G.u q
  | some true => G.extra q

theorem distinct (q:Fin c) : Function.Injective (G.extern q) := by
  have uv:G.v q≠G.u q:=by
    intro e
    have i:=congrArg G.index e
    rw [u,v,G.index0,G.index1] at i
    omega
  have ve:G.v q≠G.extra q:=by
    intro e
    have i:=congrArg G.origin e
    rw [v,extra,G.origin0,G.origin1] at i
    exact (G.tagAway _).1 i
  have ue:G.u q≠G.extra q:=by
    intro e
    have i:=congrArg G.origin e
    rw [u,extra,G.origin0,G.origin0] at i
    exact (G.tagAway _).1 i
  rintro (_|(_|_)) (_|(_|_)) h <;> simp only [extern] at h <;> first | rfl | exact (uv h).elim | exact (uv h.symm).elim | exact (ve h).elim | exact (ve h.symm).elim | exact (ue h).elim | exact (ue h.symm).elim

theorem separated (q:Fin c) (h:G.paired (G.mate q)=1) (i : Option Bool)
    (j:Fin (G.K q)⊕G.D q) : G.extern q i≠G.bank q j := by
  have near : G.origin (G.bank q j)=q ∨ G.origin (G.bank q j)∈G.crew q := by
    rcases j with t|d
    · exact .inl (G.owned q t)
    exact .inr (G.donors q d)
  have w:=G.far q h _ near
  intro y
  have m:=congrArg G.origin y.symm
  rcases i with _|(_|_) <;> simp only [extern,v,u,extra,G.origin1,G.origin0] at m <;> omega

theorem saved (q:Fin c) (h:G.paired (G.mate q)=1) (i : Option Bool) :
    G.extern q i∉G.inactive q := by
  rw [inactive, if_neg (show G.paired q≠1 by rw [G.low q h];decide),if_pos h,Finset.mem_singleton]
  intro y
  have m:=congrArg G.origin y.symm
  have := (G.apart (G.mate q)).2.2.1
  have := G.tagAway (G.mate q)
  rcases i with _|(_|_) <;> simp only [extern,v,u,extra,G.origin1,G.origin0] at m <;> omega

theorem paid (q:Fin c) (valid:G.single q) :
    ∃z:xyLabel a b r→ℂ,
      Function.Surjective ((Pair61.pure G.origin q (G.inactive q) (G.pay q)).map (MvPolynomial.eval z)).mulVec:=by
  let ends:G.A q ↪ G.D q×G.D q:=⟨prefixEnds,prefixEnds_one⟩
  have ok (e:G.A q):
      G.pay q (G.bank q (.inr (ends e).1)) (G.bank q (.inr (ends e).2)):=.inl (G.original q e)
  have enough:=G.fit q valid
  let tag (x:G.D q) := x.1
  let index (x:G.D q) : Fin (a-G.K q) := ⟨x.2.val,by
    have d:=G.preBound q x.1
    have h:=G.width q x.1
    have u : x.2.val<G.pre q x.1:=x.2.isLt
    omega⟩
  have same (e:G.A q) : tag (ends e).1=tag (ends e).2 := by
    obtain ⟨d,m,l,_⟩:=G.original q e
    have h := (G.ordered d).1
    rw [m,l] at h
    have org (x:G.D q) : G.origin (G.bank q (.inr x))=tag x := by
      let v : Σt,Fin (G.K t) := ⟨x.1,Fin.castLE (G.preBound q x.1) x.2⟩
      exact congrArg Sigma.fst (G.mark.symm_apply_apply v)
    rw [org,org] at h
    exact h
  have unique : ∀x y,tag x=tag y → index x=index y → x=y := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h e
    change i=j at h
    subst j
    have eq := congrArg Fin.val e
    exact congrArg (fun t:Fin (G.pre q i) => (⟨i,t⟩:G.D q)) (Fin.ext eq)
  have width:=G.width q q
  have floor:=G.cap q
  have volume:=G.countA q valid
  have nd:=G.countD q
  have pop:=G.cap (G.tag q)
  have pay0:=Finset.single_le_sum (f:=G.K) (fun _ _=>Nat.zero_le _) (G.apart q).2.2.2
  have bn:=G.binary (G.mate q)
  have bv:=G.binary q
  by_cases p:G.paired (G.mate q)=1
  · have l := G.low q p
    have cut:G.inactive q={G.t0 (N (G.mate q))}:=by rw [inactive,if_neg (show G.paired q≠1 by omega),if_pos p]
    have enoughR : G.K q+1≤r := by
      have nz := Fintype.card_le_of_injective _ (G.bank q).injective
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at nz
      omega
    apply thirdBlock G.origin q (G.inactive q) (G.pay q) (G.bank q) (G.owned q)
      (G.away q) ends prefixEnds_off ok (G.extern q) (G.distinct q) (G.separated q p) (G.saved q p)
      (by rintro (_|_);exact .inr ⟨p,.inl rfl,rfl⟩;exact .inr ⟨p,.inr rfl,rfl⟩)
      tag index same unique (by omega) G.ab (by omega)
    rw [cut,Finset.card_singleton]
    omega
  have size:(G.inactive q).card=G.paired q:=by
    by_cases d:G.paired q=1
    · rw [inactive,if_pos d,Finset.card_singleton,d]
    rw [inactive,if_neg d,if_neg p,Finset.card_empty];omega
  have nz := Fintype.card_le_of_injective _ (G.bank q).injective
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at nz
  apply blockBoard G.origin q (G.inactive q) (G.pay q) (G.bank q) (G.owned q)
    (G.away q) ends prefixEnds_off ok tag index same unique (by omega) G.ab (by omega)
  rw [size]
  omega
#print axioms countA
#print axioms distinct
#print axioms paid
end Mixed912
end
end RectangularH3.V24Central.Paired70
end OddPlan61

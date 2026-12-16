import SplitJoin42
import DoublePrices43

/-! The B slope is both a receiver parameter and a provisional
secondary donor parameter. Its two roles share one choice of slopes. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double
noncomputable section
variable {h m r l b : ℕ}
variable (D : Rate m) (S : Finset (Fin h)) (E : Rate h)
    (y : Team m b) (Y : Team r b) (B : Team h b)
    (z : Team m l) (W : Team r l) (Z : Team h l)

theorem receiver_along (x x' : Vec r) (p : ℂ)
    (hw : Law (line p x x') D S E y Y B z W Z) :
    Contact.Generic (fun e : Unit → ℂ => Law (line (e ()) x x') D S E y Y B z W Z) := by
  let M q := lawMap q D S E y Y B z W Z
  have ha (e v) : M (line e x x') v=M x v+e • ((M x'-M x) v) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext a
      rcases a with ⟨i,j⟩|i|i|⟨i,j⟩ <;> simp [M,lawMap,primary,line]
      ring
    · simp [M,lawMap]
    · simp [M,lawMap]
    simp [M,lawMap]
  have ht := Jet.along_any (M x) (M x') (fun e => M (line e x x')) p
    (fun v hv => (lawMap_eq _ _ _ _ _ _ _ _ _ _).mp hw v ((ha p v).trans hv)) ha
  exact ht.mono fun _ hv => (lawMap_eq _ _ _ _ _ _ _ _ _ _).mpr hv

theorem receiver_joint {P : Vec r → Prop} (hP : Regular P) (h : ∃ t,P t)
    (hA : ∃ v, Law v D S E y Y B z W Z) :
    (∃ t, P t ∧ Law t D S E y Y B z W Z) ∧
    Regular (fun t => P t ∧ Law t D S E y Y B z W Z) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have hl := receiver_along D S E y Y B z W Z
  constructor
  · obtain ⟨x,hx⟩ := h
    obtain ⟨v,hv⟩ := hA
    obtain ⟨e,h₀,h₁⟩ := ((hP x v hx).and (hl x v 1 (by simpa [line] using hv))).nonempty
    exact ⟨_,h₀,h₁⟩
  intro x v h
  exact (hP x v h.1).and (hl x v 0 (by simpa [line] using h.2))

#print axioms receiver_along
#print axioms receiver_joint
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double


/-! The same protected packet applies at A and at B. At the latter
nothing on the primary donor is withheld; at the former the marked H
labels are all withheld at once. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double
noncomputable section
variable {b m h r l d K s δ D w : ℕ}

theorem fund (hs : s≤b) (hd : d+2≤K) (hw : w≤s*d)
    (h : K*s+(l-s)≤2*b+s*d)
    (hc : (D+2)*m<K*(l-s)) (f : ℕ)
    (he : K*l+D*f≤(D+2)*m+2*(b+d)+w) :
    ∃ N, l-s≤N ∧ K*(l-s)-(D+2)*m+D*f≤N+2*d ∧ N+s*(K-d-2)≤2*(b-s) := by
  have hi : s*(K-d-2)+s*d+2*s=K*s := by
    rw [Nat.mul_comm 2 s,←Nat.mul_add,←Nat.mul_add,Nat.mul_comm K s,
      show K-d-2+d+2=K by omega]
  rw [Nat.mul_sub] at hc ⊢
  exact ⟨2*(b-s)-s*(K-d-2),by omega⟩

def Present (b l : ℕ) (T : Vec r) (V : Rate m) (S : Finset (Fin h)) (E : Rate h) : Prop :=
  ∃ (y : Team m b) (Y : Team r b) (B : Team h b) (z : Team m l) (Z : Team h l),
    Law T V S E y Y B z 0 Z

theorem pulse_open (T : Vec r) (V : Rate m) (S : Finset (Fin h)) :
    Regular (fun x => Present b l T V S (pulses x)) := by
  rintro x v ⟨y,Y,B,z,Z,h⟩
  exact (law_regular T V S y Y B z 0 Z x v h).mono
    (fun _ hu => ⟨y,Y,B,z,Z,hu⟩)

theorem both_roles {j k j' : ℕ} (T : Vec r) (V : Rate j) (R : Finset (Fin m))
    (U : Rate k) (S : Finset (Fin h)) (E : Rate h)
    (hA : ∃ x,Present b l T V R (pulses x))
    (hB : ∃ x : Vec m,Present b j' x U S E) :
    let F := fun x : Vec m => Present b l T V R (pulses x) ∧ Present b j' x U S E
    (∃ x,F x) ∧ Regular F := by
  obtain ⟨x,y,Y,B,z,Z,H⟩ := hB
  obtain ⟨⟨t,h₀,h₁⟩,_⟩ := receiver_joint U S E y Y B z 0 Z (pulse_open _ _ _) hA ⟨x,H⟩
  refine ⟨⟨t,h₀,y,Y,B,z,Z,h₁⟩,?_⟩
  rintro v u ⟨hv,q,Q,P,p,X,h⟩
  exact ((pulse_open T V R v u hv).and (receiver_along U S E q Q P p 0 X v u 0
    (by simpa [line] using h))).mono
      (fun _ H => ⟨H.1,q,Q,P,p,X,H.2⟩)

theorem spare_treasury (R : Finset (Fin m)) (ρ : Fin d ⊕ Fin s ⊕ Fin (b-s) ≃ Fin h)
    (T : Vec r) (hT : Function.Injective T)
    (hd : 0<δ) (hb : b=K+δ) (hr : r=b+δ) (hm : m=b+D)
    (hδ : D≤δ+1) (h₀ : δ+1≤l-s) (hl : l≤m) (hs : s≤b)
    (hk : d+2≤K) (hw : w≤s*d) (hy : K*s+(l-s)≤2*b+s*d)
    (hc : (D+2)*m<K*(l-s)) (he : K*l+D*R.card≤(D+2)*m+2*(b+d)+w)
    (hn : l≤b-s+(δ+1)) (P : Vec m → Prop) (hP : Regular P) (hP' : ∃ x,P x) :
    ∃ (x : Vec m) (u : ℕ),Function.Injective x ∧ P x ∧
      Present b l T (muted x u R) (marked ρ) (pulses (spikes ρ)) := by
  obtain ⟨N,hN,h₁,h₂⟩ := fund hs hk hw hy hc R.card he
  let e : Fin s ⊕ Fin (l-s) ≃ Fin l := Fintype.equivOfCardEq (by simp;omega)
  let f : Fin b ≃ Fin s ⊕ Fin (b-s) := Fintype.equivOfCardEq (by simp;omega)
  obtain ⟨x,u,z,y,Y,B,Z,hi,hP₀,h⟩ :=
    prepare ρ R e (by omega) (by omega) hd hb hr hm hδ h₀ hc hk hN h₁ hn h₂ T hT P hP hP'
  obtain ⟨z',B',hB,_,hp⟩ := reinforce ρ T (muted x u R) z y Y B Z f hl h
  exact ⟨x,u,hi,hP₀,y,Y,B',z',Z,from_body _ _ _ _ _ _ ρ f hB hp⟩

theorem treasury (R : Finset (Fin m)) (ρ : Fin d ⊕ Fin s ⊕ Fin (b-s) ≃ Fin h)
    (T : Vec r) (hT : Function.Injective T)
    (hd : 0<δ) (hb : b=K+δ) (hr : r=b+δ) (hm : m=b+D)
    (hδ : D≤δ+1) (h₀ : δ+1≤l-s) (hl : l≤m) (hs : s≤b)
    (hk : d+2≤K) (hw : w≤s*d) (hy : K*s+2*d+(l-s)≤2*(b+d)+w)
    (hc : (D+2)*m<K*(l-s)) (he : K*l+D*R.card=(D+2)*m+2*(b+d)+w)
    (hn : l≤b-s+(δ+1)) (P : Vec m → Prop) (hP : Regular P) (hP' : ∃ x,P x) :
    ∃ (x : Vec m) (u : ℕ),Function.Injective x ∧ P x ∧
      Present b l T (muted x u R) (marked ρ) (pulses (spikes ρ)) := by
  exact spare_treasury R ρ T hT hd hb hr hm hδ h₀ hl hs hk hw (by omega) hc he.le hn P hP hP'

#print axioms spare_treasury
#print axioms fund
#print axioms pulse_open
#print axioms both_roles
#print axioms treasury
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double


/-! Common primary exponents and common distinct slopes for all three
unlifted tests, including the two independently marked secondary lists. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double
noncomputable section
variable {b c m K D l s t w r : ℕ}

structure Scheme (m n h : ℕ) where
  tA : Vec m
  tB : Vec n
  tH : Vec h
  a : ℕ
  b : ℕ
  k : ℕ
  S : Finset (Fin h)
  T : Finset (Fin n)
  iA : Function.Injective tA
  iB : Function.Injective tB
  iH : Function.Injective tH

structure Raw {n : ℕ} (q : Scheme m n (m+1)) (b l j s t : ℕ) : Prop where
  sizeH : q.S.card=s
  sizeB : q.T.card=t
  atA : Present b l q.tA (muted q.tH q.k q.S) q.T (pulses q.tB)
  atB : Present b j q.tB (cuts q.tA q.a) q.S (pulses q.tH)
  atH : Present b (l-1) q.tH (muted q.tB q.b q.T) ∅ (0 : Rate m)

theorem three (P : Prices b c m K D l s t w r) :
    ∃ q : Scheme m m (m+1), Raw q b l l s t := by
  have hD := P.hD
  have hK := P.hK
  have hb := P.hb
  have hm := P.hm
  have hl := P.lm
  have ht := P.tail
  have hs := P.hs
  have ht' := P.ht
  have hw := P.kw
  have hr := P.kr
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := inside P
  let ρ : Fin (D+1) ⊕ Fin s ⊕ Fin (b-s) ≃ Fin (m+1) :=
    Fintype.equivOfCardEq (by simp;omega)
  let τ : Fin D ⊕ Fin t ⊕ Fin (b-t) ≃ Fin m :=
    Fintype.equivOfCardEq (by simp;omega)
  obtain ⟨t₀,hi,_⟩ := (nodes_open m).nonempty
  have he : K*l + D*(∅ : Finset (Fin m)).card=(D+2)*m+2*(b+(D+1))+w := by
    simp only [Finset.card_empty,mul_zero,add_zero]
    rw [hw,hm];ring
  have ht₀ : Regular (fun _ : Vec m => True) :=
    fun _ _ _ => ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨tA,uA,hiA,_,hB⟩ := treasury ∅ ρ t₀ hi hD hb hm hm (by omega)
    h₃ hl (by omega) hK P.toB (by have := P.headB;omega) h₀ he h₅ _ ht₀ ⟨0,trivial⟩
  have hc : muted tA uA ∅=cuts tA uA := by funext i j;simp [muted,cuts]
  rw [hc] at hB
  let R := fun x => Present b l t₀ (cuts tA uA) (marked ρ) (pulses x)
  have he' : K*l+(D+1)*(marked ρ).card=((D+1)+2)*(m+1)+2*(b+D)+r := by
    rw [marked_card,Nat.mul_comm (D+1) s]
    nlinarith only [hm,hw,hr]
  obtain ⟨tH,uH,hiH,hB₀,hA⟩ := treasury (marked ρ) τ tA hiA hD hb hm
    (by omega : m+1=b+(D+1)) (by omega) h₄ (by omega) (by omega) (by omega)
    P.toA (by have := P.headA;omega) P.cut he' h₆ R (pulse_open _ _ _) ⟨spikes ρ,hB⟩
  obtain ⟨hX,hY⟩ := both_roles (l:=l) (j':=l) tA (muted tH uH (marked ρ)) (marked τ)
    (cuts tA uA) (marked ρ) (pulses tH)
    ⟨spikes τ,hA⟩ ⟨t₀,hB₀⟩
  obtain ⟨tB,uB,z,y,Y,B,Z,hiB,⟨hA',hB'⟩,hH⟩ := cut_available (marked τ) tH
    (by omega : 0<l-1) (by omega : l-1≤m) (by omega : 0<D+1)
    (by omega : b=K-1+(D+1)) (by omega) hm (by omega) h₁ (by omega : l-1≤m)
    (by rw [marked_card]; exact h₂) _ hY hX hiH
  exact ⟨⟨tA,tB,tH,uA,uB,uH,marked ρ,marked τ,hiA,hiB,hiH⟩,
    ⟨marked_card ρ,marked_card τ,hA',hB',y,Y,B,z,Z,from_cut _ _ _ _ _ _ hH⟩⟩

#print axioms three
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double

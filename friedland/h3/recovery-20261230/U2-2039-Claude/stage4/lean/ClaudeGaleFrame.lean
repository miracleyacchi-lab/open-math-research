import ClaudeCertBase
/-! Gale period groups from a modular certificate.

`galeF` proves the Gale injectivity statement over `ZMod 251` from two packed
certificates (a local reconstruction certificate for each point and an inverse
of the reduced Gale matrix).  `liftC` transfers injectivity of the integer
system to `ℂ` (rank modulo p ≤ rank over ℂ, `SmallW.modRank`), and `group`
packages the result as `Gale.M2TruePeriodGroup6592135`. -/
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65000
namespace RectangularH3.ClaudeGale
noncomputable section
open Matrix Fast

/-- The nodal annihilator of `Nodal.Ann`, over an arbitrary field. -/
def AnnK {K A B R:Type} [Field K] [Fintype A] [Fintype B] (x:R→A→K) (y:R→B→K) (p:R)
    (F:B→A→K) : Prop :=
  (∀ q:R, ∑ j:B, y q j * ∑ i:A, x q i * F j i = 0) ∧
  (∀ i:A, ∑ j:B, y p j * F j i = 0) ∧ ∀ j:B, ∑ i:A, x p i * F j i = 0

/-- `Gale.GaleDirect`, over an arbitrary field. -/
def GaleK {K A B R S J:Type} [Field K] [Fintype A] [Fintype B] [Fintype S] (s:S→R)
    (L:J→S→K) (x:R→A→K) (y:R→B→K) : Prop :=
  ∀ F:S→B→A→K, (∀ t, AnnK x y (s t) (F t)) → (∀ r j i, ∑ t, L r t * F t j i = 0) → ∀ t, F t = 0

theorem galeK_iff {A B R S J:Type} [Fintype A] [Fintype B] [Fintype S] (s:S→R)
    (L:J→S→ℂ) (x:R→A→ℂ) (y:R→B→ℂ) : GaleK s L x y ↔ Gale.GaleDirect s L x y:=Iff.rfl

structure Data (a b r k n h:ℕ) where
  x : Fin r → Fin a → ℕ
  y : Fin r → Fin b → ℕ
  G : Fin k → Fin n → ℕ
  nr : n ≤ r
  U : Fin n → (Fin r ⊕ Fin a ⊕ Fin b) → ℕ
  P : Fin n → Fin h → ℕ
  sel : Fin n → Fin h → Fin b × Fin a
  rho : Fin n × Fin h → Fin k × (Fin b × Fin a)
  W : Fin n × Fin h → ℕ

variable {a b r k n h:ℕ}

/-- Column `pos` of the local constraint matrix at the point `castLE t`. -/
def Lc (D:Data a b r k n h) (t:Fin n) (e:Fin r ⊕ Fin a ⊕ Fin b) (pos:Fin b × Fin a):ℕ:=
  match e with
  | .inl q => D.y q pos.1 * D.x q pos.2
  | .inr (.inl i0) => if pos.2=i0 then D.y (Fin.castLE D.nr t) pos.1 else 0
  | .inr (.inr j0) => if pos.1=j0 then D.x (Fin.castLE D.nr t) pos.2 else 0

def Un (D:Data a b r k n h) (t:Fin n) (pos:Fin b × Fin a) (e:Fin r ⊕ Fin a ⊕ Fin b):ℕ:=
  digit (code pos) (clip (b*a) (D.U t e))
def Pn (D:Data a b r k n h) (t:Fin n) (pos:Fin b × Fin a) (f:Fin h):ℕ:=
  digit (code pos) (clip (b*a) (D.P t f))
def Wn (D:Data a b r k n h) (c ℓ:Fin n × Fin h):ℕ:=
  digit (code c) (clip (n*h) (D.W ℓ))

def checkL (D:Data a b r k n h) (t:Fin n) (pos:Fin b × Fin a):Bool:=
  checkRow (b*a) (code pos)
    (Sum.elim (fun e=>Lc D t e pos) (fun f=>if D.sel t f=pos then 1 else 0))
    (Sum.elim (D.U t) (D.P t))
def checkG (D:Data a b r k n h) (c:Fin n × Fin h):Bool:=
  checkRow (n*h) (code c) (fun ℓ=>D.G (D.rho ℓ).1 c.1 * Pn D c.1 (D.rho ℓ).2 c.2) D.W

def localOK (D:Data a b r k n h) (t:Fin n):Bool:=every (fun pos=>checkL D t pos)
def galeOK (D:Data a b r k n h) (t:Fin n):Bool:=every (fun f=>checkG D (t,f))

theorem idL (D:Data a b r k n h) (t:Fin n) (ok:localOK D t=true) (pos pos':Fin b × Fin a) :
    (∑ e, (Lc D t e pos':F)*(Un D t pos e:F)) +
      (∑ f, ((if D.sel t f=pos' then 1 else 0:ℕ):F)*(Pn D t pos f:F)) =
      if pos'=pos then 1 else 0:=by
  have hh:=readRow (b*a) (code pos') (code pos) _ _ (yes _ ok pos')
  rw [Fintype.sum_sum_type] at hh
  simpa only [inj.eq_iff,Un,Pn,Sum.elim_inl,Sum.elim_inr] using hh

theorem idG (D:Data a b r k n h) (ok:∀t,galeOK D t=true) (c0 c':Fin n × Fin h) :
    (∑ ℓ, ((D.G (D.rho ℓ).1 c'.1 * Pn D c'.1 (D.rho ℓ).2 c'.2:ℕ):F)*(Wn D c0 ℓ:F)) =
      if c'=c0 then 1 else 0:=by
  have hh:=readRow (n*h) (code c') (code c0) _ _ (yes _ (ok c'.1) c'.2)
  simpa only [inj.eq_iff,Wn] using hh

theorem localZero (D:Data a b r k n h) (t:Fin n) (Fm:Fin b→Fin a→F)
    (ann:AnnK (fun q i=>(D.x q i:F)) (fun q j=>(D.y q j:F)) (Fin.castLE D.nr t) Fm)
    (e:Fin r ⊕ Fin a ⊕ Fin b) :
    ∑ pos:Fin b × Fin a, (Lc D t e pos:F)*Fm pos.1 pos.2=0:=by
  obtain ⟨h1,h2,h3⟩:=ann
  rw [Fintype.sum_prod_type]
  rcases e with q|i0|j0
  · simpa only [Lc,Nat.cast_mul,Finset.mul_sum,mul_assoc] using h1 q
  · simpa [Lc] using h2 i0
  · have z:∀ j:Fin b, ∑ i:Fin a, ((if j=j0 then D.x (Fin.castLE D.nr t) i else 0:ℕ):F)*Fm j i=
        if j=j0 then ∑ i:Fin a, (D.x (Fin.castLE D.nr t) i:F)*Fm j i else 0:=by
      intro j; split_ifs <;> simp
    simp only [Lc]
    rw [Finset.sum_congr rfl (fun j _=>z j)]
    simpa using h3 j0

theorem recon (D:Data a b r k n h) (t:Fin n) (ok:localOK D t=true) (Fm:Fin b→Fin a→F)
    (ann:AnnK (fun q i=>(D.x q i:F)) (fun q j=>(D.y q j:F)) (Fin.castLE D.nr t) Fm)
    (pos:Fin b × Fin a) :
    Fm pos.1 pos.2=∑ f, (Pn D t pos f:F)*Fm (D.sel t f).1 (D.sel t f).2:=by
  classical
  have step1:Fm pos.1 pos.2=∑ pos':Fin b × Fin a,
      (if pos'=pos then (1:F) else 0)*Fm pos'.1 pos'.2:=by simp
  rw [step1]
  simp_rw [←idL D t ok pos,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
      (f:=fun pos' e=>(Lc D t e pos':F)*(Un D t pos e:F)*Fm pos'.1 pos'.2)]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
      (f:=fun pos' f=>((if D.sel t f=pos' then 1 else 0:ℕ):F)*(Pn D t pos f:F)*Fm pos'.1 pos'.2)]
  have z1:∀ e, ∑ pos':Fin b × Fin a, (Lc D t e pos':F)*(Un D t pos e:F)*Fm pos'.1 pos'.2=0:=by
    intro e
    have := localZero D t Fm ann e
    calc _=(Un D t pos e:F)*∑ pos':Fin b × Fin a, (Lc D t e pos':F)*Fm pos'.1 pos'.2:=by
            rw [Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by ring
      _=0:=by rw [this,mul_zero]
  have z2:∀ f, ∑ pos':Fin b × Fin a, ((if D.sel t f=pos' then 1 else 0:ℕ):F)*(Pn D t pos f:F)*Fm pos'.1 pos'.2=
      (Pn D t pos f:F)*Fm (D.sel t f).1 (D.sel t f).2:=by
    intro f
    rw [Finset.sum_eq_single (D.sel t f)]
    · simp
    · intro q _ ne; rw [if_neg (Ne.symm ne)]; simp
    · simp
  simp_rw [z1,z2]
  simp

/-- The Gale statement over `ZMod 251`. -/
theorem galeF (D:Data a b r k n h) (hL:∀t,localOK D t=true) (hG:∀t,galeOK D t=true) :
    GaleK (K:=F) (fun t:Fin n=>Fin.castLE D.nr t) (fun r t=>(D.G r t:F))
      (fun q i=>(D.x q i:F)) (fun q j=>(D.y q j:F)):=by
  classical
  intro Fm ann gale
  let c:Fin n × Fin h→F:=fun tf=>Fm tf.1 (D.sel tf.1 tf.2).1 (D.sel tf.1 tf.2).2
  have red:∀ ℓ, ∑ c':Fin n × Fin h,
      ((D.G (D.rho ℓ).1 c'.1 * Pn D c'.1 (D.rho ℓ).2 c'.2:ℕ):F)*c c'=0:=by
    intro ℓ
    have g:=gale (D.rho ℓ).1 (D.rho ℓ).2.1 (D.rho ℓ).2.2
    rw [Finset.sum_congr rfl (fun t _=>by rw [recon D t (hL t) (Fm t) (ann t) (D.rho ℓ).2])] at g
    rw [Fintype.sum_prod_type]
    rw [←g]
    refine Finset.sum_congr rfl fun t _=>?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _=>?_
    simp only [c,Nat.cast_mul]; ring
  have cz:∀ c0, c c0=0:=by
    intro c0
    have s1:c c0=∑ c':Fin n × Fin h, (if c'=c0 then (1:F) else 0)*c c':=by simp
    rw [s1]
    simp_rw [←idG D hG c0,Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ ℓ:Fin n × Fin h, ∑ c':Fin n × Fin h,
        ((D.G (D.rho ℓ).1 c'.1 * Pn D c'.1 (D.rho ℓ).2 c'.2:ℕ):F)*(Wn D c0 ℓ:F)*c c'=0:=by
      intro ℓ
      calc _=(Wn D c0 ℓ:F)*∑ c':Fin n × Fin h,
            ((D.G (D.rho ℓ).1 c'.1 * Pn D c'.1 (D.rho ℓ).2 c'.2:ℕ):F)*c c':=by
              rw [Finset.mul_sum];exact Finset.sum_congr rfl fun _ _=>by ring
        _=0:=by rw [red ℓ,mul_zero]
    simp_rw [this]; simp
  intro t
  funext j i
  have := recon D t (hL t) (Fm t) (ann t) (j,i)
  rw [this]
  simp only [Pi.zero_apply]
  refine Finset.sum_eq_zero fun f _=>?_
  have := cz (t,f)
  simp only [c] at this
  rw [this,mul_zero]

/-! ### The integer system and the transfer to ℂ -/

abbrev Var (n b a:ℕ):=Fin n × Fin b × Fin a
abbrev Eqn (n r a b k:ℕ):=(Fin n × (Fin r ⊕ Fin a ⊕ Fin b)) ⊕ (Fin k × Fin b × Fin a)

def sysZ (x:Fin r→Fin a→ℕ) (y:Fin r→Fin b→ℕ) (G:Fin k→Fin n→ℕ) (s:Fin n→Fin r) :
    Matrix (Eqn n r a b k) (Var n b a) ℤ:=
  Matrix.of fun row col=>match row with
  | .inl (t,.inl q) => if col.1=t then ((y q col.2.1 * x q col.2.2:ℕ):ℤ) else 0
  | .inl (t,.inr (.inl i0)) => if col.1=t ∧ col.2.2=i0 then ((y (s t) col.2.1:ℕ):ℤ) else 0
  | .inl (t,.inr (.inr j0)) => if col.1=t ∧ col.2.1=j0 then ((x (s t) col.2.2:ℕ):ℤ) else 0
  | .inr (r0,j0,i0) => if col.2.1=j0 ∧ col.2.2=i0 then ((G r0 col.1:ℕ):ℤ) else 0

section
variable {K:Type} [Field K] (φ:ℤ→+*K)
variable (x:Fin r→Fin a→ℕ) (y:Fin r→Fin b→ℕ) (G:Fin k→Fin n→ℕ) (s:Fin n→Fin r)

theorem mv1 (v:Var n b a→K) (t:Fin n) (q:Fin r) :
    ((sysZ x y G s).map φ *ᵥ v) (.inl (t,.inl q))=
      ∑ j, (y q j:K)*∑ i, (x q i:K)*v (t,j,i):=by
  simp only [mulVec,dotProduct,sysZ,Matrix.map_apply,Matrix.of_apply,apply_ite φ,map_zero,
    ite_mul,zero_mul,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · simp [map_mul,Finset.mul_sum,mul_assoc]
  · intro t' _ ne; simp [ne]
  · simp

theorem mv2 (v:Var n b a→K) (t:Fin n) (i0:Fin a) :
    ((sysZ x y G s).map φ *ᵥ v) (.inl (t,.inr (.inl i0)))=∑ j, (y (s t) j:K)*v (t,j,i0):=by
  simp only [mulVec,dotProduct,sysZ,Matrix.map_apply,Matrix.of_apply,apply_ite φ,map_zero,
    map_natCast,ite_mul,zero_mul,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun j _=>?_
    rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ ne; simp [ne]
    · simp
  · intro t' _ ne; simp [ne]
  · simp

theorem mv3 (v:Var n b a→K) (t:Fin n) (j0:Fin b) :
    ((sysZ x y G s).map φ *ᵥ v) (.inl (t,.inr (.inr j0)))=∑ i, (x (s t) i:K)*v (t,j0,i):=by
  simp only [mulVec,dotProduct,sysZ,Matrix.map_apply,Matrix.of_apply,apply_ite φ,map_zero,
    map_natCast,ite_mul,zero_mul,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ ne; simp [ne]
    · simp
  · intro t' _ ne; simp [ne]
  · simp

theorem mv4 (v:Var n b a→K) (r0:Fin k) (j0:Fin b) (i0:Fin a) :
    ((sysZ x y G s).map φ *ᵥ v) (.inr (r0,j0,i0))=∑ t, (G r0 t:K)*v (t,j0,i0):=by
  simp only [mulVec,dotProduct,sysZ,Matrix.map_apply,Matrix.of_apply,apply_ite φ,map_zero,
    map_natCast,ite_mul,zero_mul,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _=>?_
  rw [Finset.sum_eq_single j0]
  · rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ ne; simp [ne]
    · simp
  · intro j _ ne; simp [ne]
  · simp

theorem kerOfGale
    (hK:GaleK s (fun r t=>(G r t:K)) (fun q i=>(x q i:K)) (fun q j=>(y q j:K)))
    (v:Var n b a→K) (hv:(sysZ x y G s).map φ *ᵥ v=0) : v=0:=by
  have z:=fun row=>congrFun hv row
  have h:=hK (fun t j i=>v (t,j,i))
    (fun t=>⟨fun q=>by have:=z (.inl (t,.inl q)); rwa [mv1] at this,
      fun i0=>by have:=z (.inl (t,.inr (.inl i0))); rwa [mv2] at this,
      fun j0=>by have:=z (.inl (t,.inr (.inr j0))); rwa [mv3] at this⟩)
    (fun r0 j0 i0=>by have:=z (.inr (r0,j0,i0)); rwa [mv4] at this)
  funext ⟨t,j,i⟩
  exact congrFun (congrFun (h t) j) i

theorem galeOfKer (hv:∀ v:Var n b a→K, (sysZ x y G s).map φ *ᵥ v=0 → v=0) :
    GaleK s (fun r t=>(G r t:K)) (fun q i=>(x q i:K)) (fun q j=>(y q j:K)):=by
  intro Fm ann gale t
  have z:=hv (fun c=>Fm c.1 c.2.1 c.2.2) (by
    funext row
    rcases row with ⟨t',q|i0|j0⟩|⟨r0,j0,i0⟩
    · rw [mv1]; exact (ann t').1 q
    · rw [mv2]; exact (ann t').2.1 i0
    · rw [mv3]; exact (ann t').2.2 j0
    · rw [mv4]; exact gale r0 j0 i0)
  funext j i
  exact congrFun z (t,j,i)
end

theorem liftC {K:Type} [Field K] (φ:ℤ→+*K) (sur:Function.Surjective φ)
    (x:Fin r→Fin a→ℕ) (y:Fin r→Fin b→ℕ) (G:Fin k→Fin n→ℕ) (s:Fin n→Fin r)
    (hK:∀ v:Var n b a→K, (sysZ x y G s).map φ *ᵥ v=0 → v=0) :
    ∀ v:Var n b a→ℂ, (sysZ x y G s).map (Int.castRingHom ℂ) *ᵥ v=0 → v=0:=by
  classical
  let A:=sysZ x y G s
  have inj:Function.Injective (A.map φ).mulVecLin:=by
    intro v w e
    have:=hK (v-w) (by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr e)
    exact sub_eq_zero.mp this
  have r1:(A.map φ).rank=Fintype.card (Var n b a):=by
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fintype_fun_eq_card]
  have r2:Fintype.card (Var n b a)≤(Aᵀ.map φ).rank:=by
    rw [Matrix.transpose_map,Matrix.rank_transpose,r1]
  have r3:=SmallW.modRank Aᵀ φ sur r2
  have onto:=(SmallW.fullRank _).mp r3
  intro v hv
  funext c
  obtain ⟨u,hu⟩:=onto (Pi.single c 1)
  have e1:(Pi.single c 1:Var n b a→ℂ) ⬝ᵥ v=v c:=by simp
  rw [Pi.zero_apply,←e1,←hu,Matrix.transpose_map,Matrix.mulVec_transpose,
    ←Matrix.dotProduct_mulVec]
  change u ⬝ᵥ ((sysZ x y G s).map (Int.castRingHom ℂ) *ᵥ v)=0
  rw [hv,dotProduct_zero]


/-! ### Range checks, so that the certificate can be split into kernel-sized parts -/
def rangeOK {n:ℕ} (f:Fin n→Bool) (lo len:ℕ):Bool:=
  (List.range' lo len).all (fun i=>if hi:i<n then f ⟨i,hi⟩ else true)

theorem of_rangeOK {n:ℕ} {f:Fin n→Bool} {lo len:ℕ} (ok:rangeOK f lo len=true)
    (i : ℕ) (hi : i < n) (h1 : lo ≤ i) (h2 : i < lo + len) : f ⟨i, hi⟩ = true := by
  unfold rangeOK at ok
  rw [List.all_eq_true] at ok
  have:=ok i (List.mem_range'_1.mpr ⟨h1,h2⟩)
  simpa [hi] using this

/-- A Gale period group from a checked certificate. -/
theorem group (D:Data a b r k n h) (hL:∀t,localOK D t=true) (hG:∀t,galeOK D t=true) :
    Gale.M2TruePeriodGroup6592135 a b r k n:=by
  refine ⟨Fin.castLEEmb D.nr,fun r t=>(D.G r t:ℂ),fun q i=>(D.x q i:ℂ),fun q j=>(D.y q j:ℂ),?_⟩
  have hF:=kerOfGale (Int.castRingHom F) D.x D.y D.G (fun t=>Fin.castLE D.nr t) (galeF D hL hG)
  have hC:=liftC (Int.castRingHom F) (ZMod.intCast_surjective) D.x D.y D.G _ hF
  exact (galeK_iff _ _ _ _).mp (galeOfKer (Int.castRingHom ℂ) D.x D.y D.G _ hC)

#print axioms group
end
end RectangularH3.ClaudeGale

import Early49Seeds
import PairDualSupply39
import Early48Compact
import Early48Link

/-! Uniform priced components from independently checked Gale,
integer and nodal seeds. The selected charge includes every possible
unused seed dimension. All integer fields are untrusted. -/
namespace RectangularH3.Middle49
open Split26 Wide29 AxisGraph
variable {A B a b z d q p R c h : ℕ}

def IntegerForm (A B q p : ℕ) :=
  let t := p/B
  t*B=p ∧ ((t=1 ∧ 1+(A-1)*(q-1)≤p) ∨
    (2≤t ∧ 2*t≤A ∧ 2*t≤q ∧ (B%2=0 ∨ 2*t<A ∨ 2*t<q) ∧
     (A-t)*q≤t*(A-2)+p))

instance (A B q p : ℕ) : Decidable (IntegerForm A B q p) := by
  unfold IntegerForm;infer_instance

theorem IntegerForm.realized (h : IntegerForm A B q p) (ha : 3≤A) (hb : 3≤B) :
    NatRealized A B q p 0 0 0 := integer_seed hb h.1 h.2 ha

def Balanced (A B q p z : ℕ) :=
  let h := p-q
  let d := A*B-(p+z+L A B)
  let k := (B+(A-3))/(d+1)
  let j := (B+(A-3))%(d+1)
  let i := d+1-j
  4≤A ∧ A*B=p+z+(L A B+d) ∧ d+1=i+j ∧ p≤B ∧ q+h≤p ∧
    quota p h k≤k ∧ quota p h (k+1)≤k+1 ∧
    i*quota p h k+j*quota p h (k+1)≤p ∧
    p ≤ i*k+j*(k+1) ∧ i*k+j*(k+1)≤B+(A-3)

instance (A B q p z : ℕ) : Decidable (Balanced A B q p z) := by
  unfold Balanced;infer_instance

theorem Balanced.realized (h : Balanced A B q p z) :
    NatRealized A B q p 0 0 z := by
  obtain ⟨ha,he,hc,hn,hq,h₀,h₁,hl,hu,hw⟩ := h
  exact (two_bins_block ha he hc hn h₀ h₁ hl hu hw).ghosts hq

def Near (A B q p z : ℕ) :=
  let h := p-q
  let k := q/h
  let u := q%h
  (5≤q ∧ A=3 ∧ B=q-1 ∧ p=q+1 ∧ z=q-5) ∨
  (4≤A ∧ A≤B ∧ 7≤q ∧ q%2=1 ∧ L A B=2*q ∧ p=q+2 ∧ A*B=q+2+z+(2*q+4)) ∨
  (4≤A ∧ A≤B ∧ 3≤h ∧ 3≤k ∧ L A B=q ∧ p=q+h ∧ A*B=p+z+p ∧
   ((q=h*k+1 ∧ k+(h+1)≤B ∧ B≤p+z) ∨
    (q=h*k+u ∧ 2≤u ∧ u≤h ∧ u≤k ∧ h.descFactorial (h/2)/(h/2).factorial≤z+1)))

instance (A B q p z : ℕ) : Decidable (Near A B q p z) := by
  unfold Near;infer_instance

theorem Near.realized (hn : Near A B q p z) :
    NatRealized A B q p 0 0 z := by
  rcases hn with ⟨hq,rfl,rfl,rfl,rfl⟩|⟨ha,hb,hq,ho,hl,rfl,he⟩|⟨ha,hb,hh,hk,hl,hp,he,hs⟩
  · exact near_one hq
  · exact near_two ha hb hq ho hl he
  rcases hs with ⟨hq,hw,hr⟩|⟨hq,hu,hd,hku,hfee⟩
  · have h := near_pivot (z:=z) ha hb hh hk hq hl hw
      (by rw [←hp];exact he) (by rw [←hp];exact hr)
    rwa [←hp] at h
  apply near_seam ha hb hh hu hd hk (by omega) hku (hl.trans hq) hp hq
    (by rw [hl,←hp];exact he) (by omega) le_rfl rfl
  unfold Many.toll
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact hfee

def Seed (A B q p z : ℕ) :=
  Near A B q p z ∨ (z=0 ∧ (IntegerForm A B q p ∨ IntegerForm B A q p)) ∨
    Balanced A B q p z

instance (A B q p z : ℕ) : Decidable (Seed A B q p z) := by
  unfold Seed;infer_instance

theorem Seed.realized (h : Seed A B q p z) (ha : 3≤A) (hb : 3≤B) :
    NatRealized A B q p 0 0 z := by
  rcases h with h|⟨rfl,h|h⟩|h
  · exact h.realized
  · exact h.realized ha hb
  · exact realized_ab (h.realized hb ha)
  exact h.realized

structure Ticket where
  q : ℕ
  p : ℕ
  count : ℕ
  A : ℕ
  B : ℕ
  z : ℕ

def Price (a b R q p A B z : ℕ) :=
  let j := p/q
  Middle38.SplitPrice.RateOK a b q p R ∨
  (q=1 ∧ p≤a ∧ p+(a-p)*(b-p)≤R) ∨
  (j*q=p ∧ 2≤j ∧ 2*j≤a ∧ 2*j≤b ∧ q≠1 ∧ (q%2=0 ∨ 2*j<a ∨ 2*j<b) ∧
    p≤R ∧ (a-j)*b≤j*(a-2)+R) ∨
  (3≤A ∧ 3≤B ∧ A≤a ∧ B≤b ∧ 0<q ∧ q≤p ∧ q+p≤A*q ∧ q+p≤B*q ∧
   a*b*q+p*(A+B-2)+q*(p+z)≤p*(a+b-2)+q*R+A*B*q ∧ Seed A B q p z)

instance (a b R q p A B z : ℕ) : Decidable (Price a b R q p A B z) := by
  unfold Price;infer_instance

theorem Price.actual (ha : 3≤a) (h : Price a b R q p A B z) :
    Wide29.Piece a q b R p := by
  rcases h with h|⟨rfl,he,hf⟩|⟨hp,hj,hx,hy,hq,ho,hr,hT⟩|⟨hA,hB,h₁,h₂,hq,hp,hx,hy,hv,hs⟩
  · exact h.piece ha
  · exact Wide29.Piece.matrix he hf
  · have H := IntegerPane.paid hj hx hy hq ho (hp.le.trans hr) hT
    rwa [hp] at H
  exact (Pair39.Dual.extend_piece hA hB h₁ h₂ hq hp hx hy (hs.realized hA hB) hv).2

#print axioms Near.realized
#print axioms Balanced.realized
#print axioms Price.actual
end RectangularH3.Middle49



/-! Independent packing of paid templates. The output is a literal
grid at the top of a rank plateau, hence a witness everywhere on it. -/
namespace RectangularH3.Middle49
open Split26 Wide29
variable {a b c R : ℕ} {xs ys : List ℕ}

def width (l : List Ticket) (v : Ticket → ℕ) :=
  (l.map fun t => t.count*v t).sum

theorem stack {l : List Ticket} (ha : 3≤a)
    (ok : l.all (fun t => decide (Price a b R t.q t.p t.A t.B t.z))=true)
    (hp : width l Ticket.p≤R) : Wide29.Piece a (width l Ticket.q) b R (width l Ticket.p) := by
  induction l with
  | nil => exact realized_bc (emptyC ..)
  | cons t l ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [width,List.map_cons,List.sum_cons] at hp ⊢
    have f := Tickets.repeat_piece (Price.actual ha ok.1) t.count ((Nat.le_add_right _ _).trans hp)
    exact f.add (ih ok.2 ((Nat.le_add_left _ _).trans hp)) hp

def ticket (n : ℕ) : Ticket :=
  ⟨n%2048,n/2048%2048,n/4194304%2048,n/8589934592%128,n/1099511627776%128,
   n/140737488355328%2048⟩

def tickets : ℕ → ℕ → List Ticket
  | 0, _ => []
  | k+1, n => ticket n :: tickets k (n/288230376151711744)

def unpack (n : ℕ) := tickets (n/1048576%16) (n/16777216)

def Valid (n : ℕ) :=
  let x := Middle48.read n
  let l := unpack n
  3≤x.a ∧ 0<x.r ∧ x.r<x.a*x.b ∧
  x.r*L x.a x.b<(x.a*x.b-x.r)*(x.hi+1) ∧
  l.all (fun t => decide (Price x.a x.b x.r t.q t.p t.A t.B t.z))=true ∧
  width l Ticket.q=x.hi ∧ width l Ticket.p≤x.r

instance (n : ℕ) : Decidable (Valid n) := by unfold Valid;infer_instance

def passed (xs : List ℕ) := xs.all (fun n => decide (Valid n))

theorem endpoint {n : ℕ} (h : Valid n) :
    let x := Middle48.read n
    3≤x.a ∧ 0<x.r ∧ x.r<x.a*x.b ∧
    x.r*L x.a x.b<(x.a*x.b-x.r)*(x.hi+1) ∧ GridSpan x.a x.b x.hi x.r := by
  obtain ⟨ha,hp,hr,ht,hf,hw,hu⟩ := h
  refine ⟨ha,hp,hr,ht,?_⟩
  rw [←hw]
  exact grid_of_realized (realized_bc ((stack ha hf hu).close hu))

def carries (a b c n : ℕ) := decide (a=n%32 ∧ b=n/32%128 ∧ deficit a b c=n/4096%256)

theorem project (ok : passed xs=true)
    (h : Strict a b c) (hv : xs.any (carries a b c)=true) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨n,hn,hv⟩ := List.any_eq_true.mp hv
  obtain ⟨ha,hb,he⟩ := of_decide_eq_true hv
  let x := Middle48.read n
  have ea : a=x.a := ha
  have eb : b=x.b := hb
  have h' : Valid n := of_decide_eq_true (List.all_eq_true.mp ok n hn)
  obtain ⟨h₁,hr,hr',hx,g⟩ := endpoint h'
  have e : expected a b c=x.r := by
    have q : x.r=a*b-deficit a b c := by
      change n%32*(n/32%128)-n/4096%256=a*b-deficit a b c
      rw [ha,hb] at he ⊢
      rw [he]
    have hh : x.r<a*b := by rw [ea,eb];exact hr'
    unfold deficit at q
    omega
  rw [ea,eb] at h e ⊢
  have hc := h.ordered₂
  have hu : c≤x.hi := by
    have ht := ((critical_plateau (by omega) hr hr'.le (by omega)).mp e).2
    by_contra! h'
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left _ h').trans ht)) hx
  rw [e]
  exact grid_of_complex (span_project_last hu (complex_of_grid g))

theorem merge (hx : passed xs=true) (hy : passed ys=true) :
    passed (xs++ys)=true := by
  unfold passed at *
  simp [List.all_append,hx,hy]

#print axioms stack
#print axioms endpoint
#print axioms project
#print axioms merge
end RectangularH3.Middle49


namespace RectangularH3.Middle49
/-! Different ticket encodings share a mathematically checked endpoint
    type; no projection or width-counting obligation is duplicated. -/
theorem to_trust {xs : List ℕ} (h : passed xs=true) : Middle48.Trust xs := by
  intro n hn
  exact endpoint (of_decide_eq_true (List.all_eq_true.mp h n hn))
#print axioms to_trust
end RectangularH3.Middle49
namespace RectangularH3.Middle49
set_option maxRecDepth 8192
set_option maxHeartbeats 36000000

def kFees54P0000 : List ℕ := [
  53293917646294215392078602643859186125,
  9565374111162672410446365508368295137773,
  63927721359883920786324120188466905581,
  53293978493522712049590848833571676717,
  92811448101962416685,
  36804080293528578335652274968393886618189,
  415902166228275408577101,
  166597932090536432237,
  36124140562707648140017666632055442903761136726570425279117,
  332474302768985850509,
  5897138704115882070251181547133297667716581354162032378573,
  2757031413168301750386391173986135809714752492743890739917,
  65403832927655913613628520795591411937997,
  75612345473649037300657388190362348196589,
  23187385729330583072407013380005638091501,
  221794260229855310573,
  85195409916702182836969682640180544237,
  36804080374658216728878459706469410595629,
  53294100187980333959613462885823615789,
  90512423242526536667917885693787128621,
  68126091903568433509390789376255155426125,
  43615044645342540100992515965878599345005,
  6683308922431799988480023992574233488842435404291261006701,
  90553819808935792306195995271285195629,
  53294140752799591088186444528362935181,
  54773078805382068220609570417643781846244784829070711133101,
  31359521026385653560893662379756461708237,
  20459810023936991121310928678663047295981,
  31020930435008261651385667906546252673024213139935034831853,
  17541302530624656908302073586406072065936322287644341591837977708863722574861,
  226915129078414214136845,
  17672882324797573694994036057848406943261339950102651036717,
  9565374415398816552733928604562905859117,
  65961828755101354254835134107028438828802973635181538399309,
  68126091984698071973729748979370793600109,
  117096902187110585294276616122800546925,
  156658034873330642358041507156214272980109,
  20459810105066629377532424605426088383629,
  36804080476070264799231425897159192724621,
  75612345595343494804434029340136304780461,
  33186559391275486008493,
  21009137089895447500344275490287600743817324093077149967533,
  74206654764974114410567822015608749159467442343198550369485,
  23187385911872269450946097668251984323789,
  31359521127797701529419736592166085207309,
  69487221513219151295258531435841860130093,
  16376380265042639199591691691363353756973,
  156658034893613052327992048150288305218893,
  23187385972719498228714551660018068108621,
  28271633469753766600750604796909305348889549699865503860077,
  36804080557199903232856268387034786452845,
  27094676882685314346406894611875386532330113038330052765037,
  738302673524836595053,
  132822318493460528993532440743451633661325,
  34081780184839859955412878722217835509197,
  196850622538619362515327031910032930253,
  324879813067579239113752985579727253419501,
  113069990536894375781917436678869707146733,
  95799516941649053820328989909186695141868448489491360138765,
  68126092106392529524526996658048563713581,
  99448062096908066284748405855243708163661,
  5897138815190006507399803330623253468556838117686008653389,
  72832006282346866826986987412183748635451342763815389656685,
  360976328521173859957975208462577270298253]
theorem okkFees54P0000 : passed kFees54P0000=true := by decide +kernel

def kFees54P0001 : List ℕ := [
  80447406079404863198893,
  98086932649516625469802635737240302835405,
  221795667604739040973,
  143036106494191562236539969847069098952429,
  61315127916827941068085836009977044866797,
  51101298560214203468739969698509952964365,
  185263021423801207301922645834367806797581,
  252686782241519636390406128692694297671501,
  69487221655196018466512865735696108033869,
  82451480792384894143428311218781982015584575700037623162701,
  68126092167239758524599613441385691432781,
  65403833211609648064751906730887306651469,
  125330789630901292078414489597829710182285,
  75612345798167590769966509532426115839917,
  175049233504199813000473363204593231959981,
  49864495652274712651786641737066565815319784870150397052909,
  34081780387663955833618616584995323869165,
  191533710723926587025535914990163642349,
  79020486338834914848861715409006504589325,
  57396231660747197805787359633548163606541,
  9565374111162672497958872245354136474062,
  18425911174081141452199702753789529161544418722600600014,
  26751017750384539783025319115080487374,
  36804080293528578366366392081633931055662,
  221794049123622748718,
  23187385688765763777591165724756549984846,
  95829193347882534773455223866188284526,
  20459809902242533397832700919742386569902,
  65403832927655913682398559163407902356142,
  6683308910739786889832800646944754827112171247043800642254,
  85195409916702182836969753008924721870,
  160736147821663801274275859916654374990574,
  25223763363574963546605252970984029475566,
  36804080374658216750258956664182891799310,
  19636009095111613550140218831506706724043225042744226534190,
  406261349638793810734,
  43615044645342540181439919793311781675854,
  95829254195111525658728696586258572110,
  20459810044219400724962599102610298581966,
  31804047629012143872763489162006210369897350002668731593678,
  43615044706189768945134084517761646805998,
  223390638651363079238367878027618975699950,
  143722899273631983311239905739899470830,
  61315127734286254670657285790527113094158,
  27485475206535515894807505009511875252155062111840832295950,
  69883496816798576858130850074092229766690611073652836488238,
  26590251058629105396391147977537961047086,
  163458406838141140436278384314944185398382,
  75612345615625904495486661415489321018510,
  72890086659995794066371374517863466656910,
  78912960543594672088915352744581358415835844814593584243886,
  69487221533501560898910201859789111416078,
  163458406878705959567986679718228927964462,
  75612345656190723615389040611978058663214,
  99442786682744879056920531185565874521422,
  36804080577482312786775660903655404754254,
  72890086720843022877326385719336476374382,
  223390638712210308101417503299976758056334,
  65403833130480009650145225035063924921742,
  34081780225404679004331033801086374000046,
  90553961785803017830995545054633158062,
  347333173910752906882121544050440394782158,
  115786974118936021687118118432093493282254,
  360955102411596348278204649242251162318350]
theorem okkFees54P0001 : passed kFees54P0001=true := by decide +kernel

def kFees54P0002 : List ℕ := [
  68126092126674939286563852850987402565134,
  191533670159107379722194926358172636718,
  242457085104031561224406520514473804207694,
  129408902619779463017105530801245787571790,
  159632238735928259405803786648785626702,
  386832513033556912649225471212402598254190,
  202957746021792374695338065712052516988526,
  140303255293505144567488790748144473515662,
  148475349011600715917995749367970460387022,
  156647442749978696262560823792399966070542,
  257440143092831262477344941076617116325646,
  268334495766556943574046383200080253744942,
  434503945874456489667647781764152795924270,
  305111575913448429230596315515372676917038,
  65172605565093168599662362121536366864727887429244172973902,
  160736148024487897617894680071733856528206,
  450848133330930040105850907344454904260462,
  132303572703584781540641786295851183203141901859381308635022,
  75612345818450000609978041085492610824078,
  183891299690818351297618082705828206712718,
  468553450234795032729409717458444990363566,
  34944131056549569084510633610011064677978749796836814727086,
  260162402068743782276150113999065704650702,
  68126092248369396908473875465039654528974,
  189335817622360981291503547611166877771790,
  268334495786839353721178045137494487693326,
  183891299731383169895272961047584620013582]
theorem okkFees54P0002 : passed kFees54P0002=true := by decide +kernel

def wordsFees54P0 := (kFees54P0000 ++ (kFees54P0001 ++ kFees54P0002))
theorem validFees54P0 : passed wordsFees54P0=true := (merge okkFees54P0000 (merge okkFees54P0001 okkFees54P0002))
theorem gridFees54P0 {a b c : ℕ} (hs : Strict a b c) (h : wordsFees54P0.any (carries a b c)=true) :
    GridSpan a b c (expected a b c) := project validFees54P0 hs h
#print axioms validFees54P0
#print axioms gridFees54P0

theorem trustFees54P0 : Middle48.Trust wordsFees54P0 := to_trust validFees54P0
#print axioms trustFees54P0
end RectangularH3.Middle49

namespace RectangularH3.Middle49.Fees54Join
open Middle29 Middle48 SplitBatch27.Upper35
variable {a b c : ℕ}

theorem strip {ys : List ℕ} (h : Trust ys) (w : Wing a b) :
    DeficitEnds a b ↔
      ∀ d ∈ left (ys ++ wordsFees54P0) a b,
        GridSpan a b (endFor a b d) (expected a b (endFor a b d)) :=
  left_iff (Trust.append h trustFees54P0) w

theorem paid (h : Strict a b c) (hk : deficit a b c ∈ keysAt wordsFees54P0 a b) :
    GridSpan a b c (expected a b c) :=
  lookup trustFees54P0 h hk

theorem extend {ys : List ℕ} (h : Trust ys) :
    H3Exact ↔ ∀ a b c, Strict a b c → Middle47.front.hit a b c = false →
      deficit a b c ∉ keysAt (ys ++ wordsFees54P0) a b →
      GridSpan a b c (expected a b c) :=
  restricted (Trust.append h trustFees54P0)

#print axioms strip
#print axioms paid
#print axioms extend
end RectangularH3.Middle49.Fees54Join

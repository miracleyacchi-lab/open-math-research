import ResearchVerification.Friedland.RectH2.AdjacentCross
import ResearchVerification.Friedland.RectH2.PartialTangent
import ResearchVerification.Friedland.TensorBorderGlue

/-! Literal seeds D3 and X32 of the pinned original adjacent-width
paper c8501590fc9141b0284fc1a4922fe5e88107041e, §2 and check.py.
The integer factors are exactly those from the saved NumPy generator
(seed 20291513 and 20291609, respectively). Each selected integer minor uses a packed right inverse modulo 101.
Each row of the product is checked independently by the Lean kernel. -/
namespace ResearchVerification.Friedland.RectH2.AdjacentSeeds

open Matrix AdjacentCross
open scoped BigOperators

/-- The digits pack an integer modular right inverse in row-major order.
The check reads entries of the original minor, with no assumed rank. -/
private def unpack {n : ℕ} (code : ℕ) (i j : Fin n) : ℤ :=
  ((code / 128^(n*i.val+j.val) % 128 : ℕ) : ℤ)

private def checkRow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (code : ℕ)
    (i : Fin n) : Bool :=
  (List.finRange n).all fun j =>
    decide ((List.ofFn (fun k : Fin n => A i k * unpack code k j)).sum % 101 =
      if i=j then (1:ℤ) else 0)

private theorem unpack_correct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (code : ℕ) (h : ∀ i, checkRow A code i=true) :
    A.map (Int.castRingHom (ZMod 101)) *
      (Matrix.of (unpack (n:=n) code)).map (Int.castRingHom (ZMod 101)) = 1 := by
  ext i j
  have he := of_decide_eq_true (List.all_eq_true.mp (h i) j (List.mem_finRange j))
  rw [List.sum_ofFn] at he
  have he' := congrArg (fun z : ℤ => (z : ZMod 101)) he
  have hm (x : ℤ) : ((x % 101 : ℤ) : ZMod 101) = (x : ZMod 101) := ZMod.intCast_mod x 101
  simp only [hm, Int.cast_sum, Int.cast_mul, apply_ite,
    Int.cast_one, Int.cast_zero] at he'
  simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.of_apply,Int.coe_castRingHom,
    Matrix.one_apply]
  by_cases h : i=j <;> simpa [h] using he'

private theorem packed_surjective {n : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    (A : Matrix (Fin n) U ℤ) (c : Fin n → U) (code : ℕ)
    (h : ∀ i, checkRow (A.submatrix id c) code i=true) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  let B := A.submatrix id c
  have hu : IsUnit (B.map (Int.castRingHom (ZMod 101))) :=
    Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,unpack_correct B code h⟩)
  have hd : (B.map (Int.castRingHom (ZMod 101))).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hb : B.det ≠ 0 := by
    intro hz
    apply hd
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,hz,map_zero]
  have hc : IsUnit (B.map (Int.castRingHom ℂ)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hb
  intro T
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hc T
  refine ⟨fun u => ∑ j : Fin n,if c j=u then v j else 0,?_⟩
  funext i
  rw [TensorBorderGlue.mulVec_column_extension]
  exact congrFun hv i

private def rowD (i : Fin 36) : Fin 3 × Fin 3 × Fin 4 :=
  (⟨i.val/12,by have hi := i.isLt; omega⟩,
    ⟨i.val/4%3,by omega⟩,⟨i.val%4,by omega⟩)

private theorem rowD_surjective : Function.Surjective rowD := by
  rintro ⟨i,j,k⟩
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  refine ⟨⟨12*i.val+4*j.val+k.val,by omega⟩,?_⟩
  apply Prod.ext
  · apply Fin.ext
    change (12*i.val+4*j.val+k.val)/12=i.val
    omega
  · apply Prod.ext
    · apply Fin.ext
      change (12*i.val+4*j.val+k.val)/4%3=j.val
      omega
    · apply Fin.ext
      change (12*i.val+4*j.val+k.val)%4=k.val
      omega

private def rowX (i : Fin 18) : Fin 3 × Fin 3 × Fin 2 :=
  (⟨i.val/6,by have hi := i.isLt; omega⟩,
    ⟨i.val/2%3,by omega⟩,⟨i.val%2,by omega⟩)

private theorem rowX_surjective : Function.Surjective rowX := by
  rintro ⟨i,j,k⟩
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  refine ⟨⟨6*i.val+2*j.val+k.val,by omega⟩,?_⟩
  apply Prod.ext
  · apply Fin.ext
    change (6*i.val+2*j.val+k.val)/6=i.val
    omega
  · apply Prod.ext
    · apply Fin.ext
      change (6*i.val+2*j.val+k.val)/2%3=j.val
      omega
    · apply Fin.ext
      change (6*i.val+2*j.val+k.val)%2=k.val
      omega

private theorem surjective_of_rows {Q U : Type} [Fintype U] {n : ℕ}
    (row : Fin n → Q) (hr : Function.Surjective row)
    (A : Matrix Q U ℤ)
    (hs : Function.Surjective
      ((A.submatrix row id).map (Int.castRingHom ℂ)).mulVec) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  intro T
  obtain ⟨v,hv⟩ := hs (T ∘ row)
  refine ⟨v,?_⟩
  funext q
  obtain ⟨i,rfl⟩ := hr q
  exact congrFun hv i

private theorem cast_tangent {I J K R : Type}
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (own : R → Bool) (x : R → I → ℤ) (y : R → J → ℤ)
    (z : R → K → ℤ) :
    (PartialTangent.matrix own x y z).map (Int.castRingHom ℂ) =
      PartialTangent.matrix own (fun t i => (x t i:ℂ))
        (fun t j => (y t j:ℂ)) (fun t k => (z t k:ℂ)) := by
  ext q c
  rcases c with ⟨t,i|j|k⟩ <;>
    simp only [Matrix.map_apply,PartialTangent.matrix] <;> split <;> simp

private theorem cast_cross {I J K R S : Type}
    [DecidableEq J] [DecidableEq K]
    (x : R → I → ℤ) (y : R → J → ℤ) (x' : S → I → ℤ)
    (z : S → K → ℤ) :
    (crossMatrix x y x' z).map (Int.castRingHom ℂ) =
      crossMatrix (fun t i => (x t i:ℂ)) (fun t j => (y t j:ℂ))
        (fun t i => (x' t i:ℂ)) (fun t k => (z t k:ℂ)) := by
  ext q c
  rcases c with ⟨t,k⟩|⟨t,j⟩
  · by_cases hk : k=q.2.2 <;> simp [crossMatrix,hk]
  · by_cases hj : j=q.2.1 <;> simp [crossMatrix,hj]

private def dX : Fin 5 → Fin 3 → ℤ :=
  ![![5,5,5],![1,2,6],![4,9,6],![2,4,9],![7,0,10]]
private def dY : Fin 5 → Fin 3 → ℤ :=
  ![![2,3,4],![6,1,0],![6,1,0],![5,5,0],![4,10,5]]
private def dZ : Fin 5 → Fin 4 → ℤ :=
  ![![1,0,10,6],![4,10,3,6],![4,6,5,7],![10,0,10,3],![2,4,5,8]]

private def dA :=
  PartialTangent.matrix (fun _ : Fin 5 => true) dX dY dZ

private def dcol : Fin 36 →
    PartialTangent.Col (Fin 3) (Fin 3) (Fin 4) (Fin 5) :=
  ![(0,.inl 0),(0,.inl 1),(0,.inl 2),(0,.inr (.inl 0)),
    (0,.inr (.inl 1)),(0,.inr (.inr 0)),(0,.inr (.inr 1)),(0,.inr (.inr 2)),
    (1,.inl 0),(1,.inl 1),(1,.inl 2),(1,.inr (.inl 0)),
    (1,.inr (.inl 2)),(1,.inr (.inr 0)),(1,.inr (.inr 1)),(1,.inr (.inr 2)),
    (2,.inl 0),(2,.inl 1),(2,.inr (.inl 0)),(2,.inr (.inl 2)),
    (2,.inr (.inr 0)),(2,.inr (.inr 1)),(3,.inl 0),(3,.inl 1),
    (3,.inl 2),(3,.inr (.inl 0)),(3,.inr (.inl 2)),(3,.inr (.inr 0)),
    (3,.inr (.inr 1)),(3,.inr (.inr 2)),(4,.inl 0),(4,.inl 1),
    (4,.inl 2),(4,.inr (.inl 0)),(4,.inr (.inr 0)),(4,.inr (.inr 1))]

private def dcode : ℕ := 3191861435835496715206538477100223269786527191294454867129695916976772177391476375202424559688544040077290550055083402386707371156755634784986830556883984739733818978389509906625970786668705015781833069170427732678580292091605140982225314126930881703298459466216061847980387674465846322402078146086736043368799042812577345977385069121655045559750821750014709092064856896021954037933248392269607185978338462794575697500662363149984505590333059502846914264703085068655440619095457241842501063694172924700207895942278179654950952429670315931417743329978931346764465459867944890865556422560153460185242798557241238850377845934281387734453426061728114350999235385647325569352932899443426993829456144643398333335854191218036884139775955543972995572820809547565490065014703039431200105652147599090344725585336445140054407399843892981214867837995352674020521970893236838721726852724077333458365983934849365764379198452249109872158449221572975557749635003465406671324927312891732143303888851687096964853735887208019476587555467673055272293607221830591680245672516858339120048365229774605556535457007421166284725021240264750878540591593182983163827683885493144279006428544964712939240607250844730366959308023559540356792585696711573702561253335186504850388381354538438824742339919788278336581471463601023006914559050485687999366185545287281266040922713731437324860691361120153683563190008249706193460917263412713035688040981082102904274240908910226063354316979423199384824685241359115615914965590829640653852190596802398638471615117095426655485946954093420754970613280924216637970024863309453496541281496900761961181518555617016186960131454116914519106640755692467390483848976312035317628471633929981088442841909693112158474474085451461505853489287706997813734155857085003807203674362829289523194779362490973674184524435996127660903513281041747095098007348022483922072437775552523465593688078310299826668307488738476766130752846622764169812203522734702038746966877418815705040054785511149378295051699118230184852648342077661057160155594156463920366177568465963901267975312276985147773865020417701829907156490651088983025414852912359274479498865474308757958006381002162637167666284553313946190588095498433342579578370028482558593363126891832673469765777104116134086598334963577953771623858932732143206601226218523554124729970124107436969517837130265744731837468001458305070891136960991681451956419259434865202968058998091093932511557999003060409999569759327564750623200989238119782792101626297850235767929918698558613082756829672032160212949762618135395127662195806588022789505536785994338329225419012140188690830354530358085052866235902744794025043442044044801216993502340504801509294799243707944984865558661541416939905469289104838792092948

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow0 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 0 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow1 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 1 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow2 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 2 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow3 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 3 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow4 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 4 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow5 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 5 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow6 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 6 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow7 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 7 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow8 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 8 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow9 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 9 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow10 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 10 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow11 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 11 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow12 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow13 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 13 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow14 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 14 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow15 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 15 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow16 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 16 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow17 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 17 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow18 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow19 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 19 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow20 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 20 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow21 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 21 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow22 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 22 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow23 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 23 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow24 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 24 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow25 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 25 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow26 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 26 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow27 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 27 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow28 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 28 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow29 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 29 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow30 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 30 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow31 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 31 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow32 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 32 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow33 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 33 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow34 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 34 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow35 : checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 35 = true := by decide +kernel

private theorem dcheck : ∀ i, checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode i=true := by
  intro i
  fin_cases i
  · exact drow0
  · exact drow1
  · exact drow2
  · exact drow3
  · exact drow4
  · exact drow5
  · exact drow6
  · exact drow7
  · exact drow8
  · exact drow9
  · exact drow10
  · exact drow11
  · exact drow12
  · exact drow13
  · exact drow14
  · exact drow15
  · exact drow16
  · exact drow17
  · exact drow18
  · exact drow19
  · exact drow20
  · exact drow21
  · exact drow22
  · exact drow23
  · exact drow24
  · exact drow25
  · exact drow26
  · exact drow27
  · exact drow28
  · exact drow29
  · exact drow30
  · exact drow31
  · exact drow32
  · exact drow33
  · exact drow34
  · exact drow35

/-- D3 is the actual full tangent for the original (3,3,4;5) seed. -/
theorem triple_diagonal : ActualSpan (Fin 3) (Fin 3) (Fin 4) (Fin 5) := by
  have hs := packed_surjective
    (dA.submatrix rowD id) dcol dcode dcheck
  have hfull := surjective_of_rows rowD rowD_surjective dA hs
  unfold dA at hfull
  rw [cast_tangent] at hfull
  have h := (PartialTangent.at_iff_surjective (fun _ : Fin 5 => true)
    (fun t i => (dX t i:ℂ)) (fun t j => (dY t j:ℂ))
    (fun t k => (dZ t k:ℂ))).mpr hfull
  refine ⟨(fun t i => (dX t i:ℂ)),(fun t j => (dY t j:ℂ)),
    (fun t k => (dZ t k:ℂ)),?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩ := h T
  refine ⟨u,v,w,?_⟩
  intro i j k
  simpa only [if_true] using ht i j k

private def cX : Fin 5 → Fin 3 → ℤ :=
  ![![10,1,8],![1,6,1],![10,8,7],![5,6,3],![8,6,3]]
private def cY : Fin 5 → Fin 3 → ℤ :=
  ![![0,6,7],![0,3,8],![5,0,0],![1,6,6],![4,0,1]]
private def cX' : Fin 3 → Fin 3 → ℤ :=
  ![![7,0,3],![6,1,4],![9,3,1]]
private def cZ : Fin 3 → Fin 2 → ℤ :=
  ![![3,8],![8,6],![10,1]]

private def cA := crossMatrix cX cY cX' cZ

private def ccol : Fin 18 → CrossCol (Fin 3) (Fin 2) (Fin 5) (Fin 3) :=
  ![.inl (0,0),.inl (0,1),.inl (1,0),.inl (1,1),.inl (2,0),
    .inl (2,1),.inl (3,0),.inl (3,1),.inl (4,0),.inl (4,1),
    .inr (0,0),.inr (0,1),.inr (0,2),.inr (1,0),.inr (1,1),
    .inr (1,2),.inr (2,0),.inr (2,1)]

private def ccode : ℕ := 34049115382973178966445969717931778469901135032814251164893438526930884393182677038849641753316856712281582115034069359361844018305480317011095417597638279199085765555160040605986836738230027563338877543633822609228231766288418143527894198901093112844891363251804955346006176443692063579313925388740173962467341557896978468749637331974862662865935056065040677582251639924896789942033363769009488523499765256273590754081975027968779898971336338351671118970636751375048700253108327841422083060906140516908386903035488281217270472019374933897251361846457874186855429764559777508126318544601042264013430052347893291991159823180539806095877673471004110159844542421269522848965152482174997

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow0 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 0 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow1 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 1 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow2 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 2 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow3 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 3 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow4 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 4 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow5 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 5 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow6 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 6 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow7 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 7 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow8 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 8 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow9 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 9 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow10 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 10 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow11 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 11 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow12 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow13 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 13 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow14 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 14 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow15 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 15 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow16 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 16 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow17 : checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 17 = true := by decide +kernel

private theorem ccheck : ∀ i, checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode i=true := by
  intro i
  fin_cases i
  · exact crow0
  · exact crow1
  · exact crow2
  · exact crow3
  · exact crow4
  · exact crow5
  · exact crow6
  · exact crow7
  · exact crow8
  · exact crow9
  · exact crow10
  · exact crow11
  · exact crow12
  · exact crow13
  · exact crow14
  · exact crow15
  · exact crow16
  · exact crow17

/-- X32 is the actual pair of original C/B arm families for the
(3,3,2;5,3) cross seed. -/
theorem triple_plane_cross :
    CrossSpan (Fin 3) (Fin 3) (Fin 2) (Fin 5) (Fin 3) := by
  have hs := packed_surjective
    (cA.submatrix rowX id) ccol ccode ccheck
  have hfull := surjective_of_rows rowX rowX_surjective cA hs
  unfold cA at hfull
  rw [cast_cross] at hfull
  exact ⟨_,_,_,_,hfull⟩

#print axioms triple_diagonal
#print axioms triple_plane_cross
end ResearchVerification.Friedland.RectH2.AdjacentSeeds

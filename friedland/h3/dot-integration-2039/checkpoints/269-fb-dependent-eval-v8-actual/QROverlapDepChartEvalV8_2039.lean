import QROverlapDepChartCoreV7_2039
namespace FAHall2039
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
/-- Exact ring-map evaluation of the two normalized subspace frames,
    each actual row pivot and the original λ chart. -/
theorem qrOverlapDepChart_eval2039 {E p g D k N B Q cap:ℕ}
    (own:Fin N→Fin k) (left right:Fin B→Fin k)
    (shape:QROverlapDepShape2039 E p g k N B Q cap)
    (u:QROverlapDepParam2039 E p g D k N B Q cap shape.1→ℂ) (t:QRCountOutput2039 E p D N B):
    MvPolynomial.eval u (qrOverlapDepChart2039 own left right shape t)=
      qrOverlapDepRecordChart2039 own left right shape u t := by
  classical
  rcases shape with ⟨d,e,f,ep,es,sel,le⟩
  let Vars:=QROverlapDepParam2039 E p g D k N B Q cap d
  let ev:MvPolynomial Vars ℂ→+*ℂ:=MvPolynomial.eval u
  let Bp:Matrix (Fin (E-p)) (Fin p) (MvPolynomial Vars ℂ):=fun z h=>X (.inl (.inl (z,h)))
  let Bn:Matrix (Fin (E-p)) (Fin p) ℂ:=fun z h=>u (.inl (.inl (z,h)))
  let Fp:Matrix (Fin E) (Fin p) (MvPolynomial Vars ℂ):=qrGraphFrameRing2039 e Bp
  let Fn:Matrix (Fin E) (Fin p) ℂ:=qrGraphFrameRing2039 e Bn
  let Cp (i:Fin k):Matrix (Fin E) (Fin g) (MvPolynomial Vars ℂ):=Fp*qrGraphFrameRing2039 (f i) (fun z h=>X (.inl (.inr (i,z,h))))
  let Cn (i:Fin k):Matrix (Fin E) (Fin g) ℂ:=Fn*qrGraphFrameRing2039 (f i) (fun z h=>u (.inl (.inr (i,z,h))))
  have ef:Fp.map ev=Fn:=by
    have eb:Bp.map ev=Bn:=by
      ext z h
      change ev (X (.inl (.inl (z,h))))=u (.inl (.inl (z,h)))
      exact MvPolynomial.eval_X _
    change (qrGraphFrameRing2039 e Bp).map ev=qrGraphFrameRing2039 e Bn
    exact (qrGraphFrameRing_map2039 ev e Bp).trans (congrArg (qrGraphFrameRing2039 e) eb)
  have ec (i:Fin k):(Cp i).map ev=Cn i:=by
    let Bp':Matrix (Fin (p-g)) (Fin g) (MvPolynomial Vars ℂ):=fun z h=>X (.inl (.inr (i,z,h)))
    let Bn':Matrix (Fin (p-g)) (Fin g) ℂ:=fun z h=>u (.inl (.inr (i,z,h)))
    let Gp:Matrix (Fin p) (Fin g) (MvPolynomial Vars ℂ):=qrGraphFrameRing2039 (f i) Bp'
    let Gn:Matrix (Fin p) (Fin g) ℂ:=qrGraphFrameRing2039 (f i) Bn'
    have eg:Gp.map ev=Gn:=by
      have eb:Bp'.map ev=Bn':=by
        ext z h
        change ev (X (.inl (.inr (i,z,h))))=u (.inl (.inr (i,z,h)))
        exact MvPolynomial.eval_X _
      change (qrGraphFrameRing2039 (f i) Bp').map ev=qrGraphFrameRing2039 (f i) Bn'
      exact (qrGraphFrameRing_map2039 ev (f i) Bp').trans (congrArg (qrGraphFrameRing2039 (f i)) eb)
    change (Fp*Gp).map ev=Fn*Gn
    have em:(Fp*Gp).map ev=(Fp.map ev)*(Gp.map ev):=by
      ext x y
      simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul]
    rw [em,ef,eg]
  rcases t with (⟨r,z⟩|⟨d0,s⟩)
  · rcases r with r|r
    · let Yp:Matrix (Fin (E-g)) Unit (MvPolynomial Vars ℂ):=fun j _=>X (.inr (.inl (.inl (r,j))))
      let Yn:Matrix (Fin (E-g)) Unit ℂ:=fun j _=>u (.inr (.inl (.inl (r,j))))
      change ev (splitRowChart2039 (ep r) (Cp (own r)).transpose Yp z ())=
        splitRowChart2039 (ep r) (Cn (own r)).transpose Yn z ()
      have ey:Yp.map ev=Yn:=by ext j t;exact MvPolynomial.eval_X _
      have et:((Cp (own r)).transpose).map ev=(Cn (own r)).transpose:=by
        change ((Cp (own r)).map ev).transpose=_
        rw [ec]
      have h:=splitRowChart_map2039 ev (ep r) (Cp (own r)).transpose Yp
      rw [et,ey] at h
      exact congrFun (congrFun h z) ()
    · let Jp:Matrix (Fin (2*g-(d.val r).val)) (Fin E) (MvPolynomial Vars ℂ):=fun j i=>match sel r j with
        | .inl a=>Cp (left r) i a
        | .inr b=>Cp (right r) i b
      let Jn:Matrix (Fin (2*g-(d.val r).val)) (Fin E) ℂ:=fun j i=>match sel r j with
        | .inl a=>Cn (left r) i a
        | .inr b=>Cn (right r) i b
      let Yp:Matrix (Fin (E-(2*g-(d.val r).val))) Unit (MvPolynomial Vars ℂ):=fun j _=>X (.inr (.inl (.inr ⟨r,j⟩)))
      let Yn:Matrix (Fin (E-(2*g-(d.val r).val))) Unit ℂ:=fun j _=>u (.inr (.inl (.inr ⟨r,j⟩)))
      change ev (splitRowChart2039 (es r) Jp Yp z ())=splitRowChart2039 (es r) Jn Yn z ()
      have ey:Yp.map ev=Yn:=by ext j t;exact MvPolynomial.eval_X _
      have ej:Jp.map ev=Jn:=by
        ext j i
        change ev (Jp j i)=Jn j i
        change ev (match sel r j with | .inl a=>Cp (left r) i a | .inr b=>Cp (right r) i b)=
          (match sel r j with | .inl a=>Cn (left r) i a | .inr b=>Cn (right r) i b)
        rcases h:sel r j with a|b
        · exact congrFun (congrFun (ec (left r)) i) a
        · exact congrFun (congrFun (ec (right r)) i) b
      have h:=splitRowChart_map2039 ev (es r) Jp Yp
      rw [ej,ey] at h
      exact congrFun (congrFun h z) ()
  · change ev (RectangularH3.PaperPencil.paperLambdaChart1442 e
      (fun z h=>X (.inl (.inl (z,h)))) le (fun q=>X (.inr (.inr (d0,q)))) s)=
        RectangularH3.PaperPencil.paperLambdaChart1442 e
          (fun z h=>u (.inl (.inl (z,h)))) le (fun q=>u (.inr (.inr (d0,q)))) s
    let B0:Fin (E-p)→Fin p→MvPolynomial Vars ℂ:=fun z h=>X (.inl (.inl (z,h)))
    let U0:Fin Q→MvPolynomial Vars ℂ:=fun q=>X (.inr (.inr (d0,q)))
    have eb:(fun z h=>ev (B0 z h))=(fun z h=>u (.inl (.inl (z,h)))):=by
      funext z h
      exact MvPolynomial.eval_X _
    have eu:(fun q=>ev (U0 q))=(fun q=>u (.inr (.inr (d0,q)))):=by
      funext q
      exact MvPolynomial.eval_X _
    change ev (RectangularH3.PaperPencil.paperLambdaChart1442 e B0 le U0 s)=_
    calc
      _ = RectangularH3.PaperPencil.paperLambdaChart1442 e
          (fun z h=>ev (B0 z h)) le (fun q=>ev (U0 q)) s :=
        RectangularH3.PaperPencil.paperLambdaChart_eval1442 e B0 le U0 (show Vars→ℂ from u) s
      _ = _ := by rw [eb,eu]

#print axioms qrOverlapDepChart_eval2039
end
end FAHall2039

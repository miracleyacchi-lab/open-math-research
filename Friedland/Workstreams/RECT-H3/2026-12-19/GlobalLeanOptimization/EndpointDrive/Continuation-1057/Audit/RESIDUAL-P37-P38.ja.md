# P37/P38 と一般G9/P–Qの消費監査（ソース読取りのみ）

## 現行根・制約・P38で変わるもの
- 現行受理根は RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 :
  H3Exact ↔ Ends scopeAfterG29D2425660203。
- Strict(a,b,c) は 4≤a, a≤b, b<c, c<(a−1)(b−1)。
  expected(a,b,c)=⌈abc/(a+b+c−2)⌉、E=ab−expected。
  Goal a b c = GridSpan a b c (expected a b c)。標点の存在は任意のテンソルより外の量化。
- Ends(P) = ∀ a b c, Strict a b c → P a b c → Cap P a b c → Goal a b c。
  Cap P a b c = c+1<Upper a b → P a b (c+1) →
  expected a b (c+1) ≠ expected a b c。
- P'=afterHit P hit のメンバー条件は P ∧ Cap P ∧ ¬hit。
  このもと Cap P' は Cap P に次点の P' から P を射影すると従う。逆に P' の
  メンバー条件中に Cap P が既にある。従って、P' の正確な Ends 入力は
  Strict ∧ P ∧ Cap P ∧ ¬hit（論理展開）。祖先Capを切り離さない。
- P38原本 OfficialD242772AfterP370203.lean（SHA256
  01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2）は
  P38 = afterHit P37 fixedD242772Hit0203、hit = ((a,b,c)=(4,27,72))。
  p37_second_remaining_0203 により、これは f=E−L=2 の唯一の残存Ends入力。
  no_second_deficit_after_g29_and_d2_both_0203 の仮定は Strict∧P38∧E=L+2
  だけ（現在の Cap P38 を書かなくても P37 の Cap は P38 に内蔵）。
- P38が受理されたときの新しい実端点除外は (4,27,72;77) の1件。他の端点や
  祖先の領域定理を再検証する必要はない。P37までの全符号付き条件を保持：
  直近の D2 (4,25,66;71)、G29 (25,47,75;608)、BAND (13,13,c;135)
  92≤c≤95（旧scopeに生きる右端は95のみ）、D2 (6,11,43),(4,11,25),(4,5,8)、
  mixed/odd pencil、L≥8のD2整数条件、adaptive branches、その全祖先。
  依存復元記録を証明受理と数えず、P38未起動の間はP37のみを現行扱いにする。

## 継承した cut のソース連鎖（新しい方から）
P38候補からP37を経て、G29、BAND、D2SixEleven、D2FirstPressure、
MixedD2Literal、MixedThree、OddPencil、SmallSecond、AdaptiveRemainder、
AdaptiveSecond、AdaptiveBalanced、BalancedD8Paper、BalancedQuotas、
A17Last、A17Next6、A17Next5、HigherStaticBudget、Case3aHigh、HigherWideSqrt、
A17FifthD9AndD7 の順。各段階は直前の Scope/Cap を保持した afterHit。
古い P21 や別ルートの root に戻さない。

- D8 (13,38,369≤c≤375;437) は、旧の条件付き係数ルートとは別の
  D8Blocks2232→D8Plateau2232→OfficialAfterBalancedD8Paper2232 により
  既にP37の公式祖先に含まれる。OfficialAfterBalancedD8Paper2232.olean の
  固定 SHA256 は
  3de2dee987ea1b22293f918aa8f1817c2639568d0266c320a3bd9e055fedb089。
  実afterHit祖先を読んだ結果であり、選択表にあるだけの補助importではない。
- A17Next6 は a=17,61≤b≤63,c=b+18，A17Last は (17,64,82)。
  A17Next5（b=58〜60,c=b+18）、以前のA17/A16、D7の353≤c≤360、
  D9の384≤c≤391は祖先に残る。HIGHER広幅平方根とCase3a高欠損は
  official_after_higher_and_case3a_high_1920 の累積同値を消費して
  いる。上述の条件を超えてHIGHER全体や小欠損全体の完了を意味しない。
- OddSecondActual2258 は実際の AdaptiveBalanced2258 の親ではない。
  補助importの存在だけで公式祖先と数えない。

## G9・P/Qの実際の型と開いた接点
- 旧紙面のG9は Strict、E=t(L−t+1), 2≤t≤a。今の新規処理は特に
  t≥4、a,b≥2t+1、n=tc−R=(t−1)u+q>0、1≤q≤t−2、s_owner=t−q、
  v=c−u−1、R=u+s_owner+tv。ゼロ剰余・R≥tc・既除外t=2,3は別。
  これは全P37/P38残存がその領域に含まれると主張するものではない。
- 同一原星についての奇数通常ビン／混合最終ビン／例外小 t の実配分と
  受信先ごとの本物のhPayを供給する。各正規化商の保持長 s_raw は
  R−(所有者数)−3。g9_normalized_rankone_margin1034 が card I+card J−2<s_raw
  を供給する。rank 1では共有橋費用を使わない。
- g9_actual_normalized_rank1034 は hEdges と上記rank1条件、および
  ∀r, 2≤r → r≤card I → r≤card J → G9NormPay1034 part sel r を消費する。
  G9NormPay1034 の結論は r*(card I+card J−r)−1 < (∑ j,cost j)+min 4 (r+1)。
  cost は元のChrono/ピボット帳簿であって、別の同質量のビンではない。
- Pの正規化は G9BridgeSlot0453 OP IP JP、Qは G9BridgeSlot0453 OQ JQ IQ
  （Qの順序は転置）。閾値を比較するための数値A≤Bだけを並べ、実ピボットや
  物理ラベルは移さない。物理x⊗yのQ対応では通常辺の向きも反転するが、
  同じ元の早いドナー／マスクは保持する。原対の双方向を実ビンで確認してから
  反転を使う。
- g9_normalized_pair_point0945 は両方の存在全射 hP/hQ と同じ共有橋の
  tagP(...2)=tagQ(...2) を受け取り、同じ元raw点pにおける
  x_i=x_α, y_i=y_β、P/Qの同じ所有者分母、両側全射を返す。
  Pの残り4試験は (x_β,y_β),(x_k,y_k),(v,y_β),(x_k,y_β)、
  Qは転置順で (y_α,x_α),(y_k,x_k),(z,x_α),(y_k,x_α)。
  元の式では分母を払った各商の座標。これら4列を独立な架空の標点と扱わない。
- 実物理接続：同じ元列を選び、g9_pair_isolate_P_test0945 の対象スライス
  非零係数と反対スライス零／所有者因子を各列に供給（Q側は入れ替え）。
  g9_pair_owner_slice_zero0945 により元所有者の左/右因子を除く。
  随伴を用いた商評価係数の読み戻しには g9_raw_left/right_tail_eval0453 を、
  文字通りの試験識別と保持位置には同じ元ビンの索引を使う。両商の核零から
  実 g9PairAugment0857 の転置核零・全射を証明して初めて
  g9_pair_hlocal_of_augmented_zero0857 に hRank を渡せる。
- g9_pair_hlocal_of_augmented_zero0857 は hRank のほか、所有者 α,β、
  それらの実腕、同じ共有橋 i の元通常列 (.inl (i,.inr (.inr P/Q)))、
  同一崩壊 x_i=x_α,y_i=y_β を要求し、元 raw だけの hLocal を返す。
  速度を最終同時開条件へ余計に残さない。
- 全ビン（通常、特殊単独、完全t所有者、混合対）を同じ group/extra/order/picks
  で満たし、hsel（選んだ元列の外側零）と hcover（全第三スライス被覆）を
  g9_grid_of_literal_original_locals0857 に供給。GridSpan a b c expected が
  成立した時だけ、最新受理 P に Valid hit を渡し、afterHit_iff と all_iff_ends
  を介して次の H3Exact ↔ Ends を得る。ここまでを今回完了とは数えない。

追加の役割照合：共通橋 i を tagP.special2 = tagQ.special2 とするだけでは足りない。
実相手の所有者 β = tagP.special0 = tagQ.owner β、α = tagQ.special0 = tagP.owner α、
共通の遅いドナー k = tagP.special1 = tagQ.special1 を同じ割当で確定する。
Pの逆向き x_k⊗y_β は反対Qで所有者 β、Qの順向き x_α⊗y_k は反対Pで
所有者 α が殺す。通常の各元列のマスクと、二本の割ったradialの実列位置も
この同一選択に戻す。g9_pair_hlocal_of_augmented_zero0857 の hRank に渡す前の
検査であり、正規化二側の全射だけから自動には出ない。

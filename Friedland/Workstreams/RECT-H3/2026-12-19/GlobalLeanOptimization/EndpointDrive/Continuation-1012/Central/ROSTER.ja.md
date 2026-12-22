# 中央 X.2 ロスター／零点鎖 (1012)

出発点 ecfcd0775eaab08dfb6f7e780bcee5ef42252e56。旧オブジェクトは再走せず、全新規起動は同じ Lean 4.33.1・固定 Mathlib・従来共有ロック・memory floor・厳格 22s／独立 17s・同じ三公理監査。

- X2RealNearOwner0945.actual_near_owner_bank0945: 同じ Horner 係数列、元 p/pn、固定 Ui、射影 P、未使用 y₀ と Next/Out 核を保って、元物理ロスターと全補償係数を同時供給する（実 hP、次元予算、所属性は前提）。修正版 strict 2.984s、K 6.629s。
- X2LiteralEq72Trace0945.near_eq72_positive_zero0945: 元 NearState、N、対角冪、元巡回 C₀、実長さで正余り w>0・正末端・零欠損の全履歴を後ろから零化。hStart/hPositive/hCarry/hOutput、予算、異なる非零節点が必要。修正版 strict 3.661s、K 6.454s。
- X2DivisiblePhysicalTerminal1012.divisible_terminal_zero1012: w=0 の同一 C₀=N T における末端ゼロ化。T が第一成分に ω≠1、他に1。k≤r+1 と N D₀^t Z の全モーメント (0≤t≤r) と C₀ D₀^r Z=0 から、第一成分を抽出し、残り k 成分を Vandermonde で零化。strict 2.804s、K 6.326s。
- X2EtaArrowC01012.physical_arrow_C0_read1012: 同一元回転／色／owner で N B D₀^r = 物理 C₀ D₀^r を成分ごとに読戻し。strict 2.587s、K 6.717s。

- X2EtaLiteralOperators1012.nearD0_iterate1012 / nearNB_iterate1012: 元 NearState 上の線形作用の反復と N B D₀^r の実 C₀ 出力を一つの型で一致させた。strict 3.039s、K 6.723s。
- X2TerminalOverlap1012.physical_short_terminal_overlap1012: r=k の実末端値を同一の回転 prefix と tail の張る空間の交差に厳密に同定した。末端交差の次元や全履歴の次元は別義務。strict 2.810s、K 6.526s。

これらは元の実零点行列全体の hker/hLead の供給ではない。実 η チャートの全ラベルにわたるスペクトル基底構成、N=同じ第三因子、η=0 から非零 η に戻す共通小行列、正次元末端の厳密次元、r=0 の別通常列、例外・carry の全 hker/hRead を別に必要とする。無条件新 GridSpan/公式除外 0。

再開候補（未受理）: EtaRetry4/X2EtaPhysicalRead1012.lean は前回 strict の unused-simp 警告だけを除いた η ステージゲージ・同一 N·(B+ηΔ) への輸送。DivChainRetry2/X2DivisiblePhysicalChain1012.lean は w=0 の全正末端鎖。EigenRetry3/X2EtaPathEigen1012.lean は 1/2 辺の有限局所対角化の警告修正版で、全色経路の直接和ではない。未受理ソースは前提として利用しない。

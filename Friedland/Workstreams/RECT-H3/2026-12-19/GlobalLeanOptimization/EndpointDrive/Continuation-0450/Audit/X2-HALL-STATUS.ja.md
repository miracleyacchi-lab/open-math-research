# 中央X.2 実短枝関係 04:50 継続
既受理の元混合raw、FullGuard、物理射影・三銀行を再検証せず、実ordinary列とmarked jの(78)下界から実Radoへ逆算。全宣言名の接頭辞は RectangularH3.X2。各正確な完全型は対応する .lean、各ソース・olean・strict/K・receipt SHA256は ACCEPTED-0450.csv。標準3公理のみ、直接Leanの並行起動なし。公式切断の増分は0。全中央X.2の無条件GridSpanは未完成。

## 受理・実際に消えた義務
- NoneGenericR3, PointedGenericR2: x2_ordinary_none_block_generic0338 / x2_ordinary_pointed_block_generic0338。元のg, next, out, floor, source capと実選択basic列を使い、同じ元raw多項式環で選択列とUgを併せた正方行列det非零をGenericとして取得。個々のraw証人を直接貼り合わせていない。
- SelectedRosterR3: x2_selected_basic_roster0411。実pick:S↪B(u)と元rosterへの所属から、実元ラベルのK部分集合、owner制限、card K、R.freeBasicYの線形結合全射へ。
- ExceptionalBasicImageR3: x2_exceptional_basic_image_read0450。完全j-rosterの実 y-image は nativeBasicLift0203.range.map Jj と一致。Jjはxinputの真のP.comp phys.Jjを代入する。既受理 exceptional_literal_Hall0453 / exceptional_physical_delta0453をSHA照合のみで再利用。同一内容の再検証を取り下げた。
- MixedHallActualProfileR3: x2_mixed_hall_actual_profile0450。同一の混合原点写像・元raw・保護銀行・SY/SZのGeneric Guardとambient、実∅のrank witness、実j-roster augmented rank witness、実ordinary各選択det witnessを受け取り、Genericに同一の実NativePivotGuard、全ambient条件、H0 rank=h0、任意s⊆rosterに ownerCounts だけで決まる実literalAugProfile、j-whole-rosterの下界、全選択ownerの元K部分集合の線形結合全射を供給。単独の条件付き行列要約ではなく原rank/profileと各選択列を同じrawで結合した。
- MarkedSameRawExceptionalR3: x2_marked_same_raw_exceptional0450。元同一点tのP.ker=(nativeYMarked A g).range、P surj、P(A.donor j.y l)=Jj(Pi.basisFun l)、元h0 rankと真のbudget h0+s.card≤finrank(nativeBasicLift.range.map Jj)*card Jを使い、元評価したaugmented profileのrank≥h0+s.cardを同一点で供給。再構成した別rawを使用していない。xinputのNativeH03とPhysicalComplete2は同一Pと実j-image、∅ rankとB′=min(K,p_j−(d_j−r_j))を与えるため直接消費可能。
- InstallBasicRaw: x2_mixed_install_basic_on_raw0450 / x2_mixed_install_normalized_basic_on_raw0450。実選択zを元rawのthird slotだけで実現し、ambientと保護pivotを保持。R′=R.installBasicZ0245 s zを厳格・独立で獲得。strict 3.010s / 2449108KiB, audit 1.596s / 2393620KiB, K 8.358s / 2110184KiB。src bcd95593ea16d55cacf413300609523e42a1ba80354a1fb67a61e91f68773468、obj ea1a4735106baa352533932ad642d2b70beee2cdfdbe61f4a19a7e9ca4314746。
- ActualRadoConsumerR3: x2_mixed_short_rado_actual0450。実同一raw profileから同一点tを選び、元basic-sufficient短枝のbudgetと元rosterの容量、literal_X2_envelope_one_minor1300, literal_hall_rado0245を消費。実選択したzは元raw t′に書戻し、ambient、元y/slope、w/wp/wc/anchorを同一に保ち、同じH0と選択元ラベルordinary列がspan=topを満たす。厳格4.352s/2516004KiB、audit1.879s/2423868KiB、K12.771s/2150268KiB、標準3、src 058790cdb54090073e9fcd9c68350a8f6adfacb48b900c587a72ae517c0855ad obj21ada7976d318d4150932f4df694851dfba394b8651133df4741753794e98143。R1は最後6読戻しのlet展開で型停止、R2はproof std3だがunnecessarySeqFocusの警告→不合格、R3はその6箇所のみ修正して両受理。
これらは上述の数学的仮定を保持する。全Hall、h0/hRead、全行接続を無条件完成と数えない。とくに元(77)のD0/D*とmarked WC、正次元/長枝/不足basic/非基本/carry/例外の実構成、全受信者の同一原raw同時実現が未完。

## 次の最短経路（受理状況は SOURCE-STATE-0450.tsv を参照）
- X2OrdinaryAllSelected0450: 実g,p,j除外された全ordinary ownerについて、none/pointed二分と真のslot容量で全選択det witnessを供給。
- X2ActualMarkedShortHallExit0450: xinputの実MarkedShortPhysical、NativeH03、実同一点例外rank、FullGuard、実普通列、上記のRadoを直接消費する草稿。真の整数容量・budgetを保持し、同じ受信者の実短枝局所span=topを目標とする。全受信者・全行の物理M,d,Lとは区別。
- OutgoingKernel, ChartOutKernel, Pointed77SourceR2, Source77AugReadR2, Source77DimsR2, Source77RankIff, None77Rank, Source77RawOpen, MarkedComplementOpen: 元out交差、D0/D*同一性・marked補償を元rawの非零rank witnessから供給する草稿/待ち。受理済みとの主張なし。

## 最終試行の障害と次回の開始位置
ActualMarkedBranch/X2ActualMarkedShortHallExit0450.lean (src 7ee1bb93760641c478223476708f36607307e21e57a89aa9413c6883d9bec664) はRadoとNativeH03を原入力ごと接続する最終試行。Strict起動直後、unknown module prefix X2MixedOwnerSourcePoly0338（必要な旧受理物 h3-xhall-0338/MixedSourcePoly/X2MixedOwnerSourcePoly0338.olean の探索パスを不足）で停止。数学的な反証ではない。独立未実施。修正候補 providers-next.txt は各成功チケットの探索パス末尾まで和集合を取ったもの、未検証。今回の一回のみの許可通り再試行しない。次回はこの依存と同名異版SHAを照合して一回の実接続を優先し、無条件全行を得られない場合は残る各仮定を明記。現在新規公式cut=0（この担当）、新規無条件GridSpan=0、真のbasic-sufficient局所Radoは実選択の同じ元rawへの読戻しまで受理済み。

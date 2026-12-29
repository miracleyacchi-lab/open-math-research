Friedland 長方形 H3 / U4 / 七倍までの全域閉鎖 / Lean 4.33.1 / 2026-12-29 JST
親 Sharp702 e997538df8df223e8cd6d1754f2d0e1546c6f34c。L=a+b−2、R=expected a b c、E=ab−R。共有点側は Shared635。
主結果
  RectangularH3.Upper.Ridge.seven709 は Strict a b c、48≤a、L<c、6L<E≤7L から直接 GridSpan a b c R を与える。旧スコープ・非該当・順位端点・証人の供給仮定は不要。
  reduced709 は任意の P で U(P) ↔ U(final709 P)。U=Backwards107.YearEnd.RootPortFourth198。final709 は E>7L だけを残す。7L<E≤8L では b≤119 が既知。8L<E の全域も未完。E>7L 内での 705 以下の個別除外も維持する。現時点で U4 の全称証明は未完成。
証明と照合
  第22〜24版の式（49）（50）、第24版 §8.112（98a）（100）、§8.114 と旧 Bank29 の graphAll48, roster30, privateExtension30 を使用。旧草稿と既検査の親は Sharp702、Paired686 を参照。
  Cycle703, Alias704 は h=⌊w/2⌋ を巡回グラフの偶奇に合わせ、h 人分を双方向で確保。残り j−h 人は専用の座標を使う。Screen705 の低幅の費用は (j+1)(L−w−(j−h))。高い w は Sharp699 と同じ。追加の 658 組を Table706 で検証。親の 5374 組と交差しないことは診断用の集合比較。いずれも現在のU4の未解決数の推定には使えない。
  b≤78 では 48≤a≤b と 6L<E≤7L をすべて走査。入力は整数 E の 61,504 通りであり、実現する三つ組だけを事前選別しない。Book707, Pages707A–D, Lookup707 の decide +kernel で標点9の ticket または標点8の ticket・強側・低側の検査を保証。Rate708 は k=9 について K=E/L+6/5 と (100) を使い全 w<16 を一括処理。Seven709 では右端 ⌊RL/E⌋ での証明を任意の第三辺に戻す。b≥79 には Link.actualHighGrid668 を使用。
  12モジュールを警告エラー・カーネル検査有効の Lean と leanchecker で確認。主要結論の #print axioms は propext、Classical.choice、Quot.sound のみ。diagnostic は候補生成や集計の参考用で証明には不使用。実行する場合は作業ディレクトリに親累積の pkg と work が必要で、生成先は別コピーに限定すること。
復元
  先に Sharp702 を replay702.sh で再現し、その作業ディレクトリを指定して bash replay709.sh /復元済み作業ディレクトリ を実行。親との接続を含む一連のソースは同じ GitHub ブランチの U4 以下。parts.sha256 を照合して part ファイルを昇順に結合し、whole.sha256 照合後、空ディレクトリへ展開する。

# 1552 継続：検証記録と正しい到達点

起点は 3987975ec6d1d542e9e080bfbf27f1972fa99cfb（Continuation-1522）。
公式残存根は RectangularH3.Backwards107.official_after_a17_fifth_d9_and_d7_1104 : H3Exact ↔ Ends scopeAfterA17FifthD9AndD71104。
今回の範囲内に、新しい無条件 GridSpan または公式残存域からの除外はない。

- BAND: BandPhysicalMark*1552.lean は標点95の既合格を維持した新配置。各実腕の同じ H への包含は BAND/log の受理表で指定する。全腕の consumer は BandPhysicalArmsComplete1552.lean。受理後も donorReduced1522 lInt H pi eta の真の単射性が残る。
- D8: D8ArmH1552 と D8ArmPhysical1552 は固定 H と原ラベルの読み戻し。D8ArmDone*1552 は、その標点における実腕零化から sharedH の像への包含。部品行の受理を腕全体と数えない。大小の混合単射性が未証明。
- 混合: Mixed/STATUS.ja.md, Mixed/NEXT.md, Mixed/log/。BAND の折畳み数値演算は実 H/L/π/η の係数への消費定理と区別。MixedPilot/ は R を左逆行と独立に照合する4×4試験で、全逆積の証明ではない。
- 同階数: Endpoints/CoordinateEndpointRanks1552.lean（厳格2.297秒／独立3.187秒）。BAND=135 ⇔ 92≤c≤95、D8=437 ⇔ 369≤c≤375。代表 GridSpan が閉じてから既合格射影を適用し、改めて公式consumerを検証する。
- G29: 正式な接続位置は904。G29/CAP22-NOTE.md。936旧試験の Data は厳格86.480秒で今回の22秒制限に不適合、続く5行シャードはこのDataに依存するので合格時点に含めない。旧ワーカー停止。単一巨大リテラルの22秒タイムアウト、行幅整列8行の合格（厳格0.641秒／独立1.994秒、propextのみ）は別記録。904を再走しない。
- HIGHER: Higher/Verified と HigherFollowup/Verified の SHA256SUMS。元のスロット＋負荷と純積核、原ラベルの印を保持するテンソル・ロスター、固定可逆座標による同一点の非零引き戻し。真正raw GSの同定・非消滅と静的Formula4の消費は残る。
- G7/G8: G9の4モジュールは独立まで受理。可変分母の実係数読戻し、厳密な次元差を持つ有限有理チャートの射影と共通受信点。実G7/G8全体の被覆・次元差・元接行列の全射性は残る。

新しい受理扱いはモジュールごとの厳格・独立・ハッシュの両証跡に限る。失敗ログと未検証ソースは別扱い。Lean 4.33.1、warningAsError、-j1 -M3350、共有ロック、メモリ床4,450,000KiB。許容公理3種の範囲内。分割格納したファイルは .partNN を昇順に連結し SHA-256 を照合する。第4版・統合稿・受理済み公式根を変更しない。公式提出・PRなし。

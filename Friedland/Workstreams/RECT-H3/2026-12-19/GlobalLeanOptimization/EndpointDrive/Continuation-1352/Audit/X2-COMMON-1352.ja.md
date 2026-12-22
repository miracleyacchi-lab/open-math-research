# 中央X.2 — 1352: 実元平面と共通raw cotype

- 第4版・統合稿・既受理モジュールを保持。1328の同一(77)消費を出発点とした。Strict/M3350、独立leanchecker、単一dispatcherのみ。push・公式提出は親担当のみの管理。
- 受理した正確なLean型は各 stage のソース、4点のSHA-256と実測は ACCEPTANCE.tsv、未受理の型と状態は SOURCE-STATE.tsv。発行前に accepted receipt を再照合するが、合格証明の再検証はしない。
- 三重交差ゼロの実数値候補は CoordR3。次元和≤2b の下で、3本の座標除外帯が実 ambient Fin b を被覆するように選び、各元owner基底の列単射を保証する。個別の特殊化証人であり、任意の固定3平面の無条件横断を主張しない。
- Tests 系は実 stacked matrix の単射と Ui∩Unext, Ui∩Uout の互いに素を厳密に読み戻す。Pair 系は座標 prefix/suffix の全張り。Open→Global→Realize→Consume は元表用の同一raw環で全部の主人条件を非零積に載せ、実元交差次元を既受理の全owner(77)定理に消費する経路。
- Intersection 系は実 pair [Ai,-Aj] の元ピボット余因子を、同じ Ai の全列から実Ui∩Ujへ輸送する。全ピボット選択を一つの raw matrix に連結するため、各受信先で別々の非零ピボットを選んでも、行列族が変わらない。Chart では emit する Target の三つの座標ブロックが同じ実Next/Out/Ui生成行列の像に属したまま、label permutation の det を自由な係数に吸収する。
- 依然別の課題: hInv 全体の Source における W, W′, WC、斜率および全guard の点移送; (78)の実H₀、Hall の非消滅がその同じ拘束raw chartで成立する証明。単なるambient guardや局所(77)の全owner供給を無条件GridSpanや公式除外と数えない。

## 受理した実元平面
- CoordR3 と PairR2: 具体的な座標特殊化群。TestsR4: 元ペア-/トリプル行列の階数条件と物理部分空間の同値。OpenR4: 元全owner係数の同一環での代入・評価と単射の主開条件。
- Global: RectangularH3.X2.x2_cotype_common_physical1352 を受理。各 owner の全列階数、全非対角ペアの全張り、指定トリプルの零三重交差は同じ σ=Σg,Fin(b)×Fin(m_g) 上の一つの非零積から得る。テストの個別特殊化が最終点で共通であるとは仮定していない。
- RealizeR2: RectangularH3.X2.x2_cotype_original_planes1352 を受理。具体的に存在する同じ複素評価 x の元行列の像 U_g を使い、dim U_g=m_g、異なる g,h で dim(U_g∩U_h)=m_g+m_h−b と指定二交差の disjoint を返す。
- IntersectionR2: 実 [Ai,−Aj] のpivot版と全pivot連結版を独立受理。連結版は評価前から同じ多項式行列であり、実pair pivotが非零なら評価時に Ui∩Uj を正確に張る。PhysicalTargetPoint はこのpivot存在をpair全張りから消費する別stage。
- W/W′/WCのD*は基本ラベル上でだけ元の傾き逆数を使い、補助ラベルに恒等として延長できる。例外標点は star 自身であり、star≠star は要求しない。全係数の基本支持と同じ実投影への読み戻しが必要。
- Consume を受理: RectangularH3.X2.x2_cotype_consumes_original_77_1352 は実共通 x から U_g を構成し、その U_g を1328の全owner(77)に実消費した。元の全座標表 y、未使用ラベル不変、同じnext frameの v とのキャンセル、同一Outによる(77)の両階数と W′/WC を同時に得る。Strict 5.864秒・3,144,348 KiB、監査5.075秒、独立13.939秒・2,708,172 KiB、標準3公理のみ。
- 明示的に残る仮定: 対象枝の元ラベルの次元 m_g と cotypeの算術（各二和・三和、g/next/outの相異）、W/W′とD0/D*の横断・次元・基本支持、さらにその証人を同じ拘束raw chartへ戻して行うH₀・Hall・hInv。これらを一般rankや局所構成だけで削除していない。新規無条件GridSpan・新規公式除外なし。

# 固定1104公式根と二つの端点候補
公式根: `RectangularH3.Backwards107.official_after_a17_fifth_d9_and_d7_1104`。
旧1552で証明した臨界階数区間はBAND (13,13) の92–95、D8 (13,38) の369–375。この区間全部が最新公式残存端点という意味ではない。

`CoordinateCutRange1624.lean` は、最新Scopeと各区間との共通部分について、BANDならc=95、D8ならc=375でなければならないと証明する。最初の切断が保持する `Cap full` と同一臨界階数を組み合わせるため、旧除外の個別列挙なしにそれぞれ左側3件・6件を新規除外候補数から外せる。これは幾何証明による新規切断ではない。D8のc=375がScope+Capを満たす既受理定理は `case3a_d8_375_still_live_after_d7_1104`。

実際の公式切断は一致する元物理配置からの無条件GridSpan受理後に限る。1552の `Endpoints/generate-cut.py` に無条件端点の封印済みソース・オブジェクト・strict・kernel受付を渡し、生成consumerを現行根で別に検証する。

`RectangularH3.Backwards107.band_pilot_live_1624 : Strict 13 13 95 ∧ scopeAfterA17FifthD9AndD71104 13 13 95 ∧ Cap scopeAfterA17FifthD9AndD71104 13 13 95` を新たに証明。BAND代表点は今の公式キューに実際に残る。strict 3.326秒、3,380,640 KiB、独立3.463秒、2,947,912 KiB、標準3公理。範囲の2定理はstrict 3.303秒、3,374,820 KiB、独立3.952秒、2,946,768 KiB、標準3公理。ソースと原ログはこのディレクトリ。

`BandOfficialImportPreflight1624.lean` は、最新公式根＋階数区間＋既合格の実腕consumerを、最新公式根のLEAN_PATH優先順を維持して一緒に読み込めるかの試験。strict 2.645秒 / 3,362,448 KiB。独立検証対象となる新規定理を含まず、未完成の左逆を含む最終importや公式同値の合格ではない。

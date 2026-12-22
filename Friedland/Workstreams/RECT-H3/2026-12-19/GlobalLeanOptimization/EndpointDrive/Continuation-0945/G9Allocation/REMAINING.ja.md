# G9 Step B 09:45 checkpoint

基準 27f7b3658402cfa45a2f6b56fb176a04193a0f7e。前回 accepted の再検証なし。
厳格/K/名前付き公理の三証跡は封印内。時刻と制約は ENV.md を参照。

* `g9_even_schedule_full_owner_locals0922`: 前回未受理版の実証明を修正して受理。元実在庫、厳密普通需要、厳密特殊需要と非自己割当を入力に同一星/マスクの全割当、hsel/hcover、および全 t-owner 単独の hLocal を供給。この型も普通・特殊単独 hLocal を与えない。
* `g9_bin_whole_count0922`: 一つの bin の両端を高々二つの部分ブロックとして分離し、bin 重量 (n+2)·cap 以上なら n 個以上の完全ブロック。全binのどのブロックが例外・特殊・相互非重複かは別証明。
* `g9_native_special_stock_{label,mem}0945`, `g9_native_donor_two_size_weight0945`, `g9_native_special_stock_mass_complete0945`: 同じ物理ラベル空間で s-donor の真の重み s−1−j と t-donor の t−1−j を区別。特殊 donor は元 Step A に払わず、Step B への実非零在庫の総重みは s(s−1)/2、任意整数部分和可能。
* `g9_native_paid_stock_{label_iff,erase}0945` と `g9_native_paid_centers_ledger0945`: 元 t-donor の次数 k に対応する元中心を再選択せず消去し、正次数中心の集合は厳密に Σ k の重みを持つ。残 t-stock、実特殊 stock の両方と非交差。
* `g9_native_t_fibre_read0945`: 元 chronological key を保つ実 retained roster の中に donor 全 t ラベルがあるとき、実 G8 fibre は幅 t、G8 の j 番目のラベルは文字通り元 chronological j 番目。単なる基数一致ではなく順序保持による同一性。
* `g9_odd_native_pair_split0945`: 異なる 2 complete native block を reserve/seed 用に指定し、reserve k≠1、seed k≥3、実 bin 総重み H+H+1 と種の容量条件を満たせば、真の reserve 末尾重み1 の元ラベルを除いて、同一 bin の完全な H/H 分割。reserve を両普通集合に入れない。

## まだ必要なもの
* 原 Step A の既存幅別実 placement から、全 donor の degree ledger と特殊支払い次数和、未使用 donor、例外を同時に供給。個別スロットの順序保持を使う。偶数全binの元実在庫消費と、その ordinary/special 単独 rank の各実入力を別に追う。
* 奇数 all-bin: 同一 ordered run の完全ブロック選択、特例 s=2、末混合の clean donor と special donor の順番、相互排反の実共通星マスク。全配分を受理したのでなく一対の分割受理。
* 通常・特殊単独の真の設計で共通 cx,cy 色付け、または一般 G7/G8 rank を実証する。座標ごとに異なる色では不足。paired tail 同一点全射と全 hLocal は別。
* 無条件領域 GridSpan・公式除外は 0。

`g9_native_nonexceptional_complete0945`、`g9_native_stock_owner0945`、
`g9_native_stock_two_size_exact_mass0945` も原物理ラベル上で受理した。
この三宣言は同じ補正済み二種重量に対し k=0（無削除）又は k≥3 の完全和、
個々の真の所有者、残量＋削除 k の厳密等式を供給する。

再開スクリプトには 09:22 層と既定証跡のピンを残している。元ソース順序：
SlotPayment は ChronologicalRead + PaidStock を消費し真の Step A 選択位置を
実中心の消去へ返す。EvenNativeStock は SpecialMass + FullStock を消費し
特殊 donor と全 t-donor の在庫から例外 carry、完全 donor 列、総質量を構成。
EvenConcrete は EvenNativeStock + PaymentLedger + EvenFullLocal + TotalBudget を
消費し、元 degree ledger を仮定して実配分へ渡す。未受理のソースを合格とは数えない。

停止時点：SlotPayment は旧試験で従属型書換えのみエラー、修正版は guard 待ちで停止。
EvenNativeStock は初回の唯一の未解決ゴールが局所定義 T の未展開（厳格3.834秒）、
`simp [T,Nat.add_comm]` に修正後 guard 待ちで停止。両修正版の厳格/Kは未起動。
EvenConcrete は EvenNativeStock の受理待ちの起動前に停止。源ハッシュは PENDING-SOURCES.tsv。

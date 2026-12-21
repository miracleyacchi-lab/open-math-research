# P30の第二欠損: 一般矛盾と有限化

固定公式根 RectangularH3.Backwards107.official_after_odd_pencil_2320。
Strict (+真のP30 Scope) に対し、第二欠損 E=L+2 の a≥9 は空。
許容公理 propext, Classical.choice, Quot.sound のみ。新規除外として数えない。
厳格 7.178 s / 3,205,388 KiB、独立 2.450 s / 2,729,160 KiB。

一般の残存域は a≤8、b≤2a²−a。Nat差を先に整数に読み戻し、
σ=Eh−2R≥0 が h の下限を与える。b=a+1 なら h≥a−1、
b>2a²−a なら h≥2a−2。どちらも σ≥h を導く。
P30 が保持する祖先 Cap full から、実際の内部右端では σ<E、
上端境界は別処理。c=min(Upper−1,⌊RL/E⌋) を用いて c の全列挙は行わない。
Fin121 を a=4..8 に分けて、旧 P27 / P29 / 偶数ペンシル除外を消費。

P30の第二欠損の候補は (4,5,8),(4,11,25),(4,25,66),(4,27,72),(6,11,43) のみ。
厳格 5.838 s / 3,286,388 KiB、独立 2.819 s / 2,739,004 KiB。
この段階の有限化自体は GridSpan 命題や追加除外ではない。

## 旧証拠の復元

(4,5,8) の packed GF(2)証明書は固定コミット
c6cab75e84e4975c24e842bc53fe0d92b6df7419 の
Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/ における
replay_binary.py の POINTS[(4,5,8)]・inverse と
materialize_binary.py の render から当該1件だけをバイト一致で再生成した。
RECONSTRUCTED-SHA256SUMS の GF2Data4_5_8.lean:
fa688e33e1164ffc61ab57ae76f8ba67b9f3f66ff9b5e76db71f4a1a4fbb744a。
現在環境に未保存のこの旧データだけ復元し、受理済み PackedGF2 / BinaryTangent /
SmallModGrid は原オブジェクトを再利用する。外部生成の成否は証明に使用しない。

旧 D2 全域証明 …/LeanWave11/FinalChecks/GF5/SecondCompleted.lean
(RectangularH3.Four.strict_second) のソースおよび標準3公理・status0の旧ログは発見済み。
現行 Strict・独立 checker で未受理の旧依存があるため、これをP30公式除外に算入しない。
残る4点の復元候補:
* (4,11,25): …/LeanWave10/GF5/SecondLayer/SecondNormalOne.lean の Four.grid_4_11_25_mod5、Odd5_4_11_25Grid。
* (4,25,66): …/LeanWave11/VerifiedAddendum/GF5/GF5ShardF42566Grid.lean、旧同名 archive。
* (4,27,72): …/LeanWave11/FinalChecks/GF5/GF5ShardF42772Grid.lean、旧同名 archive。
* (6,11,43): Friedland/LeanArchive/2026-12-16/Continuation/Sources/801e9a5c7e0e7e38b978/OddException.lean の Four.grid_6_11_43。再生成に必要な mix_render.py と wit-6-11-43.json は …/LeanWave8/Finite/Exception/。

### P30 の実残存と固定証人

列挙候補5件の逆方向も、それぞれ Scope と Cap と Strict を実際に消費して検証。
(4,5,8): 5.830 s / 2.619 s、(4,11,25): 5.335 s / 1.974 s、
(4,25,66): 5.382 s / 2.191 s、(4,27,72): 5.267 s / 2.463 s、
(6,11,43): 5.477 s / 2.169 s（厳格/独立、全て標準3公理）。

RectangularH3.Binary.grid_4_5_8 :
  GridSpan 4 5 8 (expected 4 5 8) は無条件（expected=11）。
GF2Data4_5_8 厳格1.142 s、独立1.010 s、公理 propext のみ。
直接の GridSpan 厳格3.598 s、独立1.845 s、標準3公理。

帰結 p30_second_exact_five_2342 は真の Strict・Scope・Cap・E=L+2 と
5形式の同値（厳格5.651 s、独立2.101 s、標準3公理）。
P30からの消費 official_after_d2_literal_458_2342 : H3Exact ↔ Ends
scopeAfterD2Literal4582342 も両相合格（厳格4.746 s、独立2.303 s）。
これは P31 を含まない代替順序。実際の最新累積の受理は別記する。

### 最終チェックポイント

P31 公式根を消費する OfficialMixedD2Literal2342.lean は Pending。
正常な前提（両相受理済み P31、P30単独cut、実P30 Scope+Cap）を固定して用意したが、
23:54:30 の新規リース締切までに共有ロックを取得できず、この最終合成の
Strict・独立はともに未実施。P32 またはP31への新規除外合成とは報告しない。
数学的失敗やLeanのRSS失敗ではなく、共有検証キューの時間上限。

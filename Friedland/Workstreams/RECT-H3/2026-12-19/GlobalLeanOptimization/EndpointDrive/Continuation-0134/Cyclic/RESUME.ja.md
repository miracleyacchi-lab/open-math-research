# G29 01:34再開：元の25受信先を同じ定理で扱う

旧テープを再検証しない。0113受理済み grid_of_native_receiver_witnesses0027 が要求するのは、各 g : Fin 25 で同じ元のラベル集合上の t, P, Q、P.ker = yRemoved2320 t g、Q.ker = zRemoved2320 t g、元の cyclicProjectedCompletion0005 nativeGroup2342 nativeCenter2342 nativeSpeed2342 (fun _ g => g) g t P Q の全射性。受信先別の特殊化を一つの共通原変数へ移す定理は既受理で、新しい同時非消滅補題は不要。

## 実 roster 照合
audit-roster.py は旧 G29OneTargetAllocationData.lean と旧 G29OneTargetLiteralFill{g}.lean を読み取り、元の donor/start/coords、donor/slot の重複なし、送り手が receiver と prev のいずれでもないこと、各受信座標の reserve(1+d)+filler が K に等しいことを全25件で確認した。これは Lean の受理ではない。ROSTER-FIXED-AUDIT.json に donor 順、元のグループ、幅と負荷、.tsv に集計を保存。単純な巡回添字移動の同値類は全て単独。次元型は (K,ell)=(23,26),(23,27),(22,26) の3型に過ぎないが、巡回で型が一致しても donor group/slots が一致しない。特に g=7 と g=0 は (K,ell), reserve/filler の件数がすべて同じでも、実群の配置と元のバンクサイズ順が違う。g=0 の全射性を回転で残り24にコピーしない。

## 証明の分割
- CyclicReceiverData0134 の入力は元の座標表でチェックされた filler、座標予算上限、reserve donor/coordinate の一意性、元のラベル番号の一意性だけ。g=1–8 の filler 本体とその検査は2342受理済みオブジェクト、g=9–24は2320の未受理ソースを再利用する。
- CyclicAllPrefix0134 は同じ逆順式 (g+24−i)%25 を Fin25 permutation に拡張し、先頭 g−1 と末尾 g をゼロ費用として取り除く。roster の対称性を仮定せず、集計の添字だけを付け替える。
- CyclicAllLiteralBudget0134 は受理済み donor 集計と deficit の正確な重複数を消費する。stage cap / step / final は座標ごと・全受信共通。
- CyclicAllLiteralPlan0134, CyclicAllLocations0134, CyclicAllLocalBanks0134, CyclicAllLocalSeed0134 は元の Fin608 マークへ読み戻す。reserve は当該実群で評価ラベル1本＋kernel の d 列、filler は未使用原マーク1本。係数パッケージと物理 tail が通るまで local rank としない。
- 物理 tail の exact kernel/cofactor は g=0 と同じ数学的構成を用いるが、その g の元の Y/Z と同じ既受理 nativeM2342 を使用する。受信全射・公式除外は別で数える。

共有 flock、MemAvailable≥4,450,000 KiB、Lean 4.33.1 -j1 -M3350, warningAsError, strict22秒・独立K17秒を維持。log/<module>.accepted の受理単位のみを確定。Gitへ直接書かない。

### 並行中の再開順
CORE-ORDER は共通実構成と最初の別受信先 g=1 の消費順。CyclicAllLocalTail0134 は 0134/G29 の G29OneTargetPhysicalTailRead が厳格・独立に合格した実定理を参照する。既受理の g=0 物理決定と干渉しない。CyclicReceiverZeroConsumer0027 は別担当で receiver_zero_native_projected0005 が得られた場合のみ起動。
LOW-ROSTER-ORDER は g=0..8 の固定受信入力。HIGH-ROSTER-ORDER は g=9..24 の未受理 literal filler と受信入力を交互に並べる。全てが揃ってから CyclicAllLiteralRoot0134。任意の単位は既受理ならハッシュ確認だけに止める。

受理済み g=0..11 の再走は不要。次に新規受理が必要な有限データは g=12..24 の filler と ActualReceiverData。g=9..11 の一括 lease は待機130.750秒、保持31.026秒、個別の strict/kernel は METRICS.json。これは実行列の階数を計った値ではない。残りの幾何入力は全受信先の固定係数パッケージの独立性、実原配置の reserve kernel/cofactor 列の包含、最後の tensor span 合成。原純積族の同一点選択は0113の既受理定理で足り、新しい一般 genericity は不要。

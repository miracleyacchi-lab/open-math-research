# 中央近接枝、基準1207の同一点境界

## 原文と対象
V24 §8.44（印刷頁368–369）の「送る列の極限が各成分だけに台をもてば」を字義通りに処理する。旧 `nearAllReceiverPhysical0945` の通常列は (P_g(y_j)Q_g(z_j)) を全受信位置で読むため、そのままでは外側成分が零ではない。本構成の通常列は最初から元の第一腕であり、受信ラベルの座標ベクトル (e_g) を第一因子に取る。第2・3因子に偽の外側零を課さない。番号列の零 carry も同じ (e_g) で支持される。非零 carry では他受信者への真の補償成分を削らず、同一物理列の多項式として復元する。これは受信者の完全な銀行を既に構成したという主張ではない。V24の二送り手、例外、共有H0からの不足列を読む出口は同じ原実配置上で別途必要。

## 補償の共通 raw
- 原の基本点/次所有者点の第2因子は一つの指標 `(原点ラベル,座標)` の変数。同じ点の出現ごとに異なる変数を作らない。
- 現行の局所証人が重みを持つ基本点だけでは全物理第2軸のピボットがあるとは限らない。余点の重みを0にして所有者の全基底へ延長する。`near_whole_owner_receiver1237` は任意のcarryで元受信行列の全成分を保存し、`near_whole_owner_cancel1237` は同一の補償等式を保存する。
- 各二銀行 (A_i=[Y_i;Y_{mathrm{next}(i)}]) に対し、既受理 `physicalKernelNumerator0203` の列を使い、全行階数の原ピボットがある個別証人の重みを、新たに選んだ物理点ではなくその証人のまま raw へ持ち上げる。`near_compensation_raw_lift1237`。一個の全行階数ピボットが各証人で共通である必要はない。全ピボットを使った同じ raw 重み多項式の特殊化では、当該証人の一つの非零ピボット以外の重み変数を0にする。
- (U_i+U_{mathrm{next}(i)}=\mathbf C^b) は要供給。局所1207のexportは `Next` の厳密 finrankを省いている。`same_actual_Y_and_owner_intersections_0857` の構成で使う `finrank Next = n` と交差次元 (d_i)、(M_i+n-d_i=b) を同じ局所証人で読み戻す。補償等式の成立だけから全行階数を推論しない。

## 実物理出口に残る仮定
1. 元の割当済み所有者の全ラベルで、欠落や重複を作らず `p/pn`、`next`、未使用標点の保全を供給。真の第一因子は一つであり、他所有者点の座標を補償節で再選択しない。
2. (U_g) と (Q_g) の使用済み第三列（gと前所有者）の同一点射影。物理枠を raw の定数値として局所ごとに変えるのではなく、受け手の基底ピボットから得る原写像を使う。 `X2ActualNormalizedReceiver0203`、`X2NativePivotWitness0203`、`X2NormalizedPivotNumerator0203` を優先消費。H0の正確な全列は `X2ActualH0Numerator0203` の通常・primary・secondary・special・追加第三の元ラベルに対応させる。
3. それぞれの実受信者に対し、上の同じ raw で非零小行列を与える局所証人。局所単一受信者1207の証人は一部のみ。例外枠と全Hall/Rado、名前付き第三列、二送り手を含む受信者の同時実現は未供給。既受理の同じ例外枠による(77)は必要な個別像次元を与えるが、これらを単独で含意しない。
4. 本当の `x2_ordered_physical_minor0453` の η/θ/δ チャートと元の接行列の同一性。carryだけの復元で導入した他2変数はダミーであり、η/θが動く原チャートの全証明ではない。(d(0)
e0) と (hRead) を保たない形式的分母追加は禁止。

このため無条件GridSpanも公式除外もこの段階では存在しない。

## 局所証人を保つ次所有者銀行の補完
`NextExtend/X2NearNextBankExtend1237` と `NextRealize/X2NearNextBankActual1237`（最初の作成時点では未検証）は、局所1207がexportしていないNext次元を要求しない経路。(S=operatorname{span}{V_l}subseteq \mathbf C^n) 上の元の写像を維持し、補空間から (U) の補空間へ全射をつける。予算は (b+dledim U+n)。元pn上の値にだけ作用するので、pnが埋込で p と交わらないことを確認し、実受信者の所有点ラベルとも交わらないときはその (P_g) の原核を変更しない。第3因子zは一切変更しないので (Q_g) の使用済みラベルも保持される。一点に二つのyを割り当てず、当該局所化以外で他受信者の階数が保たれるとは主張しない。例外的に受信者がpnの所有者ならこの補完だけでは固定Pを保証できない。元割当で区別すること。

## 区切り記録
厳格・独立・標準3公理の受理票あり：`TaggedR3/X2NearTaggedPhysical1237`、`AssembleR2/X2NearTaggedAssemble1237`、`CompR2/X2NearCompensationChart1237`、`Whole/X2NearWholeOwnerBank1237`、`Roster/X2NearFirstFactorRoster1237`、`Polynomial/X2NearTaggedRawRead1237`。この最後のモジュールは「全成分の多項式読戻し」であって「全条件を満たすraw点の実供給」ではない。(hY,hZ) は原投影の分母を除いた評価等式として残る。 `RhoR2`、`UniversalR3`、`Pivot`、`NextExtend` はキューに投入したが、この記録作成時には受理未確認。`NextRealize` は `NextExtend` の出力を直接消費する実装下書きで、未投入。旧位置の検証済みファイルは変更していない。

封印時点の追加: `near_universal_compensation_reads1237` 等の全ピボット式（元raw固定）および `near_next_bank_extend1237` の線形拡張は受理済み。後者は指定した全Vの像を保持しつつ、旧Uと合わせて全第2軸を張る。ただし元pnの有限ラベル更新に適用する `X2NearNextBankActual1237` は未検証。採用には元の原点ラベル・原受信者の固定写像・未使用標点の読み戻しが必要。全所有者同時を主張しない。

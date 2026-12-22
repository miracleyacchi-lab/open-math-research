# G9実rankの今回の境界
`RectangularH3.ThirdG9.g9_actual_normalized_rank1034` を R4 の厳格/独立/監査で受理。
単一の元ラベル集合において hEdges（同じbinの選択済み元ラベルの両向き辺）、
hNum : card I + card J - 2 < s、およびすべての 2≤r≤min(card I, card J) の
hPay : G9NormPay1034 part sel r を与えれば、
∃ p, Function.Surjective ((g9NormalizedFamily0945 l k rev).map (eval p)).mulVec
を返す。原実規格化行列の全階数を扱うが、hPayを仮定している。rank1 margin は
元の保持ラベル数と寸法から受理した（共有橋費用をrank1へ二重計上しない）。
R4は旧ドラフトtarの収録物ではなく、G9/g9-local-1034-0004.tar.gz が受理正本。

同じ元対に対するChronoの selector/target の一致とビン内両向き辺を Step Bで検証した。
特殊枝の実全階数hPayの統合 Strict はメモリ例外（3,447,668 KiB）、分割したsupplierでも
deterministic whnf heartbeat 上限で中断（21.493秒/2,538,808 KiB、独立なし）。
数学的反例とは扱わない。残るのは同じ元支払い台帳での厳密予算、Q転置商での輸送、
奇数/非完全単独を含む全bin実入力、対内の同一点での hP/hQ 喫緊供給、元GridSpan。

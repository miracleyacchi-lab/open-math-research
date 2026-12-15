# 共同研究台帳：非等号層の構成と高階数Gale障害の絞り込み

- **M（元のH3まで導出）**: 広い非等号層：f(t)<E<f(t+1), t≥4, a≥3t, E≤tL の許容寸法すべて。並行の偶数帯成果と重なる部分は二重計上しない。[偶数差](WIDE_EVEN.md) は整数割当、[奇数差](WIDE_ODD.md) は [重なりを許す共有星](OVERLAP_BRIDGES.md) で処理。所有数の整除条件なし。E≤tL は r<tc なら自動、r≥tc では仮定。
- **M（別経路で元のH3まで導出）**: [循環割当](CYCLIC_TRANSFER.md) は s=t−1≥2, J=tL−E<L, v≥u⌈(L−J)/J⌉ を扱い、特に J が L を割り切る場合は完全予算・丸め予算ともOK。非整数比でも [巡回繰り上げ](CYCLIC_CARRY.md) が一定の最大公約数条件で対応。例 (13,37,42) は、個別に切り上げると高群27個が必要だが、配分を連動させると14個で足りる。非等号の[完全予算混合族](PERFECT_MIXED.md)も構成。例 (102,10710,12140) から始まる無限族では、どの軸寸法も臨界ランクを割り切らない。
- **M/Necessary**: [包含型の残余](BOUNDED_SATURATION.md)、[影の改善](BOUNDED_GAIN.md)、[小定数閉鎖](BOUNDED_SMALL.md)。任意の高階数 p≥6 で包含型障害が残るなら p=c<d かつ c<L。ここで d は掃引された核対上で消える双線形形式全体の空間の次元。 [追加排除](BOUNDED_COROLLARIES.md) で交代行列型も全階数から排除。
- **M/Necessary**: [非包含型にも適用する接触制約](CONTACT_REFINEMENTS.md)（左関係、動ける第3軸、縦方向を分離した影）と [任意の p≥211 での 9p>8k](CONTACT_SHARPER.md)。r が臨界でも p の絶対上界・全排除ではない。
- **M/Necessary（追加）**: [双対Gale階数の下界](DUAL_SUBMERSION.md)を局所全射の次元評価から導出。さらに [第三軸が全階数で s=1 の境界](FULL_PROJECTION_BOUNDARY.md) では c≥L を排除。
- **M（全階数排除に成功した無限領域）**: [双対階数と接触の反復](ALL_RANKS_BAND.md) により、a≥10⁶、b−a≤√a/100、c≥1000a^(3/2)、E≥L+3 の許容寸法では、未知の p に追加条件を置かずH3成立。この領域外の高階数まで排除したわけではない。
- **C**: [再現](REPLAY.md)。有限照合は一般証明と区別。
- **O**: 任意の残存非等号層の割当、および残存する高階数の完全排除は未達。[公式H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3)全体は未証明、Lean検証・提出なし。

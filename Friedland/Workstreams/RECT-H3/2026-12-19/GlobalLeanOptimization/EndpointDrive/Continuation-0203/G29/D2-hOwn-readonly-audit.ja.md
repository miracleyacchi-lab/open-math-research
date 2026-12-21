# D2 (4,25,66) hOwn依存監査 — 読取のみ
2026-12-22 02:14 JST。対象 h3-d2-0203/GF5ShardF42566VOwn.lean の check_hOwn と GF5ShardF42566Grid.lean の valid。実の各所有索引 i : Fin 66 について、GF5.flatCols (D.G (D.tag (.inl i))) (D.Sown i) * D.Bown i = 1。元の66件を fin_cases して各 link_flat_i・mOwn_i・Id29 を合成する。Gridでは check_hOwn をそのまま GF5.Valid D のhOwnに渡し、GF5.grid_of_factored5 D valid (by decide) へ直接消費。
- VOwnのMath直import 20個のすべてが、66個のmOwn、66個のlink_flat、Id29のうち少なくとも一つを供給している。丸ごと削れるMathなし。
- hOwn単独の仮想的切分け：Math4Part3v0005内の mOwn62–65 は C37+C38Part0v0113。後続の link_arm0–3 が C38Part14–17v0113 と C39 を要求。Math6Part1v0005内の link_flat0–8 は C52、先行の link_arm64–70 が C51 を要求。しかし両 arm 群は VG が実消費するため、最終 Grid の依存閉包を短縮しない。該当するソース分割・再検証はしない。
- 02:14:31の読取時点：Math2Part3–4、Math3Part0–4、Math4Part0–3（以上v0005）の11件は直接依存受理済み。Math6Part1/2/3/4/5v0005・Math7の未受理依存は順に (C51,C52),(C52,C53),(C53,C54),(C54,C55),C55,(C55,C56)。この時点で C51–C56 と VOwn の既署名 detached receipt/object は他の展開済み領域に見つからなかった。数学的不成立を示すものではない。
- 結論：combined Gridへの最短は既存の実証明と細分化済み依存を正順で消費するもの。新たな補題・計算・検証・ソース修正なし。結果は担当 higher と root に連絡済み。

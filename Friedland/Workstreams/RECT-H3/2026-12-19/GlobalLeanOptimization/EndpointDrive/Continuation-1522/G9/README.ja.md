# G7/G8: 元の ordered donor 全体と状態更新

1445 の受理済み可変 rank ピボット座標を用いる。
行列 M の rank サイズ可逆ピボットから、元の標点 U_i,V_i
の有効座標を読む。EarlierChosen sel j は i<j かつ選択済み中心
という**元ラベルの**添字部分型。

donor_ordered_incidence_readback は、任意の ordered donor 全体の
対角と双方向 cross の零点条件が、各 j の先行実中心 span の
左右零化条件と同じ j の対角条件に正確に等しいことを示す。
donor_next_centre_incidence_readback は次の中心1個を加えたとき
元のすべての相手側条件を保持し、2本の新 cross だけが増える
ことを実ラベルで示す。donor_selected_centre_transition はこの
更新後の実評価 rank を、左右で span に所属するなら増分0、
非所属なら増分1とした4状態にまとめる。hprev,hx,hy,hxy
は元行列の文字通りの評価条件で、定義が異なる標点は使わない。

未供給：全 rank 状態列に対する共通有理チャートの実被覆と
G8の射影次元上界。元の joint recipient データで非零小行列を
実現し、旧 grid_of_g9_literal_star_matrix の特別ファイバー
hzero（実行列の全射性）を供給する段階も残る。
証明の件数ではなく元ラベルで一括する。個別端点の追加検証なし、
無条件 GridSpan・公式除外なし。

| Module | Strict 秒 / KiB | 独立 秒 / KiB |
|---|---:|---:|
| OrderedDonor | 2.579 / 2,404,252 | 3.015 / 2,087,736 |
| NextPhysicalIncidence | 2.649 / 2,403,936 | 3.262 / 2,087,772 |
| ActualTransition | 3.918 / 2,417,684 | 3.371 / 2,087,744 |

標準3公理のみ。22秒、-j1 -M3350、warningAsError、独立
leanchecker -v を維持。移行定理の初回診断は transition-attempt*
に分離。旧成果の再実行なし。

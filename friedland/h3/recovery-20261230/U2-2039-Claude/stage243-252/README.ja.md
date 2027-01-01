# 第243～252段　第三次元に課した差の条件を外す

m=⌊r/a⌋、D=⌊2r/a⌋−b、r=expected a b c。元の U2 で 5≤a≤8、38≤D、24(D+1)≤m を満たす場合は closed252 が無条件で処理する。H=c−b−D に関する仮定は不要。

第24稿8.67節の二組を別々に置く評価を Tight.lower で形式化。Tight.ample244、Plan.grid245 は各群の幅と第三商の差が2以上なら使える量的条件を与える。Shift で整数の配分を処理。gap249 はランクの切り上げから H≥D+a−2 を得る。H=D+3 のとき a=5、r mod 5 は0か3であり、special250 で全5位置を検証した。high251 は必要な H の上界を与える。
target252 は元の after1267 S の U2 との同値。有限側は a≤25。全域は未完である。Lean 4.33.1 厳格コンパイルと leanchecker の再検査済み。前段までを復元し bash replay.sh で確認できる。

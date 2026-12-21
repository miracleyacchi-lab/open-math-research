# G9 Step C: 実ラベルの donor 分割と射影余裕

ThirdG9ActualIncidence1248 は、元のラベル集合 I と割当 part : I → B
から、radial と ordinary crossing の固定形 F の零点集合を、
実 donor ファイバー上の積と同一視する。逆写像は i の元の位置に
part i の同じ i の値を戻すため、標点の再抽出や重複はない。
actual_projection_budget_neg はブロックごとの損失上界を合計し、
共有橋補正を一度だけ加えて -gap-1+Σloss+bridge < 0 を与える。

ThirdG9SingletonProjection1248 は、正損失枝 x=2t-r≥2 について
loss≤(3+w/t)x²/4、bridge≤1 から loss+bridge≤x²+xw を証明する。
右根基・非左根基の rank2 は旧合格 r+1=3 で、橋の損失は1。
左 r+2、両根基2r、二重非根基4の既存証明は再検証しない。

未供給: この積同一視は集合の同値で、代数的次元の加法性や
可変Fの incidence 射影が真に小さいことは自動ではない。
固定 rank-r のピボットチャート（自由変数 r(A+B−r)−1）、各 donor
の G7 状態遷移の実チャートと G8 の比例余次元、共有橋ブロックを
含む次元上界が必要。有理チャート経路では各 rank・ピボット・状態の
incidence を分母非零の有理チャートで被覆し、射影先より自由変数が
少ないことを示す。その後、全受信先の rank-open を共通点で選び、
元の摂動済み実接写像に輸送する。無条件 GridSpan や公式除外はない。

受理: ActualIncidence strict 2.881 s / 2,296,652 KiB、独立
2.993 s / 1,974,868 KiB。SingletonProjection strict 3.137 s /
1,698,236 KiB、独立 2.973 s / 1,419,792 KiB。標準3公理以内。
初回の未使用インスタンス警告を診断保存し、設定は変えていない。

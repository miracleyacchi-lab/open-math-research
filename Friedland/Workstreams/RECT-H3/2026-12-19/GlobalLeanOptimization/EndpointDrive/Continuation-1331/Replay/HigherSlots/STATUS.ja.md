# HIGHER t=0: 元の予備行と三成分スロット
HigherActualT0SlotPlacement1331 は、既存の higherExtraRowSlot が選ぶ同じ予備行を保持し、全 (r,y) の追加積を後半の T−k スロットへ埋め込む。元の各予備行にある k 個の横断積は前半へ写すので、両者は重複せず、個々の元ラベルも変更しない。T≤B/3 のとき、既存 higherWidthSlots B 3 により各スロットの3座標を同じ幅 B に配置する。
HigherActualT0SlotRecord1331 は、その実スロットに格納される元の higherZeroAssign / higherZeroScalarBasis の成分を直接同定する。新しい予備行の選択を導入しない。
この経路は組合せ割当と元スカラー積の読戻しのみ。固定P、元の x,y,z,N、全ラベルの同時最大点、rawでの非零小行列、Schubert障害回避は別義務であり、無条件GridSpanや公式切断ではない。高欠損relinkやheader試験は再開していない。

配置側の受理: Strict 2.751s / max RSS 3,349,036 KiB、独立 kernel 3.648s / 2,949,440 KiB、標準3公理。配置ソース・object・原ログ・SHA256は Verified/HigherSlots。座標展開のR1にあった名前空間・disjoint-sumの型エラーはR2で修正済み。
元係数の読戻し側も受理: higher_zero_basis_physical_slot1331、Strict 3.107s / 3,350,244 KiB、独立 4.094s / 2,950,456 KiB、標準3公理。同じ元の割当・基底・スロットを実消費している。

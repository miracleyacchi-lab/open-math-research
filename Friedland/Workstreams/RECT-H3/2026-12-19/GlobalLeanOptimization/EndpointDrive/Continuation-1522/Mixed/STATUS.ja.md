# 固定 donor 消去（15:22）
旧成果は再検証せず、固定 seed1 の BAND/D8 候補（入力SHAはINPUT-PINS）のみを使用。数値で元 donor 部L=I、H_d 選択自由行I、自由/非自由添字の完全分割を照合し、体上のSchur補完 B−C A と成分式の一致、決定的左逆積を再確認。BAND 120×120 rank120、D8大392×392 rank392、D8小98×96 rank96（小は選択96行で計算し零埋め）。これは外部数値計算で Lean 全単射性ではない。
GaleDonorElimination1522.galeReduced_inj_of_donorReduced1522 は、元 galeReduced1422 L H に対して厳格Lean3.373秒/2,358,384KiB、独立2.524秒/2,037,084KiB、標準3公理。L donor恒等、H donor自由行恒等、明示した donorReduced のmulVec単射から元mixedのmulVec単射を導く。自由行よりdonor値を ordinary の線形和の負として得て、非自由行に代入する。
BandMixedData1522 は元 BandPilotGale.lInt、固定 seed1 Hnat/H と π/η。hL、hPi、全donorでπ/η分割が全単射を Strict7.690秒/3,369,500KiB、独立4.512秒/2,927,268KiBで受理。BANDの元代表ラベルは donor95–99、ordinary0–11。L-readback.logは元実定義の配列値とNPZとの厳密照合。
実BANDの逆候補の最初の1行×最初2マーク（20成分）の直接packed検査はStrict14.761秒、RSS3,449,816KiB、kernelメモリで未受理。8桁小代表や旧行の処理を流用しておらず、同じ実行列の係数を展開した結果。
折畳み版は donor 重みを実H上で先に v[d,g] = −Σq u[d,q]H_d(η_d q,g) と検査し、元の20成分の整数総和を同じ L/H の桁で検査する。全逆行、BAND/D8の無条件GridSpan・公式除外は未証明。

続報: 折畳み版は3分割にして受理した。BandMixedFoldedData1522.folded_matches_target1522 は Strict3.871秒/RSS3,240,448 KiB・K3.774秒/RSS2,772,340 KiB。GaleDonorFoldedIdentity1522.donor_packed_weight_fold1522（実L/Hの記号的な和の入れ替え）は Strict1.697秒/RSS2,349,268 KiB・K2.688秒/RSS2,037,652 KiB。最終 BandMixedFoldedEntry1522 の band_first_left_inverse_two_marks1522 は Strict2.697秒/RSS3,061,332 KiB・K3.071秒/RSS2,652,748 KiB、標準3公理。最初の逆行の20成分を実 donorReduced1522 L H pi eta に読戻し済み（残り100成分と他119行は未証明）。受理3工程の純Strict8.265秒・純K9.533秒。旧17×10との公平な全行ベンチにはならず、実速度比は未確定。直接版のメモリ失敗および重い同一モジュール上の代数 R2 と最初の合成のタイムアウトは原ログ保持。次工程で同一失敗を再走しない。

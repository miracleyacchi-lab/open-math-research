import Odd5_4_11_25Products
import GF5FactoredTangent
namespace RectangularH3.Packed5.Odd5_4_11_25
set_option maxRecDepth 16384
set_option maxHeartbeats 36000000

open RectangularH3.GF5
def cert : GF5.Data 4 11 25 29 4 15 where
  tag := finSumFinEquiv
  X := matrix XX 29 4
  Y := matrix YY 29 11
  Z := matrix ZZ 4 25
  Q := matrix QQ 15 44
  S := matrix SS 44 15
  B := matrix BR 44 44
  G := fun t => matrix (Gnat t) 15 15
  H := fun k => matrix (Hnat k) 2 15
  Sown := fun k => matrix (Snat k) 15 2
  Bown := fun k => matrix (Bnat k) 17 15
  Donor := matrix DD 50 60
  Bdonor := matrix BD 60 50

theorem id_2 : matrix Id_2 2 2 = 1 := packed_one _ idRow2

theorem id_15 : matrix Id_15 15 15 = 1 := packed_one _ idRow15

theorem id_44 : matrix Id_44 44 44 = 1 := packed_one _ idRow44

theorem id_50 : matrix Id_50 50 50 = 1 := packed_one _ idRow50

theorem radEq : radial cert.X cert.Y = matrix RR 44 29 := packed_radial XX YY RR radRows

theorem radJoinEq : flatCols (matrix RR 44 29) cert.S = matrix RadJoin 44 44 := packed_flat RR SS RadJoin radJoinRows

theorem geoG_0 : cert.Q * arm cert.X cert.Y (0 : Fin 29) = cert.G 0 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (0 : Fin 29) = matrix G_0 15 15
  have hA : arm cert.X cert.Y (0 : Fin 29) = matrix A_0 44 15 := packed_arm XX YY A_0 0 ar_0
  rw [hA]
  exact prG_0

theorem geoG_1 : cert.Q * arm cert.X cert.Y (1 : Fin 29) = cert.G 1 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (1 : Fin 29) = matrix G_1 15 15
  have hA : arm cert.X cert.Y (1 : Fin 29) = matrix A_1 44 15 := packed_arm XX YY A_1 1 ar_1
  rw [hA]
  exact prG_1

theorem geoG_2 : cert.Q * arm cert.X cert.Y (2 : Fin 29) = cert.G 2 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (2 : Fin 29) = matrix G_2 15 15
  have hA : arm cert.X cert.Y (2 : Fin 29) = matrix A_2 44 15 := packed_arm XX YY A_2 2 ar_2
  rw [hA]
  exact prG_2

theorem geoG_3 : cert.Q * arm cert.X cert.Y (3 : Fin 29) = cert.G 3 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (3 : Fin 29) = matrix G_3 15 15
  have hA : arm cert.X cert.Y (3 : Fin 29) = matrix A_3 44 15 := packed_arm XX YY A_3 3 ar_3
  rw [hA]
  exact prG_3

theorem geoG_4 : cert.Q * arm cert.X cert.Y (4 : Fin 29) = cert.G 4 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (4 : Fin 29) = matrix G_4 15 15
  have hA : arm cert.X cert.Y (4 : Fin 29) = matrix A_4 44 15 := packed_arm XX YY A_4 4 ar_4
  rw [hA]
  exact prG_4

theorem geoG_5 : cert.Q * arm cert.X cert.Y (5 : Fin 29) = cert.G 5 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (5 : Fin 29) = matrix G_5 15 15
  have hA : arm cert.X cert.Y (5 : Fin 29) = matrix A_5 44 15 := packed_arm XX YY A_5 5 ar_5
  rw [hA]
  exact prG_5

theorem geoG_6 : cert.Q * arm cert.X cert.Y (6 : Fin 29) = cert.G 6 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (6 : Fin 29) = matrix G_6 15 15
  have hA : arm cert.X cert.Y (6 : Fin 29) = matrix A_6 44 15 := packed_arm XX YY A_6 6 ar_6
  rw [hA]
  exact prG_6

theorem geoG_7 : cert.Q * arm cert.X cert.Y (7 : Fin 29) = cert.G 7 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (7 : Fin 29) = matrix G_7 15 15
  have hA : arm cert.X cert.Y (7 : Fin 29) = matrix A_7 44 15 := packed_arm XX YY A_7 7 ar_7
  rw [hA]
  exact prG_7

theorem geoG_8 : cert.Q * arm cert.X cert.Y (8 : Fin 29) = cert.G 8 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (8 : Fin 29) = matrix G_8 15 15
  have hA : arm cert.X cert.Y (8 : Fin 29) = matrix A_8 44 15 := packed_arm XX YY A_8 8 ar_8
  rw [hA]
  exact prG_8

theorem geoG_9 : cert.Q * arm cert.X cert.Y (9 : Fin 29) = cert.G 9 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (9 : Fin 29) = matrix G_9 15 15
  have hA : arm cert.X cert.Y (9 : Fin 29) = matrix A_9 44 15 := packed_arm XX YY A_9 9 ar_9
  rw [hA]
  exact prG_9

theorem geoG_10 : cert.Q * arm cert.X cert.Y (10 : Fin 29) = cert.G 10 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (10 : Fin 29) = matrix G_10 15 15
  have hA : arm cert.X cert.Y (10 : Fin 29) = matrix A_10 44 15 := packed_arm XX YY A_10 10 ar_10
  rw [hA]
  exact prG_10

theorem geoG_11 : cert.Q * arm cert.X cert.Y (11 : Fin 29) = cert.G 11 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (11 : Fin 29) = matrix G_11 15 15
  have hA : arm cert.X cert.Y (11 : Fin 29) = matrix A_11 44 15 := packed_arm XX YY A_11 11 ar_11
  rw [hA]
  exact prG_11

theorem geoG_12 : cert.Q * arm cert.X cert.Y (12 : Fin 29) = cert.G 12 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (12 : Fin 29) = matrix G_12 15 15
  have hA : arm cert.X cert.Y (12 : Fin 29) = matrix A_12 44 15 := packed_arm XX YY A_12 12 ar_12
  rw [hA]
  exact prG_12

theorem geoG_13 : cert.Q * arm cert.X cert.Y (13 : Fin 29) = cert.G 13 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (13 : Fin 29) = matrix G_13 15 15
  have hA : arm cert.X cert.Y (13 : Fin 29) = matrix A_13 44 15 := packed_arm XX YY A_13 13 ar_13
  rw [hA]
  exact prG_13

theorem geoG_14 : cert.Q * arm cert.X cert.Y (14 : Fin 29) = cert.G 14 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (14 : Fin 29) = matrix G_14 15 15
  have hA : arm cert.X cert.Y (14 : Fin 29) = matrix A_14 44 15 := packed_arm XX YY A_14 14 ar_14
  rw [hA]
  exact prG_14

theorem geoG_15 : cert.Q * arm cert.X cert.Y (15 : Fin 29) = cert.G 15 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (15 : Fin 29) = matrix G_15 15 15
  have hA : arm cert.X cert.Y (15 : Fin 29) = matrix A_15 44 15 := packed_arm XX YY A_15 15 ar_15
  rw [hA]
  exact prG_15

theorem geoG_16 : cert.Q * arm cert.X cert.Y (16 : Fin 29) = cert.G 16 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (16 : Fin 29) = matrix G_16 15 15
  have hA : arm cert.X cert.Y (16 : Fin 29) = matrix A_16 44 15 := packed_arm XX YY A_16 16 ar_16
  rw [hA]
  exact prG_16

theorem geoG_17 : cert.Q * arm cert.X cert.Y (17 : Fin 29) = cert.G 17 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (17 : Fin 29) = matrix G_17 15 15
  have hA : arm cert.X cert.Y (17 : Fin 29) = matrix A_17 44 15 := packed_arm XX YY A_17 17 ar_17
  rw [hA]
  exact prG_17

theorem geoG_18 : cert.Q * arm cert.X cert.Y (18 : Fin 29) = cert.G 18 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (18 : Fin 29) = matrix G_18 15 15
  have hA : arm cert.X cert.Y (18 : Fin 29) = matrix A_18 44 15 := packed_arm XX YY A_18 18 ar_18
  rw [hA]
  exact prG_18

theorem geoG_19 : cert.Q * arm cert.X cert.Y (19 : Fin 29) = cert.G 19 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (19 : Fin 29) = matrix G_19 15 15
  have hA : arm cert.X cert.Y (19 : Fin 29) = matrix A_19 44 15 := packed_arm XX YY A_19 19 ar_19
  rw [hA]
  exact prG_19

theorem geoG_20 : cert.Q * arm cert.X cert.Y (20 : Fin 29) = cert.G 20 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (20 : Fin 29) = matrix G_20 15 15
  have hA : arm cert.X cert.Y (20 : Fin 29) = matrix A_20 44 15 := packed_arm XX YY A_20 20 ar_20
  rw [hA]
  exact prG_20

theorem geoG_21 : cert.Q * arm cert.X cert.Y (21 : Fin 29) = cert.G 21 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (21 : Fin 29) = matrix G_21 15 15
  have hA : arm cert.X cert.Y (21 : Fin 29) = matrix A_21 44 15 := packed_arm XX YY A_21 21 ar_21
  rw [hA]
  exact prG_21

theorem geoG_22 : cert.Q * arm cert.X cert.Y (22 : Fin 29) = cert.G 22 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (22 : Fin 29) = matrix G_22 15 15
  have hA : arm cert.X cert.Y (22 : Fin 29) = matrix A_22 44 15 := packed_arm XX YY A_22 22 ar_22
  rw [hA]
  exact prG_22

theorem geoG_23 : cert.Q * arm cert.X cert.Y (23 : Fin 29) = cert.G 23 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (23 : Fin 29) = matrix G_23 15 15
  have hA : arm cert.X cert.Y (23 : Fin 29) = matrix A_23 44 15 := packed_arm XX YY A_23 23 ar_23
  rw [hA]
  exact prG_23

theorem geoG_24 : cert.Q * arm cert.X cert.Y (24 : Fin 29) = cert.G 24 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (24 : Fin 29) = matrix G_24 15 15
  have hA : arm cert.X cert.Y (24 : Fin 29) = matrix A_24 44 15 := packed_arm XX YY A_24 24 ar_24
  rw [hA]
  exact prG_24

theorem geoG_25 : cert.Q * arm cert.X cert.Y (25 : Fin 29) = cert.G 25 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (25 : Fin 29) = matrix G_25 15 15
  have hA : arm cert.X cert.Y (25 : Fin 29) = matrix A_25 44 15 := packed_arm XX YY A_25 25 ar_25
  rw [hA]
  exact prG_25

theorem geoG_26 : cert.Q * arm cert.X cert.Y (26 : Fin 29) = cert.G 26 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (26 : Fin 29) = matrix G_26 15 15
  have hA : arm cert.X cert.Y (26 : Fin 29) = matrix A_26 44 15 := packed_arm XX YY A_26 26 ar_26
  rw [hA]
  exact prG_26

theorem geoG_27 : cert.Q * arm cert.X cert.Y (27 : Fin 29) = cert.G 27 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (27 : Fin 29) = matrix G_27 15 15
  have hA : arm cert.X cert.Y (27 : Fin 29) = matrix A_27 44 15 := packed_arm XX YY A_27 27 ar_27
  rw [hA]
  exact prG_27

theorem geoG_28 : cert.Q * arm cert.X cert.Y (28 : Fin 29) = cert.G 28 := by
  change matrix QQ 15 44 * arm cert.X cert.Y (28 : Fin 29) = matrix G_28 15 15
  have hA : arm cert.X cert.Y (28 : Fin 29) = matrix A_28 44 15 := packed_arm XX YY A_28 28 ar_28
  rw [hA]
  exact prG_28

theorem geoHG_0 : cert.H (0 : Fin 25) * cert.G (cert.tag (.inl 0)) = 0 :=
  prHG_0.trans (matrix_zero 2 15)

theorem geoHS_0 : cert.H (0 : Fin 25) * cert.Sown 0 = 1 := prHS_0.trans id_2

theorem geoOwn_0 : flatCols (cert.G (cert.tag (.inl 0))) (cert.Sown 0) * cert.Bown 0 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_0 S_0 O_0 ow_0
  change flatCols (matrix G_0 15 15) (matrix S_0 15 2) * matrix B_0 17 15 = 1
  rw [hA]
  exact prOwn_0.trans id_15

theorem geoHG_1 : cert.H (1 : Fin 25) * cert.G (cert.tag (.inl 1)) = 0 :=
  prHG_1.trans (matrix_zero 2 15)

theorem geoHS_1 : cert.H (1 : Fin 25) * cert.Sown 1 = 1 := prHS_1.trans id_2

theorem geoOwn_1 : flatCols (cert.G (cert.tag (.inl 1))) (cert.Sown 1) * cert.Bown 1 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_1 S_1 O_1 ow_1
  change flatCols (matrix G_1 15 15) (matrix S_1 15 2) * matrix B_1 17 15 = 1
  rw [hA]
  exact prOwn_1.trans id_15

theorem geoHG_2 : cert.H (2 : Fin 25) * cert.G (cert.tag (.inl 2)) = 0 :=
  prHG_2.trans (matrix_zero 2 15)

theorem geoHS_2 : cert.H (2 : Fin 25) * cert.Sown 2 = 1 := prHS_2.trans id_2

theorem geoOwn_2 : flatCols (cert.G (cert.tag (.inl 2))) (cert.Sown 2) * cert.Bown 2 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_2 S_2 O_2 ow_2
  change flatCols (matrix G_2 15 15) (matrix S_2 15 2) * matrix B_2 17 15 = 1
  rw [hA]
  exact prOwn_2.trans id_15

theorem geoHG_3 : cert.H (3 : Fin 25) * cert.G (cert.tag (.inl 3)) = 0 :=
  prHG_3.trans (matrix_zero 2 15)

theorem geoHS_3 : cert.H (3 : Fin 25) * cert.Sown 3 = 1 := prHS_3.trans id_2

theorem geoOwn_3 : flatCols (cert.G (cert.tag (.inl 3))) (cert.Sown 3) * cert.Bown 3 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_3 S_3 O_3 ow_3
  change flatCols (matrix G_3 15 15) (matrix S_3 15 2) * matrix B_3 17 15 = 1
  rw [hA]
  exact prOwn_3.trans id_15

theorem geoHG_4 : cert.H (4 : Fin 25) * cert.G (cert.tag (.inl 4)) = 0 :=
  prHG_4.trans (matrix_zero 2 15)

theorem geoHS_4 : cert.H (4 : Fin 25) * cert.Sown 4 = 1 := prHS_4.trans id_2

theorem geoOwn_4 : flatCols (cert.G (cert.tag (.inl 4))) (cert.Sown 4) * cert.Bown 4 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_4 S_4 O_4 ow_4
  change flatCols (matrix G_4 15 15) (matrix S_4 15 2) * matrix B_4 17 15 = 1
  rw [hA]
  exact prOwn_4.trans id_15

theorem geoHG_5 : cert.H (5 : Fin 25) * cert.G (cert.tag (.inl 5)) = 0 :=
  prHG_5.trans (matrix_zero 2 15)

theorem geoHS_5 : cert.H (5 : Fin 25) * cert.Sown 5 = 1 := prHS_5.trans id_2

theorem geoOwn_5 : flatCols (cert.G (cert.tag (.inl 5))) (cert.Sown 5) * cert.Bown 5 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_5 S_5 O_5 ow_5
  change flatCols (matrix G_5 15 15) (matrix S_5 15 2) * matrix B_5 17 15 = 1
  rw [hA]
  exact prOwn_5.trans id_15

theorem geoHG_6 : cert.H (6 : Fin 25) * cert.G (cert.tag (.inl 6)) = 0 :=
  prHG_6.trans (matrix_zero 2 15)

theorem geoHS_6 : cert.H (6 : Fin 25) * cert.Sown 6 = 1 := prHS_6.trans id_2

theorem geoOwn_6 : flatCols (cert.G (cert.tag (.inl 6))) (cert.Sown 6) * cert.Bown 6 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_6 S_6 O_6 ow_6
  change flatCols (matrix G_6 15 15) (matrix S_6 15 2) * matrix B_6 17 15 = 1
  rw [hA]
  exact prOwn_6.trans id_15

theorem geoHG_7 : cert.H (7 : Fin 25) * cert.G (cert.tag (.inl 7)) = 0 :=
  prHG_7.trans (matrix_zero 2 15)

theorem geoHS_7 : cert.H (7 : Fin 25) * cert.Sown 7 = 1 := prHS_7.trans id_2

theorem geoOwn_7 : flatCols (cert.G (cert.tag (.inl 7))) (cert.Sown 7) * cert.Bown 7 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_7 S_7 O_7 ow_7
  change flatCols (matrix G_7 15 15) (matrix S_7 15 2) * matrix B_7 17 15 = 1
  rw [hA]
  exact prOwn_7.trans id_15

theorem geoHG_8 : cert.H (8 : Fin 25) * cert.G (cert.tag (.inl 8)) = 0 :=
  prHG_8.trans (matrix_zero 2 15)

theorem geoHS_8 : cert.H (8 : Fin 25) * cert.Sown 8 = 1 := prHS_8.trans id_2

theorem geoOwn_8 : flatCols (cert.G (cert.tag (.inl 8))) (cert.Sown 8) * cert.Bown 8 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_8 S_8 O_8 ow_8
  change flatCols (matrix G_8 15 15) (matrix S_8 15 2) * matrix B_8 17 15 = 1
  rw [hA]
  exact prOwn_8.trans id_15

theorem geoHG_9 : cert.H (9 : Fin 25) * cert.G (cert.tag (.inl 9)) = 0 :=
  prHG_9.trans (matrix_zero 2 15)

theorem geoHS_9 : cert.H (9 : Fin 25) * cert.Sown 9 = 1 := prHS_9.trans id_2

theorem geoOwn_9 : flatCols (cert.G (cert.tag (.inl 9))) (cert.Sown 9) * cert.Bown 9 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_9 S_9 O_9 ow_9
  change flatCols (matrix G_9 15 15) (matrix S_9 15 2) * matrix B_9 17 15 = 1
  rw [hA]
  exact prOwn_9.trans id_15

theorem geoHG_10 : cert.H (10 : Fin 25) * cert.G (cert.tag (.inl 10)) = 0 :=
  prHG_10.trans (matrix_zero 2 15)

theorem geoHS_10 : cert.H (10 : Fin 25) * cert.Sown 10 = 1 := prHS_10.trans id_2

theorem geoOwn_10 : flatCols (cert.G (cert.tag (.inl 10))) (cert.Sown 10) * cert.Bown 10 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_10 S_10 O_10 ow_10
  change flatCols (matrix G_10 15 15) (matrix S_10 15 2) * matrix B_10 17 15 = 1
  rw [hA]
  exact prOwn_10.trans id_15

theorem geoHG_11 : cert.H (11 : Fin 25) * cert.G (cert.tag (.inl 11)) = 0 :=
  prHG_11.trans (matrix_zero 2 15)

theorem geoHS_11 : cert.H (11 : Fin 25) * cert.Sown 11 = 1 := prHS_11.trans id_2

theorem geoOwn_11 : flatCols (cert.G (cert.tag (.inl 11))) (cert.Sown 11) * cert.Bown 11 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_11 S_11 O_11 ow_11
  change flatCols (matrix G_11 15 15) (matrix S_11 15 2) * matrix B_11 17 15 = 1
  rw [hA]
  exact prOwn_11.trans id_15

theorem geoHG_12 : cert.H (12 : Fin 25) * cert.G (cert.tag (.inl 12)) = 0 :=
  prHG_12.trans (matrix_zero 2 15)

theorem geoHS_12 : cert.H (12 : Fin 25) * cert.Sown 12 = 1 := prHS_12.trans id_2

theorem geoOwn_12 : flatCols (cert.G (cert.tag (.inl 12))) (cert.Sown 12) * cert.Bown 12 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_12 S_12 O_12 ow_12
  change flatCols (matrix G_12 15 15) (matrix S_12 15 2) * matrix B_12 17 15 = 1
  rw [hA]
  exact prOwn_12.trans id_15

theorem geoHG_13 : cert.H (13 : Fin 25) * cert.G (cert.tag (.inl 13)) = 0 :=
  prHG_13.trans (matrix_zero 2 15)

theorem geoHS_13 : cert.H (13 : Fin 25) * cert.Sown 13 = 1 := prHS_13.trans id_2

theorem geoOwn_13 : flatCols (cert.G (cert.tag (.inl 13))) (cert.Sown 13) * cert.Bown 13 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_13 S_13 O_13 ow_13
  change flatCols (matrix G_13 15 15) (matrix S_13 15 2) * matrix B_13 17 15 = 1
  rw [hA]
  exact prOwn_13.trans id_15

theorem geoHG_14 : cert.H (14 : Fin 25) * cert.G (cert.tag (.inl 14)) = 0 :=
  prHG_14.trans (matrix_zero 2 15)

theorem geoHS_14 : cert.H (14 : Fin 25) * cert.Sown 14 = 1 := prHS_14.trans id_2

theorem geoOwn_14 : flatCols (cert.G (cert.tag (.inl 14))) (cert.Sown 14) * cert.Bown 14 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_14 S_14 O_14 ow_14
  change flatCols (matrix G_14 15 15) (matrix S_14 15 2) * matrix B_14 17 15 = 1
  rw [hA]
  exact prOwn_14.trans id_15

theorem geoHG_15 : cert.H (15 : Fin 25) * cert.G (cert.tag (.inl 15)) = 0 :=
  prHG_15.trans (matrix_zero 2 15)

theorem geoHS_15 : cert.H (15 : Fin 25) * cert.Sown 15 = 1 := prHS_15.trans id_2

theorem geoOwn_15 : flatCols (cert.G (cert.tag (.inl 15))) (cert.Sown 15) * cert.Bown 15 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_15 S_15 O_15 ow_15
  change flatCols (matrix G_15 15 15) (matrix S_15 15 2) * matrix B_15 17 15 = 1
  rw [hA]
  exact prOwn_15.trans id_15

theorem geoHG_16 : cert.H (16 : Fin 25) * cert.G (cert.tag (.inl 16)) = 0 :=
  prHG_16.trans (matrix_zero 2 15)

theorem geoHS_16 : cert.H (16 : Fin 25) * cert.Sown 16 = 1 := prHS_16.trans id_2

theorem geoOwn_16 : flatCols (cert.G (cert.tag (.inl 16))) (cert.Sown 16) * cert.Bown 16 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_16 S_16 O_16 ow_16
  change flatCols (matrix G_16 15 15) (matrix S_16 15 2) * matrix B_16 17 15 = 1
  rw [hA]
  exact prOwn_16.trans id_15

theorem geoHG_17 : cert.H (17 : Fin 25) * cert.G (cert.tag (.inl 17)) = 0 :=
  prHG_17.trans (matrix_zero 2 15)

theorem geoHS_17 : cert.H (17 : Fin 25) * cert.Sown 17 = 1 := prHS_17.trans id_2

theorem geoOwn_17 : flatCols (cert.G (cert.tag (.inl 17))) (cert.Sown 17) * cert.Bown 17 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_17 S_17 O_17 ow_17
  change flatCols (matrix G_17 15 15) (matrix S_17 15 2) * matrix B_17 17 15 = 1
  rw [hA]
  exact prOwn_17.trans id_15

theorem geoHG_18 : cert.H (18 : Fin 25) * cert.G (cert.tag (.inl 18)) = 0 :=
  prHG_18.trans (matrix_zero 2 15)

theorem geoHS_18 : cert.H (18 : Fin 25) * cert.Sown 18 = 1 := prHS_18.trans id_2

theorem geoOwn_18 : flatCols (cert.G (cert.tag (.inl 18))) (cert.Sown 18) * cert.Bown 18 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_18 S_18 O_18 ow_18
  change flatCols (matrix G_18 15 15) (matrix S_18 15 2) * matrix B_18 17 15 = 1
  rw [hA]
  exact prOwn_18.trans id_15

theorem geoHG_19 : cert.H (19 : Fin 25) * cert.G (cert.tag (.inl 19)) = 0 :=
  prHG_19.trans (matrix_zero 2 15)

theorem geoHS_19 : cert.H (19 : Fin 25) * cert.Sown 19 = 1 := prHS_19.trans id_2

theorem geoOwn_19 : flatCols (cert.G (cert.tag (.inl 19))) (cert.Sown 19) * cert.Bown 19 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_19 S_19 O_19 ow_19
  change flatCols (matrix G_19 15 15) (matrix S_19 15 2) * matrix B_19 17 15 = 1
  rw [hA]
  exact prOwn_19.trans id_15

theorem geoHG_20 : cert.H (20 : Fin 25) * cert.G (cert.tag (.inl 20)) = 0 :=
  prHG_20.trans (matrix_zero 2 15)

theorem geoHS_20 : cert.H (20 : Fin 25) * cert.Sown 20 = 1 := prHS_20.trans id_2

theorem geoOwn_20 : flatCols (cert.G (cert.tag (.inl 20))) (cert.Sown 20) * cert.Bown 20 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_20 S_20 O_20 ow_20
  change flatCols (matrix G_20 15 15) (matrix S_20 15 2) * matrix B_20 17 15 = 1
  rw [hA]
  exact prOwn_20.trans id_15

theorem geoHG_21 : cert.H (21 : Fin 25) * cert.G (cert.tag (.inl 21)) = 0 :=
  prHG_21.trans (matrix_zero 2 15)

theorem geoHS_21 : cert.H (21 : Fin 25) * cert.Sown 21 = 1 := prHS_21.trans id_2

theorem geoOwn_21 : flatCols (cert.G (cert.tag (.inl 21))) (cert.Sown 21) * cert.Bown 21 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_21 S_21 O_21 ow_21
  change flatCols (matrix G_21 15 15) (matrix S_21 15 2) * matrix B_21 17 15 = 1
  rw [hA]
  exact prOwn_21.trans id_15

theorem geoHG_22 : cert.H (22 : Fin 25) * cert.G (cert.tag (.inl 22)) = 0 :=
  prHG_22.trans (matrix_zero 2 15)

theorem geoHS_22 : cert.H (22 : Fin 25) * cert.Sown 22 = 1 := prHS_22.trans id_2

theorem geoOwn_22 : flatCols (cert.G (cert.tag (.inl 22))) (cert.Sown 22) * cert.Bown 22 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_22 S_22 O_22 ow_22
  change flatCols (matrix G_22 15 15) (matrix S_22 15 2) * matrix B_22 17 15 = 1
  rw [hA]
  exact prOwn_22.trans id_15

theorem geoHG_23 : cert.H (23 : Fin 25) * cert.G (cert.tag (.inl 23)) = 0 :=
  prHG_23.trans (matrix_zero 2 15)

theorem geoHS_23 : cert.H (23 : Fin 25) * cert.Sown 23 = 1 := prHS_23.trans id_2

theorem geoOwn_23 : flatCols (cert.G (cert.tag (.inl 23))) (cert.Sown 23) * cert.Bown 23 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_23 S_23 O_23 ow_23
  change flatCols (matrix G_23 15 15) (matrix S_23 15 2) * matrix B_23 17 15 = 1
  rw [hA]
  exact prOwn_23.trans id_15

theorem geoHG_24 : cert.H (24 : Fin 25) * cert.G (cert.tag (.inl 24)) = 0 :=
  prHG_24.trans (matrix_zero 2 15)

theorem geoHS_24 : cert.H (24 : Fin 25) * cert.Sown 24 = 1 := prHS_24.trans id_2

theorem geoOwn_24 : flatCols (cert.G (cert.tag (.inl 24))) (cert.Sown 24) * cert.Bown 24 = 1 := by
  have hA := packed_flat (m := 15) (n := 15) (k := 2) G_24 S_24 O_24 ow_24
  change flatCols (matrix G_24 15 15) (matrix S_24 15 2) * matrix B_24 17 15 = 1
  rw [hA]
  exact prOwn_24.trans id_15

theorem valid : Valid cert where
  hG := by
    intro t
    fin_cases t
    · exact geoG_0
    · exact geoG_1
    · exact geoG_2
    · exact geoG_3
    · exact geoG_4
    · exact geoG_5
    · exact geoG_6
    · exact geoG_7
    · exact geoG_8
    · exact geoG_9
    · exact geoG_10
    · exact geoG_11
    · exact geoG_12
    · exact geoG_13
    · exact geoG_14
    · exact geoG_15
    · exact geoG_16
    · exact geoG_17
    · exact geoG_18
    · exact geoG_19
    · exact geoG_20
    · exact geoG_21
    · exact geoG_22
    · exact geoG_23
    · exact geoG_24
    · exact geoG_25
    · exact geoG_26
    · exact geoG_27
    · exact geoG_28
  hQR := by
    change matrix QQ 15 44 * radial cert.X cert.Y = 0
    rw [radEq]
    exact prQR.trans (matrix_zero 15 29)
  hQS := prQS.trans id_15
  hRad := by
    rw [radEq,radJoinEq]
    exact prRad.trans id_44
  hHG := by
    intro k
    fin_cases k
    · exact geoHG_0
    · exact geoHG_1
    · exact geoHG_2
    · exact geoHG_3
    · exact geoHG_4
    · exact geoHG_5
    · exact geoHG_6
    · exact geoHG_7
    · exact geoHG_8
    · exact geoHG_9
    · exact geoHG_10
    · exact geoHG_11
    · exact geoHG_12
    · exact geoHG_13
    · exact geoHG_14
    · exact geoHG_15
    · exact geoHG_16
    · exact geoHG_17
    · exact geoHG_18
    · exact geoHG_19
    · exact geoHG_20
    · exact geoHG_21
    · exact geoHG_22
    · exact geoHG_23
    · exact geoHG_24
  hHS := by
    intro k
    fin_cases k
    · exact geoHS_0
    · exact geoHS_1
    · exact geoHS_2
    · exact geoHS_3
    · exact geoHS_4
    · exact geoHS_5
    · exact geoHS_6
    · exact geoHS_7
    · exact geoHS_8
    · exact geoHS_9
    · exact geoHS_10
    · exact geoHS_11
    · exact geoHS_12
    · exact geoHS_13
    · exact geoHS_14
    · exact geoHS_15
    · exact geoHS_16
    · exact geoHS_17
    · exact geoHS_18
    · exact geoHS_19
    · exact geoHS_20
    · exact geoHS_21
    · exact geoHS_22
    · exact geoHS_23
    · exact geoHS_24
  hOwn := by
    intro k
    fin_cases k
    · exact geoOwn_0
    · exact geoOwn_1
    · exact geoOwn_2
    · exact geoOwn_3
    · exact geoOwn_4
    · exact geoOwn_5
    · exact geoOwn_6
    · exact geoOwn_7
    · exact geoOwn_8
    · exact geoOwn_9
    · exact geoOwn_10
    · exact geoOwn_11
    · exact geoOwn_12
    · exact geoOwn_13
    · exact geoOwn_14
    · exact geoOwn_15
    · exact geoOwn_16
    · exact geoOwn_17
    · exact geoOwn_18
    · exact geoOwn_19
    · exact geoOwn_20
    · exact geoOwn_21
    · exact geoOwn_22
    · exact geoOwn_23
    · exact geoOwn_24
  hDonor := (packed_donor (a := 4) (b := 11) (c := 25) (d := 4) (e := 15) ZZ DD Hnat Gnat donorRows).symm
  hD := prD.trans id_50

theorem grid : GridSpan 4 11 25 29 :=
  grid_of_factored5 cert valid (by decide)

#print axioms grid

end RectangularH3.Packed5.Odd5_4_11_25

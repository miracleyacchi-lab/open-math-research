# BAND 13 13 91;134: 物理の共有圧縮経路

固定 raw91seed1、法1009、原 quick.cpp seed1/lag0。全42窓、初窓の実ドナーは91、三腕重み578/516/775。古いBAND c=95のrank135は使わない。最新公式根に対する (13,13,91) の生存は ../P38Live/Band91AfterWideG9Centered1818.lean (object 0caadd6b…) の実 strict/K 受理で確定。

* 最初の腕 t=0 の物理 24×35=840 成分を24 packed wordとして全受理。24×35 の正規化出力も全受理。共有受理済み zmod_matmul_of_exact_packed_rows1312 の桁条件は radix=2^25、24⋅1008²より大。pivot δij、自由行単位性・残余符号を消費した一方向完全復元 arm0_kernel_reconstruct1818 が厳格2.344s/2,635,808 KiB、独立2.300s/2,301,460 KiB、公理3件以内で受理。obj 7191abd578edfa967842916e18281ddad503c677f219adefd269579d9bbe64a1。Field の Fact (Nat.Prime 1009) とMatrixの明示型別名によって二つの型推論停止を解決した。以降この既合格腕は再走しない。
* 対の真の現物行 Q(k,(i,j))=x(k,i)y(k,j) の整数未剰余代表を、radix 2^38 で一行を pack(B^13,X_k)*pack(B,Y_k) と共通Lean定理で因数分解。これにより各169係数の実PM読戻しが26座標に帰着。対 row0 の二つの正規化積項と工程の完全一致は pairRow0_first_two_actual_partial1818 (obj d84b4aef…) で厳格2.224s/2,616,984、独立2.518s/2,311,676受理。これは全対正規化でも行0全体でもない。物理座標の全域回収は stage-pair-remaining-physical.py --submit、先頭0–7と末尾130–133は固定。残122は21小シャード＋型付き区間合成、最終 all_pair_words_physical1818。別担当の L/R/Q・cached wordを介した正規化はこの結果をそのまま消費可能。
* 初窓ドナー行0の全35係数と物理圧縮 C[0,0]=966 が Band91Window0PhysicalFirst1818 (aac428de…) で受理。実 y ドナー91 と既合格 arm0 の同じN候補、実帯重み578を使用。末尾23ドナー行は x/y の共有読戻し＋4 packed shardsで準備。3腕を同じ圧縮Vに結合する Band91Window0WeightedBlock1818 は同一ラベルの nArm0/1/2、整数重み（モジュロ1009）、24×33 C。これが受理されても C 全係数・初窓核・残41窓の連鎖は別に供給する。
* 1回の巨大積による monolithic proof は元の厳格22秒またはカーネルメモリで停止。個別行のランダム試験ではなく共有桁定理と確定した行区間を使う。各本体の未受理と、部分検査・定理のみ受理を混同しない。GridSpan／公式cutは未達。

## 実窓の再開位置

三つの初期実腕 t=0/1/2 の一方向核復元は受理済み。t=91 のドナーについては全24×35の packed word 読戻しが受理済み (Band91Window0AllDonorRead1818, eee82d28…)。現時点で C の全24×33及び次9自由変数への Carry、本体区間の端末は未受理。3腕の同じ実位置・第三標点重みから V を組む共有 driver と C=donor×V の carry-bound/完全読戻しを段階的にキューに投入した。外部だけのテープは別の ../Band91Tape/ にあり、5.0MiB展開/744KiB圧縮、966件のSHA-256。最短再開順は次のとおり。

1. 134 physical pair words・cached wordsの一致・134正規化積・RHS/自由行 → Band91PairNativeKernel1818。初回小規模 physical pair 読戻しと対積前2項は受理済み。
2. Band91FlatPhysicalPair1818 と Band91PhysicalSliceArms1818 → Band91InitialThreeState1818。元 u から同一pairの z:Fin91→Fin35 と active:Fin3→Fin11 を復元する。本体は stage-window0-initial.py が正しい受理オブジェクトだけで提出。
3. t91 共有実ドナー全行は受理済み。Band91Window0WeightedBlock1818 → 六つのV packed読戻し＋全V → Band91Window0AllCPhysical1818 と Band91Window0NativeKernel1818。
4. Band91PhysicalDonorArms1818 → Band91Window0ActualConstraint1818 → Band91Window0ActualCarry1818。後二者は stage-window0-carry.py が必要前段の受理を確認したときだけ提出。初窓後、活性読出しは k=2 だけだが、自由変数が零なら退役済み k=0,1 も含む三つすべてが零、という一方向不変条件を保持。
5. lag0 実支持は各 w の block id w/11 に属することを Band91Lag0Support1818 として提出済み（受理は別ログ）。外部数値例は j=10/21/32/41 に d=0 を示し、独立の4ブロックは先頭24、次24、次24、残19スライス、対応するドナーは11+11+11+9。末尾行列は24×17でありrank24の仮定を課さない。数値でのd=0はLean terminalの代用ではない。

### 受理更新

全134対行の実PM因子、未剰余整数 packed identity、cached literal読戻し、正規化右辺・自由行を統合した pair_kernel_reconstruct1818 は、実 strict2.603s/2,655,632 KiB、独立2.474s/2,316,840 KiB、公理3件で受理（root/Band91PairFinal、object 072e61b0efe1aad49704adf08481d2830e77a51bff0de50fd2ebfa1a9e1e370f）。計22,646係数は共有 packed 証明。Band91InitialThreeState1818 (65094601…) は実際に同じ元 u を Fin169→Fin35×91 と初期3×Fin11に読戻し、三腕の無条件核包含を消費する。逆 AN は不要。

Band91Lag0Support1818 (40513b4f…) で原座標 support と4ブロック境界をStrict/K受理。Band91PhysicalDonorArms1818 (14749ea7…) で任意ドナーの同じ x/y と実 z を使った重み付きスライス読戻しを受理。Band91Window0AllVRead1818 (420a49c6…) で35×33=1,155実V成分、実圧縮Cの行0全33成分を受理。Band91Window0AllCData1818 (d3627ddc…) で後半共有検証に必要な同じ t91 の物理ドナー24×35と数値入力の全一致を受理。これらの受理は全41後続窓の完了ではない。

### 最終受理：実第1窓 carry

物理 C 全792係数（24×33）の一致が Band91Window0AllCPhysical1818 (49c41832…) で受理。全正規化係数と零核包含を Band91Window0NativeKernel1818 (13e1a8a9…) で受理。同じ u, z, active, donor から実 C の零方程式を合わせた Band91Window0ActualConstraint1818 (808090cb…) を消費し、実第1窓の一方向 carry を無条件に受理した（原接行列の零化仮定を満たす任意 u とそれから供給された状態 s に対して）。

    RectangularH3.LowDeficit.BAND.band91_window0_actual_carry1818
      (u : TensorIndex 13 13 91 → ZMod 1009)
      (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec u = 0)
      (s : Band91InitialThreeState1818 u) :
      bandCarry1818 s.z 2 3 window0PostReader1818

source 232bc78a6a13210f633d433210bb8ca1ba6e637b0e7632920ff3010cb272e1ee、
olean eb97c97f0969ac51c2b488334915c644a331f0f73e56195a18aeec8ce86020cd。
Strict 2.065s / 2,628,244 KiB、独立2.838s / 2,322,368 KiB、標準3公理。
九自由変数を供給し、後続の読み出しが必要なラベル2を保持する。この九成分が零なら退役済みラベル0,1も含む先頭3スライスすべてが零。前段 s の存在は band91_initial_three_state1818 で同じ u,h から供給済み。

次の実依存は窓1（実ドナー92、1つの旧ラベル2と2つの新規ラベル3,4、9+22=31入力、数値候補で rank24・次7）。窓1–41の真正 carry 連鎖と4ブロック各終端、最終 conormal 零→GridSpan→最新公式cutは未受理。第一窓受理をBAND91無条件GridSpanとは扱わない。

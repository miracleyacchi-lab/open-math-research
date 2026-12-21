# 固定BANDの消費順序（ソースのみ、結合の新規合格を意味しない）

bandRows の受理済み各区分は同一の `BandCoordinate.Mixed1522.canonU1624` と同一の `donorReduced1522 L H pi eta` を使用する。必要120行を9範囲の `rowLowerChecked1828` にまとめ、run-final.sh の終端 `BandLowerGridComplete1920.lean` へ渡す。全幅の等号を再要求しない。

実消費側の既存型：
```lean
RectangularH3.BandCoordinate.Mixed1522.donor_injective_of_lower_rows1828
    (h : ∀ r, rowLowerChecked1828 r) :
    Function.Injective (donorReduced1522 L H pi eta).mulVec
RectangularH3.BandCoordinate1522.grid_of_lower_rows1828
    (h : ∀ r, RectangularH3.BandCoordinate.Mixed1522.rowLowerChecked1828 r) :
    GridSpan 13 13 95 135
```

全行の無条件証明後は `BandPlateau2342.lean` の4点 rank=135 と既存の `case3a_from_fixed_rank_endpoint` を消費する。P30用合成案は `OfficialFixedBandP302342.lean`。実際の最終合成はその時点の最新公式根からafterHitするので、P30より後の既受理根を巻き戻さない。最終追加importで新しいメモリ失敗がないか厳格・独立で確認する。現在はどの新規出口も未実行。

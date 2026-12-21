Only the original fixed GF5 configuration `D : GF5.Data 4 27 72 77 5 31` is used. "Staged" below does not mean verified.

The arithmetic/symbolic producer chain ends at these four physical fields; their exact statements are from the staged sources (functions over the same D):
- `RectangularH3.Packed5.GF5ShardF42772.check_hHG : ∀ i, D.H i * D.G (D.tag (.inl i)) = 0` (`GF5ShardF42772VHG.lean`).
- `RectangularH3.Packed5.GF5ShardF42772.check_hHS : ∀ i, D.H i * D.Sown i = 1` (`GF5ShardF42772VHS.lean`).
- `RectangularH3.Packed5.GF5ShardF42772.check_hG : ∀ t, D.Q * GF5.arm D.X D.Y t = D.G t` (`GF5ShardF42772VG.lean`).
- `RectangularH3.Packed5.GF5ShardF42772.check_hOwn : ∀ i, GF5.flatCols (D.G (D.tag (.inl i))) (D.Sown i) * D.Bown i = 1` (`GF5ShardF42772VOwn.lean`).

The existing five other fields connect exact literal arithmetic to this same original D. Final staged file `GF5ShardF42772Grid.lean` supplies all nine to `valid : GF5.Valid D`, then uses the frozen `GF5.grid_of_factored5 D valid (by decide)` to prove `exact_grid : GridSpan 4 27 72 (expected 4 27 72)`. Current witness size is 77; no Grid proof or P38 cut is accepted before the actual strict, independent and axiom receipts. The parent owns the P38 integration against P37.

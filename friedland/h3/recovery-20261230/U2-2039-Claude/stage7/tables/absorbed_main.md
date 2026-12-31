## RectangularH3.U2Sector40.log40
module: PivotWidth40
absorbed as: RectangularH3.ClaudeAuto.MD1 / RectangularH3.ClaudeAuto.MG1
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    100 ≤ b →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ^ d + 6 ≤ a → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.window1080
module: Window1080
absorbed as: RectangularH3.ClaudeAuto.MD2 / RectangularH3.ClaudeAuto.MG2
```
∀ {a b c d w v : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      3 ≤ d →
        d < b - a + 2 →
          2 ≤ w →
            1 ≤ v →
              v ≤ a - 3 →
                RectangularH3.deficit a b c % d ≤ v * (RectangularH3.deficit a b c / d) →
                  w * (d + v) ≤ RectangularH3.deficit a b c →
                    3 * (RectangularH3.deficit a b c - b) + w ≤ RectangularH3.deficit a b c →
                      RectangularH3.deficit a b c - b ≤ (w - 1) * (RectangularH3.deficit a b c / d + 1) ∨
                          2 ≤ d - RectangularH3.deficit a b c % d ∧
                            RectangularH3.deficit a b c - b ≤ (w - 1) * (2 * (RectangularH3.deficit a b c / d) + 1) →
                        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.edgeGrid
module: Edge41
absorbed as: RectangularH3.ClaudeAuto.MD3 / RectangularH3.ClaudeAuto.MG3
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.U2Sector40.edge a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.wide_u6_upper_actual_native_record_implies_original_grid1414
module: UpperCanonical193
absorbed as: RectangularH3.ClaudeAuto.MD4 / RectangularH3.ClaudeAuto.MG4
```
∀ (a b c : ℕ),
  25 ≤ a →
    a ≤ 47 →
      400 * a ≤ b →
        2 * (a + b - 2) ≤ c + 5 →
          c ≤ (a - 1) * (b - 1) →
            3 * b < RectangularH3.deficit a b c →
              have r := RectangularH3.expected a b c;
              have L := a + b - 2;
              have E := RectangularH3.deficit a b c;
              have j := ⌈↑E / ↑L + 5 / (↑L - 5)⌉₊;
              have k := j + 2;
              ∀ (mark : Fin k ↪ Fin r),
                (∀
                    (q :
                      MvPolynomial
                        (RectangularH3.PaperPencil.HighRealRows2227 (Fin k) (Fin (a - k)) (Fin (b - k)) ×
                          Fin (a * b - r))
                        ℂ),
                    q ≠ 0 →
                      ∃ dy dx v N,
                        (RectangularH3.SharedSpine.highRadial2135 (RectangularH3.PaperPencil.paperRawX1716 v)
                                (RectangularH3.PaperPencil.paperRawY1716 v)).rank =
                            r ∧
                          Function.Injective N.mulVec ∧
                            N.mulVecLin.range =
                                (RectangularH3.SharedSpine.highRadial2135 (RectangularH3.PaperPencil.paperRawX1716 v)
                                      (RectangularH3.PaperPencil.paperRawY1716 v)).mulVecLin.ker ∧
                              (MvPolynomial.eval fun t =>
                                    ((RectangularH3.PaperPencil.high_real_alias_poly2227 mark dy dx).map
                                          ⇑(MvPolynomial.eval v) *
                                        N)
                                      t.1 t.2)
                                  q ≠
                                0) →
                  RectangularH3.GridSpan a b c r
```

## RectangularH3.AxisGraph.strict_unit_remainder_grid1550
module: UnitRemainderGrid1550
absorbed as: RectangularH3.ClaudeAuto.MD5 / RectangularH3.ClaudeAuto.MG5
```
∀ {a b c m s k : ℕ},
  RectangularH3.Strict a b c →
    3 ≤ k →
      2 ≤ s →
        k + 3 ≤ m →
          s ≤ m →
            k * m + 1 ≤ b →
              RectangularH3.deficit a b c = RectangularH3.L a b + k * s →
                s * (k * m + 1) = RectangularH3.L a b + k * s →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.eleven_and_twelve_true_entire_upper_from_just_the_two_many_endpoint_marked_jets
module: CanonicalU2U3SharedElevenTwelveUpperAfterTheMinimalPureIntegerRectangleDec25
absorbed as: RectangularH3.ClaudeAuto.MD6 / RectangularH3.ClaudeAuto.MG6
```
∀ {a b c : ℕ},
  a = 11 ∧ 246 ≤ b ∨ a = 12 ∧ 138 ≤ b →
    2 * (a + b - 2) ≤ c + 5 →
      c ≤ (a - 1) * (b - 1) →
        3 * b < a * b - RectangularH3.expected a b c →
          RectangularH3.PaperPencil.U3TrueManyEndpointRows1225 10 4 →
            RectangularH3.PaperPencil.U3TrueManyEndpointRows1225 9 5 →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.U1AllOwner.unequal_seam_from_correct_sparse_counts
module: U1ActualRationalSeamFromUniformSparsePairs
absorbed as: RectangularH3.ClaudeAuto.MD7 / RectangularH3.ClaudeAuto.MG7
```
∀ {a b c n t p u : ℕ},
  a ≤ b →
    a + b = c →
      3 * n ≤ a →
        2 ≤ n →
          t = 2 * u + 1 →
            t + 3 ≤ c →
              u < n →
                2 * p < u →
                  a * b + 2 * n = 2 * c * n + 2 * t →
                    c - (t + 1) ≤ (t + 1) * p →
                      p * (2 * u) ≤ c - (t + 1) → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.g9_odd_full_rank_top_grid0615
module: G9FullOddRankTop0615
absorbed as: RectangularH3.ClaudeAuto.MD8 / RectangularH3.ClaudeAuto.MG8
```
∀ {a b c t : ℕ},
  RectangularH3.Strict a b c →
    c = RectangularH3.Backwards107.smallRankHigh0225 a b (RectangularH3.expected a b c) →
      RectangularH3.L a b ≤ c →
        6 ≤ t →
          2 * t + 1 ≤ a →
            RectangularH3.deficit a b c = t * (RectangularH3.L a b - t + 1) →
              (RectangularH3.expected a b c - c) % (t - 1) = 0 →
                (t - 1) * (RectangularH3.L a b - t) % 2 = 1 →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.beyond1085
module: All1085
absorbed as: RectangularH3.ClaudeAuto.MD9 / RectangularH3.ClaudeAuto.MG9
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      RectangularH3.deficit a b c < d * d →
        d * d ≤ 4 * RectangularH3.deficit a b c →
          4 * a < b →
            25000 ≤ b →
              RectangularH3.deficit a b c % d ≤ (a - 2) * (RectangularH3.deficit a b c / d) →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.case3a_two_integer_grid_0941
module: Case3aTwoInteger0941
absorbed as: RectangularH3.ClaudeAuto.MD10 / RectangularH3.ClaudeAuto.MG10
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.sharedSpineCase3aTwoIntegerHit0941 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.slim1085
module: All1085
absorbed as: RectangularH3.ClaudeAuto.MD11 / RectangularH3.ClaudeAuto.MG11
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.U2Sector40.Slim1078 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.native_true_u5u4_full37_arithmetic_grid_dec26
module: OriginalU5U4Full37RealNumericSupplyDec26
absorbed as: RectangularH3.ClaudeAuto.MD12 / RectangularH3.ClaudeAuto.MG12
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.NativeTrueU5U4Full37HighDegreeArithmeticRegionDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.grid_general_first_excess1015
module: GeneralS1Valid1015
absorbed as: RectangularH3.ClaudeAuto.MD13 / RectangularH3.ClaudeAuto.MG13
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    4 ≤ a →
      (a - 1) * (a - 1) < b →
        RectangularH3.deficit a b c = RectangularH3.L a b + 1 →
          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.SmallW.Raw.zone1288
module: PortAA1288
absorbed as: RectangularH3.ClaudeAuto.MD14 / RectangularH3.ClaudeAuto.MG14
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      RectangularH3.SmallW.Layout.Zone55 a b d (RectangularH3.L a b) →
        RectangularH3.SmallW.Raw.need1287 a (min (d + 2 - RectangularH3.L a b) 6) →
          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Gale.u2_original_expected_grid_of_gcd_at_least_three_on_the_large_d_arm
module: U2OriginalGridAtNativeCriticalRankOnEveryReducedWidth1225
absorbed as: RectangularH3.ClaudeAuto.MD15 / RectangularH3.ClaudeAuto.MG15
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    0 < d →
      b - a + 2 ≤ d →
        d + 2 ≤ b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            3 ≤ (RectangularH3.deficit a b c).gcd d → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.six_exact_owners_at_same_rank_force_grid_also_across_both_denser_palettes
module: CanonicalU3NineTwelveNativeSlice21225
absorbed as: RectangularH3.ClaudeAuto.MD16 / RectangularH3.ClaudeAuto.MG16
```
∀ {a b c : ℕ},
  9 ≤ a →
    3 * a ≤ b →
      2 * (a + b - 2) ≤ c + 5 →
        c ≤ (a - 1) * (b - 1) →
          3 * b < a * b - RectangularH3.expected a b c →
            a * b - RectangularH3.expected a b c + 12 ≤ 4 * (a + b - 2) →
              c + (a * b - RectangularH3.expected a b c) + 30 ≤ 6 * (a + b - 2) →
                c + (a * b - RectangularH3.expected a b c) + 3 * (a + 3) ≤ RectangularH3.expected a b c →
                  ∀ (mark : Fin 6 ↪ Fin (RectangularH3.expected a b c)),
                    RectangularH3.PaperPencil.Paper721ActualWholeAliasedBank1753 a b (RectangularH3.expected a b c)
                        (Fin (RectangularH3.expected a b c - c)) (Fin 6) (Fin (a - 6)) (Fin (b - 6)) mark →
                      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.grid_of_reduced_leaf_inputs0013
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD17 / RectangularH3.ClaudeAuto.MG17
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ}, RectangularH3.Strict a b c → Q a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.u2_all_intrinsic_native_widths_include_the_zero_anchor_boundary
module: U2AllIntrinsicPhysicalWidthsUpToTheZeroAnchorBoundary1225
absorbed as: RectangularH3.ClaudeAuto.MD18 / RectangularH3.ClaudeAuto.MG18
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.YearEnd.U2PaidLargeDIncludingZeroAnchors1225 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.oneRow
module: PivotPeriod40
absorbed as: RectangularH3.ClaudeAuto.MD19 / RectangularH3.ClaudeAuto.MG19
```
∀ {a b c d p : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ d →
          d + 2 ≤ b →
            p ≤ b →
              p * d ≤ RectangularH3.deficit a b c →
                RectangularH3.expected a b c ≤ p * (RectangularH3.expected a b c - c) →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.grid_general_first_excess_short1015
module: GeneralS1ShortValid1015
absorbed as: RectangularH3.ClaudeAuto.MD20 / RectangularH3.ClaudeAuto.MG20
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + 1 →
        c ≤ RectangularH3.expected a b c →
          RectangularH3.expected a b c ≤ (RectangularH3.expected a b c - c) * (b + 3) →
            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.period42
module: Slot42
absorbed as: RectangularH3.ClaudeAuto.MD21 / RectangularH3.ClaudeAuto.MG21
```
∀ {a b c d q p : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ d →
          RectangularH3.deficit a b c ≤ 2 * b →
            0 < q →
              p ≤ b →
                d * p ≤ q * RectangularH3.deficit a b c →
                  RectangularH3.deficit a b c % d ≤ (a - 3) * (RectangularH3.deficit a b c / d) →
                    q * (RectangularH3.deficit a b c / d) ≤ p →
                      q * RectangularH3.expected a b c ≤ p * (RectangularH3.expected a b c - c) →
                        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.real_six_owner_grid_across_the_upper_seam_from_only_two_native_products
module: CanonicalU3NineTwelveNativeSlice11225
absorbed as: RectangularH3.ClaudeAuto.MD22 / RectangularH3.ClaudeAuto.MG22
```
∀ {a b c : ℕ},
  9 ≤ a →
    3 * a ≤ b →
      a + b - 2 ≤ c →
        5 * (a + b - 2) ≤ 2 * (a * b - RectangularH3.expected a b c) →
          c ≤ (a - 1) * (b - 1) →
            3 * b < a * b - RectangularH3.expected a b c →
              a * b - RectangularH3.expected a b c + 12 ≤ 4 * (a + b - 2) →
                (a + b - 2) ^ 2 ≤ (c - (a + b - 2)) * (a * b - RectangularH3.expected a b c - (a + b - 2)) →
                  (a + b - 2) ^ 2 ≤ (c - (a + b - 2)) * (5 * (a + b - 2) - (a * b - RectangularH3.expected a b c)) →
                    c + (a * b - RectangularH3.expected a b c) + 30 ≤ 6 * (a + b - 2) →
                      c + (a * b - RectangularH3.expected a b c) + 3 * (a + 3) ≤ RectangularH3.expected a b c →
                        ∀ (mark : Fin 6 ↪ Fin (RectangularH3.expected a b c)),
                          RectangularH3.PaperPencil.Paper721ActualWholeAliasedBank1753 a b
                              (RectangularH3.expected a b c) (Fin (RectangularH3.expected a b c - c)) (Fin 6)
                              (Fin (a - 6)) (Fin (b - 6)) mark →
                            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.an_actual_six_owner_bank_excludes_every_mixed_stall_on_the_native_exact_density_three_to_four_locus
module: CanonicalThirdRealElevenAndTwelveNativeLowerPencilsAfterSharedUpperDec25
absorbed as: RectangularH3.ClaudeAuto.MD23 / RectangularH3.ClaudeAuto.MG23
```
∀ {a b c : ℕ},
  9 ≤ a →
    3 * a ≤ b →
      a + b - 2 ≤ c →
        3 * (a + b - 2) ≤ a * b - RectangularH3.expected a b c →
          (a + b - 2) * (a + b - 2) ≤ (c - (a + b - 2)) * (5 * (a + b - 2) - (a * b - RectangularH3.expected a b c)) →
            c ≤ (a - 1) * (b - 1) →
              3 * b < a * b - RectangularH3.expected a b c →
                a * b - RectangularH3.expected a b c + 12 ≤ 4 * (a + b - 2) →
                  c + (a * b - RectangularH3.expected a b c) + 30 ≤ 6 * (a + b - 2) →
                    c + (a * b - RectangularH3.expected a b c) + 3 * (a + 3) ≤ RectangularH3.expected a b c →
                      ∀ (mark : Fin 6 ↪ Fin (RectangularH3.expected a b c)),
                        RectangularH3.PaperPencil.Paper721ActualWholeAliasedBank1753 a b (RectangularH3.expected a b c)
                            (Fin (RectangularH3.expected a b c - c)) (Fin 6) (Fin (a - 6)) (Fin (b - 6)) mark →
                          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.flex1059
module: Flex1059
absorbed as: RectangularH3.ClaudeAuto.MD24 / RectangularH3.ClaudeAuto.MG24
```
∀ {a b c d E p q k : ℕ},
  RectangularH3.U2Sector40.Model1048 a b (RectangularH3.expected a b c) d E →
    RectangularH3.Strict a b c →
      5 ≤ a →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          RectangularH3.deficit a b c = E →
            5 ≤ d →
              2 ≤ k →
                0 < q →
                  k * q < d →
                    q * E = p * d + 1 ∨ p * d = q * E + 1 →
                      E - b ≤ (k - 1) * p →
                        k * (d + (a - 3)) ≤ E →
                          k ≤ p →
                            k ≤ E - k * p →
                              (p * d = q * E + 1 → k ≤ a - 3) →
                                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_below_three15_2333
module: BelowThree15ValidSplit0225
absorbed as: RectangularH3.ClaudeAuto.MD25 / RectangularH3.ClaudeAuto.MG25
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.belowThree15Hit2333 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.squareBase42
module: Square42
absorbed as: RectangularH3.ClaudeAuto.MD26 / RectangularH3.ClaudeAuto.MG26
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        a * a ≤ d →
          d * (d - 1) ≤ RectangularH3.deficit a b c →
            RectangularH3.deficit a b c ≤ d * (a - 2 + d) → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.case3a_low_integer_grid_0925
module: Case3aLowInteger0925
absorbed as: RectangularH3.ClaudeAuto.MD27 / RectangularH3.ClaudeAuto.MG27
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.sharedSpineCase3aLowIntegerHit0925 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Gale.u2_paper_six_seventynine_for_every_true_positive_residue_on_its_original_unrounded_budgets_is_the_unconditional_original_critical_grid_dec26
module: CanonicalU2EveryTruePositiveResidue679ExactCriticalGridSelectedDec26
absorbed as: RectangularH3.ClaudeAuto.MD28 / RectangularH3.ClaudeAuto.MG28
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    2 ≤ d →
      d + 2 ≤ b →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          0 < RectangularH3.deficit a b c % d →
            RectangularH3.deficit a b c % d ≤ min (a - 3) (b - d - 1) →
              (have E := RectangularH3.deficit a b c;
                have s := E % d;
                have g := d.gcd s;
                E / d - 1 + d / g + s / g ≤ b) →
                (have E := RectangularH3.deficit a b c;
                  have s := E % d;
                  have g := d.gcd s;
                  (E / g + if s / g = 1 then d.choose s else (2 * d).choose s) - 1 ≤ RectangularH3.expected a b c) →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_dvd
module: AxisGraphRemainder
absorbed as: RectangularH3.ClaudeAuto.MD29 / RectangularH3.ClaudeAuto.MG29
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    3 ≤ d →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        d < RectangularH3.L a b → d ∣ RectangularH3.L a b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.wholeSquare1057
module: High1057Plus
absorbed as: RectangularH3.ClaudeAuto.MD30 / RectangularH3.ClaudeAuto.MG30
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ d →
          d * d ≤ RectangularH3.deficit a b c →
            RectangularH3.L a b + 5 ≤ c →
              RectangularH3.Backwards107.CurrentP71.hard a b c (RectangularH3.expected a b c) →
                (d = 3 → b = 8 → a ≠ 5 ∧ a ≠ 8) → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.divisor1059
module: Flex1059
absorbed as: RectangularH3.ClaudeAuto.MD31 / RectangularH3.ClaudeAuto.MG31
```
∀ {a b c d E : ℕ},
  RectangularH3.U2Sector40.Model1048 a b (RectangularH3.expected a b c) d E →
    RectangularH3.Strict a b c →
      5 ≤ a →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          RectangularH3.deficit a b c = E →
            2 ≤ d → E ≤ 2 * b → d.gcd E ≠ 1 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_third_g9_even_wide_p37_1300
module: ThirdG9EvenWideValidP371300
absorbed as: RectangularH3.ClaudeAuto.MD32 / RectangularH3.ClaudeAuto.MG32
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.thirdG9EvenWideHitP371300 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_third_g9_mixed1702
module: ThirdG9MixedValid1702
absorbed as: RectangularH3.ClaudeAuto.MD33 / RectangularH3.ClaudeAuto.MG33
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.thirdG9MixedHit1702 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_six_short_one_tail2009
module: SixOneTailLeaf2009
absorbed as: RectangularH3.ClaudeAuto.MD34 / RectangularH3.ClaudeAuto.MG34
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.sixShortOneTailHit2009 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.small_deficit_grid_from_unchanged_rank_top0143
module: SmallDeficitPlateau0143
absorbed as: RectangularH3.ClaudeAuto.MD35 / RectangularH3.ClaudeAuto.MG35
```
∀ {a b c r : ℕ},
  RectangularH3.Strict a b c →
    0 < r →
      r < a * b →
        RectangularH3.expected a b c = r →
          RectangularH3.SpanAt a b (min (RectangularH3.Upper a b - 1) (r * RectangularH3.L a b / (a * b - r))) →
            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.covered1086
module: Large1086
absorbed as: RectangularH3.ClaudeAuto.MD36 / RectangularH3.ClaudeAuto.MG36
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      RectangularH3.deficit a b c < d * d →
        4 * a < b →
          25000 ≤ b →
            RectangularH3.U2Sector40.bounds1086 a d (RectangularH3.deficit a b c) →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.period1029
module: Pair1029
absorbed as: RectangularH3.ClaudeAuto.MD37 / RectangularH3.ClaudeAuto.MG37
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        5 ≤ d →
          d < b - a + 2 →
            RectangularH3.deficit a b c - b ≤ 2 * (RectangularH3.deficit a b c / d) →
              2 ≤ RectangularH3.deficit a b c % d →
                2 ≤ d - RectangularH3.deficit a b c % d →
                  d.gcd (RectangularH3.deficit a b c) = 1 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ReducedLeafInputs0013.outer
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD38 / RectangularH3.ClaudeAuto.MG38
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        Q a b c →
          RectangularH3.L a b + 5 ≤ c →
            3 * b < RectangularH3.deficit a b c →
              25 ≤ a → a ≤ 47 → 400 * a ≤ b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.borderGrid1056
module: High1056
absorbed as: RectangularH3.ClaudeAuto.MD39 / RectangularH3.ClaudeAuto.MG39
```
∀ {a b c d k t z : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        1 ≤ t →
          k * 2 ≤ k * t →
            d = RectangularH3.deficit a b c % d + t →
              RectangularH3.deficit a b c % d = k * t + (z + 1) →
                2 * b ≤ RectangularH3.deficit a b c →
                  d + 3 ≤ b →
                    RectangularH3.deficit a b c % d < RectangularH3.deficit a b c / d →
                      k + (t + z) ≤ RectangularH3.deficit a b c / d →
                        z + 1 ≤ b - 1 - d →
                          (k + 2) * (RectangularH3.deficit a b c / d) + k + 1 ≤ b →
                            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.paper_all_eleven_and_twelve_upper_widths_in_the_two_genuine_sectors_have_unconditional_gridspan
module: CanonicalU3FourAxesPhysicalSupply1225
absorbed as: RectangularH3.ClaudeAuto.MD40 / RectangularH3.ClaudeAuto.MG40
```
∀ {a b c : ℕ},
  11 ≤ a →
    a ≤ 12 →
      198 ≤ b →
        2 * (a + b - 2) ≤ c + 5 →
          c ≤ (a - 1) * (b - 1) →
            3 * b < a * b - RectangularH3.expected a b c →
              2 * (a * b - RectangularH3.expected a b c) ≤ 7 * (b - 6) →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_two_slot_period2135
module: BalancedSlotGrid2135
absorbed as: RectangularH3.ClaudeAuto.MD41 / RectangularH3.ClaudeAuto.MG41
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.twoSlotPeriodHit2135 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_seven_one_all_widths2227
module: SevenOneAllWidths2227
absorbed as: RectangularH3.ClaudeAuto.MD42 / RectangularH3.ClaudeAuto.MG42
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.sevenOneAllWidthsHit2227 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Four.odd_shared_large_grid_1000
module: OddSecondActual1000
absorbed as: RectangularH3.ClaudeAuto.MD43 / RectangularH3.ClaudeAuto.MG43
```
∀ {a b c m : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + 2 →
        a + b = 2 * m + 1 → 9 ≤ m → m + 2 ≤ b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.low40
module: PivotSmall40
absorbed as: RectangularH3.ClaudeAuto.MD44 / RectangularH3.ClaudeAuto.MG44
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c ≤ RectangularH3.L a b + 1 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.u6SkewGrid193
module: SkewGrid193
absorbed as: RectangularH3.ClaudeAuto.MD45 / RectangularH3.ClaudeAuto.MG45
```
∀ {a b c : ℕ},
  25 ≤ a →
    400 * a ≤ b →
      RectangularH3.L a b + 5 ≤ c →
        c + 6 ≤ 2 * RectangularH3.L a b →
          37 * b < 100 * (c - RectangularH3.L a b) →
            3 * b < RectangularH3.deficit a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.grid_general_first_excess_all1059
module: FirstDeficitFullCapacity1059
absorbed as: RectangularH3.ClaudeAuto.MD46 / RectangularH3.ClaudeAuto.MG46
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + 1 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_grid
module: AxisGraphCoverage
absorbed as: RectangularH3.ClaudeAuto.MD47 / RectangularH3.ClaudeAuto.MG47
```
∀ {a b c d q : ℕ},
  RectangularH3.Strict a b c →
    3 ≤ d →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ q →
          d * q ≤ RectangularH3.L a b →
            c ≤ (RectangularH3.expected a b c - c) * q → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_hybrid_row_period_grid2135
module: HybridRowPeriod2135
absorbed as: RectangularH3.ClaudeAuto.MD48 / RectangularH3.ClaudeAuto.MG48
```
∀ {a b c d q s k T U : ℕ},
  RectangularH3.Strict a b c →
    3 ≤ d →
      d + 1 ≤ b →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          q * k + s + c = RectangularH3.expected a b c →
            RectangularH3.expected a b c ≤ q * T + s * U →
              3 ≤ U →
                d * (U - 1) ≤ RectangularH3.L a b →
                  RectangularH3.AxisGraph.twoSlotClassGate2135 a b d T k →
                    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ReducedLeafInputs0013.centered
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD49 / RectangularH3.ClaudeAuto.MG49
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        Q a b c →
          RectangularH3.L a b + 5 ≤ c →
            3 * b < RectangularH3.deficit a b c →
              25 ≤ a →
                a ≤ 47 →
                  b < 4 * a →
                    c + 6 ≤ 2 * RectangularH3.L a b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ThirdV.ofSpecial714
module: ThirdVClose
absorbed as: RectangularH3.ClaudeAuto.MD50 / RectangularH3.ClaudeAuto.MG50
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      0 < d →
        d ≤ RectangularH3.L a b →
          2 * RectangularH3.deficit a b c ≤ RectangularH3.expected a b c →
            RectangularH3.ThirdV.Special714 a b (RectangularH3.expected a b c) (RectangularH3.expected a b c - c)
                (RectangularH3.ThirdV.K715 (RectangularH3.deficit a b c) (RectangularH3.expected a b c) d
                  (RectangularH3.L a b))
                (RectangularH3.L a b) (RectangularH3.deficit a b c) →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.flex1079
module: TrimPair1079
absorbed as: RectangularH3.ClaudeAuto.MD51 / RectangularH3.ClaudeAuto.MG51
```
∀ {a b c d E p q k m extra : ℕ},
  1 ≤ extra →
    RectangularH3.U2Sector40.Model1079 a b (RectangularH3.expected a b c) d E extra →
      RectangularH3.U2Sector40.Model1063 a b (RectangularH3.expected a b c) d E 1 →
        RectangularH3.Strict a b c →
          4 ≤ a →
            RectangularH3.deficit a b c = RectangularH3.L a b + d →
              RectangularH3.deficit a b c = E →
                3 ≤ d →
                  2 ≤ k →
                    0 < q →
                      k * q < d →
                        q * E = p * d + 1 ∨ p * d = q * E + 1 →
                          E - b ≤ (k - 1) * p →
                            k * (d + extra) ≤ E →
                              k ≤ p →
                                k ≤ E - k * p →
                                  E ≤ m * (d + extra) →
                                    m * d + k ≤ E → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.grid_deficit_multiple0258
module: SmallDeficitMatching0258
absorbed as: RectangularH3.ClaudeAuto.MD52 / RectangularH3.ClaudeAuto.MG52
```
∀ {a b c t : ℕ},
  RectangularH3.Strict a b c →
    2 * t ≤ a →
      2 * t ≤ b →
        RectangularH3.deficit a b c = t * RectangularH3.L a b →
          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.u2_any_actual_bounded_two_face_small_width_supplies_the_native_grid
module: U2BothActualOwnerChartsPayTheCriticalGridAtEveryRealIntegralWidthInTheirDistinctDomainsDec25
absorbed as: RectangularH3.ClaudeAuto.MD53 / RectangularH3.ClaudeAuto.MG53
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.YearEnd.U2SmallTwoFacePaid1225 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.polyGrid47
module: PolyRoot47
absorbed as: RectangularH3.ClaudeAuto.MD54 / RectangularH3.ClaudeAuto.MG54
```
∀ {a b c d p : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        0 < RectangularH3.deficit a b c % d →
          d = RectangularH3.deficit a b c % d + p * (RectangularH3.deficit a b c % d) + 1 →
            d < b - a + 2 →
              RectangularH3.deficit a b c % d < RectangularH3.deficit a b c / d →
                (p + 2) * (RectangularH3.deficit a b c / d) + 1 ≤ b →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_partial_remainder_grid2101
module: PartialRemainderGrid2101
absorbed as: RectangularH3.ClaudeAuto.MD55 / RectangularH3.ClaudeAuto.MG55
```
∀ {a b c m s k p : ℕ},
  RectangularH3.Strict a b c →
    3 ≤ k →
      2 ≤ s →
        2 ≤ p →
          p < k →
            k + p + 2 ≤ m →
              p * s ≤ m →
                k * m + p ≤ b →
                  RectangularH3.deficit a b c = RectangularH3.L a b + k * s →
                    s * (k * m + p) = RectangularH3.L a b + k * s →
                      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_grid_multi_colour_period1338
module: AxisGraphGalePeriod1338
absorbed as: RectangularH3.ClaudeAuto.MD56 / RectangularH3.ClaudeAuto.MG56
```
∀ {a b c d q : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      d + 1 ≤ b →
        ∀ (w k : Fin q → ℕ),
          ∑ t, w t = RectangularH3.expected a b c →
            ∑ t, k t + c = RectangularH3.expected a b c →
              (∀ (t : Fin q), w t ≤ b ∧ RectangularH3.AxisGraph.MultiColourBudget1338 a b d (w t) (k t)) →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.all_even_from_six_original_grid
module: U1AllEvenOutsideFourAppliedToStrongest
absorbed as: RectangularH3.ClaudeAuto.MD57 / RectangularH3.ClaudeAuto.MG57
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.ActualEvenFromSix a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_odd_two_row_slack_grid1550
module: OddTwoRowSlackGrid1550
absorbed as: RectangularH3.ClaudeAuto.MD58 / RectangularH3.ClaudeAuto.MG58
```
∀ {a b c m s : ℕ},
  RectangularH3.Strict a b c →
    s ≤ m →
      2 ≤ s →
        5 ≤ m →
          2 * m + 2 ≤ b →
            RectangularH3.deficit a b c = RectangularH3.L a b + (2 * s + 1) →
              (2 * s + 1) * m + s + 1 ≤ RectangularH3.L a b + (2 * s + 1) →
                2 * RectangularH3.expected a b c ≤ (2 * m + 1) * (RectangularH3.expected a b c - c) →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Reduction980.unbounded736
module: V24Tail1143
absorbed as: RectangularH3.ClaudeAuto.MD59 / RectangularH3.ClaudeAuto.MG59
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    12 ≤ a →
      25000 ≤ b →
        RectangularH3.Reduction980.zone736 a b (RectangularH3.deficit a b c) (RectangularH3.L a b) →
          RectangularH3.Reduction980.realize714 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.squareWide1057
module: High1057Plus
absorbed as: RectangularH3.ClaudeAuto.MD60 / RectangularH3.ClaudeAuto.MG60
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        5 ≤ d → d * d ≤ RectangularH3.deficit a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ThirdV.narrow1239
module: Conclude1239
absorbed as: RectangularH3.ClaudeAuto.MD61 / RectangularH3.ClaudeAuto.MG61
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      a ≤ 11 →
        900 ≤ b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            RectangularH3.L a b + 2 * d < d * d →
              a ≤ 6 ∧ 6 * d ≤ b ∨ 7 ≤ a ∧ 25 * d ≤ 8 * b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.smallSquare1057
module: High1057Plus
absorbed as: RectangularH3.ClaudeAuto.MD62 / RectangularH3.ClaudeAuto.MG62
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ d →
          d ≤ 4 →
            d * d ≤ RectangularH3.deficit a b c →
              RectangularH3.L a b + 5 ≤ c →
                RectangularH3.Backwards107.CurrentP71.hard a b c (RectangularH3.expected a b c) →
                  (d = 3 → b = 8 → a ≠ 5 ∧ a ≠ 8) → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ThirdV.ofSpecial736
module: ThirdVClose
absorbed as: RectangularH3.ClaudeAuto.MD63 / RectangularH3.ClaudeAuto.MG63
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    12 ≤ a →
      900 ≤ b →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          (a - 8) * (a - 8) < RectangularH3.L a b →
            RectangularH3.L a b + 2 * d < d * d →
              3 * d ≤ RectangularH3.L a b →
                25 * d ≤ 8 * b →
                  (RectangularH3.ThirdV.Corr715 a b (RectangularH3.deficit a b c) (RectangularH3.expected a b c) d
                        (RectangularH3.L a b) →
                      RectangularH3.ThirdV.Special714 a b (RectangularH3.expected a b c)
                        (RectangularH3.expected a b c - c)
                        (RectangularH3.ThirdV.K715 (RectangularH3.deficit a b c) (RectangularH3.expected a b c) d
                          (RectangularH3.L a b))
                        (RectangularH3.L a b) (RectangularH3.deficit a b c)) →
                    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.u2_a_purely_integer_all_pivot_and_endpoint_chart_always_supplies_the_unconditional_native_critical_grid
module: CanonicalU2MinimalActualNativeIntegerRectangleBeforeSharedThirdUpperDec25
absorbed as: RectangularH3.ClaudeAuto.MD64 / RectangularH3.ClaudeAuto.MG64
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    0 < d →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        d + 2 ≤ RectangularH3.L a b →
          RectangularH3.PaperPencil.U2GenuineAllPivotIntegerChartDec25 a b c d →
            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.mid1093
module: Mid1093
absorbed as: RectangularH3.ClaudeAuto.MD65 / RectangularH3.ClaudeAuto.MG65
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      4 * (RectangularH3.deficit a b c / d) + 1 ≤ d →
        3 ≤ RectangularH3.deficit a b c / d →
          RectangularH3.deficit a b c % d ≤ (a - 2) * (RectangularH3.deficit a b c / d) →
            (have m := RectangularH3.deficit a b c / d;
              have s := RectangularH3.deficit a b c % d;
              8 ≤ m ∧ a ≤ m + 4 ∧ s ≤ (m - 3) * m ∨ m ≤ 7 ∧ a ≤ 11 ∧ 2500 ≤ d ∧ s < (m - 2) * m) →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_eight_short_five_all2135
module: WidthEightFiveAll2135
absorbed as: RectangularH3.ClaudeAuto.MD66 / RectangularH3.ClaudeAuto.MG66
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.eightShortFiveAllHit2135 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.U1AllOwner.original_grid_of_exact_sparse_seam_test
module: U1ExactSeamSparseDecisionWithoutSearchingScales
absorbed as: RectangularH3.ClaudeAuto.MD67 / RectangularH3.ClaudeAuto.MG67
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.U1AllOwner.exactSparseSeamTest a b c = true →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.true_five_by_six_remainder_axes_put_the_actual_physical_grid_at_the_official_rank_without_a_strict_reordering_Dec26
module: TheTwoOtherGenuineModuloThreeAxisClassesPayAnActualPhysicalGridAtTheOriginalTopRankInEveryOrderDec26R3
absorbed as: RectangularH3.ClaudeAuto.MD68 / RectangularH3.ClaudeAuto.MG68
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.OriginalTwoExtraAxisResiduesOfTheFiveOverThreeRankEndDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.star1104
module: StarGrid1104
absorbed as: RectangularH3.ClaudeAuto.MD69 / RectangularH3.ClaudeAuto.MG69
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        4 * (a - 2) ≤ RectangularH3.deficit a b c / d →
          (a - 2) * (RectangularH3.deficit a b c / d) < RectangularH3.deficit a b c % d →
            RectangularH3.deficit a b c % d ≤ 2 * (a - 3) * (RectangularH3.deficit a b c / d) →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.oneWidth1033
module: Unify1033
absorbed as: RectangularH3.ClaudeAuto.MD70 / RectangularH3.ClaudeAuto.MG70
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        5 ≤ d →
          RectangularH3.deficit a b c - b ≤ RectangularH3.deficit a b c / d →
            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_third_g9_odd_wide_no_min1521
module: ThirdG9OddWideMinRoster1521
absorbed as: RectangularH3.ClaudeAuto.MD71 / RectangularH3.ClaudeAuto.MG71
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.thirdG9OddWideHitNoMin1521 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_seven_short_one_even2101
module: WidthSevenOneEven2101
absorbed as: RectangularH3.ClaudeAuto.MD72 / RectangularH3.ClaudeAuto.MG72
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.sevenShortOneEvenHit2101 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.squareEnd43
module: SquareEnd43
absorbed as: RectangularH3.ClaudeAuto.MD73 / RectangularH3.ClaudeAuto.MG73
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        a * a ≤ d →
          d * (d - 1) ≤ RectangularH3.deficit a b c →
            ¬RectangularH3.U2Sector40.squareLeft43 a b c d → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Gale.odd_grid_of_local
module: OddSecondTarget1000
absorbed as: RectangularH3.ClaudeAuto.MD74 / RectangularH3.ClaudeAuto.MG74
```
∀ {a b c m : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + 2 →
      a + b = 2 * m + 1 →
        (∀ (e : RectangularH3.Gale.Paired m ↪ Fin (RectangularH3.expected a b c)),
            ∃ x y, RectangularH3.Gale.GaleDirect (⇑e) (RectangularH3.Gale.pairCharge m) x y) →
          (∀ (e : RectangularH3.Gale.Single m ↪ Fin (RectangularH3.expected a b c)),
              ∃ x y, RectangularH3.Gale.GaleDirect (⇑e) (RectangularH3.Gale.singleCharge m) x y) →
            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.coveredGrid42
module: WaveRoot42
absorbed as: RectangularH3.ClaudeAuto.MD75 / RectangularH3.ClaudeAuto.MG75
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.U2Sector40.covered42 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_even_two_row_slack_grid1520
module: EvenTwoRowSlackGrid1520
absorbed as: RectangularH3.ClaudeAuto.MD76 / RectangularH3.ClaudeAuto.MG76
```
∀ {a b c m s : ℕ},
  RectangularH3.Strict a b c →
    s ≤ m →
      2 ≤ s →
        5 ≤ m →
          2 * m + 1 ≤ b →
            RectangularH3.deficit a b c = RectangularH3.L a b + 2 * s →
              s * (2 * m + 1) ≤ RectangularH3.L a b + 2 * s →
                2 * RectangularH3.expected a b c ≤ (2 * m + 1) * (RectangularH3.expected a b c - c) →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.cluster1060
module: Interval1060
absorbed as: RectangularH3.ClaudeAuto.MD77 / RectangularH3.ClaudeAuto.MG77
```
∀ {a b c d u : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        5 ≤ d →
          d < b - a + 2 →
            2 ≤ u →
              u ≤ a - 3 →
                2 ≤ d - RectangularH3.deficit a b c % d →
                  RectangularH3.deficit a b c % d ≤ (a - 2) * (RectangularH3.deficit a b c / d) →
                    u * (d + (a - 3)) ≤ RectangularH3.deficit a b c →
                      3 * (RectangularH3.deficit a b c - b) + u ≤ RectangularH3.deficit a b c →
                        RectangularH3.deficit a b c - b ≤ (u - 1) * (2 * (RectangularH3.deficit a b c / d)) →
                          u ≤ RectangularH3.deficit a b c % d →
                            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Gale.u2_the_genuine_single_shared_positive_free_tail_clipped_sector_also_reaches_the_critical_grid_from_the_same_true_integer_budgets
module: CanonicalS1TrueFourAxisPositiveTailAndFullPaper679Dec26Part2
absorbed as: RectangularH3.ClaudeAuto.MD78 / RectangularH3.ClaudeAuto.MG78
```
∀ {a b c d p : ℕ},
  RectangularH3.Strict a b c →
    0 < d →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        RectangularH3.deficit a b c = p * d + (d + 1) →
          b + 2 ≤ a + d →
            d + 2 ≤ b →
              p + d + 1 ≤ b →
                (d - 1) * (p + 1) + (p + 1 + d - 1) ≤ RectangularH3.expected a b c - 1 →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Gale.u2_small_d_native_expected_at_the_minimal_true_colour_count
module: U2FullAndNativeShortRemainderGroupsUnderOneSmallDefectCostGiveTheActualCriticalGridDec25
absorbed as: RectangularH3.ClaudeAuto.MD79 / RectangularH3.ClaudeAuto.MG79
```
∀ {a b c d P Q : ℕ},
  RectangularH3.Strict a b c →
    0 < d →
      4 ≤ d + (a - 3) + 1 →
        d < b - a + 2 →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            0 < Q →
              c ≤ RectangularH3.expected a b c →
                RectangularH3.Gale.M2PaperSlot6592135 a b (d + (a - 3)) (RectangularH3.deficit a b c) d Q P →
                  Q * RectangularH3.expected a b c ≤ P * (RectangularH3.expected a b c - c) →
                    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.highSquare1057
module: High1057
absorbed as: RectangularH3.ClaudeAuto.MD80 / RectangularH3.ClaudeAuto.MG80
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      5 ≤ d →
        2 * b ≤ RectangularH3.deficit a b c →
          d * d ≤ RectangularH3.deficit a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.gridMinus1079
module: TrimPair1079
absorbed as: RectangularH3.ClaudeAuto.MD81 / RectangularH3.ClaudeAuto.MG81
```
∀ {a b c d extra E m z p q P Q x y : ℕ},
  RectangularH3.U2Sector40.ReceiverClaim1071 →
    1 ≤ extra →
      RectangularH3.U2Sector40.Model1079 a b (RectangularH3.expected a b c) d E extra →
        RectangularH3.Strict a b c →
          4 ≤ a →
            E = RectangularH3.L a b + d →
              RectangularH3.deficit a b c = E →
                p + P ≤ b →
                  2 ≤ p →
                    0 < q →
                      0 < P →
                        0 < Q →
                          0 < 1 →
                            1 < d →
                              E ≤ m * (d + extra) →
                                m * d + (z + 1) ≤ E →
                                  p * d = q * E + 1 →
                                    Q * E = P * d + (z + 1) →
                                      (1 + z) * (d + extra) ≤ E →
                                        1 + z ≤ p →
                                          0 < x →
                                            0 < y →
                                              x * 1 ≤ y * (z + 1) →
                                                RectangularH3.expected a b c = x * p + y * P →
                                                  RectangularH3.expected a b c - c = x * q + y * Q →
                                                    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.long1091
module: Long1091
absorbed as: RectangularH3.ClaudeAuto.MD82 / RectangularH3.ClaudeAuto.MG82
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      4 * a + 1 ≤ d →
        2 * a ≤ RectangularH3.deficit a b c / d →
          RectangularH3.deficit a b c % d ≤ (a - 2) * (RectangularH3.deficit a b c / d) →
            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.u2_literal_original_receiver_679_grid_dec26
module: U2BothPreciseOriginalSecond199ConjunctsAfterTheFullyNumericalUnroundedV24SixSeventyNineAtTheUnchangedRootGcdAndTwoChartScopeDec26R1
absorbed as: RectangularH3.ClaudeAuto.MD83 / RectangularH3.ClaudeAuto.MG83
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.YearEnd.U2FullyPaidLiteralOriginalReceiver679Dec26 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.u5_exact_118b_native_grid_dec26
module: U5Original118bPureSharpScopeAndAllSixRealAxisSupplyDec26
absorbed as: RectangularH3.ClaudeAuto.MD84 / RectangularH3.ClaudeAuto.MG84
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.U5Original118bArithmeticSmallDegreeScopeDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.band1047
module: Band1047
absorbed as: RectangularH3.ClaudeAuto.MD85 / RectangularH3.ClaudeAuto.MG85
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    6 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 * a ≤ RectangularH3.deficit a b c / d →
          RectangularH3.deficit a b c / d ≤ d →
            RectangularH3.deficit a b c - b ≤ (a - 4) * (RectangularH3.deficit a b c / d) →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ReducedLeafInputs0013.smallLower
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD86 / RectangularH3.ClaudeAuto.MG86
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        Q a b c →
          RectangularH3.L a b + 5 ≤ c →
            3 * b < RectangularH3.deficit a b c →
              13 ≤ a →
                a ≤ 24 →
                  b ≤ 64 → c + 6 ≤ 2 * RectangularH3.L a b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.third_original_critical_grid_for_the_entire_nine_tail_twelve_flank_or_lower_cones_dec25
module: CanonicalU3NineFrom85TwelveAfter91AndBothLowerNativeDec25
absorbed as: RectangularH3.ClaudeAuto.MD87 / RectangularH3.ClaudeAuto.MG87
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    3 * b < RectangularH3.deficit a b c →
      RectangularH3.Backwards107.YearEnd.ThirdExactNativeLowerAndNineTwelveUpperDec25 a b c →
        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.actual_packed_independent_native_grade_cash_pays_the_original_grid_without_any_extraneous_ordering
module: U1OriginalTwoStockDonorPaymentsCanMergeAllTicketsOfOnePayerForUnboundedFanAndRealGridDec26V2
absorbed as: RectangularH3.ClaudeAuto.MD88 / RectangularH3.ClaudeAuto.MG88
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.ActualPhysicallyPackedIndependentNativeStockCashDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.fullSquare1058
module: High1058
absorbed as: RectangularH3.ClaudeAuto.MD89 / RectangularH3.ClaudeAuto.MG89
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ d →
          d * d ≤ RectangularH3.deficit a b c →
            RectangularH3.L a b + 5 ≤ c →
              RectangularH3.Backwards107.CurrentP71.hard a b c (RectangularH3.expected a b c) →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_residue_remainder_grid1716
module: ResidueRemainderGrid1716
absorbed as: RectangularH3.ClaudeAuto.MD90 / RectangularH3.ClaudeAuto.MG90
```
∀ {a b c m s k p : ℕ},
  RectangularH3.Strict a b c →
    3 ≤ k →
      2 ≤ s →
        2 ≤ p →
          p < k →
            k + p + 2 ≤ m →
              p * s ≤ m →
                k * m + p ≤ b →
                  RectangularH3.deficit a b c = RectangularH3.L a b + k * s →
                    s * (k * m + p) = RectangularH3.L a b + k * s →
                      p * ((RectangularH3.expected a b c - c) % k) < k →
                        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ReducedLeafInputs0013.smallDeficit
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD91 / RectangularH3.ClaudeAuto.MG91
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        Q a b c → RectangularH3.deficit a b c ≤ 3 * b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.wideCore1031
module: Wide1031
absorbed as: RectangularH3.ClaudeAuto.MD92 / RectangularH3.ClaudeAuto.MG92
```
∀ {a b c d m E p q : ℕ},
  RectangularH3.U2Sector40.PairClaim1028 →
    RectangularH3.Strict a b c →
      5 ≤ a →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          RectangularH3.deficit a b c = E →
            5 ≤ d →
              d < b - a + 2 →
                E % d ≤ (a - 3) * (E / d) →
                  E ≤ m * (d + (a - 3)) →
                    m * d + 2 ≤ E →
                      0 < q →
                        2 * q < d →
                          q * E = p * d + 1 ∨ p * d = q * E + 1 →
                            E - b ≤ p → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Boundary.Matching.grid_of_equal_budget
module: MatchingSliceBudget
absorbed as: RectangularH3.ClaudeAuto.MD93 / RectangularH3.ClaudeAuto.MG93
```
∀ {a b c t : ℕ},
  RectangularH3.Strict a b c →
    2 * t ≤ a →
      RectangularH3.deficit a b c = t * RectangularH3.L a b →
        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_canonical_colour_capacity_grid2135
module: CompleteColourPlan2135
absorbed as: RectangularH3.ClaudeAuto.MD94 / RectangularH3.ClaudeAuto.MG94
```
∀ {a b c d q : ℕ},
  RectangularH3.Strict a b c →
    d + 1 ≤ b →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        ∀ (width rows : Fin q → ℕ),
          RectangularH3.expected a b c ≤ ∑ i, width i →
            ∑ i, rows i + c = RectangularH3.expected a b c →
              (∀ (i : Fin q), RectangularH3.AxisGraph.canonicalEmptySlot2135 a b d (width i) (rows i)) →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.literal_large193_original_one_phase_window_gives_the_actual_rectangular_grid_without_a_percentage_cap_Dec26
module: GenuineOriginalLarge193PhysicalAllSixAxisSupplyAndTheTrueLowerFortyNineThresholdOnCanonicalC4Dec26
absorbed as: RectangularH3.ClaudeAuto.MD95 / RectangularH3.ClaudeAuto.MG95
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.OriginalSameIntegerPhaseLarge193AtEveryPermittedNativeMiddleFormatDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.squareWide1028
module: Square1028
absorbed as: RectangularH3.ClaudeAuto.MD96 / RectangularH3.ClaudeAuto.MG96
```
∀ {a b c d : ℕ},
  RectangularH3.U2Sector40.PairClaim1028 →
    RectangularH3.Strict a b c →
      5 ≤ a →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          5 ≤ d →
            d < b - a + 2 →
              RectangularH3.deficit a b c - b ≤ 2 * (RectangularH3.deficit a b c / d) →
                2 ≤ RectangularH3.deficit a b c % d →
                  2 ≤ d - RectangularH3.deficit a b c % d →
                    d.gcd (RectangularH3.deficit a b c) = 1 →
                      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_residue_remainder_slack_grid1716
module: ResidueRemainderGrid1716
absorbed as: RectangularH3.ClaudeAuto.MD97 / RectangularH3.ClaudeAuto.MG97
```
∀ {a b c m s k p : ℕ},
  RectangularH3.Strict a b c →
    3 ≤ k →
      2 ≤ s →
        2 ≤ p →
          p < k →
            k + p + 2 ≤ m →
              p * s ≤ m →
                k * m + p ≤ b →
                  RectangularH3.deficit a b c = RectangularH3.L a b + k * s →
                    s * (k * m + p) ≤ RectangularH3.L a b + k * s →
                      k * RectangularH3.expected a b c ≤ (k * m + p) * (RectangularH3.expected a b c - c) →
                        p * ((RectangularH3.expected a b c - c) % k) < k →
                          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.fullWidth42
module: Rim42
absorbed as: RectangularH3.ClaudeAuto.MD98 / RectangularH3.ClaudeAuto.MG98
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ d →
          RectangularH3.deficit a b c ≤ 2 * b →
            RectangularH3.deficit a b c % d ≤ (a - 3) * (RectangularH3.deficit a b c / d) →
              a * (d * (a - 2 + d) % RectangularH3.deficit a b c) < RectangularH3.deficit a b c →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.archive_wing_constructive_grid_next
module: ArchiveWingConstructiveNext
absorbed as: RectangularH3.ClaudeAuto.MD99 / RectangularH3.ClaudeAuto.MG99
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.archiveWingConstructiveHitNext a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.unitGrid47
module: Grid47
absorbed as: RectangularH3.ClaudeAuto.MD100 / RectangularH3.ClaudeAuto.MG100
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        a * a ≤ d →
          d * (d - 1) ≤ RectangularH3.deficit a b c →
            d = RectangularH3.deficit a b c % d + 1 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_d8_paper2232
module: D8Plateau2232
absorbed as: RectangularH3.ClaudeAuto.MD101 / RectangularH3.ClaudeAuto.MG101
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.d8PaperHit2232 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.SmallW.Raw.whole1293
module: SmallAA1293
absorbed as: RectangularH3.ClaudeAuto.MD102 / RectangularH3.ClaudeAuto.MG102
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Reduction980.covers1292 a b (RectangularH3.deficit a b c - RectangularH3.L a b) →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.higher_wide_sqrt_hit_grid1828
module: HigherWideSqrtScope1828Thin1419
absorbed as: RectangularH3.ClaudeAuto.MD103 / RectangularH3.ClaudeAuto.MG103
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.higherWideSqrtHit1828 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.LowDeficit.higher_actual_wide_sqrt_grid1759
module: HigherActualWideSqrtGridNarrow1828Light1828Thin1419
absorbed as: RectangularH3.ClaudeAuto.MD104 / RectangularH3.ClaudeAuto.MG104
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    350 ≤ b →
      2 * b < RectangularH3.deficit a b c →
        4 * RectangularH3.deficit a b c < 5 * RectangularH3.L a b →
          (have f := ↑(RectangularH3.deficit a b c - RectangularH3.L a b);
            ↑(RectangularH3.L a b) < f ^ 2 - 2 * f) →
            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.each_stripe_member_directly_pays_the_original_expected_grid_before_any_axis_permutation_Dec26
module: TrueTwoParameterMixedStripeScopeHasOriginalExpectedGridAndEveryOfficialCapDec26R3
absorbed as: RectangularH3.ClaudeAuto.MD105 / RectangularH3.ClaudeAuto.MG105
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.OriginalBothAxesMixedStripeRankEndScopeDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759
module: HigherStaticGridOfRawOpen1759Split1352
absorbed as: RectangularH3.ClaudeAuto.MD106 / RectangularH3.ClaudeAuto.MG106
```
∀ {a b c k : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.L a b < RectangularH3.deficit a b c →
      RectangularH3.deficit a b c ≤ 2 * RectangularH3.L a b →
        RectangularH3.deficit a b c < c →
          (have Lq := ↑(RectangularH3.L a b);
            have f := ↑(RectangularH3.deficit a b c - RectangularH3.L a b);
            (1 + f / Lq) * (1 / (1 - Lq / ↑c) + f / Lq) ≤ ↑k * (f / Lq)) →
            (have r := RectangularH3.expected a b c;
              have E := RectangularH3.deficit a b c;
              have f := E - RectangularH3.L a b;
              let Z := (Fin r × Fin a ⊕ Fin r × Fin b) ⊕ Fin r × Fin c;
              ∀ (pa : Fin a) (pb : Fin b) (Q : MvPolynomial (Fin k × Fin E × Fin f) ℂ),
                Q ≠ 0 →
                  Nonempty (RectangularH3.LowDeficit.HigherActualRawGS1732 pa pb { toFun := Sum.inl, inj' := ⋯ } Q)) →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.paper_eleven_and_twelve_upper_widths_from_eighty_six_have_unconditional_gridspan
module: CanonicalU3AdditionalUpperAndDirectLower1225
absorbed as: RectangularH3.ClaudeAuto.MD107 / RectangularH3.ClaudeAuto.MG107
```
∀ {a b c : ℕ},
  11 ≤ a →
    a ≤ 12 →
      86 ≤ b →
        2 * (a + b - 2) ≤ c + 5 →
          c ≤ (a - 1) * (b - 1) →
            3 * b < a * b - RectangularH3.expected a b c →
              2 * (a * b - RectangularH3.expected a b c) ≤ 7 * (b - 6) →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.small40
module: PivotSmall40
absorbed as: RectangularH3.ClaudeAuto.MD108 / RectangularH3.ClaudeAuto.MG108
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    25000 ≤ b →
      b ≤ 4 * a →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          d ≤ 15 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ReducedLeafInputs0013.early
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD109 / RectangularH3.ClaudeAuto.MG109
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        Q a b c → c ≤ RectangularH3.L a b + 4 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.borderGrid49
module: Root49
absorbed as: RectangularH3.ClaudeAuto.MD110 / RectangularH3.ClaudeAuto.MG110
```
∀ {a b c d k t z : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ t →
          d = RectangularH3.deficit a b c % d + t →
            RectangularH3.deficit a b c % d = k * t + (z + 1) →
              d < b - a + 2 →
                RectangularH3.deficit a b c % d < RectangularH3.deficit a b c / d →
                  k + (t + z) ≤ RectangularH3.deficit a b c / d →
                    z + 1 ≤ a - 3 →
                      (k + 2) * (RectangularH3.deficit a b c / d) + k + 1 ≤ b →
                        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.u2_both_actual_small_exceptions_to_shared_owner_room_already_have_the_original_critical_grid
module: CanonicalS1TrueFourAxisPositiveTailAndFullPaper679Dec26Part1
absorbed as: RectangularH3.ClaudeAuto.MD111 / RectangularH3.ClaudeAuto.MG111
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      a = 4 ∧ b = 7 ∧ d = 4 ∨ a = 6 ∧ b = 6 ∧ d = 3 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.grid_from_rank_atlas
module: PlateauEndpoint
absorbed as: RectangularH3.ClaudeAuto.MD112 / RectangularH3.ClaudeAuto.MG112
```
∀ {a b c cap : ℕ},
  RectangularH3.Strict a b c →
    c ≤ cap →
      cap < RectangularH3.Upper a b →
        (∀ (r : ℕ),
            0 < r →
              r < a * b →
                have top := RectangularH3.plateauTop a b r cap;
                RectangularH3.Strict a b top → RectangularH3.expected a b top = r → RectangularH3.GridSpan a b top r) →
          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.u2_one_true_bank_with_the_unrounded_integer_incidence_tests_gives_the_actual_grid
module: CanonicalU2MinimalActualNativeIntegerRectangleBeforeSharedThirdUpperDec25
absorbed as: RectangularH3.ClaudeAuto.MD113 / RectangularH3.ClaudeAuto.MG113
```
∀ {a b c d k : ℕ},
  RectangularH3.Strict a b c →
    0 < d →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        d + 2 ≤ RectangularH3.L a b →
          2 ≤ k →
            k ≤ a →
              k ≤ b →
                RectangularH3.deficit a b c + 3 ≤ RectangularH3.expected a b c →
                  RectangularH3.deficit a b c ^ 2 ≤ RectangularH3.expected a b c * d →
                    (b - (k - 1)) * RectangularH3.deficit a b c ^ 2 ≤
                        k * (b - (k - 1) - (k - 1)) * d * RectangularH3.L a b →
                      k - 1 ≤ b - (k - 1) →
                        ∀ (mark : Fin k ↪ Fin (RectangularH3.expected a b c)),
                          RectangularH3.PaperPencil.Paper721ActualWholeAliasedBank1753 a b
                              (RectangularH3.expected a b c) (Fin (RectangularH3.expected a b c - c)) (Fin k)
                              (Fin (a - k)) (Fin (b - k)) mark →
                            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.all_three_complementary_original_axis_congruences_give_the_physical_native_grid_at_the_genuine_rank_Dec26
module: TheEntireFiveInThreeOriginalRankEndWithNoRestrictionOnTheAxisResiduesBesidesThreeDividingTheirSumMinusTwoDec26R3
absorbed as: RectangularH3.ClaudeAuto.MD114 / RectangularH3.ClaudeAuto.MG114
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.PureNumericalFiveOfThreeGlobalRankEndDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.dispatch195
module: One195
absorbed as: RectangularH3.ClaudeAuto.MD115 / RectangularH3.ClaudeAuto.MG115
```
RectangularH3.Backwards107.YearEnd.One195 →
  ∀ {a b c : ℕ},
    RectangularH3.Strict a b c →
      RectangularH3.Backwards107.ScopeRankTopGuard0711 RectangularH3.Backwards107.YearEnd.W193 a b c →
        RectangularH3.Backwards107.CurrentP71.hard a b c (RectangularH3.expected a b c) →
          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.flex1084
module: Bridge1084
absorbed as: RectangularH3.ClaudeAuto.MD116 / RectangularH3.ClaudeAuto.MG116
```
∀ {a b c d E p q k : ℕ},
  RectangularH3.U2Sector40.Model1084 a b (RectangularH3.expected a b c) d E →
    RectangularH3.Strict a b c →
      4 ≤ a →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          RectangularH3.deficit a b c = E →
            3 ≤ d →
              2 ≤ k →
                0 < q →
                  k * q < d →
                    q * E = p * d + 1 ∨ p * d = q * E + 1 →
                      E - b ≤ (k - 1) * p →
                        k * (d + (a - 3)) ≤ E →
                          k ≤ p →
                            k ≤ E - k * p →
                              k - 1 ≤ d - k * q → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.grid_deficit_axis_divisor0338
module: SmallDeficitSpareAxes0338
absorbed as: RectangularH3.ClaudeAuto.MD117 / RectangularH3.ClaudeAuto.MG117
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c % a = 0 ∨ RectangularH3.deficit a b c % b = 0 →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_seven_below_seam_all2227
module: SevenAllBelowSeam2227
absorbed as: RectangularH3.ClaudeAuto.MD118 / RectangularH3.ClaudeAuto.MG118
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.sevenBelowSeamAllHit2227 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.third_true_critical_grid_also_on_the_reserved_nine_upper_widths_65_through_84_dec25
module: Third198AloneOutsideTheEntirePreviousGPlusAndThePhysicalReservedNineMiddleUpperDec25
absorbed as: RectangularH3.ClaudeAuto.MD119 / RectangularH3.ClaudeAuto.MG119
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    3 * b < RectangularH3.deficit a b c →
      RectangularH3.Backwards107.YearEnd.ThirdPaidPreviousPlusGenuineNinePositiveReservation1225 a b c →
        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Boundary.Matching.grid_of_cover
module: MatchingCovers
absorbed as: RectangularH3.ClaudeAuto.MD120 / RectangularH3.ClaudeAuto.MG120
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Boundary.Matching.Covers a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.bridge43
module: Bridge43
absorbed as: RectangularH3.ClaudeAuto.MD121 / RectangularH3.ClaudeAuto.MG121
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        a * a ≤ d →
          d * (d - 1) ≤ RectangularH3.deficit a b c →
            (RectangularH3.U2Sector40.squareLeft43 a b c d → RectangularH3.U2Sector40.rowPatch43 a b c d) →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_roster_mixed_long_2227
module: ValidRosterMixedLong2227
absorbed as: RectangularH3.ClaudeAuto.MD122 / RectangularH3.ClaudeAuto.MG122
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.rosterMixedLongHit2227 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.third_four_all_axes_actual_next
module: ThirdFourAllAxisActualNext
absorbed as: RectangularH3.ClaudeAuto.MD123 / RectangularH3.ClaudeAuto.MG123
```
∀ {a b c : ℕ},
  4 ≤ a →
    a ≤ b →
      c = a + b + 1 ∧ RectangularH3.expected a b c = a * (2 * b + 3) ⌈/⌉ 4 →
        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Gale.u2_original_grid_at_last_width_with_zero_anchored_rows
module: U2NativeLargeDWithNoAnchorRowsAtTheLastMissingWidth1225
absorbed as: RectangularH3.ClaudeAuto.MD124 / RectangularH3.ClaudeAuto.MG124
```
∀ {a b c d P Q : ℕ},
  RectangularH3.Strict a b c →
    0 < d →
      d + 1 = b →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          0 < Q →
            P ≤ b →
              P * d ≤ Q * RectangularH3.deficit a b c →
                Q * RectangularH3.expected a b c ≤ P * (RectangularH3.expected a b c - c) →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.square1072
module: Square1072
absorbed as: RectangularH3.ClaudeAuto.MD125 / RectangularH3.ClaudeAuto.MG125
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      2 ≤ d →
        d * d ≤ RectangularH3.deficit a b c →
          RectangularH3.L a b + 5 ≤ c →
            RectangularH3.Backwards107.CurrentP71.hard a b c (RectangularH3.expected a b c) →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.grid1071
module: Seed1071
absorbed as: RectangularH3.ClaudeAuto.MD126 / RectangularH3.ClaudeAuto.MG126
```
∀ {a b c d E m z p q P Q x y : ℕ},
  RectangularH3.U2Sector40.ReceiverClaim1071 →
    RectangularH3.U2Sector40.Model1063 a b (RectangularH3.expected a b c) d E 1 →
      RectangularH3.Strict a b c →
        4 ≤ a →
          E = RectangularH3.L a b + d →
            RectangularH3.deficit a b c = E →
              p + P ≤ b →
                2 ≤ p →
                  0 < q →
                    0 < P →
                      0 < Q →
                        0 < 1 →
                          1 < d →
                            E ≤ m * (d + (a - 3)) →
                              m * d + (z + 1) ≤ E →
                                p * d = q * E + 1 →
                                  Q * E = P * d + (z + 1) →
                                    (1 + z) * (d + (a - 3)) ≤ E →
                                      1 + z ≤ p →
                                        0 < x →
                                          0 < y →
                                            x * 1 ≤ y * (z + 1) →
                                              RectangularH3.expected a b c = x * p + y * P →
                                                RectangularH3.expected a b c - c = x * q + y * Q →
                                                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.wave42
module: Wave42
absorbed as: RectangularH3.ClaudeAuto.MD127 / RectangularH3.ClaudeAuto.MG127
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ d →
          RectangularH3.deficit a b c % d ≤ (a - 3) * (RectangularH3.deficit a b c / d) →
            RectangularH3.deficit a b c ≤ 2 * b ∧ 2 ≤ d.gcd (RectangularH3.deficit a b c) ∨
                2 * RectangularH3.deficit a b c ≤ 3 * b ∧
                  d * RectangularH3.expected a b c + (RectangularH3.expected a b c - c) ≤
                    RectangularH3.deficit a b c * (RectangularH3.expected a b c - c) →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ThirdV.FarY.byCorr
module: FarYCorr
absorbed as: RectangularH3.ClaudeAuto.MD128 / RectangularH3.ClaudeAuto.MG128
```
RectangularH3.ThirdV.FromTests733 →
  ∀ {a b c d : ℕ},
    RectangularH3.Strict a b c →
      4 ≤ a →
        0 < d →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            RectangularH3.ThirdV.Corr715 a b (RectangularH3.deficit a b c) (RectangularH3.expected a b c) d
                (RectangularH3.L a b) →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.actual_arbitrary_nonadjacent_fan_grid_dec26
module: ActualCanonicalArbitraryFanFullS1SecondReservedNineThirdWithoutWholeLow193Dec26
absorbed as: RectangularH3.ClaudeAuto.MD129 / RectangularH3.ClaudeAuto.MG129
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.ActualNonAdjacentArbitraryTrueDonorFanInAndFanOutDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.u2_the_entire_actual_second_leaf_above_the_larger_axis_at_every_format_from_twelve_by_forty_nine_has_the_original_grid
module: U2UpperHalfOfEveryTrueSecondLeafWidthAboveTwelveByFortyNineAtALargeExcessHasTheOriginalNativeFiveOwnerCriticalGridDec25
absorbed as: RectangularH3.ClaudeAuto.MD130 / RectangularH3.ClaudeAuto.MG130
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    12 ≤ a →
      49 ≤ b →
        RectangularH3.deficit a b c ≤ 3 * b →
          b ≤ d →
            RectangularH3.deficit a b c = RectangularH3.L a b + d →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.eventual40
module: U2Sector40
absorbed as: RectangularH3.ClaudeAuto.MD131 / RectangularH3.ClaudeAuto.MG131
```
∀ {a b c q : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c ≤ 3 * b →
      2 ^ RectangularH3.U2Sector40.exp40 q + 6 ≤ a →
        b ≤ q * a → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_seven_short_four_even2135
module: WidthSevenFourEven2135
absorbed as: RectangularH3.ClaudeAuto.MD132 / RectangularH3.ClaudeAuto.MG132
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.sevenShortFourEvenHit2135 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.flex1072
module: Square1072
absorbed as: RectangularH3.ClaudeAuto.MD133 / RectangularH3.ClaudeAuto.MG133
```
∀ {a b c d E p q k m : ℕ},
  RectangularH3.U2Sector40.Model1063 a b (RectangularH3.expected a b c) d E 1 →
    RectangularH3.Strict a b c →
      4 ≤ a →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          RectangularH3.deficit a b c = E →
            3 ≤ d →
              2 ≤ k →
                0 < q →
                  k * q < d →
                    q * E = p * d + 1 ∨ p * d = q * E + 1 →
                      E - b ≤ (k - 1) * p →
                        k * (d + (a - 3)) ≤ E →
                          k ≤ p →
                            k ≤ E - k * p →
                              E ≤ m * (d + (a - 3)) →
                                m * d + k ≤ E → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.curve40
module: U2Sector40
absorbed as: RectangularH3.ClaudeAuto.MD134 / RectangularH3.ClaudeAuto.MG134
```
∀ {a b c e : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c ≤ 3 * b →
      2 ^ e + 6 ≤ a →
        30 ≤ a →
          10 * a ≤ b → b + 10 * a ≤ (a - 6) * (e + 1) → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.zeroResidue
module: PivotPeriod40
absorbed as: RectangularH3.ClaudeAuto.MD135 / RectangularH3.ClaudeAuto.MG135
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ d →
          d + 2 ≤ b → RectangularH3.deficit a b c % d = 0 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.chosen40
module: PivotSmall40
absorbed as: RectangularH3.ClaudeAuto.MD136 / RectangularH3.ClaudeAuto.MG136
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      100 ≤ b →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          2 ≤ d →
            d + 2 ≤ a →
              7 * d ≤ b →
                RectangularH3.deficit a b c + (2 * d).choose d ≤ RectangularH3.expected a b c + 1 →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.all_actual_packed_or_arbitrary_two_original_integer_bills_pay_the_true_grid_without_ordering
module: U1TheWholeFiniteIntegerTwoPaymentTableAtEveryStockAndAxisIsASharpPureScopeWithBothOldPackedAndOldIrregularInclusionsDec26
absorbed as: RectangularH3.ClaudeAuto.MD137 / RectangularH3.ClaudeAuto.MG137
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.ActualPackedOrArbitraryTwoBillsNativeIntegerTableDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.third_native_critical_grid_also_on_entire_eleven_and_twelve_upper_dec25
module: CanonicalOriginalThird198OutsideAllTheNineElevenAndTwelveWholeUpperAndBothLowerAxesDec25
absorbed as: RectangularH3.ClaudeAuto.MD138 / RectangularH3.ClaudeAuto.MG138
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    3 * b < RectangularH3.deficit a b c →
      RectangularH3.Backwards107.YearEnd.ThirdAllPreviousPlusFullElevenTwelveUpper1225 a b c →
        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.grid_of_mixed_short_hit1015
module: MixedShortArithmeticGrid1015
absorbed as: RectangularH3.ClaudeAuto.MD139 / RectangularH3.ClaudeAuto.MG139
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.mixedShortHit0853 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_remainder
module: AxisGraphRemainder
absorbed as: RectangularH3.ClaudeAuto.MD140 / RectangularH3.ClaudeAuto.MG140
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    3 ≤ d →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 * d ≤ RectangularH3.L a b →
          (RectangularH3.expected a b c - c) * (RectangularH3.L a b % d) ≤
              RectangularH3.expected a b c * RectangularH3.L a b - RectangularH3.deficit a b c * c →
            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.u2_any_true_integer_rectangle_gives_the_original_critical_grid_throughout_the_whole_second_leaf_at_every_axis_from_twelve
module: U2CanonicalOriginalAliasedIntegralOwnerAreaFromTwelveRowsWithoutThePreviousCeilingDec25
absorbed as: RectangularH3.ClaudeAuto.MD141 / RectangularH3.ClaudeAuto.MG141
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    0 < d →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        12 ≤ a →
          RectangularH3.deficit a b c ≤ 3 * b →
            RectangularH3.PaperPencil.U2GenuineAllPivotIntegerChartDec25 a b c d →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.third_exact_donor_to_grid0031
module: ThirdOriginalOneDonorHit0031
absorbed as: RectangularH3.ClaudeAuto.MD142 / RectangularH3.ClaudeAuto.MG142
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.thirdExactDonorHit0031 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.window1046
module: Window1046
absorbed as: RectangularH3.ClaudeAuto.MD143 / RectangularH3.ClaudeAuto.MG143
```
∀ {a b c d w : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        5 ≤ d →
          d < b - a + 2 →
            2 ≤ w →
              w ≤ a - 3 →
                2 ≤ RectangularH3.deficit a b c % d →
                  RectangularH3.deficit a b c % d ≤ (a - 3) * (RectangularH3.deficit a b c / d) →
                    w * (d + (a - 3)) ≤ RectangularH3.deficit a b c →
                      3 * (RectangularH3.deficit a b c - b) + w ≤ RectangularH3.deficit a b c →
                        RectangularH3.deficit a b c - b ≤ (w - 1) * (RectangularH3.deficit a b c / d) →
                          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ShortPencil.Wide.certified_grid
module: PencilWideGate
absorbed as: RectangularH3.ClaudeAuto.MD144 / RectangularH3.ClaudeAuto.MG144
```
∀ {a b c : ℕ},
  RectangularH3.ShortPencil.Wide.Certified a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ReducedLeafInputs0013.projective
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD145 / RectangularH3.ClaudeAuto.MG145
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        Q a b c →
          RectangularH3.L a b + 5 ≤ c →
            3 * b < RectangularH3.deficit a b c →
              25 ≤ a →
                a ≤ 47 →
                  4 * a ≤ b →
                    b < 400 * a →
                      RectangularH3.L a b + b < c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.square42
module: Square42
absorbed as: RectangularH3.ClaudeAuto.MD146 / RectangularH3.ClaudeAuto.MG146
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        a * a ≤ d →
          d * (d - 1) ≤ RectangularH3.deficit a b c →
            d * (a - 2 + d) ≥ RectangularH3.deficit a b c ∨
                a * (a - 2 + d) * d ≤ RectangularH3.deficit a b c ∨
                  d.gcd (RectangularH3.deficit a b c) ≠ 1 ∨
                    ¬(d * RectangularH3.expected a b c <
                          RectangularH3.deficit a b c * (RectangularH3.expected a b c - c) ∧
                        RectangularH3.deficit a b c * (RectangularH3.expected a b c - c) <
                          d * RectangularH3.expected a b c + (RectangularH3.expected a b c - c)) →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.squareCore1028
module: Square1028
absorbed as: RectangularH3.ClaudeAuto.MD147 / RectangularH3.ClaudeAuto.MG147
```
∀ {a b c d m E s : ℕ},
  RectangularH3.U2Sector40.PairClaim1028 →
    RectangularH3.Strict a b c →
      5 ≤ a →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          RectangularH3.deficit a b c = E →
            5 ≤ d →
              d < b - a + 2 →
                E = m * d + s →
                  2 ≤ s →
                    2 ≤ d - s →
                      d.gcd E = 1 → E - b ≤ 2 * m → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.the_whole_pure_native_integer_table_with_arbitrary_receivers_and_unequal_two_way_bills_has_real_grid
module: U1TheWholeFiniteIntegerTwoPaymentTableAtEveryStockAndAxisIsASharpPureScopeWithBothOldPackedAndOldIrregularInclusionsDec26
absorbed as: RectangularH3.ClaudeAuto.MD148 / RectangularH3.ClaudeAuto.MG148
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.ActualArbitraryTwoBillsNativeIntegerTableAtTrueHeightDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.eleven_and_twelve_every_true_density_four_seam_upper_grid
module: CanonicalU3NineTwelveNativeSlice21225
absorbed as: RectangularH3.ClaudeAuto.MD149 / RectangularH3.ClaudeAuto.MG149
```
∀ {a b c : ℕ},
  11 ≤ a →
    a ≤ 12 →
      86 ≤ b →
        2 * (a + b - 2) ≤ c + 5 →
          c ≤ (a - 1) * (b - 1) →
            3 * b < a * b - RectangularH3.expected a b c →
              a * b - RectangularH3.expected a b c = 4 * (b - 6) →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.paper_any_genuine_six_owner_format_with_the_actual_rank_margins_has_gridspan
module: CanonicalU3FourAxesPhysicalSupply1225
absorbed as: RectangularH3.ClaudeAuto.MD150 / RectangularH3.ClaudeAuto.MG150
```
∀ {a b c : ℕ},
  9 ≤ a →
    198 ≤ b →
      3 * a ≤ b →
        2 * (a + b - 2) ≤ c + 5 →
          c ≤ (a - 1) * (b - 1) →
            3 * b < a * b - RectangularH3.expected a b c →
              2 * (a * b - RectangularH3.expected a b c) ≤ 7 * (b - 6) →
                c + (a * b - RectangularH3.expected a b c) + 30 ≤ 6 * (a + b - 2) →
                  c + (a * b - RectangularH3.expected a b c) + 3 * (a + 3) ≤ RectangularH3.expected a b c →
                    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_hybrid_row_period2135
module: HybridRowPeriod2135
absorbed as: RectangularH3.ClaudeAuto.MD151 / RectangularH3.ClaudeAuto.MG151
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.hybridRowPeriodHit2135 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ReducedLeafInputs0013.largeFirst
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD152 / RectangularH3.ClaudeAuto.MG152
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        Q a b c →
          RectangularH3.L a b + 5 ≤ c →
            3 * b < RectangularH3.deficit a b c → 48 ≤ a → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.third_direct_four_actual_grid_next
module: ThirdDirectFourActualGridNext
absorbed as: RectangularH3.ClaudeAuto.MD153 / RectangularH3.ClaudeAuto.MG153
```
∀ {a b c : ℕ},
  c = a + b + 1 ∧ 6 ≤ a ∧ 17 ≤ b ∧ RectangularH3.expected a b c = a * (2 * b + 3) ⌈/⌉ 4 →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.seven197
module: Join31
absorbed as: RectangularH3.ClaudeAuto.MD154 / RectangularH3.ClaudeAuto.MG154
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.Seven197 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_two_grid_width_2320
module: OfficialSmallSecond2320
absorbed as: RectangularH3.ClaudeAuto.MD155 / RectangularH3.ClaudeAuto.MG155
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    8 ≤ RectangularH3.L a b →
      RectangularH3.deficit a b c = RectangularH3.L a b + 2 →
        (RectangularH3.expected a b c - c) * (RectangularH3.L a b % 2) ≤
            RectangularH3.expected a b c * RectangularH3.L a b - RectangularH3.deficit a b c * c →
          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.u2_both_new_original_arithmetic_charts_really_pay_the_unconditional_original_critical_grid_dec26
module: U2OriginalSecond199AtBothFurtherUnboundedArithmeticChartsAndTheFullPrimitiveGCDDec26
absorbed as: RectangularH3.ClaudeAuto.MD156 / RectangularH3.ClaudeAuto.MG156
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.YearEnd.U2BothNewUnboundedArithmeticChartsDec26 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_case3a_d7_fixed_rank_1031
module: Case3aD7FixedRank1031
absorbed as: RectangularH3.ClaudeAuto.MD157 / RectangularH3.ClaudeAuto.MG157
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.case3aD7FixedRankHit1031 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.case3a_from_fixed_rank_endpoint
module: Case3aLowRoute
absorbed as: RectangularH3.ClaudeAuto.MD158 / RectangularH3.ClaudeAuto.MG158
```
∀ {a b c u r : ℕ},
  c ≤ u →
    RectangularH3.expected a b c = r →
      RectangularH3.GridSpan a b u r → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.canonical_three_native_unrestricted_grid_dec25
module: ActualThreeOriginalSuppliesUnrestrictedMultiF116NaturalFirstFullThirdDec25
absorbed as: RectangularH3.ClaudeAuto.MD159 / RectangularH3.ClaudeAuto.MG159
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.CanonicalThreeNativeUnrestrictedSuppliesDec25 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.case3a_local_grid_minimum_0925
module: Case3aLocalStandardMinimum0925
absorbed as: RectangularH3.ClaudeAuto.MD160 / RectangularH3.ClaudeAuto.MG160
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.sharedSpineCase3aHighHit0848 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.ratio42
module: Rim42
absorbed as: RectangularH3.ClaudeAuto.MD161 / RectangularH3.ClaudeAuto.MG161
```
∀ {a b c d q p : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ d →
          RectangularH3.deficit a b c ≤ 2 * b →
            0 < q →
              p ≤ b →
                d * p ≤ q * RectangularH3.deficit a b c →
                  RectangularH3.deficit a b c % d ≤ (a - 3) * (RectangularH3.deficit a b c / d) →
                    q * RectangularH3.expected a b c ≤ p * (RectangularH3.expected a b c - c) →
                      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_free_period_remainder_grid2135
module: FreePeriodRemainder2135
absorbed as: RectangularH3.ClaudeAuto.MD162 / RectangularH3.ClaudeAuto.MG162
```
∀ {a b c d m k p S : ℕ},
  RectangularH3.Strict a b c →
    0 < k →
      0 < p →
        p < k →
          2 * k + 1 ≤ d →
            k + p + 3 ≤ m →
              S ≤ m →
                d * p ≤ k * S →
                  d + 1 ≤ b →
                    k * m + p ≤ b →
                      RectangularH3.deficit a b c = RectangularH3.L a b + d →
                        d * m + S ≤ RectangularH3.L a b + d →
                          k * RectangularH3.expected a b c ≤ (k * m + p) * (RectangularH3.expected a b c - c) →
                            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.rimGrid42
module: RimRoot42
absorbed as: RectangularH3.ClaudeAuto.MD163 / RectangularH3.ClaudeAuto.MG163
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.U2Sector40.rim42 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_two_slot_period_grid2135
module: BalancedSlotGrid2135
absorbed as: RectangularH3.ClaudeAuto.MD164 / RectangularH3.ClaudeAuto.MG164
```
∀ {a b c d m k p : ℕ},
  RectangularH3.Strict a b c →
    0 < k →
      0 < d →
        d + 1 ≤ b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            k * RectangularH3.expected a b c ≤ (k * m + p) * (RectangularH3.expected a b c - c) →
              RectangularH3.AxisGraph.twoSlotClassGate2135 a b d (k * m + p) k →
                (have j := (RectangularH3.expected a b c - c) % k;
                  j = 0 ∨ RectangularH3.AxisGraph.twoSlotClassGate2135 a b d (j * m + p * j / k) j) →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_partial_remainder2101
module: PartialRemainderLeaf2101
absorbed as: RectangularH3.ClaudeAuto.MD165 / RectangularH3.ClaudeAuto.MG165
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.partialRemainderHit2101 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_third_g9_odd_wide1444
module: ThirdG9OddWideValid1444
absorbed as: RectangularH3.ClaudeAuto.MD166 / RectangularH3.ClaudeAuto.MG166
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.thirdG9OddWideHit1444 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_partial_remainder_slack_grid2101
module: PartialRemainderGrid2101
absorbed as: RectangularH3.ClaudeAuto.MD167 / RectangularH3.ClaudeAuto.MG167
```
∀ {a b c m s k p : ℕ},
  RectangularH3.Strict a b c →
    3 ≤ k →
      2 ≤ s →
        2 ≤ p →
          p < k →
            k + p + 2 ≤ m →
              p * s ≤ m →
                k * m + p ≤ b →
                  RectangularH3.deficit a b c = RectangularH3.L a b + k * s →
                    s * (k * m + p) ≤ RectangularH3.L a b + k * s →
                      k * RectangularH3.expected a b c ≤ (k * m + p) * (RectangularH3.expected a b c - c) →
                        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.highWeakSquare1057
module: High1057
absorbed as: RectangularH3.ClaudeAuto.MD168 / RectangularH3.ClaudeAuto.MG168
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      5 ≤ d →
        2 * b ≤ RectangularH3.deficit a b c →
          d * (d - 1) ≤ RectangularH3.deficit a b c →
            RectangularH3.deficit a b c + 1 ≠ d * d → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.grid1084
module: Bridge1084
absorbed as: RectangularH3.ClaudeAuto.MD169 / RectangularH3.ClaudeAuto.MG169
```
∀ {a b c d E z p q P Q x y : ℕ},
  RectangularH3.U2Sector40.ReceiverClaim1071 →
    RectangularH3.U2Sector40.Model1084 a b (RectangularH3.expected a b c) d E →
      RectangularH3.Strict a b c →
        4 ≤ a →
          E = RectangularH3.L a b + d →
            RectangularH3.deficit a b c = E →
              p + P ≤ b →
                2 ≤ p →
                  0 < q →
                    0 < P →
                      0 < Q →
                        0 < 1 →
                          1 < d →
                            z ≤ Q →
                              p * d = q * E + 1 →
                                Q * E = P * d + (z + 1) →
                                  (1 + z) * (d + (a - 3)) ≤ E →
                                    1 + z ≤ p →
                                      0 < x →
                                        0 < y →
                                          x * 1 ≤ y * (z + 1) →
                                            RectangularH3.expected a b c = x * p + y * P →
                                              RectangularH3.expected a b c - c = x * q + y * Q →
                                                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.u5_all_short_offsets_true_unconditional_original_grid_for_the_entire_width_bound_dec26
module: U5ActualEveryLargeWidthLowDegreeExcludedAtTheOriginalFifthPortDec26
absorbed as: RectangularH3.ClaudeAuto.MD170 / RectangularH3.ClaudeAuto.MG170
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.U5OriginalAllFourShortOffsetsRealWidthBoundDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.u2_true_additional_s1_has_unconditional_same_critical_grid_dec26
module: U2Original199AtTrueFullFourAxisSingleSharedAndAllPaper679Dec26
absorbed as: RectangularH3.ClaudeAuto.MD171 / RectangularH3.ClaudeAuto.MG171
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.YearEnd.U2S1FourAndPositiveTailDec26 a b c ∨
        RectangularH3.Backwards107.YearEnd.U2S1NativePaper679Dec26 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.long40
module: PivotDense40
absorbed as: RectangularH3.ClaudeAuto.MD172 / RectangularH3.ClaudeAuto.MG172
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    26 ≤ a →
      4 * a ≤ b →
        RectangularH3.deficit a b c ≤ 3 * b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            4 * b ≤ a * d → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.dualGrid48
module: Root48
absorbed as: RectangularH3.ClaudeAuto.MD173 / RectangularH3.ClaudeAuto.MG173
```
∀ {a b c d k t : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ t →
          d = RectangularH3.deficit a b c % d + t →
            RectangularH3.deficit a b c % d = k * t + 1 →
              d < b - a + 2 →
                RectangularH3.deficit a b c % d < RectangularH3.deficit a b c / d →
                  k + t ≤ RectangularH3.deficit a b c / d →
                    (k + 2) * (RectangularH3.deficit a b c / d) + k + 1 ≤ b →
                      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Gale.u2_every_true_low_deficit_single_native_residue_on_every_genuine_unclipped_axis_from_seven_has_the_original_grid
module: CanonicalU2OnlyTheGenuineOriginalUnclippedSingleSharedPhysicalLawDec25
absorbed as: RectangularH3.ClaudeAuto.MD174 / RectangularH3.ClaudeAuto.MG174
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    7 ≤ a →
      3 ≤ d →
        a + d ≤ b + 2 →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            (a + b - 3) % d = 0 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.stretch40
module: PivotStretch40
absorbed as: RectangularH3.ClaudeAuto.MD175 / RectangularH3.ClaudeAuto.MG175
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    30 ≤ a →
      10 * a ≤ b →
        RectangularH3.deficit a b c ≤ 3 * b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            b + 10 * a ≤ (a - 6) * d → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_arbitrary_colour_plan2135
module: CompleteColourPlan2135
absorbed as: RectangularH3.ClaudeAuto.MD176 / RectangularH3.ClaudeAuto.MG176
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.arbitraryColourPlanHit2135 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.u5_native_all_degrees_9_to_30_true_critical_grid_without_lift_dec26
module: U5ActualLowOffsetAllDegreesNumericNaturalSupplyDec26
absorbed as: RectangularH3.ClaudeAuto.MD177 / RectangularH3.ClaudeAuto.MG177
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.U5NativeSmallOffsetActualAllDegreeRegionDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ReducedLeafInputs0013.firstAxes
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD178 / RectangularH3.ClaudeAuto.MG178
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        Q a b c →
          RectangularH3.L a b + 5 ≤ c →
            3 * b < RectangularH3.deficit a b c →
              7 ≤ a → a ≤ 12 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.native_six_full_grid_already_from_five_thirds_with_genuine_six_row_payment
module: CanonicalU3AdditionalUpperAndDirectLower1225
absorbed as: RectangularH3.ClaudeAuto.MD179 / RectangularH3.ClaudeAuto.MG179
```
∀ {a b c : ℕ} (T : ℕ),
  9 ≤ a →
    6 ≤ T →
      (8 + (a - 8) - 1) * 6 ≤ (a - 8) * T →
        T * 4 ≤ b - 6 →
          3 * a ≤ b →
            5 * (a + b - 2) ≤ 3 * c →
              5 * (a + b - 2) ≤ 2 * (a * b - RectangularH3.expected a b c) →
                c ≤ (a - 1) * (b - 1) →
                  3 * b < a * b - RectangularH3.expected a b c →
                    2 * (a * b - RectangularH3.expected a b c) ≤ 7 * (b - 6) →
                      c + (a * b - RectangularH3.expected a b c) + 30 ≤ 6 * (a + b - 2) →
                        c + (a * b - RectangularH3.expected a b c) + 3 * (a + 3) ≤ RectangularH3.expected a b c →
                          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.square1028
module: Square1028
absorbed as: RectangularH3.ClaudeAuto.MD180 / RectangularH3.ClaudeAuto.MG180
```
∀ {a b c d : ℕ},
  RectangularH3.U2Sector40.PairClaim1028 →
    RectangularH3.Strict a b c →
      5 ≤ a →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          5 ≤ d →
            d < b - a + 2 →
              d * d ≤ RectangularH3.deficit a b c →
                RectangularH3.deficit a b c - b ≤ 2 * (RectangularH3.deficit a b c / d) →
                  2 ≤ RectangularH3.deficit a b c % d →
                    2 ≤ d - RectangularH3.deficit a b c % d →
                      d.gcd (RectangularH3.deficit a b c) = 1 →
                        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.smallResidue43
module: LowEdge43
absorbed as: RectangularH3.ClaudeAuto.MD181 / RectangularH3.ClaudeAuto.MG181
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        a * a ≤ d →
          d * (d - 1) ≤ RectangularH3.deficit a b c →
            (2 * a - 3) * (RectangularH3.deficit a b c % d) ≤ d →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.third_all_native_lower_cones_and_upper_fourth_density_give_the_original_rank
module: CanonicalU3NineTwelveNativeSlice21225
absorbed as: RectangularH3.ClaudeAuto.MD182 / RectangularH3.ClaudeAuto.MG182
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    3 * b < RectangularH3.deficit a b c →
      RectangularH3.Backwards107.YearEnd.ThirdWholeNativeConeAndDensity1225 a b c →
        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.grid_all_axes_through_six_below_seam2135
module: EarlyLowAxesBelowSeam2135
absorbed as: RectangularH3.ClaudeAuto.MD183 / RectangularH3.ClaudeAuto.MG183
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    a ≤ 6 → c < RectangularH3.L a b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.wide1033
module: Unify1033
absorbed as: RectangularH3.ClaudeAuto.MD184 / RectangularH3.ClaudeAuto.MG184
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        5 ≤ d →
          d < b - a + 2 →
            RectangularH3.deficit a b c % d ≤ (a - 3) * (RectangularH3.deficit a b c / d) →
              (∀ (p q : ℕ),
                  0 < q →
                    2 * q < d →
                      q * RectangularH3.deficit a b c = p * d + 1 ∨ p * d = q * RectangularH3.deficit a b c + 1 →
                        RectangularH3.deficit a b c - b ≤ p) →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.gridPlus1079
module: TrimPair1079
absorbed as: RectangularH3.ClaudeAuto.MD185 / RectangularH3.ClaudeAuto.MG185
```
∀ {a b c d extra E t z p q P Q x y : ℕ},
  RectangularH3.U2Sector40.Model1079 a b (RectangularH3.expected a b c) d E extra →
    RectangularH3.Strict a b c →
      4 ≤ a →
        E = RectangularH3.L a b + d →
          RectangularH3.deficit a b c = E →
            p + P ≤ b →
              2 ≤ p →
                0 < q →
                  0 < P →
                    0 < Q →
                      0 < t →
                        t < d →
                          z + 1 ≤ 1 →
                            p * d = q * E + t →
                              Q * E = P * d + (z + 1) →
                                (t + z) * (d + extra) ≤ E →
                                  t + z ≤ p →
                                    0 < x →
                                      0 < y →
                                        x * t ≤ y * (z + 1) →
                                          RectangularH3.expected a b c = x * p + y * P →
                                            RectangularH3.expected a b c - c = x * q + y * Q →
                                              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.divisor1068
module: Width1068
absorbed as: RectangularH3.ClaudeAuto.MD186 / RectangularH3.ClaudeAuto.MG186
```
∀ {a b c d E : ℕ},
  RectangularH3.U2Sector40.Model1063 a b (RectangularH3.expected a b c) d E 0 →
    RectangularH3.Strict a b c →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        RectangularH3.deficit a b c = E →
          2 ≤ d → E ≤ 2 * b → d.gcd E ≠ 1 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.U1AllOwner.native_grid_of_odd_family
module: U1OddUnconditionalConsumption
absorbed as: RectangularH3.ClaudeAuto.MD187 / RectangularH3.ClaudeAuto.MG187
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.U1AllOwner.OddDiagonalFamily a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ReducedLeafInputs0013.smallUpper34
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD188 / RectangularH3.ClaudeAuto.MG188
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        Q a b c →
          RectangularH3.L a b + 5 ≤ c →
            3 * b < RectangularH3.deficit a b c →
              13 ≤ a →
                a ≤ 24 →
                  b ≤ 34 → 2 * RectangularH3.L a b ≤ c + 5 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_six_short_one_small2101
module: WidthSixOneSmall2101
absorbed as: RectangularH3.ClaudeAuto.MD189 / RectangularH3.ClaudeAuto.MG189
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.sixShortOneSmallHit2101 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_effective_floor_raw_period560185
module: M2EffectiveFloorBudget2135
absorbed as: RectangularH3.ClaudeAuto.MD190 / RectangularH3.ClaudeAuto.MG190
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.effectiveFloorRawPeriodHit560185 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.window1073
module: Window1073
absorbed as: RectangularH3.ClaudeAuto.MD191 / RectangularH3.ClaudeAuto.MG191
```
∀ {a b c d w : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      3 ≤ d →
        d < b - a + 2 →
          2 ≤ w →
            RectangularH3.deficit a b c % d ≤ (a - 3) * (RectangularH3.deficit a b c / d) →
              w * (d + (a - 3)) ≤ RectangularH3.deficit a b c →
                3 * (RectangularH3.deficit a b c - b) + w ≤ RectangularH3.deficit a b c →
                  RectangularH3.deficit a b c - b ≤ (w - 1) * (RectangularH3.deficit a b c / d + 1) ∨
                      2 ≤ d - RectangularH3.deficit a b c % d ∧
                        RectangularH3.deficit a b c - b ≤ (w - 1) * (2 * (RectangularH3.deficit a b c / d) + 1) →
                    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.the_actual_nine_remainders_of_the_genuine_ten_for_three_rank_end_pay_the_correct_expected_grid_Dec26
module: OneDirectAssemblyFromTheTwoActualThreeColourPortsThroughTheTrueOriginalMarkRosterToTheUnconditionalTenForThreeGridAndItsUpperFiniteCBranchDec26R4
absorbed as: RectangularH3.ClaudeAuto.MD192 / RectangularH3.ClaudeAuto.MG192
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.ActualNineRemaindersOfTheOriginalTenInThreeNumericEndDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_padded_mixed_long_2227
module: ValidPaddedMixedLong2227
absorbed as: RectangularH3.ClaudeAuto.MD193 / RectangularH3.ClaudeAuto.MG193
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.paddedMixedLongHit2135 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Gale.u2_paper_679_with_a_single_true_residue_in_all_its_original_dimensions_gives_the_unconditional_critical_grid
module: CanonicalS1TrueFourAxisPositiveTailAndFullPaper679Dec26Part3
absorbed as: RectangularH3.ClaudeAuto.MD194 / RectangularH3.ClaudeAuto.MG194
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    2 ≤ d →
      d + 2 ≤ b →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          RectangularH3.deficit a b c % d = 1 →
            RectangularH3.deficit a b c / d - 1 + d + 1 ≤ b →
              RectangularH3.deficit a b c + d - 1 ≤ RectangularH3.expected a b c →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.wide1074
module: Regions1074
absorbed as: RectangularH3.ClaudeAuto.MD195 / RectangularH3.ClaudeAuto.MG195
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.U2Sector40.wider1074 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_four_positive_fourth_all2227
module: FourFourthAllGeometry2227
absorbed as: RectangularH3.ClaudeAuto.MD196 / RectangularH3.ClaudeAuto.MG196
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.fourPositiveFourthAllHit2227 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.u2_either_correct_original_owner_chart_pays_the_same_critical_grid
module: U2BothActualOwnerChartsPayTheCriticalGridAtEveryRealIntegralWidthInTheirDistinctDomainsDec25
absorbed as: RectangularH3.ClaudeAuto.MD197 / RectangularH3.ClaudeAuto.MG197
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.YearEnd.U2PaidLargeDIncludingZeroAnchors1225 a b c ∨
        RectangularH3.Backwards107.YearEnd.U2SmallTwoFacePaid1225 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.canonical_three_native_edge_grid_dec25
module: ActualCanonicalEdgeF116NaturalFirstLargeSecondGplusWithoutTiny193Dec25
absorbed as: RectangularH3.ClaudeAuto.MD198 / RectangularH3.ClaudeAuto.MG198
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.CanonicalThreeNativeEdgeSuppliesDec25 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_free_period_remainder2135
module: FreePeriodRemainderLeaf2135
absorbed as: RectangularH3.ClaudeAuto.MD199 / RectangularH3.ClaudeAuto.MG199
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.freePeriodRemainderHit2135 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.grid_from_rank_top_spare_residue0338
module: SmallDeficitSpareAxes0338
absorbed as: RectangularH3.ClaudeAuto.MD200 / RectangularH3.ClaudeAuto.MG200
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    c = RectangularH3.Backwards107.smallRankHigh0225 a b (RectangularH3.expected a b c) →
      RectangularH3.deficit a b c ≠ RectangularH3.L a b →
        RectangularH3.expected a b c % a * RectangularH3.L b c ≤
              RectangularH3.expected a b c * RectangularH3.L a b % RectangularH3.deficit a b c ∨
            RectangularH3.expected a b c % b * RectangularH3.L a c ≤
              RectangularH3.expected a b c * RectangularH3.L a b % RectangularH3.deficit a b c →
          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.SmallW.Raw.primary
module: Main1266
absorbed as: RectangularH3.ClaudeAuto.MD201 / RectangularH3.ClaudeAuto.MG201
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Reduction980.active1263 a b (RectangularH3.L a b) (RectangularH3.deficit a b c)
        (RectangularH3.expected a b c) →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.LowDeficit.higher_actual_t0_grid1759
module: HigherActualT0Grid1759Light1828Thin1419
absorbed as: RectangularH3.ClaudeAuto.MD202 / RectangularH3.ClaudeAuto.MG202
```
∀ {a b c k n B : ℕ},
  RectangularH3.Strict a b c →
    k = 3 + n →
      k + B = b →
        3 + 2 * n < a →
          k ≤ B / 3 →
            (a - 1) * k ≤ (a - (3 + 2 * n)) * (B / 3) →
              2 * B ≤ RectangularH3.deficit a b c →
                RectangularH3.deficit a b c ≤ 3 * B →
                  2 * k + RectangularH3.deficit a b c < 2 * RectangularH3.L a b →
                    RectangularH3.L a b < RectangularH3.deficit a b c →
                      RectangularH3.deficit a b c ≤ 2 * RectangularH3.L a b →
                        RectangularH3.deficit a b c < c →
                          (have Lq := ↑(RectangularH3.L a b);
                            have f := ↑(RectangularH3.deficit a b c - RectangularH3.L a b);
                            (1 + f / Lq) * (1 / (1 - Lq / ↑c) + f / Lq) ≤ ↑k * (f / Lq)) →
                            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.native_full37_from_width48a_arithmetic_grid_dec26
module: OriginalU5U4Full37Width48aNumericSupplyDec26
absorbed as: RectangularH3.ClaudeAuto.MD203 / RectangularH3.ClaudeAuto.MG203
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.NativeU5U4Full37NoFixedWidthArithmeticRegionDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.grid1064
module: Four1064
absorbed as: RectangularH3.ClaudeAuto.MD204 / RectangularH3.ClaudeAuto.MG204
```
∀ {a b c d E t z p q P Q x y : ℕ},
  RectangularH3.U2Sector40.Model1063 a b (RectangularH3.expected a b c) d E 1 →
    RectangularH3.Strict a b c →
      4 ≤ a →
        E = RectangularH3.L a b + d →
          RectangularH3.deficit a b c = E →
            p + P ≤ b →
              2 ≤ p →
                0 < q →
                  0 < P →
                    0 < Q →
                      0 < t →
                        t < d →
                          z + 1 ≤ 1 →
                            p * d = q * E + t →
                              Q * E = P * d + (z + 1) →
                                (t + z) * (d + (a - 3)) ≤ E →
                                  t + z ≤ p →
                                    0 < x →
                                      0 < y →
                                        x * t ≤ y * (z + 1) →
                                          RectangularH3.expected a b c = x * p + y * P →
                                            RectangularH3.expected a b c - c = x * q + y * Q →
                                              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ThirdV.fiveSix1241
module: Conclude1239
absorbed as: RectangularH3.ClaudeAuto.MD205 / RectangularH3.ClaudeAuto.MG205
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    a = 5 ∨ a = 6 →
      15 ≤ d →
        6 * d ≤ b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Gale.u2_grid_on_whole_genuine_large_d_interval_including_last_owner_width
module: U2NativeLargeDWithNoAnchorRowsAtTheLastMissingWidth1225
absorbed as: RectangularH3.ClaudeAuto.MD206 / RectangularH3.ClaudeAuto.MG206
```
∀ {a b c d P Q : ℕ},
  RectangularH3.Strict a b c →
    0 < d →
      b - a + 2 ≤ d →
        d < b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            0 < Q →
              P ≤ b →
                P * d ≤ Q * RectangularH3.deficit a b c →
                  Q * RectangularH3.expected a b c ≤ P * (RectangularH3.expected a b c - c) →
                    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_half_remainder_grid1338
module: HalfRemainderGrid1338
absorbed as: RectangularH3.ClaudeAuto.MD207 / RectangularH3.ClaudeAuto.MG207
```
∀ {a b c m s : ℕ},
  RectangularH3.Strict a b c →
    s ≤ m →
      2 ≤ s →
        5 ≤ m →
          2 * m + 1 ≤ b →
            RectangularH3.deficit a b c = RectangularH3.L a b + 2 * s →
              s * (2 * m + 1) = RectangularH3.L a b + 2 * s →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.starGrid1100
module: StarArith1100
absorbed as: RectangularH3.ClaudeAuto.MD208 / RectangularH3.ClaudeAuto.MG208
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        4 * (a - 2) ≤ RectangularH3.deficit a b c / d →
          (a - 2) * (RectangularH3.deficit a b c / d) < RectangularH3.deficit a b c % d →
            RectangularH3.deficit a b c % d ≤ 2 * (a - 3) * (RectangularH3.deficit a b c / d) →
              RectangularH3.U2Sector40.Model1084 a b (RectangularH3.expected a b c) d (RectangularH3.deficit a b c) →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.shortGrid47
module: Short47
absorbed as: RectangularH3.ClaudeAuto.MD209 / RectangularH3.ClaudeAuto.MG209
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ d →
          d = RectangularH3.deficit a b c % d + 1 →
            d < b - a + 2 →
              RectangularH3.deficit a b c % d < RectangularH3.deficit a b c / d →
                2 * (RectangularH3.deficit a b c / d) + 1 ≤ b →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.original_nonadjacent_twin_budget_pays_original_critical_grid_dec26
module: U1GenuinePerfectFamilyDec26
absorbed as: RectangularH3.ClaudeAuto.MD210 / RectangularH3.ClaudeAuto.MG210
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.ActualNonAdjacentTwinNativeBudgetDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.actual_from_37_through_43_true_unconditional_middlestrip_grid_dec26
module: U5Actual43RealNativeTrueMiddleStripNumericSupplyDec26
absorbed as: RectangularH3.ClaudeAuto.MD211 / RectangularH3.ClaudeAuto.MG211
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.OriginalFullMiddle37Through43NumericRegionDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.SmallW.Raw.route1264
module: Route1264
absorbed as: RectangularH3.ClaudeAuto.MD212 / RectangularH3.ClaudeAuto.MG212
```
RectangularH3.SmallW.Raw.Plain56 →
  RectangularH3.SmallW.Raw.Family 5 7 →
    RectangularH3.SmallW.Raw.Family 5 9 →
      RectangularH3.SmallW.Raw.Family 6 7 →
        ∀ {a b c : ℕ},
          RectangularH3.Strict a b c →
            RectangularH3.Reduction980.active1263 a b (RectangularH3.L a b) (RectangularH3.deficit a b c)
                (RectangularH3.expected a b c) →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.true_upper_o3_window_actually_gives_grid1225
module: CanonicalU3FourAxesPhysicalSupply1225
absorbed as: RectangularH3.ClaudeAuto.MD213 / RectangularH3.ClaudeAuto.MG213
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    3 * b < RectangularH3.deficit a b c →
      RectangularH3.Backwards107.YearEnd.TrueUpperO3Window1225 a b c →
        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.large1086
module: Large1086
absorbed as: RectangularH3.ClaudeAuto.MD214 / RectangularH3.ClaudeAuto.MG214
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      2 ≤ d →
        RectangularH3.L a b + 5 ≤ c →
          RectangularH3.Backwards107.CurrentP71.hard a b c (RectangularH3.expected a b c) →
            4 * a < b →
              25000 ≤ b →
                RectangularH3.U2Sector40.bounds1086 a d (RectangularH3.deficit a b c) →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.u5_true_every_degree_low_9_to_30_native_dec26
module: U5OriginalEveryDegreeFromNineThroughThirtyTrueWidthOrLargeAtAllAxesDec26
absorbed as: RectangularH3.ClaudeAuto.MD215 / RectangularH3.ClaudeAuto.MG215
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.U5TrueEveryDegreeLow9To30OriginalScopeDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.grid_on_smaller_critical_plateau
module: Plateau
absorbed as: RectangularH3.ClaudeAuto.MD216 / RectangularH3.ClaudeAuto.MG216
```
∀ {a b c c' : ℕ},
  c' ≤ c →
    RectangularH3.expected a b c' = RectangularH3.expected a b c →
      RectangularH3.SpanAt a b c → RectangularH3.GridSpan a b c' (RectangularH3.expected a b c')
```

## RectangularH3.Backwards107.YearEnd.all_six_original_axes_consume_the_same_actual_grid_supply_without_any_strict_reordering
module: U1UseExactlyTheOldTwoNativeGridTranspositionsToCloseAllSixPhysicalOrdersDec25
absorbed as: RectangularH3.ClaudeAuto.MD217 / RectangularH3.ClaudeAuto.MG217
```
∀ {P : ℕ → ℕ → ℕ → Prop},
  (∀ {a b c : ℕ}, P a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)) →
    ∀ {a b c : ℕ},
      RectangularH3.Backwards107.YearEnd.OriginalMarkSupplyInAnyAxisOrder P a b c →
        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.grid_from_plateauTop
module: PlateauEndpoint
absorbed as: RectangularH3.ClaudeAuto.MD218 / RectangularH3.ClaudeAuto.MG218
```
∀ {a b c cap : ℕ},
  RectangularH3.Strict a b c →
    c ≤ cap →
      RectangularH3.SpanAt a b (RectangularH3.plateauTop a b (RectangularH3.expected a b c) cap) →
        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.case3a_two_full_grid_1000
module: OddSecondActual1000
absorbed as: RectangularH3.ClaudeAuto.MD219 / RectangularH3.ClaudeAuto.MG219
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    13 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + 2 →
        2 * RectangularH3.deficit a b c ≤ 3 * b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.NarrowY.narrow736
module: NarrowYApply
absorbed as: RectangularH3.ClaudeAuto.MD220 / RectangularH3.ClaudeAuto.MG220
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      a ≤ 11 →
        900 ≤ b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            RectangularH3.L a b + 2 * d < d * d →
              a ≤ 6 ∧ 6 * d ≤ b ∨ 7 ≤ a ∧ 25 * d ≤ 8 * b →
                (RectangularH3.ThirdV.Corr715 a b (RectangularH3.deficit a b c) (RectangularH3.expected a b c) d
                      (RectangularH3.L a b) →
                    RectangularH3.ThirdV.Raw714 a b (RectangularH3.expected a b c) (RectangularH3.expected a b c - c)
                      (RectangularH3.ThirdV.K715 (RectangularH3.deficit a b c) (RectangularH3.expected a b c) d
                        (RectangularH3.L a b))
                      (RectangularH3.L a b) (RectangularH3.deficit a b c)) →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.short1031
module: Wide1031
absorbed as: RectangularH3.ClaudeAuto.MD221 / RectangularH3.ClaudeAuto.MG221
```
∀ {a b c d E p q : ℕ},
  RectangularH3.U2Sector40.PairClaim1028 →
    RectangularH3.Strict a b c →
      5 ≤ a →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          RectangularH3.deficit a b c = E →
            5 ≤ d →
              d < b - a + 2 →
                E % d ≤ (a - 3) * (E / d) →
                  0 < q →
                    2 * q < d →
                      q * E = p * d + 1 ∨ p * d = q * E + 1 →
                        E - b ≤ p → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.passing_the_original_rolling_DP_supplies_the_same_complex_grid_Dec25
module: OriginalFull75AllOwnerRadoRollingDPR3Dec25
absorbed as: RectangularH3.ClaudeAuto.MD222 / RectangularH3.ClaudeAuto.MG222
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.actualOriginalFull75RollingDPDec25 a b c = true →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_residue_remainder1716
module: ResidueRemainderLeaf1716
absorbed as: RectangularH3.ClaudeAuto.MD223 / RectangularH3.ClaudeAuto.MG223
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.residueRemainderHit1716 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.u2_and_u3_unconditional_original_eleven_and_twelve_upper_grid_from_the_shared_gauged_endpoints
module: CanonicalU2U3SharedElevenTwelveUpperAfterTheMinimalPureIntegerRectangleDec25
absorbed as: RectangularH3.ClaudeAuto.MD224 / RectangularH3.ClaudeAuto.MG224
```
∀ {a b c : ℕ},
  a = 11 ∧ 246 ≤ b ∨ a = 12 ∧ 138 ≤ b →
    2 * (a + b - 2) ≤ c + 5 →
      c ≤ (a - 1) * (b - 1) →
        3 * b < a * b - RectangularH3.expected a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Gale.u2_the_entire_original_single_shared_residue_locus_is_critical_grid_from_just_its_native_slot_and_disjoint_owner_counts
module: CanonicalU2SingleSharedPhysicalGaleSegment8Dec25
absorbed as: RectangularH3.ClaudeAuto.MD225 / RectangularH3.ClaudeAuto.MG225
```
∀ {a b c d p : ℕ},
  RectangularH3.Strict a b c →
    0 < d →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        RectangularH3.deficit a b c = p * d + (d + 1) →
          a + d ≤ b + 2 →
            p + d + 1 ≤ b →
              (d - 1) * (p + 1) + (p + 1 + d - 1) ≤ RectangularH3.expected a b c - 1 →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.all_axes_raw_irregular_155_grid_dec26
module: ActualCanonicalFan48aStripeMiddle43Irregular155PureFiveThreeGcd679ReservedNineWithoutU6Dec26
absorbed as: RectangularH3.ClaudeAuto.MD226 / RectangularH3.ClaudeAuto.MG226
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.NativeNonuniformTwoStockFiveToFourActualCashScopeDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ReducedLeafInputs0013.smallWide
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD227 / RectangularH3.ClaudeAuto.MG227
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        Q a b c →
          RectangularH3.L a b + 5 ≤ c →
            3 * b < RectangularH3.deficit a b c →
              13 ≤ a → a ≤ 24 → 65 ≤ b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.interval1060
module: Interval1060
absorbed as: RectangularH3.ClaudeAuto.MD228 / RectangularH3.ClaudeAuto.MG228
```
∀ {a b c d u : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        5 ≤ d →
          d < b - a + 2 →
            2 ≤ u →
              u ≤ a - 3 →
                u ≤ RectangularH3.deficit a b c % d →
                  2 ≤ d - RectangularH3.deficit a b c % d →
                    RectangularH3.U2Sector40.Model1048 a b (RectangularH3.expected a b c) d
                        (RectangularH3.deficit a b c) →
                      u * (d + (a - 3)) ≤ RectangularH3.deficit a b c →
                        3 * (RectangularH3.deficit a b c - b) + u ≤ RectangularH3.deficit a b c →
                          RectangularH3.deficit a b c - b ≤ (u - 1) * (2 * (RectangularH3.deficit a b c / d)) →
                            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_eight_four_both_widths0031
module: EightFourBothWidths0031
absorbed as: RectangularH3.ClaudeAuto.MD229 / RectangularH3.ClaudeAuto.MG229
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.eightFourBothWidthsHit0031 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.each_original_two_axis_stripe_key_physically_pays_its_own_expected_grid_Dec26
module: AddEveryActualAxisOrderOfTheMixedStripeGridToAnyVerifiedOfficialSupplyDec26R4
absorbed as: RectangularH3.ClaudeAuto.MD230 / RectangularH3.ClaudeAuto.MG230
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.OriginalBothAxesMixedStripeRankEndScopeDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.g9_even_full_rank_top_grid0615
module: G9FullRankTop0615
absorbed as: RectangularH3.ClaudeAuto.MD231 / RectangularH3.ClaudeAuto.MG231
```
∀ {a b c t : ℕ},
  RectangularH3.Strict a b c →
    c = RectangularH3.Backwards107.smallRankHigh0225 a b (RectangularH3.expected a b c) →
      RectangularH3.L a b ≤ c →
        6 ≤ t →
          2 * t + 1 ≤ a →
            RectangularH3.deficit a b c = t * (RectangularH3.L a b - t + 1) →
              (RectangularH3.expected a b c - c) % (t - 1) = 0 →
                (t - 1) * (RectangularH3.L a b - t) % 2 = 0 →
                  RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.valid1062
module: Regions1062
absorbed as: RectangularH3.ClaudeAuto.MD232 / RectangularH3.ClaudeAuto.MG232
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.U2Sector40.region1062 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.band91_singleton_grid_supply0013
module: Band91SingletonSupply0013
absorbed as: RectangularH3.ClaudeAuto.MD233 / RectangularH3.ClaudeAuto.MG233
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.band91Hit0013 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.seven_below_seam_six_original_inputs2227
module: SevenExactSqrtSupply2227
absorbed as: RectangularH3.ClaudeAuto.MD234 / RectangularH3.ClaudeAuto.MG234
```
RectangularH3.GridSpan 7 7 8 20 →
  RectangularH3.GridSpan 7 7 10 23 →
    RectangularH3.GridSpan 7 11 14 36 →
      RectangularH3.GridSpan 7 12 14 38 →
        RectangularH3.GridSpan 7 39 40 130 →
          RectangularH3.GridSpan 7 70 72 240 →
            ∀ {a b c : ℕ},
              RectangularH3.Strict a b c →
                a ≤ 7 → c ≤ RectangularH3.L a b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.V24U2.subperiod1058
module: High1058
absorbed as: RectangularH3.ClaudeAuto.MD235 / RectangularH3.ClaudeAuto.MG235
```
∀ {a b c d p s j q : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      2 ≤ d →
        d + 2 ≤ b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            p * d + (d + s) = RectangularH3.deficit a b c →
              0 < s →
                s < d →
                  s ≤ min (a - 3) (b - d - 1) →
                    0 < j →
                      p + (q + j) ≤ b →
                        q * d ≤ j * s →
                          j * RectangularH3.expected a b c ≤ (j * (p + 1) + q) * (RectangularH3.expected a b c - c) →
                            (j * (p + 1) + q + if s / d.gcd s = 1 then d.choose s else (2 * d).choose s) - 1 ≤
                                RectangularH3.expected a b c →
                              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.original_full75_grid_of_one_seed1550
module: OriginalFull75ActualAllOwnersGridOfSeed1550_R61555_R71605_R81626_R91630_R101645_R111654_R121711_R131718_R141729_R151739_R161744
absorbed as: RectangularH3.ClaudeAuto.MD236 / RectangularH3.ClaudeAuto.MG236
```
RectangularH3.X2.OriginalLongSeedSupply1548 1 →
  ∀ {a b c : ℕ},
    RectangularH3.Backwards107.rosterFull75ActualHit1353 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.highResidue1105
module: StarResidue1105
absorbed as: RectangularH3.ClaudeAuto.MD237 / RectangularH3.ClaudeAuto.MG237
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      RectangularH3.U2Sector40.bigRem1105 a d (RectangularH3.deficit a b c) →
        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.full75Grid193
module: SkewGrid193
absorbed as: RectangularH3.ClaudeAuto.MD238 / RectangularH3.ClaudeAuto.MG238
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.rosterFull75ActualHit1353 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.wide1031
module: Wide1031
absorbed as: RectangularH3.ClaudeAuto.MD239 / RectangularH3.ClaudeAuto.MG239
```
∀ {a b c d : ℕ},
  RectangularH3.U2Sector40.PairClaim1028 →
    RectangularH3.Strict a b c →
      5 ≤ a →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          5 ≤ d →
            d < b - a + 2 →
              RectangularH3.deficit a b c % d ≤ (a - 3) * (RectangularH3.deficit a b c / d) →
                d.gcd (RectangularH3.deficit a b c) = 1 →
                  (∀ (p q : ℕ),
                      0 < q →
                        2 * q < d →
                          q * RectangularH3.deficit a b c = p * d + 1 ∨ p * d = q * RectangularH3.deficit a b c + 1 →
                            RectangularH3.deficit a b c - b ≤ p) →
                    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.six_genuine_original_rank_owners_force_grid_on_the_true_new_lower_cone
module: CanonicalThirdElevenTwelveLowerSliced11225
absorbed as: RectangularH3.ClaudeAuto.MD240 / RectangularH3.ClaudeAuto.MG240
```
∀ {a b c : ℕ},
  9 ≤ a →
    3 * a ≤ b →
      15 * (a + b - 2) ≤ 8 * c →
        5 * (a + b - 2) ≤ 2 * (a * b - RectangularH3.expected a b c) →
          23 * (a * b - RectangularH3.expected a b c) ≤ 88 * (a + b - 2) →
            c ≤ (a - 1) * (b - 1) →
              3 * b < a * b - RectangularH3.expected a b c →
                a * b - RectangularH3.expected a b c + 12 ≤ 4 * (a + b - 2) →
                  c + (a * b - RectangularH3.expected a b c) + 30 ≤ 6 * (a + b - 2) →
                    c + (a * b - RectangularH3.expected a b c) + 3 * (a + 3) ≤ RectangularH3.expected a b c →
                      ∀ (mark : Fin 6 ↪ Fin (RectangularH3.expected a b c)),
                        RectangularH3.PaperPencil.Paper721ActualWholeAliasedBank1753 a b (RectangularH3.expected a b c)
                            (Fin (RectangularH3.expected a b c - c)) (Fin 6) (Fin (a - 6)) (Fin (b - 6)) mark →
                          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.u2_critical_grid_on_every_upper_six_owner_edge_of_the_original_second_leaf
module: CanonicalU2ActualSixOwnerGrid1225
absorbed as: RectangularH3.ClaudeAuto.MD241 / RectangularH3.ClaudeAuto.MG241
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    65 ≤ b →
      RectangularH3.L a b ≤ c →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          d < b →
            3 * (b - 6) ≤ RectangularH3.deficit a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ReducedLeafInputs0013.smallUpper35
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD242 / RectangularH3.ClaudeAuto.MG242
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        Q a b c →
          RectangularH3.L a b + 5 ≤ c →
            3 * b < RectangularH3.deficit a b c →
              13 ≤ a →
                a ≤ 24 →
                  35 ≤ b →
                    b ≤ 64 →
                      2 * RectangularH3.L a b ≤ c + 5 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.original_full75_grid_of_qone1550
module: OriginalFull75ActualAllOwnersGridOfSeed1550_R61555_R71605_R81626_R91630_R101645_R111654_R121711_R131718_R141729_R151739_R161744
absorbed as: RectangularH3.ClaudeAuto.MD243 / RectangularH3.ClaudeAuto.MG243
```
RectangularH3.Backwards107.OriginalQOneLiteralSeedDemand1550 →
  ∀ {a b c : ℕ},
    RectangularH3.Backwards107.rosterFull75ActualHit1353 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.all_further_genuine_direct_and_upper_U3_loci_have_the_original_GridSpan_dec25
module: CanonicalU3AdditionalUpperAndDirectLower1225
absorbed as: RectangularH3.ClaudeAuto.MD244 / RectangularH3.ClaudeAuto.MG244
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    3 * b < RectangularH3.deficit a b c →
      RectangularH3.Backwards107.YearEnd.FurtherTrueU3LocusDec25 a b c →
        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_unit_remainder_slack_grid1550
module: UnitRemainderGrid1550
absorbed as: RectangularH3.ClaudeAuto.MD245 / RectangularH3.ClaudeAuto.MG245
```
∀ {a b c m s k : ℕ},
  RectangularH3.Strict a b c →
    3 ≤ k →
      2 ≤ s →
        k + 3 ≤ m →
          s ≤ m →
            k * m + 1 ≤ b →
              RectangularH3.deficit a b c = RectangularH3.L a b + k * s →
                s * (k * m + 1) ≤ RectangularH3.L a b + k * s →
                  k * RectangularH3.expected a b c ≤ (k * m + 1) * (RectangularH3.expected a b c - c) →
                    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.any_mark_original_grid1019
module: UnmarkedAllOwnerPhysicalR11031
absorbed as: RectangularH3.ClaudeAuto.MD246 / RectangularH3.ClaudeAuto.MG246
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.rosterAnyMarkLongHit1019 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ReducedLeafInputs0013.upper47
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD247 / RectangularH3.ClaudeAuto.MG247
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        Q a b c →
          RectangularH3.L a b + 5 ≤ c →
            3 * b < RectangularH3.deficit a b c →
              25 ≤ a →
                a ≤ 47 →
                  b < 4 * a →
                    2 * RectangularH3.L a b ≤ c + 5 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Gale.u2_native_integer_width_test_consumed_at_original_expected_rank
module: U2ActualLargeDGroupingIffTheFiniteTestAndNativeGrid1225
absorbed as: RectangularH3.ClaudeAuto.MD248 / RectangularH3.ClaudeAuto.MG248
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    0 < d →
      b - a + 2 ≤ d →
        d + 2 ≤ b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            0 < RectangularH3.expected a b c →
              RectangularH3.Gale.U2NativeWidthTest1225 b d (RectangularH3.deficit a b c)
                  (RectangularH3.expected a b c - c) (RectangularH3.expected a b c) →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.u2_paid_original_dimensions_need_no_physical_input
module: U2PaidOriginalNativeWidthsHaveUnconditionalOriginalGrid1225
absorbed as: RectangularH3.ClaudeAuto.MD249 / RectangularH3.ClaudeAuto.MG249
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.YearEnd.U2PaidLargeDNative1225 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.rawSix193
module: Join193
absorbed as: RectangularH3.ClaudeAuto.MD250 / RectangularH3.ClaudeAuto.MG250
```
∀ {P : RectangularH3.Backwards107.Scope},
  RectangularH3.Backwards107.YearEnd.SixUpper P →
    RectangularH3.Backwards107.YearEnd.SixLow P →
      ∀ {a b c : ℕ},
        RectangularH3.Strict a b c →
          RectangularH3.Backwards107.ScopeRankTopGuard0711 P a b c →
            RectangularH3.L a b + 5 ≤ c →
              3 * b < RectangularH3.deficit a b c →
                25 ≤ a →
                  a ≤ 47 →
                    400 * a ≤ b →
                      ¬RectangularH3.PaperPencil.highAllNatGate0218 a b c (RectangularH3.expected a b c) →
                        RectangularH3.Backwards107.CurrentP71.hard a b c (RectangularH3.expected a b c) →
                          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.paper_genuine_six_owner_gridspan_with_the_actual_allowable_arm_budget
module: CanonicalU3AdditionalUpperAndDirectLower1225
absorbed as: RectangularH3.ClaudeAuto.MD251 / RectangularH3.ClaudeAuto.MG251
```
∀ {a b c : ℕ} (T : ℕ),
  9 ≤ a →
    6 ≤ T →
      (8 + (a - 8) - 1) * 6 ≤ (a - 8) * T →
        T * 4 ≤ b - 6 →
          3 * a ≤ b →
            2 * (a + b - 2) ≤ c + 5 →
              c ≤ (a - 1) * (b - 1) →
                3 * b < a * b - RectangularH3.expected a b c →
                  2 * (a * b - RectangularH3.expected a b c) ≤ 7 * (b - 6) →
                    c + (a * b - RectangularH3.expected a b c) + 30 ≤ 6 * (a + b - 2) →
                      c + (a * b - RectangularH3.expected a b c) + 3 * (a + 3) ≤ RectangularH3.expected a b c →
                        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_seven_four_all_widths2135
module: SevenFourAllWidths2135
absorbed as: RectangularH3.ClaudeAuto.MD252 / RectangularH3.ClaudeAuto.MG252
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.sevenFourAllWidthsHit2135 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.grid1049
module: Pair1049
absorbed as: RectangularH3.ClaudeAuto.MD253 / RectangularH3.ClaudeAuto.MG253
```
∀ {a b c d E t z p q P Q x y : ℕ},
  RectangularH3.U2Sector40.Model1048 a b (RectangularH3.expected a b c) d E →
    RectangularH3.Strict a b c →
      5 ≤ a →
        E = RectangularH3.L a b + d →
          RectangularH3.deficit a b c = E →
            p + P ≤ b →
              2 ≤ p →
                0 < q →
                  0 < P →
                    0 < Q →
                      0 < t →
                        t < d →
                          z + 1 ≤ a - 3 →
                            p * d = q * E + t →
                              Q * E = P * d + (z + 1) →
                                (t + z) * (d + (a - 3)) ≤ E →
                                  t + z ≤ p →
                                    0 < x →
                                      0 < y →
                                        x * t ≤ y * (z + 1) →
                                          RectangularH3.expected a b c = x * p + y * P →
                                            RectangularH3.expected a b c - c = x * q + y * Q →
                                              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.two40
module: PivotMedium40
absorbed as: RectangularH3.ClaudeAuto.MD254 / RectangularH3.ClaudeAuto.MG254
```
∀ {a b c d n m k T : ℕ},
  RectangularH3.Strict a b c →
    12 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        4 * d < b →
          3 ≤ k →
            2 * k ≤ a + 1 →
              5 * k ≤ b →
                0 < m →
                  n ≤ m →
                    n * (b - (k - 1)) ≤ m * (b - (k - 1) - (k - 1)) →
                      m * (RectangularH3.L a b + 3 * d) ≤ n * k * d →
                        k ≤ T →
                          (a - 1) * k ≤ (a - (2 * k - 3)) * T →
                            3 * T ≤ b - k → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_eight_even_two_all2227
module: EightEvenTwoAllWidths2227
absorbed as: RectangularH3.ClaudeAuto.MD255 / RectangularH3.ClaudeAuto.MG255
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.eightEvenTwoAllHit2227 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.multiple1074
module: Regions1074
absorbed as: RectangularH3.ClaudeAuto.MD256 / RectangularH3.ClaudeAuto.MG256
```
∀ {a b c d j : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      2 ≤ j →
        j + 3 ≤ a →
          a ≤ d →
            4 * j + 2 ≤ RectangularH3.deficit a b c / d →
              d ≤ j * (RectangularH3.deficit a b c / d) + 1 →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.secondNear
module: PivotPeriod40
absorbed as: RectangularH3.ClaudeAuto.MD257 / RectangularH3.ClaudeAuto.MG257
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      b = a + 1 →
        RectangularH3.deficit a b c = RectangularH3.L a b + 2 →
          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.four40
module: PivotWidth40
absorbed as: RectangularH3.ClaudeAuto.MD258 / RectangularH3.ClaudeAuto.MG258
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    25000 ≤ b →
      b ≤ 4 * a → RectangularH3.deficit a b c ≤ 3 * b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Gale.u2_original_expected_large_d_grid_from_one_paying_ratio
module: U2OriginalGridAtNativeCriticalRankOnEveryReducedWidth1225
absorbed as: RectangularH3.ClaudeAuto.MD259 / RectangularH3.ClaudeAuto.MG259
```
∀ {a b c d P Q : ℕ},
  RectangularH3.Strict a b c →
    0 < d →
      b - a + 2 ≤ d →
        d + 2 ≤ b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            0 < Q →
              P ≤ b →
                P * d ≤ Q * RectangularH3.deficit a b c →
                  Q * RectangularH3.expected a b c ≤ P * (RectangularH3.expected a b c - c) →
                    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Packet.Multi.Spare.grid_slice
module: MidSpareCritical
absorbed as: RectangularH3.ClaudeAuto.MD260 / RectangularH3.ClaudeAuto.MG260
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Packet.Multi.Spare.Slice a b c (RectangularH3.expected a b c) ∨
        RectangularH3.Packet.Multi.Spare.Slice b a c (RectangularH3.expected a b c) →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.SmallW.Raw.MediumAA.consumeDirect
module: ThinAA1310
absorbed as: RectangularH3.ClaudeAuto.MD261 / RectangularH3.ClaudeAuto.MG261
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.deficit a b c = RectangularH3.L a b + d →
      0 < d →
        RectangularH3.SmallW.Raw.MediumAA.direct a b d → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.validCluster1062
module: Regions1062
absorbed as: RectangularH3.ClaudeAuto.MD262 / RectangularH3.ClaudeAuto.MG262
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.U2Sector40.clustered1062 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.pairedGrid43
module: PairGrid43
absorbed as: RectangularH3.ClaudeAuto.MD263 / RectangularH3.ClaudeAuto.MG263
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        a * a ≤ d →
          d * (d - 1) ≤ RectangularH3.deficit a b c →
            d = RectangularH3.deficit a b c % d + 1 →
              (RectangularH3.U2Sector40.squareLeft43 a b c d → RectangularH3.U2Sector40.linearInput43 a b c d) →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.medium40
module: PivotMedium40
absorbed as: RectangularH3.ClaudeAuto.MD264 / RectangularH3.ClaudeAuto.MG264
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    3500 ≤ b →
      b ≤ 4 * a →
        RectangularH3.deficit a b c ≤ 3 * b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            16 ≤ d → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.seven_below_seam_two_small_exact2227
module: SevenBelowSeamTwoFinal2227
absorbed as: RectangularH3.ClaudeAuto.MD265 / RectangularH3.ClaudeAuto.MG265
```
RectangularH3.GridSpan 7 11 14 36 →
  RectangularH3.GridSpan 7 12 14 38 →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        a ≤ 7 → c ≤ RectangularH3.L a b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.validated_grid_high_whole_diagonal
module: U1HighWholeFirstStandalone199
absorbed as: RectangularH3.ClaudeAuto.MD266 / RectangularH3.ClaudeAuto.MG266
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.HighWholeDiagonal a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.oneWidth1031
module: Wide1031
absorbed as: RectangularH3.ClaudeAuto.MD267 / RectangularH3.ClaudeAuto.MG267
```
∀ {a b c d : ℕ},
  RectangularH3.U2Sector40.PairClaim1028 →
    RectangularH3.Strict a b c →
      5 ≤ a →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          5 ≤ d →
            d.gcd (RectangularH3.deficit a b c) = 1 →
              RectangularH3.deficit a b c - b ≤ RectangularH3.deficit a b c / d →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Gale.u2_original_expected_grid_when_reduced_true_E_over_d_fits
module: U2OriginalGridAtNativeCriticalRankOnEveryReducedWidth1225
absorbed as: RectangularH3.ClaudeAuto.MD268 / RectangularH3.ClaudeAuto.MG268
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    0 < d →
      b - a + 2 ≤ d →
        d + 2 ≤ b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            RectangularH3.deficit a b c / (RectangularH3.deficit a b c).gcd d ≤ b →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.all_five_authentic_current_official_supply_terms_already_give_grid_in_every_order
module: U1AllSixAxisOrdersOfTheActualCurrentFiveOriginalPaidScopesAreUnconditionallyValidDec25
absorbed as: RectangularH3.ClaudeAuto.MD269 / RectangularH3.ClaudeAuto.MG269
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.ActualDPMinPairAndSoloDec25 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.dense40
module: PivotDense40
absorbed as: RectangularH3.ClaudeAuto.MD270 / RectangularH3.ClaudeAuto.MG270
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    40 ≤ a →
      156 ≤ b →
        RectangularH3.deficit a b c ≤ 3 * b →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            b ≤ 4 * d → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.flex1041
module: Flex1042
absorbed as: RectangularH3.ClaudeAuto.MD271 / RectangularH3.ClaudeAuto.MG271
```
∀ {a b c d m E p q k u : ℕ},
  RectangularH3.U2Sector40.PairClaim1041 →
    RectangularH3.Strict a b c →
      5 ≤ a →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          RectangularH3.deficit a b c = E →
            5 ≤ d →
              d < b - a + 2 →
                E % d ≤ (a - 3) * (E / d) →
                  E ≤ m * (d + (a - 3)) →
                    m * d + u ≤ E →
                      2 ≤ u →
                        u ≤ a - 3 →
                          2 ≤ k →
                            0 < q →
                              k * q < d →
                                q * E = p * d + 1 ∨ p * d = q * E + 1 →
                                  E - b ≤ (k - 1) * p →
                                    k * (d + (a - 3)) ≤ E →
                                      k ≤ p →
                                        k ≤ E - k * p →
                                          (p * d = q * E + 1 → k ≤ u) →
                                            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ReducedLeafInputs0013.braid
module: ReducedLeafInputs0013
absorbed as: RectangularH3.ClaudeAuto.MD272 / RectangularH3.ClaudeAuto.MG272
```
∀ {Q : ℕ → ℕ → ℕ → Prop},
  RectangularH3.ReducedLeafInputs0013 Q →
    ∀ {a b c : ℕ},
      RectangularH3.Strict a b c →
        Q a b c →
          RectangularH3.L a b + 5 ≤ c →
            3 * b < RectangularH3.deficit a b c →
              25 ≤ a →
                a ≤ 47 →
                  4 * a ≤ b →
                    b < 400 * a →
                      c ≤ RectangularH3.L a b + b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.interval1043
module: Extend1043
absorbed as: RectangularH3.ClaudeAuto.MD273 / RectangularH3.ClaudeAuto.MG273
```
∀ {a b c d u : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        5 ≤ d →
          d < b - a + 2 →
            2 ≤ u →
              u ≤ a - 3 →
                u ≤ RectangularH3.deficit a b c % d →
                  2 ≤ d - RectangularH3.deficit a b c % d →
                    RectangularH3.deficit a b c % d ≤ (a - 3) * (RectangularH3.deficit a b c / d) →
                      u * (d + (a - 3)) ≤ RectangularH3.deficit a b c →
                        3 * (RectangularH3.deficit a b c - b) + u ≤ RectangularH3.deficit a b c →
                          RectangularH3.deficit a b c - b ≤ (u - 1) * (2 * (RectangularH3.deficit a b c / d)) →
                            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_unit_remainder1550
module: UnitRemainderLeaf1550
absorbed as: RectangularH3.ClaudeAuto.MD274 / RectangularH3.ClaudeAuto.MG274
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.unitRemainderHit1550 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.pivotGrid
module: PivotCost40
absorbed as: RectangularH3.ClaudeAuto.MD275 / RectangularH3.ClaudeAuto.MG275
```
∀ {a b c d k n m i o T : ℕ},
  RectangularH3.Strict a b c →
    12 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        d ≤ b →
          2 * k ≤ a + 1 →
            5 * k ≤ b →
              0 < m →
                n ≤ m →
                  n * (b - (k - 1)) ≤ m * (b - (k - 1) - (k - 1)) →
                    m * (RectangularH3.L a b + 3 * d) ≤ n * k * d →
                      i + 2 ≤ k →
                        o = i + 2 + (k - (i + 2)) * (i + 1) →
                          o ≤ a →
                            k ≤ T →
                              (a - 1) * k ≤ (a - o) * T →
                                T * (i + 2) ≤ b - k →
                                  (i + 1) * (b - k) ≤ RectangularH3.deficit a b c →
                                    RectangularH3.deficit a b c ≤ (i + 2) * (b - k) →
                                      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.case3a_two_odd_residual_grid_1000
module: OddSecondActual1000
absorbed as: RectangularH3.ClaudeAuto.MD276 / RectangularH3.ClaudeAuto.MG276
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.sharedSpineCase3aTwoOddResidualHit1000 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.AxisGraph.strict_two_grid
module: Case3aTwoInteger0941
absorbed as: RectangularH3.ClaudeAuto.MD277 / RectangularH3.ClaudeAuto.MG277
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    13 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + 2 →
        (RectangularH3.expected a b c - c) * (RectangularH3.L a b % 2) ≤
            RectangularH3.expected a b c * RectangularH3.L a b - RectangularH3.deficit a b c * c →
          RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_case3a_d9_fixed_rank_1031
module: Case3aD9Plateau1031
absorbed as: RectangularH3.ClaudeAuto.MD278 / RectangularH3.ClaudeAuto.MG278
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.case3aD9FixedRankHit1031 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.third_exact_grouped_grid0031
module: ThirdPhysicalGroupSourceValid0031
absorbed as: RectangularH3.ClaudeAuto.MD279 / RectangularH3.ClaudeAuto.MG279
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.thirdExactGroupedHit0031 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.true_critical_grid_in_every_already_paid_upper_or_new_eleven_and_twelve_lower_dec25
module: Third198AloneAfterAllGenuineWholeElevenAndTwelveUpperAndNewElevenTwelveLowerAndNineDec25
absorbed as: RectangularH3.ClaudeAuto.MD280 / RectangularH3.ClaudeAuto.MG280
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    3 * b < RectangularH3.deficit a b c →
      RectangularH3.Backwards107.YearEnd.ThirdPaidWholeUpperAndElevenTwelveLowerDec25 a b c →
        RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Bank29.apply89
module: Grid89
absorbed as: RectangularH3.ClaudeAuto.MD281 / RectangularH3.ClaudeAuto.MG281
```
∀ {a b c j : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Bank29.Accept89 a b c j → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.grid_of_mixed_collision_short_hit1442
module: MixedCollisionShortArithmeticGrid1442
absorbed as: RectangularH3.ClaudeAuto.MD282 / RectangularH3.ClaudeAuto.MG282
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.mixedCollisionShortHit1225 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_six_short_one_all2101
module: WidthSixOneAll2101
absorbed as: RectangularH3.ClaudeAuto.MD283 / RectangularH3.ClaudeAuto.MG283
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.sixShortOneAllHit2101 a b c → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.true_nine_original_bank_room_grid_for_the_pure_scope_before_any_permutation
module: U3CanonicalTrueNineUpperWindowAsOneLiteralSharedSupplyInAllSixPhysicalAxisOrdersAfterFullGPlusDec26
absorbed as: RectangularH3.ClaudeAuto.MD284 / RectangularH3.ClaudeAuto.MG284
```
∀ {a b c : ℕ},
  RectangularH3.Backwards107.YearEnd.TrueNineUpperAllBankRoomOriginalDec26 a b c →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.YearEnd.u2_all_true_single_shared_second_excesses_up_to_the_third_last_width_from_the_original_four_rows_pay_the_critical_grid
module: CanonicalS1TrueFourAxisPositiveTailAndFullPaper679Dec26Part3
absorbed as: RectangularH3.ClaudeAuto.MD285 / RectangularH3.ClaudeAuto.MG285
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    3 ≤ d →
      d + 3 ≤ b →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          (a + b - 3) % d = 0 → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.U1AllOwner.true_sparse_integer_packet_sound
module: U1ExactSeamSparseDecisionWithoutSearchingScales
absorbed as: RectangularH3.ClaudeAuto.MD286 / RectangularH3.ClaudeAuto.MG286
```
∀ {a b c n t p u : ℕ},
  RectangularH3.Backwards107.U1AllOwner.TrueSparseSeamCounts a b c n t p u →
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.ThirdV.byCorr1239
module: Conclude1239
absorbed as: RectangularH3.ClaudeAuto.MD287 / RectangularH3.ClaudeAuto.MG287
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    4 ≤ a →
      0 < d →
        RectangularH3.deficit a b c = RectangularH3.L a b + d →
          RectangularH3.ThirdV.Corr715 a b (RectangularH3.deficit a b c) (RectangularH3.expected a b c) d
              (RectangularH3.L a b) →
            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.largeResidue42
module: Wave42
absorbed as: RectangularH3.ClaudeAuto.MD288 / RectangularH3.ClaudeAuto.MG288
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        7 ≤ d →
          a - 3 < RectangularH3.deficit a b c % d →
            d * (d - 1) ≤ RectangularH3.deficit a b c →
              2 ≤ d.gcd (RectangularH3.deficit a b c) ∨
                  d * RectangularH3.expected a b c + (RectangularH3.expected a b c - c) ≤
                    RectangularH3.deficit a b c * (RectangularH3.expected a b c - c) →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.case3a_low_divisible_grid_0925
module: Case3aLowInteger0925
absorbed as: RectangularH3.ClaudeAuto.MD289 / RectangularH3.ClaudeAuto.MG289
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    13 ≤ a →
      3 ≤ d →
        d ≤ 9 →
          RectangularH3.deficit a b c = RectangularH3.L a b + d →
            d ∣ RectangularH3.L a b → RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.valid_seven_short_three_even2101
module: WidthSevenThreeEven2101
absorbed as: RectangularH3.ClaudeAuto.MD290 / RectangularH3.ClaudeAuto.MG290
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    RectangularH3.Backwards107.sevenShortThreeEvenHit2101 a b c →
      RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.Backwards107.early_first_unbounded_rank_window0208
module: FirstLeafNoWidthThreshold0208
absorbed as: RectangularH3.ClaudeAuto.MD291 / RectangularH3.ClaudeAuto.MG291
```
∀ {a b c : ℕ},
  RectangularH3.Strict a b c →
    c ≤ RectangularH3.L a b + 4 →
      ¬RectangularH3.Backwards107.shortEarlyClosedHit1442 a b c →
        RectangularH3.Backwards107.earlySqrtResidual2135 a b c →
          (RectangularH3.Backwards107.earlyFirstAxisSharp0208 a b c →
              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)) →
            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.highResidue43
module: LowEdge43
absorbed as: RectangularH3.ClaudeAuto.MD292 / RectangularH3.ClaudeAuto.MG292
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        a * a ≤ d →
          d * (d - 1) ≤ RectangularH3.deficit a b c →
            (a - 1) * (d - RectangularH3.deficit a b c % d) < d →
              ¬RectangularH3.deficit a b c / d + 1 ∣ a * (a - 2 + d) →
                RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.U2Sector40.far42
module: Pole42
absorbed as: RectangularH3.ClaudeAuto.MD293 / RectangularH3.ClaudeAuto.MG293
```
∀ {a b c d : ℕ},
  RectangularH3.Strict a b c →
    5 ≤ a →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        2 ≤ d →
          a * (a - 2 + d) * d ≤ RectangularH3.deficit a b c →
            RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

## RectangularH3.PaperPencil.u2_any_unrounded_integral_bank_pays_original_Gale_grid_throughout_the_low_defect_range_at_both_true_rank_denominators
module: U2CanonicalTruePositiveRankDenominatorsOfAllSecondLeafIntegerRectanglesDec25
absorbed as: RectangularH3.ClaudeAuto.MD294 / RectangularH3.ClaudeAuto.MG294
```
∀ {a b c d k : ℕ},
  RectangularH3.Strict a b c →
    0 < d →
      RectangularH3.deficit a b c = RectangularH3.L a b + d →
        RectangularH3.deficit a b c ≤ 3 * b →
          3 ≤ k →
            k ≤ a →
              k ≤ b →
                RectangularH3.deficit a b c + 4 ≤ RectangularH3.expected a b c →
                  RectangularH3.deficit a b c ^ 2 ≤ RectangularH3.expected a b c * d →
                    RectangularH3.deficit a b c ^ 2 ≤ RectangularH3.expected a b c * RectangularH3.L a b →
                      (b - (k - 1)) * RectangularH3.deficit a b c ^ 2 ≤
                          k * (b - (k - 1) - (k - 1)) * d * RectangularH3.L a b →
                        k - 1 ≤ b - (k - 1) →
                          ∀ (mark : Fin k ↪ Fin (RectangularH3.expected a b c)),
                            RectangularH3.PaperPencil.Paper721ActualWholeAliasedBank1753 a b
                                (RectangularH3.expected a b c) (Fin (RectangularH3.expected a b c - c)) (Fin k)
                                (Fin (a - k)) (Fin (b - k)) mark →
                              RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

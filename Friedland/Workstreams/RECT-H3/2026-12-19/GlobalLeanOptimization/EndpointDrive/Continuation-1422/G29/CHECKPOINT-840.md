# 840 combined physical and Padé checkpoint

Portable 20261221T053501Z-22sealed.tar.gz SHA-256 762110ae262f0241a6b277eb40aea6e731dd6f7575676c6892c3fa87254d8c11; outer SHA, internal SHA256SUMS, additive restore verified. Baseline archive 808 SHA c89b7bab812058d032cf9f80df77366ac5a8d2018fd07ec411ef2dc4b51bc1e8.

RectangularH3.Krylov.TemporalCompact01L.first_eight_hundred_forty_actual_joined :
  G29Temporal32At808_01L.at840Last = (exactScaled^840).mulVec actualInitial ∧
  ∀ k<840, observed840 k = moments exactScaled actualObserver actualInitial k.
RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix840_physical (k : ℕ) (hk : k<840) :
  (digit (2^40) packedmoments k : ZMod 1009) = moments exactScaled actualObserver actualInitial k.

Actual strict3.358/K5.547s object 846adfbc30779512b5f3db5dddf58184d0169a054cffb92757991702e94c422e; prefix strict3.032/K5.121s object f7f2dae43b0f93b81757a4cdc69094d975cc40c49a862dff731b0f284b704ed0. Only [propext, Classical.choice, Quot.sound]. Sources under archive payload; raw receipts payload/log/{G29Temporal01LActual840Joined,G29Small01LeftPolyPrefix840}.{strict,kernel,log,kernel.log}.

Full 22/22 deterministic window: strict137.451/K109.630 s, guard availability wait473.590 s and hold248.900 s; peaks3,303,188/2,847,948 KiB. No accepted predecessor replay. 1,242 remaining moments =39 windows (including final 26) for first residual's 2,082-input det proof. No new determinant, grouped block, GridSpan or official cut.

Next872 generated only in 0.270 s. Archive next872-generated-only.tar.gz SHA ba7756f0cc6914705cf6c14ada1dd313fb09fb0123c387f42968dcd8255b149f. Extract into h3-g29-rehydrate/left32 as next840 after restoring prior 840 durable seal, in exact existing toolchain/overlay. Verify SOURCE-SHA256 in next840, mkdir -p obj log, then bash run.sh under standard sole-run guard. No 872 verification started; continuation exclusive lock checked available at 14:35:14 JST. Dependency safeguards and no overwrites are in seal840.py and archive restore.py.

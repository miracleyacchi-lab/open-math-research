# Combined physical and Padé 872
Archive 20261221T060027Z-22sealed.tar.gz SHA-256 3a2093e908fb612479af0971f9087ce4513d60801965de08bc5f1c1c403bfd0b. Outer and inner manifests checked; restore.py checked additive recovery. Baseline seal of 840: 762110ae262f0241a6b277eb40aea6e731dd6f7575676c6892c3fa87254d8c11.
RectangularH3.Krylov.TemporalCompact01L.first_eight_hundred_seventy_two_actual_joined :
  G29Temporal32At840_01L.at872Last = (exactScaled^872).mulVec actualInitial ∧
  ∀ k<872, observed872 k = moments exactScaled actualObserver actualInitial k.
RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix872_physical (k : ℕ) (hk : k<872) :
  (digit (2^40) packedmoments k : ZMod 1009) = moments exactScaled actualObserver actualInitial k.
Strict/K respectively 3.590/5.362 and 3.265/5.595 s. Objects SHA-256 03db6c31e672a8c654a5ac36e75bb04bbec70ed8f2e6d2e6d3c2fb556423e958 and 4b1091b4fdd48db93379bbe5116c58c03a87f0bdabc1076465c03b949b0df618. Both exactly propext, Classical.choice, Quot.sound. Sources payload/{G29Temporal01LActual872Joined,G29Small01LeftPolyPrefix872}.lean and raw receipts payload/log/{G29Temporal01LActual872Joined,G29Small01LeftPolyPrefix872}.{strict,kernel,log,kernel.log}.
Strict134.281s/K111.000s, separate guard wait601.124s/hold247.149s, peaks3301256/2847888 KiB, 22/22. No previous accepted work replayed. Old-route 1210 moments remain to verify first determinant (38 windows, final26). No newly completed determinant, grouped G29 block or official cut.

Next904 is generated-only (0.370s). Archive next904-generated-only.tar.gz SHA cd1c83542f9fdd6c26ff537a0a2488f75c419daa023336f77fd2d5985aa1a413. Verify archive hash; restore the 872 delta on the original pinned G29 layout; extract as h3-g29-rehydrate/left32/next872, verify SOURCE-SHA256 and create obj/log directories. Use original run.sh with exclusive worker lock. No 904 validation started; no active original worker at 15:00:38 JST.

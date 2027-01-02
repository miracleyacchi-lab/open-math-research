import U2Table1583
import U2PackSound
import U2DoubleSolve
import U2P5_7_15
import U2P5_8_16
import U2P5_8_18
import U2P5_9_18
import U2P5_9_19
import U2P5_10_19
import U2P5_10_21
import U2P5_10_23
import U2P5_11_19
import U2Double5_11_21
import U2P5_11_22
import U2P5_11_24
import U2P5_11_26
import U2Double5_12_21
import U2P5_12_22
import U2Double5_12_24
import U2P5_12_25
import U2Double5_13_21
import U2P5_13_22
import U2Double5_13_24
import U2P5_14_22
import U2P6_6_15
import U2P6_7_16
import U2P6_7_17
import U2P6_7_19
import U2P6_8_18
import U2P6_8_20
import U2P6_8_21
import U2P6_9_18
import U2P6_9_20
import U2P6_9_22
import U2P6_9_23
import U2P6_9_26
import U2P6_10_19
import U2P6_10_21
import U2P6_10_22
import U2P6_10_24
import U2P6_10_26
import U2P6_11_20
import U2P6_11_21
import U2P6_11_23
import U2P6_12_21
import U2P7_7_17
import U2P7_7_18
import U2P7_7_20
import U2P7_7_22
import U2P7_8_18
import U2P7_8_20
import U2P7_8_21
import U2P7_8_23
import U2P7_8_25
import U2P7_8_27
import U2P7_9_19
import U2P7_9_21
import U2P7_9_22
import U2P7_9_24
import U2P7_10_20
import U2P7_10_21
import U2P7_10_22
import U2P8_8_23
import U2P8_8_24
namespace RectangularH3.U2Jan.Check1583
open Binary
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
theorem grid {a b c : ℕ} (f : CertificateScope.finite a b c) (vol : a*b*c≤1583) :
    GridSpan a b c (expected a b c) := by
  have h := inside f vol
  simp only [table,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact packed_grid (a:=5) (b:=7) (c:=15) (r:=21) (by decide) pass5_7_15
  · exact packed_grid (a:=5) (b:=8) (c:=16) (r:=24) (by decide) pass5_8_16
  · exact packed_grid (a:=5) (b:=8) (c:=18) (r:=25) (by decide) pass5_8_18
  · exact packed_grid (a:=5) (b:=9) (c:=18) (r:=27) (by decide) pass5_9_18
  · exact packed_grid (a:=5) (b:=9) (c:=19) (r:=28) (by decide) pass5_9_19
  · exact packed_grid (a:=5) (b:=10) (c:=19) (r:=30) (by decide) pass5_10_19
  · exact packed_grid (a:=5) (b:=10) (c:=21) (r:=31) (by decide) pass5_10_21
  · exact packed_grid (a:=5) (b:=10) (c:=23) (r:=32) (by decide) pass5_10_23
  · exact packed_grid (a:=5) (b:=11) (c:=19) (r:=32) (by decide) pass5_11_19
  · exact Double.via_solve (a:=5) (b:=11) (c:=21) (r:=33) (h:=2442) (n:=2310) (by decide) (by decide) (by decide) Double.Data5_11_21.certificate
  · exact packed_grid (a:=5) (b:=11) (c:=22) (r:=34) (by decide) pass5_11_22
  · exact packed_grid (a:=5) (b:=11) (c:=24) (r:=35) (by decide) pass5_11_24
  · exact packed_grid (a:=5) (b:=11) (c:=26) (r:=36) (by decide) pass5_11_26
  · exact Double.via_solve (a:=5) (b:=12) (c:=21) (r:=35) (h:=2660) (n:=2520) (by decide) (by decide) (by decide) Double.Data5_12_21.certificate
  · exact packed_grid (a:=5) (b:=12) (c:=22) (r:=36) (by decide) pass5_12_22
  · exact Double.via_solve (a:=5) (b:=12) (c:=24) (r:=37) (h:=3034) (n:=2880) (by decide) (by decide) (by decide) Double.Data5_12_24.certificate
  · exact packed_grid (a:=5) (b:=12) (c:=25) (r:=38) (by decide) pass5_12_25
  · exact Double.via_solve (a:=5) (b:=13) (c:=21) (r:=37) (h:=2886) (n:=2730) (by decide) (by decide) (by decide) Double.Data5_13_21.certificate
  · exact packed_grid (a:=5) (b:=13) (c:=22) (r:=38) (by decide) pass5_13_22
  · exact Double.via_solve (a:=5) (b:=13) (c:=24) (r:=39) (h:=3276) (n:=3120) (by decide) (by decide) (by decide) Double.Data5_13_24.certificate
  · exact packed_grid (a:=5) (b:=14) (c:=22) (r:=40) (by decide) pass5_14_22
  · exact packed_grid (a:=6) (b:=6) (c:=15) (r:=22) (by decide) pass6_6_15
  · exact packed_grid (a:=6) (b:=7) (c:=16) (r:=25) (by decide) pass6_7_16
  · exact packed_grid (a:=6) (b:=7) (c:=17) (r:=26) (by decide) pass6_7_17
  · exact packed_grid (a:=6) (b:=7) (c:=19) (r:=27) (by decide) pass6_7_19
  · exact packed_grid (a:=6) (b:=8) (c:=18) (r:=29) (by decide) pass6_8_18
  · exact packed_grid (a:=6) (b:=8) (c:=20) (r:=30) (by decide) pass6_8_20
  · exact packed_grid (a:=6) (b:=8) (c:=21) (r:=31) (by decide) pass6_8_21
  · exact packed_grid (a:=6) (b:=9) (c:=18) (r:=32) (by decide) pass6_9_18
  · exact packed_grid (a:=6) (b:=9) (c:=20) (r:=33) (by decide) pass6_9_20
  · exact packed_grid (a:=6) (b:=9) (c:=22) (r:=34) (by decide) pass6_9_22
  · exact packed_grid (a:=6) (b:=9) (c:=23) (r:=35) (by decide) pass6_9_23
  · exact packed_grid (a:=6) (b:=9) (c:=26) (r:=36) (by decide) pass6_9_26
  · exact packed_grid (a:=6) (b:=10) (c:=19) (r:=35) (by decide) pass6_10_19
  · exact packed_grid (a:=6) (b:=10) (c:=21) (r:=36) (by decide) pass6_10_21
  · exact packed_grid (a:=6) (b:=10) (c:=22) (r:=37) (by decide) pass6_10_22
  · exact packed_grid (a:=6) (b:=10) (c:=24) (r:=38) (by decide) pass6_10_24
  · exact packed_grid (a:=6) (b:=10) (c:=26) (r:=39) (by decide) pass6_10_26
  · exact packed_grid (a:=6) (b:=11) (c:=20) (r:=38) (by decide) pass6_11_20
  · exact packed_grid (a:=6) (b:=11) (c:=21) (r:=39) (by decide) pass6_11_21
  · exact packed_grid (a:=6) (b:=11) (c:=23) (r:=40) (by decide) pass6_11_23
  · exact packed_grid (a:=6) (b:=12) (c:=21) (r:=41) (by decide) pass6_12_21
  · exact packed_grid (a:=7) (b:=7) (c:=17) (r:=29) (by decide) pass7_7_17
  · exact packed_grid (a:=7) (b:=7) (c:=18) (r:=30) (by decide) pass7_7_18
  · exact packed_grid (a:=7) (b:=7) (c:=20) (r:=31) (by decide) pass7_7_20
  · exact packed_grid (a:=7) (b:=7) (c:=22) (r:=32) (by decide) pass7_7_22
  · exact packed_grid (a:=7) (b:=8) (c:=18) (r:=33) (by decide) pass7_8_18
  · exact packed_grid (a:=7) (b:=8) (c:=20) (r:=34) (by decide) pass7_8_20
  · exact packed_grid (a:=7) (b:=8) (c:=21) (r:=35) (by decide) pass7_8_21
  · exact packed_grid (a:=7) (b:=8) (c:=23) (r:=36) (by decide) pass7_8_23
  · exact packed_grid (a:=7) (b:=8) (c:=25) (r:=37) (by decide) pass7_8_25
  · exact packed_grid (a:=7) (b:=8) (c:=27) (r:=38) (by decide) pass7_8_27
  · exact packed_grid (a:=7) (b:=9) (c:=19) (r:=37) (by decide) pass7_9_19
  · exact packed_grid (a:=7) (b:=9) (c:=21) (r:=38) (by decide) pass7_9_21
  · exact packed_grid (a:=7) (b:=9) (c:=22) (r:=39) (by decide) pass7_9_22
  · exact packed_grid (a:=7) (b:=9) (c:=24) (r:=40) (by decide) pass7_9_24
  · exact packed_grid (a:=7) (b:=10) (c:=20) (r:=40) (by decide) pass7_10_20
  · exact packed_grid (a:=7) (b:=10) (c:=21) (r:=41) (by decide) pass7_10_21
  · exact packed_grid (a:=7) (b:=10) (c:=22) (r:=42) (by decide) pass7_10_22
  · exact packed_grid (a:=8) (b:=8) (c:=23) (r:=40) (by decide) pass8_8_23
  · exact packed_grid (a:=8) (b:=8) (c:=24) (r:=41) (by decide) pass8_8_24

theorem remainder (large : ∀ a b c, CertificateScope.finite a b c → 1583<a*b*c →
    GridSpan a b c (expected a b c)) :
    ∀ a b c, CertificateScope.finite a b c → GridSpan a b c (expected a b c) := by
  intro a b c f
  rcases le_or_gt (a*b*c) 1583 with v|v
  · exact grid f v
  exact large a b c f v

#print axioms grid
#print axioms remainder
end RectangularH3.U2Jan.Check1583

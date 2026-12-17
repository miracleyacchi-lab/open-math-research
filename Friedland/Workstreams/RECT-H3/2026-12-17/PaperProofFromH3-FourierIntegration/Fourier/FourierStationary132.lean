import FourierDispatchLight132
import FourierMainProvider132
import FourierShortProvider132

/-! Constant-size proof term applying the three independently checked pieces. -/
namespace RectangularH3.FortyEight.Mixed
open RectangularH3.FortyEight.Mixed.Fourier129

theorem stationary_fourier_code_open132 {a b c : ℕ} (ha : 10 ≤ a)
    (hs : Strict a b c) (hc : L a b < c) :
    Contact.Generic (fun z : Raw (expected a b c) a b c => Function.Injective (codedSecond z)) :=
  stationary_of_providers132 main_geometry132 short_geometry132 ha hs hc

#print axioms stationary_fourier_code_open132
end RectangularH3.FortyEight.Mixed

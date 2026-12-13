# RECT-H2: interval Hall focused verification
Original source cdf0c916 §3 and canonical paper 2c864453 §2(a), §6. The existing 214-line draft (blob 3c2b336af46ef20ee2b2b8f9febadb3f95b80e33) is registered unchanged.
- mixed_density_bound: compare ceilings via cross multiplication and verified FourierDensity.floor_add_ge_ceil.
- slots, mem_slots, slots_mono, linear_hall_count: split at an omitted integer position and add cardinalities of disjoint neighbor components using strong induction.
- linear_matching: Mathlib finite Hall theorem for the linear chart.
DAG: FourierDensity -> mixed_density_bound -> concrete balanced cardinalities (pending) -> linear_hall_count -> cyclic rotation at an omitted slot and full orbit case (pending) -> Hall matching -> FourierCyclicOrder.band_det_ne_zero -> Fourier rank and castling -> Laurent actual-factor repair / secondary HIGH LOW / diagonal Hall-Rado / finite lifts / common-factor gluing / grid -> exact H2.
No extra geometric hypothesis or change of proof architecture. The linear chart cannot be mistaken for the full cyclic theorem: each subset may need a different cut. Full unconditional target remains incomplete.

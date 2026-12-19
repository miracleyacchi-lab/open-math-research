import CenteredOrientedCatalogueBase
namespace RectangularH3.Packet.OrientedCatalogue
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
def rows_hall00 : List Row := [(25,28,65,true,true), (26,72,131,true,true), (27,76,147,true,true), (28,49,116,true,true), (29,40,95,true,true), (29,88,163,true,true), (32,102,193,true,true), (33,71,157,true,true), (33,120,205,true,true), (34,129,204,true,true), (37,147,267,true,true)]
theorem rows_ok_hall00 : rows_hall00.all checkRow=true := by decide +kernel
theorem rows_grid_hall00 (u : Row) (h : u∈rows_hall00) :
    GridSpan u.1 u.2.1 u.2.2.1 (expected u.1 u.2.1 u.2.2.1) :=
  checkRow_grid u (List.all_eq_true.mp rows_ok_hall00 u h)
#print axioms rows_grid_hall00
end RectangularH3.Packet.OrientedCatalogue

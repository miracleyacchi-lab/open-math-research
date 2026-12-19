import CenteredOrientedCatalogueBase
namespace RectangularH3.Packet.OrientedCatalogue
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
def rows_pos06 : List Row := [(47,121,293,true,true), (47,127,213,true,true), (47,128,255,true,true), (47,130,282,true,true), (47,132,239,true,true), (47,138,191,true,true), (47,138,208,true,true), (47,138,323,true,true), (47,147,283,true,true), (47,148,239,true,true), (47,148,311,true,true), (47,152,266,true,true), (47,155,353,true,true), (47,160,233,true,true), (47,161,215,true,true), (47,166,311,true,true), (47,166,340,true,true), (47,169,265,true,true), (47,172,293,true,true), (47,172,383,true,true), (47,182,258,true,true), (47,184,239,true,true), (47,184,369,true,true), (47,185,339,true,true)]
theorem rows_ok_pos06 : rows_pos06.all checkRow=true := by decide +kernel
theorem rows_grid_pos06 (u : Row) (h : u∈rows_pos06) :
    GridSpan u.1 u.2.1 u.2.2.1 (expected u.1 u.2.1 u.2.2.1) :=
  checkRow_grid u (List.all_eq_true.mp rows_ok_pos06 u h)
#print axioms rows_grid_pos06
end RectangularH3.Packet.OrientedCatalogue

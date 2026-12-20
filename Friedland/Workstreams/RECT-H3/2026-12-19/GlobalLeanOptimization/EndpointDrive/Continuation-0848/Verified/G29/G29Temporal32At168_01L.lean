import G29Temporal32At168_01LRows0
import G29Temporal32At168_01LRows64
import G29Temporal32At168_01LRows128
import G29Temporal32At168_01LRows192
import G29Temporal32At168_01LRows256
import G29Temporal32At168_01LRows320
import G29Temporal32At168_01LRows384
import G29Temporal32At168_01LRows448
import G29Temporal32At168_01LRows512
import G29Temporal32At168_01LRows576
import G29Temporal32At168_01LRows640
import G29Temporal32At168_01LRows704
import G29Temporal32At168_01LRows768
import G29Temporal32At168_01LRows832
import G29Temporal32At168_01LRows896
import G29Temporal32At168_01LRows960
import G29Temporal32At168_01LRows1024
namespace RectangularH3.Krylov.G29Temporal32At168_01L
theorem checked_rows : (List.range n).all rowOK=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range.mp hi
  change i < 1041 at h
  by_cases h0 : i < 64
  · exact rowOK_of_range 0 64 checkedPackedRows0 i (by omega) h0
  by_cases h64 : i < 128
  · exact rowOK_of_range 64 64 checkedPackedRows64 i (by omega) h64
  by_cases h128 : i < 192
  · exact rowOK_of_range 128 64 checkedPackedRows128 i (by omega) h128
  by_cases h192 : i < 256
  · exact rowOK_of_range 192 64 checkedPackedRows192 i (by omega) h192
  by_cases h256 : i < 320
  · exact rowOK_of_range 256 64 checkedPackedRows256 i (by omega) h256
  by_cases h320 : i < 384
  · exact rowOK_of_range 320 64 checkedPackedRows320 i (by omega) h320
  by_cases h384 : i < 448
  · exact rowOK_of_range 384 64 checkedPackedRows384 i (by omega) h384
  by_cases h448 : i < 512
  · exact rowOK_of_range 448 64 checkedPackedRows448 i (by omega) h448
  by_cases h512 : i < 576
  · exact rowOK_of_range 512 64 checkedPackedRows512 i (by omega) h512
  by_cases h576 : i < 640
  · exact rowOK_of_range 576 64 checkedPackedRows576 i (by omega) h576
  by_cases h640 : i < 704
  · exact rowOK_of_range 640 64 checkedPackedRows640 i (by omega) h640
  by_cases h704 : i < 768
  · exact rowOK_of_range 704 64 checkedPackedRows704 i (by omega) h704
  by_cases h768 : i < 832
  · exact rowOK_of_range 768 64 checkedPackedRows768 i (by omega) h768
  by_cases h832 : i < 896
  · exact rowOK_of_range 832 64 checkedPackedRows832 i (by omega) h832
  by_cases h896 : i < 960
  · exact rowOK_of_range 896 64 checkedPackedRows896 i (by omega) h896
  by_cases h960 : i < 1024
  · exact rowOK_of_range 960 64 checkedPackedRows960 i (by omega) h960
  exact rowOK_of_range 1024 17 checkedPackedRows1024 i (by omega) h
#print axioms checked_rows
end RectangularH3.Krylov.G29Temporal32At168_01L

from pathlib import Path
import numpy as np,sys
d=Path(__file__).resolve().parent;w=d/'work';z=np.load(d/'n4-41-lu/charts.npz');a=np.load(d/'N4-prime1009-41-54-sharp-channel-band3.npz')
x=a['x'];y=a['y'];v=z['row'];piv=z['piv'];H=z['left'].astype(np.int64);I=np.eye(133,dtype=np.int64);E=(x[:,:,None]*y[:,None,:]).reshape(133,256)%1009;A=E[np.ix_(v,piv)];prod=H@A;assert np.array_equal(prod%1009,I);Q=(prod-I)//1009
def word(row,k):return sum(int(v)<<(k*j) for j,v in enumerate(row))
def arr(name,li):return 'def '+name+' : Array Nat := #['+',\n'.join(str(n) for n in li)+']\n'
s='''import U1PhysicalOriginal41By54FullFloorAndRank133OnExplicitMarksToHistoricalHitAndGridDec27
import U1Prime1009OriginalMarkedMinorAtUpTo4096RowsUsesExactPacked32BitRowProductsWithNoCarryDec27
namespace RectangularH3.Backwards107.YearEnd.N4Original041Dec27
open Matrix RectangularH3.Packet.G29Packed RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27
open scoped Matrix BigOperators
set_option maxRecDepth 20000
'''
for name,array,k in [('a10',A,10),('h10',H,10),('a32',A,32),('q22',Q,22)]:s+=arr('simple133'+name,[word(row,k) for row in array])
for name,vec in [('row',v),('px',piv//16),('py',piv%16)]:s+=arr('simple133'+name,vec)
s+='''
def markRow (i:Fin 133):Fin 133:=⟨simple133row[i.val]!%133, Nat.mod_lt _ (by decide)⟩
def markX (j:Fin 133):Fin 16:=⟨simple133px[j.val]!%16, Nat.mod_lt _ (by decide)⟩
def markY (j:Fin 133):Fin 16:=⟨simple133py[j.val]!%16, Nat.mod_lt _ (by decide)⟩
def trueMinorAt133OriginalMarkedRows : Matrix (Fin 133) (Fin 133) F:=
 fun i j=>xx (markRow i) (markX j)*yy (markRow i) (markY j)
def actual130ProductNat (i j:Fin 133):ℕ:=
 (pureEntry10 xWords (markRow i).val (markX j).val * pureEntry10 yWords (markRow i).val (markY j).val)%1009
theorem original_natural_record_is_the_unmodified_product_at_each_actual_mark_dec27 (i j:Fin 133):
 (actual130ProductNat i j:F)=trueMinorAt133OriginalMarkedRows i j:=by
 simp only [actual130ProductNat,ZMod.natCast_mod,Nat.cast_mul,trueMinorAt133OriginalMarkedRows,xx,yy,x,y,rd10,Int.cast_natCast,pureEntry10]
def simple133checks (i:Fin 133):Bool := decide (
 (∀j:Fin 133, actual130ProductNat i j=pureEntry10 simple133a10 i.val j.val) ∧
 (pack 4294967296 (List.ofFn (fun j:Fin 133=>pureEntry10 simple133a10 i.val j.val))=simple133a32[i.val]!) ∧
 (∑j:Fin 133,pureEntry10 simple133h10 i.val j.val*simple133a32[j.val]!) =
    pack 4294967296 (List.ofFn (unitDigit i))+
    1009*pack 4294967296 (List.ofFn (fun j:Fin 133=>quotient22 simple133q22 i.val j.val)))
theorem the_full_native_133_row_by_133_selected_actual_product_minor_has_a_true_left_inverse_if_its_exact_row_receipts_are_verified_dec27
 (h:∀i,simple133checks i=true):
 (Matrix.of fun (i j:Fin 133)=>(pureEntry10 simple133h10 i.val j.val:F))*trueMinorAt133OriginalMarkedRows=1:=by
 have hs(i:Fin 133):=of_decide_eq_true (h i)
 have eq: trueMinorAt133OriginalMarkedRows=Matrix.of (fun (i j:Fin 133)=>(pureEntry10 simple133a10 i.val j.val:F)):=by
  ext i j
  rw[←original_natural_record_is_the_unmodified_product_at_each_actual_mark_dec27,(hs i).1 j]
  rfl
 rw[eq]
 exact a_true_left_inverse_over_1009_from_all_packed_32bit_rows_up_to_4096_terms_dec27 (k:=133) (n:=133) (by decide)
    simple133h10 simple133a10 simple133q22 simple133a32 (fun i=>(hs i).2.1) (fun i=>(hs i).2.2)
#print axioms the_full_native_133_row_by_133_selected_actual_product_minor_has_a_true_left_inverse_if_its_exact_row_receipts_are_verified_dec27
end RectangularH3.Backwards107.YearEnd.N4Original041Dec27
'''
name='U1ExactBackwards133By133PhysicalProductPivotFromAllOriginalMarksAtTheTrueN4RawChartDec27';(w/(name+'.lean')).write_text(s)
for lo,hi in [(i,min(i+7,133)) for i in range(0,133,7)]:
 mod=f'U1ActualRawMinor133AtTheOriginalFirst041MarksRows{lo:03d}Through{hi-1:03d}Dec27'
 ss=f'''import {name}
namespace RectangularH3.Backwards107.YearEnd.N4Original041Dec27
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem original_product_133_chart_lu_rows_{lo}_through_{hi-1}_dec27 :
 ∀ t:Fin {hi-lo},simple133checks ⟨{lo}+t.val,by omega⟩=true:=by decide
#print axioms original_product_133_chart_lu_rows_{lo}_through_{hi-1}_dec27
end RectangularH3.Backwards107.YearEnd.N4Original041Dec27
'''
 (w/(mod+'.lean')).write_text(ss)
print(name,len(s.encode()),'19 coupled original mark/packed left-inverse row shards')

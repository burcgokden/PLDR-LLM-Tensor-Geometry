module
public import RealCore.Binary.Row0
public import RealCore.Binary.Row1
public import RealCore.Binary.Row2
public import RealCore.Binary.Row3
public import RealCore.Binary.Row4
public import RealCore.Binary.Row5
public import RealCore.Binary.Row6
public import RealCore.Binary.Row7
public import RealCore.Binary.Row8
public import RealCore.Binary.Row9
public import RealCore.Binary.Row10
public import RealCore.Binary.Row11
public import RealCore.Binary.Row12
public import RealCore.Binary.Row13
public import RealCore.Binary.Row14
public import RealCore.Binary.Row15
public import RealCore.Binary.Row16
public import RealCore.Binary.Row17
public import RealCore.Binary.Row18
public import RealCore.Binary.Row19
public import RealCore.Binary.Row20
public import RealCore.Binary.Row21
public import RealCore.Binary.Row22
public import RealCore.Binary.Row23
public import RealCore.Binary.Row24
public import RealCore.Binary.Row25
public import RealCore.Binary.Row26
public import RealCore.Binary.Row27
public import RealCore.Binary.Row28
public import RealCore.Binary.Row29
public import RealCore.Binary.Row30
public import RealCore.Binary.Row31

@[expose] public section
noncomputable section
namespace IntegralSlices.Binary

def rows (t : Fin 32) : List Entry :=
  ![row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31] t

theorem rows_ok (t : Fin 32) : checked data t.val (rows t) = true := by
  fin_cases t
  · exact row0_ok
  · exact row1_ok
  · exact row2_ok
  · exact row3_ok
  · exact row4_ok
  · exact row5_ok
  · exact row6_ok
  · exact row7_ok
  · exact row8_ok
  · exact row9_ok
  · exact row10_ok
  · exact row11_ok
  · exact row12_ok
  · exact row13_ok
  · exact row14_ok
  · exact row15_ok
  · exact row16_ok
  · exact row17_ok
  · exact row18_ok
  · exact row19_ok
  · exact row20_ok
  · exact row21_ok
  · exact row22_ok
  · exact row23_ok
  · exact row24_ok
  · exact row25_ok
  · exact row26_ok
  · exact row27_ok
  · exact row28_ok
  · exact row29_ok
  · exact row30_ok
  · exact row31_ok

end IntegralSlices.Binary

import RiseRowData.Part00
import RiseRowData.Part01
import RiseRowData.Part02
import RiseRowData.Part03

namespace CollatzRiseRowTable
open CollatzRiseRows
set_option maxHeartbeats 4500000
set_option maxRecDepth 100000

private theorem s6_5 : Covers 5 6 := two 5 6 s12_5 s12_11
private theorem s3_2 : Covers 2 3 := two 2 3 s6_2 s6_5
private theorem s72_7 : Covers 7 72 := two 7 72 s144_7 s144_79
private theorem s36_7 : Covers 7 36 := two 7 36 s72_7 s72_43
private theorem s12_7 : Covers 7 12 := three 7 12 s36_7 s36_19 s36_31
private theorem s6_7 : Covers 7 6 := two 7 6 s12_7 s12_13
private theorem s3_4 : Covers 4 3 := two 4 3 s6_4 s6_7
theorem s1_2 : Covers 2 1 := three 2 1 s3_2 s3_3 s3_4
end CollatzRiseRowTable

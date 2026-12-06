import OneOddTable.Part00
import OneOddTable.Part01
import OneOddTable.Part02
import OneOddTable.Part03
import OneOddTable.Part04
import OneOddTable.Part05
import OneOddTable.Part06
import OneOddTable.Part07
import OneOddTable.Part08
import OneOddTable.Part09
import OneOddTable.Part10
import OneOddTable.Part11

namespace CollatzOneOddTable
open CollatzOneOddWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

private theorem c2_2 : Covers 2 2 := two 2 2 c4_2 c4_4
private theorem c2592_315 : Covers 315 2592 := three 315 2592 c7776_315 c7776_2907 c7776_5499
private theorem c1296_315 : Covers 315 1296 := two 315 1296 c2592_315 c2592_1611
private theorem c432_315 : Covers 315 432 := three 315 432 c1296_315 c1296_747 c1296_1179
private theorem c144_27 : Covers 27 144 := three 27 144 c432_27 c432_171 c432_315
private theorem c1728_795 : Covers 795 1728 := two 795 1728 c3456_795 c3456_2523
private theorem c864_795 : Covers 795 864 := two 795 864 c1728_795 c1728_1659
private theorem c432_363 : Covers 363 432 := two 363 432 c864_363 c864_795
private theorem c144_75 : Covers 75 144 := three 75 144 c432_75 c432_219 c432_363
private theorem c864_411 : Covers 411 864 := three 411 864 c2592_411 c2592_1275 c2592_2139
private theorem c288_123 : Covers 123 288 := three 123 288 c864_123 c864_411 c864_699
private theorem c144_123 : Covers 123 144 := two 123 144 c288_123 c288_267
private theorem c48_27 : Covers 27 48 := three 27 48 c144_27 c144_75 c144_123
private theorem c16_11 : Covers 11 16 := three 11 16 c48_11 c48_27 c48_43
private theorem c8_3 : Covers 3 8 := two 3 8 c16_3 c16_11
private theorem c2592_1191 : Covers 1191 2592 := three 1191 2592 c7776_1191 c7776_3783 c7776_6375
private theorem c864_327 : Covers 327 864 := three 327 864 c2592_327 c2592_1191 c2592_2055
private theorem c432_327 : Covers 327 432 := two 327 432 c864_327 c864_759
private theorem c144_39 : Covers 39 144 := three 39 144 c432_39 c432_183 c432_327
private theorem c432_87 : Covers 87 432 := three 87 432 c1296_87 c1296_519 c1296_951
private theorem c1296_663 : Covers 663 1296 := three 663 1296 c3888_663 c3888_1959 c3888_3255
private theorem c432_231 : Covers 231 432 := three 231 432 c1296_231 c1296_663 c1296_1095
private theorem c144_87 : Covers 87 144 := three 87 144 c432_87 c432_231 c432_375
private theorem c144_135 : Covers 135 144 := three 135 144 c432_135 c432_279 c432_423
private theorem c48_39 : Covers 39 48 := three 39 48 c144_39 c144_87 c144_135
private theorem c16_7 : Covers 7 16 := three 7 16 c48_7 c48_23 c48_39
private theorem c1296_879 : Covers 879 1296 := three 879 1296 c3888_879 c3888_2175 c3888_3471
private theorem c432_15 : Covers 15 432 := three 15 432 c1296_15 c1296_447 c1296_879
private theorem c6912_159 : Covers 159 6912 := two 159 6912 c13824_159 c13824_7071
private theorem c3456_159 : Covers 159 3456 := two 159 3456 c6912_159 c6912_3615
private theorem c1728_159 : Covers 159 1728 := two 159 1728 c3456_159 c3456_1887
private theorem c864_159 : Covers 159 864 := two 159 864 c1728_159 c1728_1023
private theorem c55296_55023 : Covers 55023 55296 := three 55023 55296 c165888_55023 c165888_110319 c165888_165615
private theorem c27648_27375 : Covers 27375 27648 := two 27375 27648 c55296_27375 c55296_55023
private theorem c13824_13551 : Covers 13551 13824 := two 13551 13824 c27648_13551 c27648_27375
private theorem c6912_6639 : Covers 6639 6912 := two 6639 6912 c13824_6639 c13824_13551
private theorem c3456_3183 : Covers 3183 3456 := two 3183 3456 c6912_3183 c6912_6639
private theorem c1728_1455 : Covers 1455 1728 := two 1455 1728 c3456_1455 c3456_3183
private theorem c864_591 : Covers 591 864 := two 591 864 c1728_591 c1728_1455
private theorem c432_159 : Covers 159 432 := two 159 432 c864_159 c864_591
private theorem c144_15 : Covers 15 144 := three 15 144 c432_15 c432_159 c432_303
private theorem c432_351 : Covers 351 432 := three 351 432 c1296_351 c1296_783 c1296_1215
private theorem c144_63 : Covers 63 144 := three 63 144 c432_63 c432_207 c432_351
private theorem c6912_3999 : Covers 3999 6912 := two 3999 6912 c13824_3999 c13824_10911
private theorem c3456_543 : Covers 543 3456 := two 543 3456 c6912_543 c6912_3999
private theorem c1728_543 : Covers 543 1728 := two 543 1728 c3456_543 c3456_2271
private theorem c864_543 : Covers 543 864 := two 543 864 c1728_543 c1728_1407
private theorem c432_111 : Covers 111 432 := two 111 432 c864_111 c864_543
private theorem c6912_6303 : Covers 6303 6912 := two 6303 6912 c13824_6303 c13824_13215
private theorem c3456_2847 : Covers 2847 3456 := two 2847 3456 c6912_2847 c6912_6303
private theorem c1728_1119 : Covers 1119 1728 := two 1119 1728 c3456_1119 c3456_2847
private theorem c864_255 : Covers 255 864 := two 255 864 c1728_255 c1728_1119
private theorem c432_255 : Covers 255 432 := two 255 432 c864_255 c864_687
private theorem c144_111 : Covers 111 144 := three 111 144 c432_111 c432_255 c432_399
private theorem c48_15 : Covers 15 48 := three 15 48 c144_15 c144_63 c144_111
private theorem c15552_2239 : Covers 2239 15552 := three 2239 15552 c46656_2239 c46656_17791 c46656_33343
private theorem c5184_2239 : Covers 2239 5184 := three 2239 5184 c15552_2239 c15552_7423 c15552_12607
private theorem c1728_511 : Covers 511 1728 := three 511 1728 c5184_511 c5184_2239 c5184_3967
private theorem c864_511 : Covers 511 864 := two 511 864 c1728_511 c1728_1375
private theorem c432_79 : Covers 79 432 := two 79 432 c864_79 c864_511
private theorem c144_79 : Covers 79 144 := three 79 144 c432_79 c432_223 c432_367
private theorem c48_31 : Covers 31 48 := three 31 48 c144_31 c144_79 c144_127
private theorem c16_15 : Covers 15 16 := three 15 16 c48_15 c48_31 c48_47
private theorem c8_7 : Covers 7 8 := two 7 8 c16_7 c16_15
private theorem c4_3 : Covers 3 4 := two 3 4 c8_3 c8_7
private theorem c2_3 : Covers 3 2 := two 3 2 c4_3 c4_5
theorem c1_2 : Covers 2 1 := two 2 1 c2_2 c2_3
end CollatzOneOddTable

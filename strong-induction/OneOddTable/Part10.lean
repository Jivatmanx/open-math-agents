import CollatzOneOddWords

namespace CollatzOneOddTable
open CollatzOneOddWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

-- row 3999 55296 ODDDDIIDDDDIDDIIDIIICOHHHHOOHHOHODDIIDDIDIDIIICOHHHHHHHCOHHII
private theorem c55296_3999 : Covers 3999 55296 := certified 3999 55296 2847 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨3999,55296⟩ ⟨2847,39366⟩ ⟨242968,3359232⟩ "ODDDDIIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3999,55296⟩ ⟨242968,3359232⟩ ⟨341287,4718592⟩ "DIDDIIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3999,55296⟩ ⟨341287,4718592⟩ ⟨53993,746496⟩ "COHHHHOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3999,55296⟩ ⟨53993,746496⟩ ⟨287965,3981312⟩ "OHODDIIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3999,55296⟩ ⟨287965,3981312⟩ ⟨255968,3538944⟩ "DIDIIICOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3999,55296⟩ ⟨255968,3538944⟩ ⟨5999,82944⟩ "HHHHHCOHHI" (by decide +kernel)) (
    block ⟨3999,55296⟩ ⟨5999,82944⟩ ⟨3999,55296⟩ "I" (by decide +kernel))))))))
-- row 31647 110592 DDDDIIDIIIII
private theorem c110592_31647 : Covers 31647 110592 := certified 31647 110592 16898 59049 (by decide) (
    CollatzOneOddWords.append (block ⟨31647,110592⟩ ⟨16898,59049⟩ ⟨71207,248832⟩ "DDDDIIDIII" (by decide +kernel)) (
    block ⟨31647,110592⟩ ⟨71207,248832⟩ ⟨31647,110592⟩ "II" (by decide +kernel)))
-- row 86943 110592 ODDIDIDDDIICOHOOOHOHHHOHHOHHIDDDIIDIIIII
private theorem c110592_86943 : Covers 86943 110592 := certified 86943 110592 73359 93312 (by decide) (
    CollatzOneOddWords.append (block ⟨86943,110592⟩ ⟨73359,93312⟩ ⟨2086661,2654208⟩ "ODDIDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨86943,110592⟩ ⟨2086661,2654208⟩ ⟨3961396,5038848⟩ "ICOHOOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨86943,110592⟩ ⟨3961396,5038848⟩ ⟨185690,236196⟩ "HHOHHOHHID" (by decide +kernel)) (
    block ⟨86943,110592⟩ ⟨185690,236196⟩ ⟨86943,110592⟩ "DDIIDIIIII" (by decide +kernel)))))
private theorem c55296_31647 : Covers 31647 55296 := two 31647 55296 c110592_31647 c110592_86943
private theorem c27648_3999 : Covers 3999 27648 := two 3999 27648 c55296_3999 c55296_31647
-- row 17823 2239488 ODDDDIIIDDDIICOHCOHHHCOHHHHOHHICOHHII
private theorem c2239488_17823 : Covers 17823 2239488 := certified 17823 2239488 15843 1990656 (by decide) (
    CollatzOneOddWords.append (block ⟨17823,2239488⟩ ⟨15843,1990656⟩ ⟨450652,56623104⟩ "ODDDDIIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17823,2239488⟩ ⟨450652,56623104⟩ ⟨1013966,127401984⟩ "DIICOHCOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17823,2239488⟩ ⟨1013966,127401984⟩ ⟨53471,6718464⟩ "HCOHHHHOHH" (by decide +kernel)) (
    block ⟨17823,2239488⟩ ⟨53471,6718464⟩ ⟨17823,2239488⟩ "ICOHHII" (by decide +kernel)))))
-- row 764319 2239488 DDIDIICOHOHOOOHOHHI
private theorem c2239488_764319 : Covers 764319 2239488 := certified 764319 2239488 452930 1327104 (by decide) (
    CollatzOneOddWords.append (block ⟨764319,2239488⟩ ⟨452930,1327104⟩ ⟨3623438,10616832⟩ "DDIDIICOHO" (by decide +kernel)) (
    block ⟨764319,2239488⟩ ⟨3623438,10616832⟩ ⟨764319,2239488⟩ "HOOOHOHHI" (by decide +kernel)))
-- row 1510815 2239488 CODDDDIIDDIICOHOOHOHHOOOHCOHOHHHHOHHIDIIIII
private theorem c2239488_1510815 : Covers 1510815 2239488 := certified 1510815 2239488 1193731 1769472 (by decide) (
    CollatzOneOddWords.append (block ⟨1510815,2239488⟩ ⟨1193731,1769472⟩ ⟨152797580,226492416⟩ "CODDDDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1510815,2239488⟩ ⟨152797580,226492416⟩ ⟨128922958,191102976⟩ "IICOHOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1510815,2239488⟩ ⟨128922958,191102976⟩ ⟨183564136,272097792⟩ "HOOOHCOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1510815,2239488⟩ ⟨183564136,272097792⟩ ⟨5099003,7558272⟩ "HHHOHHIDII" (by decide +kernel)) (
    block ⟨1510815,2239488⟩ ⟨5099003,7558272⟩ ⟨1510815,2239488⟩ "III" (by decide +kernel))))))
private theorem c746496_17823 : Covers 17823 746496 := three 17823 746496 c2239488_17823 c2239488_764319 c2239488_1510815
-- row 266655 746496 DDDDDDIDIIICOHHHHHOOOHOHHI
private theorem c746496_266655 : Covers 266655 746496 := certified 266655 746496 177770 497664 (by decide) (
    CollatzOneOddWords.append (block ⟨266655,746496⟩ ⟨177770,497664⟩ ⟨6742091,18874368⟩ "DDDDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨266655,746496⟩ ⟨6742091,18874368⟩ ⟨1422161,3981312⟩ "ICOHHHHHOO" (by decide +kernel)) (
    block ⟨266655,746496⟩ ⟨1422161,3981312⟩ ⟨266655,746496⟩ "OHOHHI" (by decide +kernel))))
-- row 515487 746496 DDDDIICOHCOHHOOHHHHI
private theorem c746496_515487 : Covers 515487 746496 := certified 515487 746496 305474 442368 (by decide) (
    CollatzOneOddWords.append (block ⟨515487,746496⟩ ⟨305474,442368⟩ ⟨14662749,21233664⟩ "DDDDIICOHC" (by decide +kernel)) (
    block ⟨515487,746496⟩ ⟨14662749,21233664⟩ ⟨515487,746496⟩ "OHHOOHHHHI" (by decide +kernel)))
private theorem c248832_17823 : Covers 17823 248832 := three 17823 248832 c746496_17823 c746496_266655 c746496_515487
-- row 100767 248832 ODDIDIICOHOHOOHHICOHHII
private theorem c248832_100767 : Covers 100767 248832 := certified 100767 248832 89571 221184 (by decide) (
    CollatzOneOddWords.append (block ⟨100767,248832⟩ ⟨89571,221184⟩ ⟨716569,1769472⟩ "ODDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨100767,248832⟩ ⟨716569,1769472⟩ ⟨453454,1119744⟩ "OHOOHHICOH" (by decide +kernel)) (
    block ⟨100767,248832⟩ ⟨453454,1119744⟩ ⟨100767,248832⟩ "HII" (by decide +kernel))))
-- row 183711 248832 DDDDDDIIDIIDIIDDIDIICOHOHCOHOHOHHOOHHIDIDDIIDDDDIIDIIIICOHHOHHICOHHHHOHHICOHHII
private theorem c248832_183711 : Covers 183711 248832 := certified 183711 248832 130787 177147 (by decide) (
    CollatzOneOddWords.append (block ⟨183711,248832⟩ ⟨130787,177147⟩ ⟨4960217,6718464⟩ "DDDDDDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨183711,248832⟩ ⟨4960217,6718464⟩ ⟨6967435,9437184⟩ "IDIIDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨183711,248832⟩ ⟨6967435,9437184⟩ ⟨19840861,26873856⟩ "COHOHCOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨183711,248832⟩ ⟨19840861,26873856⟩ ⟨3720161,5038848⟩ "OHHOOHHIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨183711,248832⟩ ⟨3720161,5038848⟩ ⟨47030179,63700992⟩ "DDIIDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨183711,248832⟩ ⟨47030179,63700992⟩ ⟨31353452,42467328⟩ "DIIIICOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨183711,248832⟩ ⟨31353452,42467328⟩ ⟨2204540,2985984⟩ "HHICOHHHHO" (by decide +kernel)) (
    block ⟨183711,248832⟩ ⟨2204540,2985984⟩ ⟨183711,248832⟩ "HHICOHHII" (by decide +kernel)))))))))
private theorem c82944_17823 : Covers 17823 82944 := three 17823 82944 c248832_17823 c248832_100767 c248832_183711
-- row 45471 82944 DDDDDDIIDIDDIIIDDIICOHOOHOOOHHHCOHHHHIDIDIIDIIDDDIDIIICOHHHHHOOHHICOHHII
private theorem c82944_45471 : Covers 45471 82944 := certified 45471 82944 32372 59049 (by decide) (
    CollatzOneOddWords.append (block ⟨45471,82944⟩ ⟨32372,59049⟩ ⟨1227737,2239488⟩ "DDDDDDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨45471,82944⟩ ⟨1227737,2239488⟩ ⟨7760505,14155776⟩ "DDIIIDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨45471,82944⟩ ⟨7760505,14155776⟩ ⟨5524814,10077696⟩ "OHOOHOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨45471,82944⟩ ⟨5524814,10077696⟩ ⟨690601,1259712⟩ "HCOHHHHIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨45471,82944⟩ ⟨690601,1259712⟩ ⟨2910181,5308416⟩ "DIIDIIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨45471,82944⟩ ⟨2910181,5308416⟩ ⟨485030,884736⟩ "DIIICOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨45471,82944⟩ ⟨485030,884736⟩ ⟨102311,186624⟩ "HOOHHICOHH" (by decide +kernel)) (
    block ⟨45471,82944⟩ ⟨102311,186624⟩ ⟨45471,82944⟩ "II" (by decide +kernel)))))))))
-- row 73119 165888 DDDDDDIDIICOHODDIICOHOOOHHOHOOHOOHHHHOHODDIIIDIIIIIIDDDDIICOHCOHHOHHIDIICOHOHHHHIIII
private theorem c165888_73119 : Covers 73119 165888 := certified 73119 165888 36560 82944 (by decide) (
    CollatzOneOddWords.append (block ⟨73119,165888⟩ ⟨36560,82944⟩ ⟨1386571,3145728⟩ "DDDDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨73119,165888⟩ ⟨1386571,3145728⟩ ⟨37437422,84934656⟩ "COHODDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨73119,165888⟩ ⟨37437422,84934656⟩ ⟨26652230,60466176⟩ "HOOOHHOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨73119,165888⟩ ⟨26652230,60466176⟩ ⟨2108234,4782969⟩ "HOOHHHHOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨73119,165888⟩ ⟨2108234,4782969⟩ ⟨987119,2239488⟩ "DDIIIDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨73119,165888⟩ ⟨987119,2239488⟩ ⟨14039006,31850496⟩ "IIDDDDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨73119,165888⟩ ⟨14039006,31850496⟩ ⟨3948470,8957952⟩ "HCOHHOHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨73119,165888⟩ ⟨3948470,8957952⟩ ⟨370169,839808⟩ "IICOHOHHHH" (by decide +kernel)) (
    block ⟨73119,165888⟩ ⟨370169,839808⟩ ⟨73119,165888⟩ "IIII" (by decide +kernel))))))))))
-- row 156063 165888 DDDDDDIDIICOHODDIICOHOOOHHOHOOHOOHHHHOHHIDIDDDIDIIDIICOHOHHHHIIIII
private theorem c165888_156063 : Covers 156063 165888 := certified 156063 165888 78032 82944 (by decide) (
    CollatzOneOddWords.append (block ⟨156063,165888⟩ ⟨78032,82944⟩ ⟨2959435,3145728⟩ "DDDDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨156063,165888⟩ ⟨2959435,3145728⟩ ⟨79904750,84934656⟩ "COHODDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨156063,165888⟩ ⟨79904750,84934656⟩ ⟨56885318,60466176⟩ "HOOOHHOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨156063,165888⟩ ⟨56885318,60466176⟩ ⟨1499906,1594323⟩ "HOOHHHHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨156063,165888⟩ ⟨1499906,1594323⟩ ⟨6320587,6718464⟩ "IDIDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨156063,165888⟩ ⟨6320587,6718464⟩ ⟨2370220,2519424⟩ "DIICOHOHHH" (by decide +kernel)) (
    block ⟨156063,165888⟩ ⟨2370220,2519424⟩ ⟨156063,165888⟩ "HIIIII" (by decide +kernel))))))))
private theorem c82944_73119 : Covers 73119 82944 := two 73119 82944 c165888_73119 c165888_156063
private theorem c27648_17823 : Covers 17823 27648 := three 17823 27648 c82944_17823 c82944_45471 c82944_73119
theorem c13824_3999 : Covers 3999 13824 := two 3999 13824 c27648_3999 c27648_17823
-- row 543 82944 ODDDDIICOHOOOOHHOHOOHHHOHODDIDDIDIIDIICOHOHHHHIIIII
private theorem c82944_543 : Covers 543 82944 := certified 543 82944 483 73728 (by decide) (
    CollatzOneOddWords.append (block ⟨543,82944⟩ ⟨483,73728⟩ ⟨11599,1769472⟩ "ODDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨543,82944⟩ ⟨11599,1769472⟩ ⟨24776,3779136⟩ "OOOOHHOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨543,82944⟩ ⟨24776,3779136⟩ ⟨18586,2834352⟩ "HHHOHODDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨543,82944⟩ ⟨18586,2834352⟩ ⟨88106,13436928⟩ "DIDIIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨543,82944⟩ ⟨88106,13436928⟩ ⟨815,124416⟩ "HOHHHHIIII" (by decide +kernel)) (
    block ⟨543,82944⟩ ⟨815,124416⟩ ⟨543,82944⟩ "I" (by decide +kernel)))))))
-- row 42015 82944 DDDDDDIDIICOHODDIICOHOOOHHOHOOHOOHHHCOHHIDDIDIDIIDIICOHOHHHHHHIDIIIII
private theorem c82944_42015 : Covers 42015 82944 := certified 42015 82944 21008 41472 (by decide) (
    CollatzOneOddWords.append (block ⟨42015,82944⟩ ⟨21008,41472⟩ ⟨796747,1572864⟩ "DDDDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42015,82944⟩ ⟨796747,1572864⟩ ⟨21512174,42467328⟩ "COHODDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42015,82944⟩ ⟨21512174,42467328⟩ ⟨15314822,30233088⟩ "HOOOHHOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42015,82944⟩ ⟨15314822,30233088⟩ ⟨2422853,4782969⟩ "HOOHHHCOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42015,82944⟩ ⟨2422853,4782969⟩ ⟨10209878,20155392⟩ "IDDIDIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42015,82944⟩ ⟨10209878,20155392⟩ ⟨957176,1889568⟩ "IICOHOHHHH" (by decide +kernel)) (
    block ⟨42015,82944⟩ ⟨957176,1889568⟩ ⟨42015,82944⟩ "HHIDIIIII" (by decide +kernel))))))))
private theorem c41472_543 : Covers 543 41472 := two 543 41472 c82944_543 c82944_42015
-- row 14367 41472 ODDDDIDIDIICOHOHOHCOHHOHHHHODDDDDDIIIDIIICOHHHHOHODDIIDDIDIIDIICOHOHHHHHOHHI
private theorem c41472_14367 : Covers 14367 41472 := certified 14367 41472 10775 31104 (by decide) (
    CollatzOneOddWords.append (block ⟨14367,41472⟩ ⟨10775,31104⟩ ⟨306497,884736⟩ "ODDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨14367,41472⟩ ⟨306497,884736⟩ ⟨1163732,3359232⟩ "ICOHOHOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨14367,41472⟩ ⟨1163732,3359232⟩ ⟨163652,472392⟩ "HHOHHHHODD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨14367,41472⟩ ⟨163652,472392⟩ ⟨689627,1990656⟩ "DDDDIIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨14367,41472⟩ ⟨689627,1990656⟩ ⟨145469,419904⟩ "ICOHHHHOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨14367,41472⟩ ⟨145469,419904⟩ ⟨613003,1769472⟩ "DDIIDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨14367,41472⟩ ⟨613003,1769472⟩ ⟨229876,663552⟩ "DIICOHOHHH" (by decide +kernel)) (
    block ⟨14367,41472⟩ ⟨229876,663552⟩ ⟨14367,41472⟩ "HHOHHI" (by decide +kernel)))))))))
-- row 28191 1119744 ODDDDIDIDIICOHOHOHOOOOHODDIIIIDDIDIIIIDIIIICOHHOHHOHHOOHOHHI
private theorem c1119744_28191 : Covers 28191 1119744 := certified 28191 1119744 21143 839808 (by decide) (
    CollatzOneOddWords.append (block ⟨28191,1119744⟩ ⟨21143,839808⟩ ⟨601409,23887872⟩ "ODDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28191,1119744⟩ ⟨601409,23887872⟩ ⟨1141739,45349632⟩ "ICOHOHOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28191,1119744⟩ ⟨1141739,45349632⟩ ⟨1522319,60466176⟩ "OOHODDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28191,1119744⟩ ⟨1522319,60466176⟩ ⟨2138345,84934656⟩ "DDIDIIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28191,1119744⟩ ⟨2138345,84934656⟩ ⟨267293,10616832⟩ "IIICOHHOHH" (by decide +kernel)) (
    block ⟨28191,1119744⟩ ⟨267293,10616832⟩ ⟨28191,1119744⟩ "OHHOOHOHHI" (by decide +kernel)))))))
-- row 401439 1119744 ODDIIIDIDIDIIIDDDDDIDDIDIICOHOHOOHHOOOOHHICOHOHHHHOHHIDIIIII
private theorem c1119744_401439 : Covers 401439 1119744 := certified 401439 1119744 381055 1062882 (by decide) (
    CollatzOneOddWords.append (block ⟨401439,1119744⟩ ⟨381055,1062882⟩ ⟨1204321,3359232⟩ "ODDIIIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨401439,1119744⟩ ⟨1204321,3359232⟩ ⟨15224981,42467328⟩ "DIIIDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨401439,1119744⟩ ⟨15224981,42467328⟩ ⟨121799846,339738624⟩ "DDIDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨401439,1119744⟩ ⟨121799846,339738624⟩ ⟨86711026,241864704⟩ "HOOHHOOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨401439,1119744⟩ ⟨86711026,241864704⟩ ⟨6096869,17006112⟩ "HICOHOHHHH" (by decide +kernel)) (
    block ⟨401439,1119744⟩ ⟨6096869,17006112⟩ ⟨401439,1119744⟩ "OHHIDIIIII" (by decide +kernel)))))))
-- row 774687 1119744 DDIDDIDIICOHOHOOHHOOHOOHOHHODDDDDDIIIDIIICOHHHHOHODDIIDDIDIDDIIIDIIICOHHHHOHCOHHOOHHHHI
private theorem c1119744_774687 : Covers 774687 1119744 := certified 774687 1119744 516458 746496 (by decide) (
    CollatzOneOddWords.append (block ⟨774687,1119744⟩ ⟨516458,746496⟩ ⟨9793569,14155776⟩ "DDIDDIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨774687,1119744⟩ ⟨9793569,14155776⟩ ⟨6972182,10077696⟩ "OHOHOOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨774687,1119744⟩ ⟨6972182,10077696⟩ ⟨8824172,12754584⟩ "HOOHOHHODD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨774687,1119744⟩ ⟨8824172,12754584⟩ ⟨37184987,53747712⟩ "DDDDIIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨774687,1119744⟩ ⟨37184987,53747712⟩ ⟨7843709,11337408⟩ "ICOHHHHOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨774687,1119744⟩ ⟨7843709,11337408⟩ ⟨99159970,143327232⟩ "DDIIDDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨774687,1119744⟩ ⟨99159970,143327232⟩ ⟨156697232,226492416⟩ "DIIIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨774687,1119744⟩ ⟨156697232,226492416⟩ ⟨8263331,11943936⟩ "HHHHOHCOHH" (by decide +kernel)) (
    block ⟨774687,1119744⟩ ⟨8263331,11943936⟩ ⟨774687,1119744⟩ "OOHHHHI" (by decide +kernel))))))))))
private theorem c373248_28191 : Covers 28191 373248 := three 28191 373248 c1119744_28191 c1119744_401439 c1119744_774687
-- row 152607 373248 DDIICOHOOOHOHHI
private theorem c373248_152607 : Covers 152607 373248 := certified 152607 373248 90434 221184 (by decide) (
    CollatzOneOddWords.append (block ⟨152607,373248⟩ ⟨90434,221184⟩ ⟨1220858,2985984⟩ "DDIICOHOOO" (by decide +kernel)) (
    block ⟨152607,373248⟩ ⟨1220858,2985984⟩ ⟨152607,373248⟩ "HOHHI" (by decide +kernel)))
-- row 277023 373248 ODDDDIDIDIICOHOHOHOOOOHODDIIIIDDIDIIIIDIIICOHHHHOHHOOHOHHI
private theorem c373248_277023 : Covers 277023 373248 := certified 277023 373248 207767 279936 (by decide) (
    CollatzOneOddWords.append (block ⟨277023,373248⟩ ⟨207767,279936⟩ ⟨5909825,7962624⟩ "ODDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨277023,373248⟩ ⟨5909825,7962624⟩ ⟨11219435,15116544⟩ "ICOHOHOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨277023,373248⟩ ⟨11219435,15116544⟩ ⟨14959247,20155392⟩ "OOHODDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨277023,373248⟩ ⟨14959247,20155392⟩ ⟨21012713,28311552⟩ "DDIDIIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨277023,373248⟩ ⟨21012713,28311552⟩ ⟨1969942,2654208⟩ "IICOHHHHOH" (by decide +kernel)) (
    block ⟨277023,373248⟩ ⟨1969942,2654208⟩ ⟨277023,373248⟩ "HOOHOHHI" (by decide +kernel)))))))
private theorem c124416_28191 : Covers 28191 124416 := three 28191 124416 c373248_28191 c373248_152607 c373248_277023
-- row 69663 124416 ODDIDIICOHOHOOHHICOHHII
private theorem c124416_69663 : Covers 69663 124416 := certified 69663 124416 61923 110592 (by decide) (
    CollatzOneOddWords.append (block ⟨69663,124416⟩ ⟨61923,110592⟩ ⟨495385,884736⟩ "ODDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨69663,124416⟩ ⟨495385,884736⟩ ⟨313486,559872⟩ "OHOOHHICOH" (by decide +kernel)) (
    block ⟨69663,124416⟩ ⟨313486,559872⟩ ⟨69663,124416⟩ "HII" (by decide +kernel))))
-- row 111135 124416 ODDDDIDIDIICOHOHOHCOHHOHHHHODDDDDDIIIDIIICOHHHHIDDDIIDIIICOHHHHOOHOHHI
private theorem c124416_111135 : Covers 111135 124416 := certified 111135 124416 83351 93312 (by decide) (
    CollatzOneOddWords.append (block ⟨111135,124416⟩ ⟨83351,93312⟩ ⟨2370881,2654208⟩ "ODDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨111135,124416⟩ ⟨2370881,2654208⟩ ⟨9001940,10077696⟩ "ICOHOHOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨111135,124416⟩ ⟨9001940,10077696⟩ ⟨1265900,1417176⟩ "HHOHHHHODD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨111135,124416⟩ ⟨1265900,1417176⟩ ⟨5334491,5971968⟩ "DDDDIIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨111135,124416⟩ ⟨5334491,5971968⟩ ⟨2667244,2985984⟩ "ICOHHHHIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨111135,124416⟩ ⟨2667244,2985984⟩ ⟨3161176,3538944⟩ "DIIDIIICOH" (by decide +kernel)) (
    block ⟨111135,124416⟩ ⟨3161176,3538944⟩ ⟨111135,124416⟩ "HHHOOHOHHI" (by decide +kernel))))))))
private theorem c41472_28191 : Covers 28191 41472 := three 28191 41472 c124416_28191 c124416_69663 c124416_111135
private theorem c13824_543 : Covers 543 13824 := three 543 13824 c41472_543 c41472_14367 c41472_28191
-- row 7455 13824 ODDIDIIIII
private theorem c13824_7455 : Covers 7455 13824 := certified 7455 13824 7077 13122 (by decide) (
    block ⟨7455,13824⟩ ⟨7077,13122⟩ ⟨7455,13824⟩ "ODDIDIIIII" (by decide +kernel))
theorem c6912_543 : Covers 543 6912 := two 543 6912 c13824_543 c13824_7455
-- row 279 1296 DDIDIICOHOHCOHHII
private theorem c1296_279 : Covers 279 1296 := certified 279 1296 140 648 (by decide) (
    CollatzOneOddWords.append (block ⟨279,1296⟩ ⟨140,648⟩ ⟨1118,5184⟩ "DDIDIICOHO" (by decide +kernel)) (
    block ⟨279,1296⟩ ⟨1118,5184⟩ ⟨279,1296⟩ "HCOHHII" (by decide +kernel)))
-- row 711 3888 DDIDIDDDDIICOHOOOOHHHHHHII
private theorem c3888_711 : Covers 711 3888 := certified 711 3888 356 1944 (by decide) (
    CollatzOneOddWords.append (block ⟨711,3888⟩ ⟨356,1944⟩ ⟨13493,73728⟩ "DDIDIDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨711,3888⟩ ⟨13493,73728⟩ ⟨25616,139968⟩ "ICOHOOOOHH" (by decide +kernel)) (
    block ⟨711,3888⟩ ⟨25616,139968⟩ ⟨711,3888⟩ "HHHHII" (by decide +kernel))))
-- row 2007 7776 DDIII
private theorem c7776_2007 : Covers 2007 7776 := certified 2007 7776 1694 6561 (by decide) (
    block ⟨2007,7776⟩ ⟨1694,6561⟩ ⟨2007,7776⟩ "DDIII" (by decide +kernel))
-- row 5895 7776 DDDDIIDDIICOHOOHOHHOOOOHODDIIIIIDDIICOHCOHOHHHHHHIDIII
private theorem c7776_5895 : Covers 5895 7776 := certified 5895 7776 2948 3888 (by decide) (
    CollatzOneOddWords.append (block ⟨5895,7776⟩ ⟨2948,3888⟩ ⟨37267,49152⟩ "DDDDIIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5895,7776⟩ ⟨37267,49152⟩ ⟨53063,69984⟩ "COHOOHOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5895,7776⟩ ⟨53063,69984⟩ ⟨159191,209952⟩ "OOOHODDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5895,7776⟩ ⟨159191,209952⟩ ⟨849009,1119744⟩ "IIDDIICOHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5895,7776⟩ ⟨849009,1119744⟩ ⟨9949,13122⟩ "OHOHHHHHHI" (by decide +kernel)) (
    block ⟨5895,7776⟩ ⟨9949,13122⟩ ⟨5895,7776⟩ "DIII" (by decide +kernel)))))))
private theorem c3888_2007 : Covers 2007 3888 := two 2007 3888 c7776_2007 c7776_5895
-- row 3303 69984 DDDDIIDDIDDIDIICOHOHOOHHOHOHHOOOOHODDIIIIIDDIICOHCOHOHHHHHHIDIII
private theorem c69984_3303 : Covers 3303 69984 := certified 3303 69984 1652 34992 (by decide) (
    CollatzOneOddWords.append (block ⟨3303,69984⟩ ⟨1652,34992⟩ ⟨62650,1327104⟩ "DDDDIIDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3303,69984⟩ ⟨62650,1327104⟩ ⟨125299,2654208⟩ "DIDIICOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3303,69984⟩ ⟨125299,2654208⟩ ⟨29735,629856⟩ "OOHHOHOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3303,69984⟩ ⟨29735,629856⟩ ⟨89207,1889568⟩ "OOOHODDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3303,69984⟩ ⟨89207,1889568⟩ ⟨475761,10077696⟩ "IIDDIICOHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3303,69984⟩ ⟨475761,10077696⟩ ⟨5575,118098⟩ "OHOHHHHHHI" (by decide +kernel)) (
    block ⟨3303,69984⟩ ⟨5575,118098⟩ ⟨3303,69984⟩ "DIII" (by decide +kernel))))))))
-- row 26631 69984 DDIDDDIICOHOOOHCOHCOHOHHHHHHIDIII
private theorem c69984_26631 : Covers 26631 69984 := certified 26631 69984 15782 41472 (by decide) (
    CollatzOneOddWords.append (block ⟨26631,69984⟩ ⟨15782,41472⟩ ⟨673358,1769472⟩ "DDIDDDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨26631,69984⟩ ⟨673358,1769472⟩ ⟨5752490,15116544⟩ "HOOOHCOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨26631,69984⟩ ⟨5752490,15116544⟩ ⟨89882,236196⟩ "HOHHHHHHID" (by decide +kernel)) (
    block ⟨26631,69984⟩ ⟨89882,236196⟩ ⟨26631,69984⟩ "III" (by decide +kernel)))))
-- row 49959 69984 OOOOOOHOHOHHI
private theorem c69984_49959 : Covers 49959 69984 := certified 49959 69984 46783 65536 (by decide) (
    CollatzOneOddWords.append (block ⟨49959,69984⟩ ⟨46783,65536⟩ ⟨299756,419904⟩ "OOOOOOHOHO" (by decide +kernel)) (
    block ⟨49959,69984⟩ ⟨299756,419904⟩ ⟨49959,69984⟩ "HHI" (by decide +kernel)))
private theorem c23328_3303 : Covers 3303 23328 := three 3303 23328 c69984_3303 c69984_26631 c69984_49959
-- row 14967 23328 DDIII
private theorem c23328_14967 : Covers 14967 23328 := certified 14967 23328 12629 19683 (by decide) (
    block ⟨14967,23328⟩ ⟨12629,19683⟩ ⟨14967,23328⟩ "DDIII" (by decide +kernel))
private theorem c11664_3303 : Covers 3303 11664 := two 3303 11664 c23328_3303 c23328_14967
-- row 7191 11664 DDIDIDDIDDDIICOHCOHHHHOHHHCOHHII
private theorem c11664_7191 : Covers 7191 11664 := certified 7191 11664 3596 5832 (by decide) (
    CollatzOneOddWords.append (block ⟨7191,11664⟩ ⟨3596,5832⟩ ⟨136372,221184⟩ "DDIDIDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7191,11664⟩ ⟨136372,221184⟩ ⟨306836,497664⟩ "DIICOHCOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7191,11664⟩ ⟨306836,497664⟩ ⟨16181,26244⟩ "HHOHHHCOHH" (by decide +kernel)) (
    block ⟨7191,11664⟩ ⟨16181,26244⟩ ⟨7191,11664⟩ "II" (by decide +kernel)))))
-- row 11079 11664 DDDDIIIDDDIICOHCOHHHCOHHHHICOHHII
private theorem c11664_11079 : Covers 11079 11664 := certified 11079 11664 5540 5832 (by decide) (
    CollatzOneOddWords.append (block ⟨11079,11664⟩ ⟨5540,5832⟩ ⟨210104,221184⟩ "DDDDIIIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11079,11664⟩ ⟨210104,221184⟩ ⟨118183,124416⟩ "IICOHCOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11079,11664⟩ ⟨118183,124416⟩ ⟨49858,52488⟩ "COHHHHICOH" (by decide +kernel)) (
    block ⟨11079,11664⟩ ⟨49858,52488⟩ ⟨11079,11664⟩ "HII" (by decide +kernel)))))
private theorem c3888_3303 : Covers 3303 3888 := three 3303 3888 c11664_3303 c11664_7191 c11664_11079
private theorem c1296_711 : Covers 711 1296 := three 711 1296 c3888_711 c3888_2007 c3888_3303
-- row 1143 2592 DDIII
private theorem c2592_1143 : Covers 1143 2592 := certified 1143 2592 965 2187 (by decide) (
    block ⟨1143,2592⟩ ⟨965,2187⟩ ⟨1143,2592⟩ "DDIII" (by decide +kernel))
-- row 2439 10368 DDIDIII
private theorem c10368_2439 : Covers 2439 10368 := certified 2439 10368 1544 6561 (by decide) (
    block ⟨2439,10368⟩ ⟨1544,6561⟩ ⟨2439,10368⟩ "DDIDIII" (by decide +kernel))
-- row 7623 10368 DDDIDDDIICOHCOHHHHICOHHHHIDIDIII
private theorem c10368_7623 : Covers 7623 10368 := certified 7623 10368 6433 8748 (by decide) (
    CollatzOneOddWords.append (block ⟨7623,10368⟩ ⟨6433,8748⟩ ⟨365961,497664⟩ "DDDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7623,10368⟩ ⟨365961,497664⟩ ⟨154389,209952⟩ "OHCOHHHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7623,10368⟩ ⟨154389,209952⟩ ⟨17153,23328⟩ "OHHHHIDIDI" (by decide +kernel)) (
    block ⟨7623,10368⟩ ⟨17153,23328⟩ ⟨7623,10368⟩ "II" (by decide +kernel)))))
private theorem c5184_2439 : Covers 2439 5184 := two 2439 5184 c10368_2439 c10368_7623
-- row 5031 5184 ODDIDDDDDIICOHCOHHOOHHIDIIIDIDIIICOHHHHHHI
private theorem c5184_5031 : Covers 5031 5184 := certified 5031 5184 4245 4374 (by decide) (
    CollatzOneOddWords.append (block ⟨5031,5184⟩ ⟨4245,4374⟩ ⟨362261,373248⟩ "ODDIDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5031,5184⟩ ⟨362261,373248⟩ ⟨1375460,1417176⟩ "ICOHCOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5031,5184⟩ ⟨1375460,1417176⟩ ⟨362258,373248⟩ "HHIDIIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5031,5184⟩ ⟨362258,373248⟩ ⟨15094,15552⟩ "IIICOHHHHH" (by decide +kernel)) (
    block ⟨5031,5184⟩ ⟨15094,15552⟩ ⟨5031,5184⟩ "HI" (by decide +kernel))))))
private theorem c2592_2439 : Covers 2439 2592 := two 2439 2592 c5184_2439 c5184_5031
private theorem c1296_1143 : Covers 1143 1296 := two 1143 1296 c2592_1143 c2592_2439
theorem c432_279 : Covers 279 432 := three 279 432 c1296_279 c1296_711 c1296_1143
-- row 27 7776 DDIDIDIICOHOHOHCOHHII
private theorem c7776_27 : Covers 27 7776 := certified 27 7776 14 3888 (by decide) (
    CollatzOneOddWords.append (block ⟨27,7776⟩ ⟨14,3888⟩ ⟨194,55296⟩ "DDIDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨27,7776⟩ ⟨194,55296⟩ ⟨41,11664⟩ "HOHOHCOHHI" (by decide +kernel)) (
    block ⟨27,7776⟩ ⟨41,11664⟩ ⟨27,7776⟩ "I" (by decide +kernel))))
-- row 2619 7776 DDDDIDDIDDIDIIIICOHHOHHHOHOHHI
private theorem c7776_2619 : Covers 2619 7776 := certified 2619 7776 2210 6561 (by decide) (
    CollatzOneOddWords.append (block ⟨2619,7776⟩ ⟨2210,6561⟩ ⟨251444,746496⟩ "DDDDIDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2619,7776⟩ ⟨251444,746496⟩ ⟨74501,221184⟩ "IDIIIICOHH" (by decide +kernel)) (
    block ⟨2619,7776⟩ ⟨74501,221184⟩ ⟨2619,7776⟩ "OHHHOHOHHI" (by decide +kernel))))
-- row 5211 23328 DDDDIIDDDIDDIDIIDIICOHOHHHHHOHOHOHHI
private theorem c23328_5211 : Covers 5211 23328 := certified 5211 23328 4397 19683 (by decide) (
    CollatzOneOddWords.append (block ⟨5211,23328⟩ ⟨4397,19683⟩ ⟨166757,746496⟩ "DDDDIIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5211,23328⟩ ⟨166757,746496⟩ ⟨1054065,4718592⟩ "DDIDIIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5211,23328⟩ ⟨1054065,4718592⟩ ⟨27793,124416⟩ "OHOHHHHHOH" (by decide +kernel)) (
    block ⟨5211,23328⟩ ⟨27793,124416⟩ ⟨5211,23328⟩ "OHOHHI" (by decide +kernel)))))
-- row 12987 23328 DDIDDDIIDDIICOHOOHOHHOHHICOHHII
private theorem c23328_12987 : Covers 12987 23328 := certified 12987 23328 6494 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨12987,23328⟩ ⟨6494,11664⟩ ⟨246284,442368⟩ "DDIDDDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12987,23328⟩ ⟨246284,442368⟩ ⟨207802,373248⟩ "IICOHOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12987,23328⟩ ⟨207802,373248⟩ ⟨19481,34992⟩ "HOHHICOHHI" (by decide +kernel)) (
    block ⟨12987,23328⟩ ⟨19481,34992⟩ ⟨12987,23328⟩ "I" (by decide +kernel)))))
-- row 20763 23328 DDIDIDDDDDIDIICOHOHCOHHOOHHHHHHII
private theorem c23328_20763 : Covers 20763 23328 := certified 20763 23328 10382 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨20763,23328⟩ ⟨10382,11664⟩ ⟨1181216,1327104⟩ "DDIDIDDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨20763,23328⟩ ⟨1181216,1327104⟩ ⟨3543645,3981312⟩ "IDIICOHOHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨20763,23328⟩ ⟨3543645,3981312⟩ ⟨93436,104976⟩ "OHHOOHHHHH" (by decide +kernel)) (
    block ⟨20763,23328⟩ ⟨93436,104976⟩ ⟨20763,23328⟩ "HII" (by decide +kernel)))))
private theorem c7776_5211 : Covers 5211 7776 := three 5211 7776 c23328_5211 c23328_12987 c23328_20763
private theorem c2592_27 : Covers 27 2592 := three 27 2592 c7776_27 c7776_2619 c7776_5211
-- row 1323 2592 DIDII
private theorem c2592_1323 : Covers 1323 2592 := certified 1323 2592 1117 2187 (by decide) (
    block ⟨1323,2592⟩ ⟨1117,2187⟩ ⟨1323,2592⟩ "DIDII" (by decide +kernel))
private theorem c1296_27 : Covers 27 1296 := two 27 1296 c2592_27 c2592_1323
-- row 459 1296 DDIDDDIICOHCOHHHHICOHHII
private theorem c1296_459 : Covers 459 1296 := certified 459 1296 230 648 (by decide) (
    CollatzOneOddWords.append (block ⟨459,1296⟩ ⟨230,648⟩ ⟨9806,27648⟩ "DDIDDDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨459,1296⟩ ⟨9806,27648⟩ ⟨4136,11664⟩ "HCOHHHHICO" (by decide +kernel)) (
    block ⟨459,1296⟩ ⟨4136,11664⟩ ⟨459,1296⟩ "HHII" (by decide +kernel))))
-- row 891 2592 DDDDIDDIDDIDIIICOHHHHHOHOHHI
private theorem c2592_891 : Covers 891 2592 := certified 891 2592 752 2187 (by decide) (
    CollatzOneOddWords.append (block ⟨891,2592⟩ ⟨752,2187⟩ ⟨85556,248832⟩ "DDDDIDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨891,2592⟩ ⟨85556,248832⟩ ⟨19012,55296⟩ "IDIIICOHHH" (by decide +kernel)) (
    block ⟨891,2592⟩ ⟨19012,55296⟩ ⟨891,2592⟩ "HHOHOHHI" (by decide +kernel))))
-- row 2187 2592 DIDII
private theorem c2592_2187 : Covers 2187 2592 := certified 2187 2592 1846 2187 (by decide) (
    block ⟨2187,2592⟩ ⟨1846,2187⟩ ⟨2187,2592⟩ "DIDII" (by decide +kernel))
private theorem c1296_891 : Covers 891 1296 := two 891 1296 c2592_891 c2592_2187
theorem c432_27 : Covers 27 432 := three 27 432 c1296_27 c1296_459 c1296_891
-- row 6639 27648 DDDDDDIDIIDIICOHOHHHHIIII
private theorem c27648_6639 : Covers 6639 27648 := certified 6639 27648 4727 19683 (by decide) (
    CollatzOneOddWords.append (block ⟨6639,27648⟩ ⟨4727,19683⟩ ⟨179275,746496⟩ "DDDDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6639,27648⟩ ⟨179275,746496⟩ ⟨67228,279936⟩ "DIICOHOHHH" (by decide +kernel)) (
    block ⟨6639,27648⟩ ⟨67228,279936⟩ ⟨6639,27648⟩ "HIIII" (by decide +kernel))))
-- row 20463 110592 DDDIDIICOHOHCOHHHHIDDDIIIDIIII
private theorem c110592_20463 : Covers 20463 110592 := certified 20463 110592 14569 78732 (by decide) (
    CollatzOneOddWords.append (block ⟨20463,110592⟩ ⟨14569,78732⟩ ⟨155401,839808⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨20463,110592⟩ ⟨155401,839808⟩ ⟨43706,236196⟩ "OHCOHHHHID" (by decide +kernel)) (
    block ⟨20463,110592⟩ ⟨43706,236196⟩ ⟨20463,110592⟩ "DDIIIDIIII" (by decide +kernel))))
-- row 75759 110592 DDDDIIIDIIII
private theorem c110592_75759 : Covers 75759 110592 := certified 75759 110592 40451 59049 (by decide) (
    CollatzOneOddWords.append (block ⟨75759,110592⟩ ⟨40451,59049⟩ ⟨170459,248832⟩ "DDDDIIIDII" (by decide +kernel)) (
    block ⟨75759,110592⟩ ⟨170459,248832⟩ ⟨75759,110592⟩ "II" (by decide +kernel)))
private theorem c55296_20463 : Covers 20463 55296 := two 20463 55296 c110592_20463 c110592_75759
-- row 48111 55296 ODDDDIICOHODDIDDIIDIDIDIIIICOHHOHHHHHHII
private theorem c55296_48111 : Covers 48111 55296 := certified 48111 55296 34251 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨48111,55296⟩ ⟨34251,39366⟩ ⟨822031,944784⟩ "ODDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨48111,55296⟩ ⟨822031,944784⟩ ⟨7794073,8957952⟩ "ODDIDDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨48111,55296⟩ ⟨7794073,8957952⟩ ⟨9237418,10616832⟩ "DIDIIIICOH" (by decide +kernel)) (
    block ⟨48111,55296⟩ ⟨9237418,10616832⟩ ⟨48111,55296⟩ "HOHHHHHHII" (by decide +kernel)))))
private theorem c27648_20463 : Covers 20463 27648 := two 20463 27648 c55296_20463 c55296_48111
theorem c13824_6639 : Covers 6639 13824 := two 6639 13824 c27648_6639 c27648_20463
-- row 17791 46656 OODDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHIDIIDIDDIDDIIDIIIICOHHOHHOOHHOHHI
theorem c46656_17791 : Covers 17791 46656 := certified 17791 46656 13343 34992 (by decide) (
    CollatzOneOddWords.append (block ⟨17791,46656⟩ ⟨13343,34992⟩ ⟨853987,2239488⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17791,46656⟩ ⟨853987,2239488⟩ ⟨7295588,19131876⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17791,46656⟩ ⟨7295588,19131876⟩ ⟨2161652,5668704⟩ "HHIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17791,46656⟩ ⟨2161652,5668704⟩ ⟨240182,629856⟩ "HHOHHIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17791,46656⟩ ⟨240182,629856⟩ ⟨1012121,2654208⟩ "IDDIDDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17791,46656⟩ ⟨1012121,2654208⟩ ⟨126515,331776⟩ "IIICOHHOHH" (by decide +kernel)) (
    block ⟨17791,46656⟩ ⟨126515,331776⟩ ⟨17791,46656⟩ "OOHHOHHI" (by decide +kernel))))))))
-- row 747 1296 DDIDDDDDIICOHCOHHOOHHIDIIICOHHHHICOHHII
theorem c1296_747 : Covers 747 1296 := certified 747 1296 374 648 (by decide) (
    CollatzOneOddWords.append (block ⟨747,1296⟩ ⟨374,648⟩ ⟨14179,24576⟩ "DDIDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨747,1296⟩ ⟨14179,24576⟩ ⟨40378,69984⟩ "COHCOHHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨747,1296⟩ ⟨40378,69984⟩ ⟨8972,15552⟩ "HIDIIICOHH" (by decide +kernel)) (
    block ⟨747,1296⟩ ⟨8972,15552⟩ ⟨747,1296⟩ "HHICOHHII" (by decide +kernel)))))
-- row 2907 7776 CODDIDIICOHOHCOHHHHICOHHII
theorem c7776_2907 : Covers 2907 7776 := certified 2907 7776 1723 4608 (by decide) (
    CollatzOneOddWords.append (block ⟨2907,7776⟩ ⟨1723,4608⟩ ⟨82706,221184⟩ "CODDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2907,7776⟩ ⟨82706,221184⟩ ⟨5815,15552⟩ "HOHCOHHHHI" (by decide +kernel)) (
    block ⟨2907,7776⟩ ⟨5815,15552⟩ ⟨2907,7776⟩ "COHHII" (by decide +kernel))))
end CollatzOneOddTable

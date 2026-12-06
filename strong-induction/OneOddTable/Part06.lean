import CollatzOneOddWords

namespace CollatzOneOddTable
open CollatzOneOddWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

-- row 303 1296 OOOOHCOHHII
private theorem c1296_303 : Covers 303 1296 := certified 303 1296 239 1024 (by decide) (
    CollatzOneOddWords.append (block ⟨303,1296⟩ ⟨239,1024⟩ ⟨455,1944⟩ "OOOOHCOHHI" (by decide +kernel)) (
    block ⟨303,1296⟩ ⟨455,1944⟩ ⟨303,1296⟩ "I" (by decide +kernel)))
-- row 735 3888 DDDDIDIDIICOHODDIICOHOOOHOHCOHHOHHIDIIDIICOHOHHHHIIII
private theorem c3888_735 : Covers 735 3888 := certified 735 3888 368 1944 (by decide) (
    CollatzOneOddWords.append (block ⟨735,3888⟩ ⟨368,1944⟩ ⟨4651,24576⟩ "DDDDIDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨735,3888⟩ ⟨4651,24576⟩ ⟨125582,663552⟩ "COHODDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨735,3888⟩ ⟨125582,663552⟩ ⟨178810,944784⟩ "HOOOHOHCOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨735,3888⟩ ⟨178810,944784⟩ ⟨26489,139968⟩ "HOHHIDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨735,3888⟩ ⟨26489,139968⟩ ⟨2483,13122⟩ "ICOHOHHHHI" (by decide +kernel)) (
    block ⟨735,3888⟩ ⟨2483,13122⟩ ⟨735,3888⟩ "III" (by decide +kernel)))))))
-- row 2031 34992 DDDIDIICOHOHCOHHOOHHICOHHII
private theorem c34992_2031 : Covers 2031 34992 := certified 2031 34992 1204 20736 (by decide) (
    CollatzOneOddWords.append (block ⟨2031,34992⟩ ⟨1204,20736⟩ ⟨12841,221184⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2031,34992⟩ ⟨12841,221184⟩ ⟨6095,104976⟩ "OHCOHHOOHH" (by decide +kernel)) (
    block ⟨2031,34992⟩ ⟨6095,104976⟩ ⟨2031,34992⟩ "ICOHHII" (by decide +kernel))))
-- row 13695 34992 DDDDIDDDIIIDDDIICOHCOHHHCOHHHHHODDIDDIDIICOHOHOOHHICOHOHHHHIIIICOHHII
private theorem c34992_13695 : Covers 13695 34992 := certified 13695 34992 6848 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨13695,34992⟩ ⟨6848,17496⟩ ⟨259715,663552⟩ "DDDDIDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13695,34992⟩ ⟨259715,663552⟩ ⟨4155429,10616832⟩ "IDDDIICOHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13695,34992⟩ ⟨4155429,10616832⟩ ⟨219134,559872⟩ "OHHHCOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13695,34992⟩ ⟨219134,559872⟩ ⟨1558289,3981312⟩ "HODDIDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13695,34992⟩ ⟨1558289,3981312⟩ ⟨986105,2519424⟩ "ICOHOHOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13695,34992⟩ ⟨986105,2519424⟩ ⟨92447,236196⟩ "ICOHOHHHHI" (by decide +kernel)) (
    block ⟨13695,34992⟩ ⟨92447,236196⟩ ⟨13695,34992⟩ "IIICOHHII" (by decide +kernel))))))))
-- row 25359 104976 ODDDDIDDDIIDDDIDIIDIIICOHHHHOOOHHOHHOHOHOOHODDIIDDDDIIIDIIDIIIICOHHOHHOOOOHHOHHHHI
private theorem c104976_25359 : Covers 25359 104976 := certified 25359 104976 19019 78732 (by decide) (
    CollatzOneOddWords.append (block ⟨25359,104976⟩ ⟨19019,78732⟩ ⟨1622981,6718464⟩ "ODDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨25359,104976⟩ ⟨1622981,6718464⟩ ⟨6839225,28311552⟩ "IDDDIDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨25359,104976⟩ ⟨6839225,28311552⟩ ⟨1923533,7962624⟩ "IICOHHHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨25359,104976⟩ ⟨1923533,7962624⟩ ⟨152155,629856⟩ "OHHOHHOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨25359,104976⟩ ⟨152155,629856⟩ ⟨1825868,7558272⟩ "OOHODDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨25359,104976⟩ ⟨1825868,7558272⟩ ⟨2564729,10616832⟩ "DDIIIDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨25359,104976⟩ ⟨2564729,10616832⟩ ⟨320591,1327104⟩ "IIICOHHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨25359,104976⟩ ⟨320591,1327104⟩ ⟨76078,314928⟩ "OOOOHHOHHH" (by decide +kernel)) (
    block ⟨25359,104976⟩ ⟨76078,314928⟩ ⟨25359,104976⟩ "HI" (by decide +kernel))))))))))
-- row 60351 104976 COHOOOHHOOHCOHHII
private theorem c104976_60351 : Covers 60351 104976 := certified 60351 104976 56515 98304 (by decide) (
    CollatzOneOddWords.append (block ⟨60351,104976⟩ ⟨56515,98304⟩ ⟨241406,419904⟩ "COHOOOHHOO" (by decide +kernel)) (
    block ⟨60351,104976⟩ ⟨241406,419904⟩ ⟨60351,104976⟩ "HCOHHII" (by decide +kernel)))
-- row 95343 104976 DDDDIDDDIIDDIDDIDIICOHOHOOHHICOHOHOOHHICOHOHHHHIIIICOHHII
private theorem c104976_95343 : Covers 95343 104976 := certified 95343 104976 47672 52488 (by decide) (
    CollatzOneOddWords.append (block ⟨95343,104976⟩ ⟨47672,52488⟩ ⟨1808003,1990656⟩ "DDDDIDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨95343,104976⟩ ⟨1808003,1990656⟩ ⟨34285089,37748736⟩ "DDIDDIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨95343,104976⟩ ⟨34285089,37748736⟩ ⟨21696033,23887872⟩ "OHOHOOHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨95343,104976⟩ ⟨21696033,23887872⟩ ⟨13729521,15116544⟩ "OHOHOOHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨95343,104976⟩ ⟨13729521,15116544⟩ ⟨286031,314928⟩ "OHOHHHHIII" (by decide +kernel)) (
    block ⟨95343,104976⟩ ⟨286031,314928⟩ ⟨95343,104976⟩ "ICOHHII" (by decide +kernel)))))))
private theorem c34992_25359 : Covers 25359 34992 := three 25359 34992 c104976_25359 c104976_60351 c104976_95343
private theorem c11664_2031 : Covers 2031 11664 := three 2031 11664 c34992_2031 c34992_13695 c34992_25359
-- row 5919 11664 DDDDDIICOHCOHHOOOOHHIDIIIIICOHHOOHHICOHHII
private theorem c11664_5919 : Covers 5919 11664 := certified 5919 11664 3508 6912 (by decide) (
    CollatzOneOddWords.append (block ⟨5919,11664⟩ ⟨3508,6912⟩ ⟨112255,221184⟩ "DDDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5919,11664⟩ ⟨112255,221184⟩ ⟨159833,314928⟩ "COHHOOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5919,11664⟩ ⟨159833,314928⟩ ⟨63142,124416⟩ "IDIIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5919,11664⟩ ⟨63142,124416⟩ ⟨13319,26244⟩ "HOOHHICOHH" (by decide +kernel)) (
    block ⟨5919,11664⟩ ⟨13319,26244⟩ ⟨5919,11664⟩ "II" (by decide +kernel))))))
-- row 9807 11664 OOOHOOOHCOHHII
private theorem c11664_9807 : Covers 9807 11664 := certified 9807 11664 6887 8192 (by decide) (
    CollatzOneOddWords.append (block ⟨9807,11664⟩ ⟨6887,8192⟩ ⟨88268,104976⟩ "OOOHOOOHCO" (by decide +kernel)) (
    block ⟨9807,11664⟩ ⟨88268,104976⟩ ⟨9807,11664⟩ "HHII" (by decide +kernel)))
private theorem c3888_2031 : Covers 2031 3888 := three 2031 3888 c11664_2031 c11664_5919 c11664_9807
-- row 3327 11664 DDDDDIDIIICOHHHHHOOOHCOHHII
private theorem c11664_3327 : Covers 3327 11664 := certified 3327 11664 2218 7776 (by decide) (
    CollatzOneOddWords.append (block ⟨3327,11664⟩ ⟨2218,7776⟩ ⟨28039,98304⟩ "DDDDDIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3327,11664⟩ ⟨28039,98304⟩ ⟨13310,46656⟩ "COHHHHHOOO" (by decide +kernel)) (
    block ⟨3327,11664⟩ ⟨13310,46656⟩ ⟨3327,11664⟩ "HCOHHII" (by decide +kernel))))
-- row 7215 34992 DDDDDDDIIIDDIICOHCOHOHHOHHICOHHIDDIDIDIICOHOHOHOOHOOHHOHHIDDDIDIDDIIIIIDIIICOHHHHOHHHOOOHCOHHII
private theorem c34992_7215 : Covers 7215 34992 := certified 7215 34992 4810 23328 (by decide) (
    CollatzOneOddWords.append (block ⟨7215,34992⟩ ⟨4810,23328⟩ ⟨182423,884736⟩ "DDDDDDDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7215,34992⟩ ⟨182423,884736⟩ ⟨1641805,7962624⟩ "DDIICOHCOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7215,34992⟩ ⟨1641805,7962624⟩ ⟨346318,1679616⟩ "OHHOHHICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7215,34992⟩ ⟨346318,1679616⟩ ⟨364843,1769472⟩ "HIDDIDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7215,34992⟩ ⟨364843,1769472⟩ ⟨519475,2519424⟩ "COHOHOHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7215,34992⟩ ⟨519475,2519424⟩ ⟨292204,1417176⟩ "OOHHOHHIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7215,34992⟩ ⟨292204,1417176⟩ ⟨410447,1990656⟩ "DIDIDDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7215,34992⟩ ⟨410447,1990656⟩ ⟨91210,442368⟩ "IDIIICOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7215,34992⟩ ⟨91210,442368⟩ ⟨43293,209952⟩ "HOHHHOOOHC" (by decide +kernel)) (
    block ⟨7215,34992⟩ ⟨43293,209952⟩ ⟨7215,34992⟩ "OHHII" (by decide +kernel)))))))))))
-- row 18879 34992 DDDDDDDIICOHCOHHOOOOHHIDIIIIICOHHOOHHOHHHHI
private theorem c34992_18879 : Covers 18879 34992 := certified 18879 34992 14917 27648 (by decide) (
    CollatzOneOddWords.append (block ⟨18879,34992⟩ ⟨14917,27648⟩ ⟨2545833,4718592⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18879,34992⟩ ⟨2545833,4718592⟩ ⟨10874492,20155392⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18879,34992⟩ ⟨10874492,20155392⟩ ⟨1432029,2654208⟩ "HHIDIIIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18879,34992⟩ ⟨1432029,2654208⟩ ⟨113276,209952⟩ "OHHOOHHOHH" (by decide +kernel)) (
    block ⟨18879,34992⟩ ⟨113276,209952⟩ ⟨18879,34992⟩ "HHI" (by decide +kernel))))))
-- row 30543 34992 COHOHOOOHCOHHII
private theorem c34992_30543 : Covers 30543 34992 := certified 30543 34992 21451 24576 (by decide) (
    CollatzOneOddWords.append (block ⟨30543,34992⟩ ⟨21451,24576⟩ ⟨183261,209952⟩ "COHOHOOOHC" (by decide +kernel)) (
    block ⟨30543,34992⟩ ⟨183261,209952⟩ ⟨30543,34992⟩ "OHHII" (by decide +kernel)))
private theorem c11664_7215 : Covers 7215 11664 := three 7215 11664 c34992_7215 c34992_18879 c34992_30543
-- row 11103 11664 DDDIICOHCOHHOOHHICOHHII
private theorem c11664_11103 : Covers 11103 11664 := certified 11103 11664 6580 6912 (by decide) (
    CollatzOneOddWords.append (block ⟨11103,11664⟩ ⟨6580,6912⟩ ⟨236876,248832⟩ "DDDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11103,11664⟩ ⟨236876,248832⟩ ⟨49966,52488⟩ "HHOOHHICOH" (by decide +kernel)) (
    block ⟨11103,11664⟩ ⟨49966,52488⟩ ⟨11103,11664⟩ "HII" (by decide +kernel))))
private theorem c3888_3327 : Covers 3327 3888 := three 3327 3888 c11664_3327 c11664_7215 c11664_11103
private theorem c1296_735 : Covers 735 1296 := three 735 1296 c3888_735 c3888_2031 c3888_3327
-- row 1167 1296 DDDDIDDDIICOHOOOHCOHOHHHHIIIIICOHHII
private theorem c1296_1167 : Covers 1167 1296 := certified 1167 1296 584 648 (by decide) (
    CollatzOneOddWords.append (block ⟨1167,1296⟩ ⟨584,648⟩ ⟨22147,24576⟩ "DDDDIDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1167,1296⟩ ⟨22147,24576⟩ ⟨189205,209952⟩ "COHOOOHCOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1167,1296⟩ ⟨189205,209952⟩ ⟨2335,2592⟩ "OHHHHIIIII" (by decide +kernel)) (
    block ⟨1167,1296⟩ ⟨2335,2592⟩ ⟨1167,1296⟩ "COHHII" (by decide +kernel)))))
theorem c432_303 : Covers 303 432 := three 303 432 c1296_303 c1296_735 c1296_1167
-- row 2523 6912 DDIIIDII
private theorem c6912_2523 : Covers 2523 6912 := certified 2523 6912 2396 6561 (by decide) (
    block ⟨2523,6912⟩ ⟨2396,6561⟩ ⟨2523,6912⟩ "DDIIIDII" (by decide +kernel))
-- row 5979 27648 DDDDDIDIDDIICOHCOHOOOHHICOHOHHHHIIIIDDDDIIDIDIIIICOHHOHHHHI
private theorem c27648_5979 : Covers 5979 27648 := certified 5979 27648 3784 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨5979,27648⟩ ⟨3784,17496⟩ ⟨430532,1990656⟩ "DDDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5979,27648⟩ ⟨430532,1990656⟩ ⟨2179565,10077696⟩ "IICOHCOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5979,27648⟩ ⟨2179565,10077696⟩ ⟨459752,2125764⟩ "OHHICOHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5979,27648⟩ ⟨459752,2125764⟩ ⟨363248,1679616⟩ "HHIIIIDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5979,27648⟩ ⟨363248,1679616⟩ ⟨255117,1179648⟩ "IIDIDIIIIC" (by decide +kernel)) (
    block ⟨5979,27648⟩ ⟨255117,1179648⟩ ⟨5979,27648⟩ "OHHOHHHHI" (by decide +kernel)))))))
-- row 19803 27648 DDIDIIIDII
private theorem c27648_19803 : Covers 19803 27648 := certified 19803 27648 14099 19683 (by decide) (
    block ⟨19803,27648⟩ ⟨14099,19683⟩ ⟨19803,27648⟩ "DDIDIIIDII" (by decide +kernel))
private theorem c13824_5979 : Covers 5979 13824 := two 5979 13824 c27648_5979 c27648_19803
-- row 12891 27648 DDDDDIDIICOHOHCOHHOOOHHIDIIIICOHHIDDDDIIDIDIIIICOHHOHHHHI
private theorem c27648_12891 : Covers 12891 27648 := certified 12891 27648 8158 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨12891,27648⟩ ⟨8158,17496⟩ ⟨464097,995328⟩ "DDDDDIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12891,27648⟩ ⟨464097,995328⟩ ⟨660797,1417176⟩ "OHOHCOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12891,27648⟩ ⟨660797,1417176⟩ ⟨195789,419904⟩ "OHHIDIIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12891,27648⟩ ⟨195789,419904⟩ ⟨348067,746496⟩ "OHHIDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12891,27648⟩ ⟨348067,746496⟩ ⟨412522,884736⟩ "DIDIIIICOH" (by decide +kernel)) (
    block ⟨12891,27648⟩ ⟨412522,884736⟩ ⟨12891,27648⟩ "HOHHHHI" (by decide +kernel)))))))
-- row 26715 82944 OODDDDIDIIDIDDDDIIIDIIICOHHHHOHOOHHHCOHHOOHHIDIIIDII
private theorem c82944_26715 : Covers 26715 82944 := certified 26715 82944 25359 78732 (by decide) (
    CollatzOneOddWords.append (block ⟨26715,82944⟩ ⟨25359,78732⟩ ⟨541003,1679616⟩ "OODDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨26715,82944⟩ ⟨541003,1679616⟩ ⟨6839342,21233664⟩ "DIDDDDIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨26715,82944⟩ ⟨6839342,21233664⟩ ⟨854918,2654208⟩ "IIICOHHHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨26715,82944⟩ ⟨854918,2654208⟩ ⟨135251,419904⟩ "HOOHHHCOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨26715,82944⟩ ⟨135251,419904⟩ ⟨60110,186624⟩ "OOHHIDIIID" (by decide +kernel)) (
    block ⟨26715,82944⟩ ⟨60110,186624⟩ ⟨26715,82944⟩ "II" (by decide +kernel)))))))
-- row 54363 248832 DDDDDIDIIDDDIDIIDIICOHOHHHHHOOHHICOHHII
private theorem c248832_54363 : Covers 54363 248832 := certified 54363 248832 34402 157464 (by decide) (
    CollatzOneOddWords.append (block ⟨54363,248832⟩ ⟨34402,157464⟩ ⟨1304726,5971968⟩ "DDDDDIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨54363,248832⟩ ⟨1304726,5971968⟩ ⟨8247153,37748736⟩ "DDIDIIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨54363,248832⟩ ⟨8247153,37748736⟩ ⟨652364,2985984⟩ "OHOHHHHHOO" (by decide +kernel)) (
    block ⟨54363,248832⟩ ⟨652364,2985984⟩ ⟨54363,248832⟩ "HHICOHHII" (by decide +kernel)))))
-- row 137307 248832 DDIICOHOOHOHHI
private theorem c248832_137307 : Covers 137307 248832 := certified 137307 248832 122051 221184 (by decide) (
    CollatzOneOddWords.append (block ⟨137307,248832⟩ ⟨122051,221184⟩ ⟨549229,995328⟩ "DDIICOHOOH" (by decide +kernel)) (
    block ⟨137307,248832⟩ ⟨549229,995328⟩ ⟨137307,248832⟩ "OHHI" (by decide +kernel)))
-- row 220251 248832 DDIDDDDDIDDIDIDIIICOHHHHHHHOOHOHHI
private theorem c248832_220251 : Covers 220251 248832 := certified 220251 248832 185837 209952 (by decide) (
    CollatzOneOddWords.append (block ⟨220251,248832⟩ ⟨185837,209952⟩ ⟨21144106,23887872⟩ "DDIDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨220251,248832⟩ ⟨21144106,23887872⟩ ⟨100238720,113246208⟩ "DIDIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨220251,248832⟩ ⟨100238720,113246208⟩ ⟨881005,995328⟩ "HHHHHHHOOH" (by decide +kernel)) (
    block ⟨220251,248832⟩ ⟨881005,995328⟩ ⟨220251,248832⟩ "OHHI" (by decide +kernel)))))
private theorem c82944_54363 : Covers 54363 82944 := three 54363 82944 c248832_54363 c248832_137307 c248832_220251
-- row 82011 248832 DDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHHHI
private theorem c248832_82011 : Covers 82011 248832 := certified 82011 248832 72899 221184 (by decide) (
    CollatzOneOddWords.append (block ⟨82011,248832⟩ ⟨72899,221184⟩ ⟨9331070,28311552⟩ "DDDDDDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨82011,248832⟩ ⟨9331070,28311552⟩ ⟨4428614,13436928⟩ "HCOHHOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨82011,248832⟩ ⟨4428614,13436928⟩ ⟨1312181,3981312⟩ "IDIIIICOHH" (by decide +kernel)) (
    block ⟨82011,248832⟩ ⟨1312181,3981312⟩ ⟨82011,248832⟩ "OHHHHI" (by decide +kernel)))))
-- row 164955 248832 DDDDIICOHODDIDDIIDIDIIDIICOHOHHHHHHOHOHHI
private theorem c248832_164955 : Covers 164955 248832 := certified 164955 248832 139181 209952 (by decide) (
    CollatzOneOddWords.append (block ⟨164955,248832⟩ ⟨139181,209952⟩ ⟨3340343,5038848⟩ "DDDDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨164955,248832⟩ ⟨3340343,5038848⟩ ⟨42228530,63700992⟩ "DDIDDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨164955,248832⟩ ⟨42228530,63700992⟩ ⟨28152352,42467328⟩ "IIDIICOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨164955,248832⟩ ⟨28152352,42467328⟩ ⟨247433,373248⟩ "HHHHHOHOHH" (by decide +kernel)) (
    block ⟨164955,248832⟩ ⟨247433,373248⟩ ⟨164955,248832⟩ "I" (by decide +kernel))))))
-- row 247899 746496 DDDDIDIICOHOHCOHHOHHHHI
private theorem c746496_247899 : Covers 247899 746496 := certified 247899 746496 220355 663552 (by decide) (
    CollatzOneOddWords.append (block ⟨247899,746496⟩ ⟨220355,663552⟩ ⟨9401810,28311552⟩ "DDDDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨247899,746496⟩ ⟨9401810,28311552⟩ ⟨1487396,4478976⟩ "HOHCOHHOHH" (by decide +kernel)) (
    block ⟨247899,746496⟩ ⟨1487396,4478976⟩ ⟨247899,746496⟩ "HHI" (by decide +kernel))))
-- row 496731 746496 ODDIICOHCOHOHHHCOHHII
private theorem c746496_496731 : Covers 496731 746496 := certified 496731 746496 392479 589824 (by decide) (
    CollatzOneOddWords.append (block ⟨496731,746496⟩ ⟨392479,589824⟩ ⟨10596938,15925248⟩ "ODDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨496731,746496⟩ ⟨10596938,15925248⟩ ⟨745097,1119744⟩ "HOHHHCOHHI" (by decide +kernel)) (
    block ⟨496731,746496⟩ ⟨745097,1119744⟩ ⟨496731,746496⟩ "I" (by decide +kernel))))
-- row 745563 746496 DDDIDDDIIIDIDIDIDDDIICOHOOOHOHHOHHICOHCOHHHHIDIDIDIIIIIIDDIICOHOOHCOHOHHOHHICOHHOOHHIDIIIDII
private theorem c746496_745563 : Covers 745563 746496 := certified 745563 746496 707704 708588 (by decide) (
    CollatzOneOddWords.append (block ⟨745563,746496⟩ ⟨707704,708588⟩ ⟨8946775,8957952⟩ "DDDIDDDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨745563,746496⟩ ⟨8946775,8957952⟩ ⟨113104901,113246208⟩ "DIDIDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨745563,746496⟩ ⟨113104901,113246208⟩ ⟨214722586,214990848⟩ "ICOHOOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨745563,746496⟩ ⟨214722586,214990848⟩ ⟨271758272,272097792⟩ "HOHHICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨745563,746496⟩ ⟨271758272,272097792⟩ ⟨40260482,40310784⟩ "HHHHIDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨745563,746496⟩ ⟨40260482,40310784⟩ ⟨6283603,6291456⟩ "IIIIIIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨745563,746496⟩ ⟨6283603,6291456⟩ ⟨53680628,53747712⟩ "COHOOHCOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨745563,746496⟩ ⟨53680628,53747712⟩ ⟨3774419,3779136⟩ "HHOHHICOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨745563,746496⟩ ⟨3774419,3779136⟩ ⟨1677518,1679616⟩ "OOHHIDIIID" (by decide +kernel)) (
    block ⟨745563,746496⟩ ⟨1677518,1679616⟩ ⟨745563,746496⟩ "II" (by decide +kernel)))))))))))
private theorem c248832_247899 : Covers 247899 248832 := three 247899 248832 c746496_247899 c746496_496731 c746496_745563
private theorem c82944_82011 : Covers 82011 82944 := three 82011 82944 c248832_82011 c248832_164955 c248832_247899
private theorem c27648_26715 : Covers 26715 27648 := three 26715 27648 c82944_26715 c82944_54363 c82944_82011
private theorem c13824_12891 : Covers 12891 13824 := two 12891 13824 c27648_12891 c27648_26715
private theorem c6912_5979 : Covers 5979 6912 := two 5979 6912 c13824_5979 c13824_12891
theorem c3456_2523 : Covers 2523 3456 := two 2523 3456 c6912_2523 c6912_5979
-- row 699 7776 DDDDDDDDIDIDIIIIICOHHOOHHHHHOHHI
private theorem c7776_699 : Covers 699 7776 := certified 699 7776 590 6561 (by decide) (
    CollatzOneOddWords.append (block ⟨699,7776⟩ ⟨590,6561⟩ ⟨201386,2239488⟩ "DDDDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨699,7776⟩ ⟨201386,2239488⟩ ⟨79558,884736⟩ "IDIIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨699,7776⟩ ⟨79558,884736⟩ ⟨2098,23328⟩ "HOOHHHHHOH" (by decide +kernel)) (
    block ⟨699,7776⟩ ⟨2098,23328⟩ ⟨699,7776⟩ "HI" (by decide +kernel)))))
-- row 3291 209952 DDDIIIDDDDIICOHCOHHOHHICOHHHHOHCOHHII
private theorem c209952_3291 : Covers 3291 209952 := certified 3291 209952 2926 186624 (by decide) (
    CollatzOneOddWords.append (block ⟨3291,209952⟩ ⟨2926,186624⟩ ⟨110960,7077888⟩ "DDDIIIDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3291,209952⟩ ⟨110960,7077888⟩ ⟨187244,11943936⟩ "IICOHCOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3291,209952⟩ ⟨187244,11943936⟩ ⟨13166,839808⟩ "HHICOHHHHO" (by decide +kernel)) (
    block ⟨3291,209952⟩ ⟨13166,839808⟩ ⟨3291,209952⟩ "HCOHHII" (by decide +kernel)))))
-- row 73275 209952 DDDDIICODDDDIIIIIDIIIIICOHHOOHHOHHHCOHOHHI
private theorem c209952_73275 : Covers 73275 209952 := certified 73275 209952 61826 177147 (by decide) (
    CollatzOneOddWords.append (block ⟨73275,209952⟩ ⟨61826,177147⟩ ⟨7913720,22674816⟩ "DDDDIICODD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨73275,209952⟩ ⟨7913720,22674816⟩ ⟨3705371,10616832⟩ "DDIIIIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨73275,209952⟩ ⟨3705371,10616832⟩ ⟨1389514,3981312⟩ "IIICOHHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨73275,209952⟩ ⟨1389514,3981312⟩ ⟨219826,629856⟩ "HOHHHCOHOH" (by decide +kernel)) (
    block ⟨73275,209952⟩ ⟨219826,629856⟩ ⟨73275,209952⟩ "HI" (by decide +kernel))))))
-- row 143259 209952 DDDDIIDDDIIIDDDIDIIDIICOHOHHHHHOOHHHCOHOHHI
private theorem c209952_143259 : Covers 143259 209952 := certified 143259 209952 120875 177147 (by decide) (
    CollatzOneOddWords.append (block ⟨143259,209952⟩ ⟨120875,177147⟩ ⟨4584293,6718464⟩ "DDDDIIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨143259,209952⟩ ⟨4584293,6718464⟩ ⟨19318166,28311552⟩ "IIDDDIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨143259,209952⟩ ⟨19318166,28311552⟩ ⟨1811078,2654208⟩ "IICOHOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨143259,209952⟩ ⟨1811078,2654208⟩ ⟨859556,1259712⟩ "HOOHHHCOHO" (by decide +kernel)) (
    block ⟨143259,209952⟩ ⟨859556,1259712⟩ ⟨143259,209952⟩ "HHI" (by decide +kernel))))))
private theorem c69984_3291 : Covers 3291 69984 := three 3291 69984 c209952_3291 c209952_73275 c209952_143259
-- row 26619 69984 DDDDIICODDDDIIIIIDIIIICOHHOHHOHHHCOHOHHI
private theorem c69984_26619 : Covers 26619 69984 := certified 26619 69984 22460 59049 (by decide) (
    CollatzOneOddWords.append (block ⟨26619,69984⟩ ⟨22460,59049⟩ ⟨2874872,7558272⟩ "DDDDIICODD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨26619,69984⟩ ⟨2874872,7558272⟩ ⟨1346075,3538944⟩ "DDIIIIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨26619,69984⟩ ⟨1346075,3538944⟩ ⟨378584,995328⟩ "IICOHHOHHO" (by decide +kernel)) (
    block ⟨26619,69984⟩ ⟨378584,995328⟩ ⟨26619,69984⟩ "HHHCOHOHHI" (by decide +kernel)))))
-- row 49947 69984 DDDIDIIDIDDDDIDDIDIICOHOHOOHHOOOHHHOHOHHHHIIDII
private theorem c69984_49947 : Covers 49947 69984 := certified 49947 69984 28096 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨49947,69984⟩ ⟨28096,39366⟩ ⟨355186,497664⟩ "DDDIDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨49947,69984⟩ ⟨355186,497664⟩ ⟨4490251,6291456⟩ "DDDIDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨49947,69984⟩ ⟨4490251,6291456⟩ ⟨6393347,8957952⟩ "COHOHOOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨49947,69984⟩ ⟨6393347,8957952⟩ ⟨505724,708588⟩ "OOHHHOHOHH" (by decide +kernel)) (
    block ⟨49947,69984⟩ ⟨505724,708588⟩ ⟨49947,69984⟩ "HHIIDII" (by decide +kernel))))))
private theorem c23328_3291 : Covers 3291 23328 := three 3291 23328 c69984_3291 c69984_26619 c69984_49947
-- row 11067 23328 DIDIICOHOHCOHOHHI
private theorem c23328_11067 : Covers 11067 23328 := certified 11067 23328 9838 20736 (by decide) (
    CollatzOneOddWords.append (block ⟨11067,23328⟩ ⟨9838,20736⟩ ⟨19675,41472⟩ "DIDIICOHOH" (by decide +kernel)) (
    block ⟨11067,23328⟩ ⟨19675,41472⟩ ⟨11067,23328⟩ "COHOHHI" (by decide +kernel)))
-- row 18843 23328 DDIDDDIDIDDDIDIDIIICOHHHHHHHOHCOHOHHI
private theorem c23328_18843 : Covers 18843 23328 := certified 18843 23328 15899 19683 (by decide) (
    CollatzOneOddWords.append (block ⟨18843,23328⟩ ⟨15899,19683⟩ ⟨602978,746496⟩ "DDIDDDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18843,23328⟩ ⟨602978,746496⟩ ⟨3811413,4718592⟩ "DDIDIDIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18843,23328⟩ ⟨3811413,4718592⟩ ⟨33499,41472⟩ "OHHHHHHHOH" (by decide +kernel)) (
    block ⟨18843,23328⟩ ⟨33499,41472⟩ ⟨18843,23328⟩ "COHOHHI" (by decide +kernel)))))
private theorem c7776_3291 : Covers 3291 7776 := three 3291 7776 c23328_3291 c23328_11067 c23328_18843
-- row 5883 7776 DDDIICOHCOHHOHHICOHHII
private theorem c7776_5883 : Covers 5883 7776 := certified 5883 7776 5230 6912 (by decide) (
    CollatzOneOddWords.append (block ⟨5883,7776⟩ ⟨5230,6912⟩ ⟨188276,248832⟩ "DDDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5883,7776⟩ ⟨188276,248832⟩ ⟨13238,17496⟩ "HHOHHICOHH" (by decide +kernel)) (
    block ⟨5883,7776⟩ ⟨13238,17496⟩ ⟨5883,7776⟩ "II" (by decide +kernel))))
private theorem c2592_699 : Covers 699 2592 := three 699 2592 c7776_699 c7776_3291 c7776_5883
-- row 1563 7776 DDDDDDDIICOHCOHHOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHICOHHII
private theorem c7776_1563 : Covers 1563 7776 := certified 1563 7776 1390 6912 (by decide) (
    CollatzOneOddWords.append (block ⟨1563,7776⟩ ⟨1390,6912⟩ ⟨237225,1179648⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1563,7776⟩ ⟨237225,1179648⟩ ⟨1013309,5038848⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1563,7776⟩ ⟨1013309,5038848⟩ ⟨66719,331776⟩ "OHHIDIIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1563,7776⟩ ⟨66719,331776⟩ ⟨42221,209952⟩ "ICOHHOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1563,7776⟩ ⟨42221,209952⟩ ⟨12509,62208⟩ "IDIIIICOHH" (by decide +kernel)) (
    block ⟨1563,7776⟩ ⟨12509,62208⟩ ⟨1563,7776⟩ "OHHICOHHII" (by decide +kernel)))))))
-- row 4155 7776 COHCOHOHHI
private theorem c7776_4155 : Covers 4155 7776 := certified 4155 7776 3283 6144 (by decide) (
    block ⟨4155,7776⟩ ⟨3283,6144⟩ ⟨4155,7776⟩ "COHCOHOHHI" (by decide +kernel))
-- row 6747 7776 DDDDIDDIDDIDIDIIICOHHHHHHHCOHOHHI
private theorem c7776_6747 : Covers 6747 7776 := certified 6747 7776 5693 6561 (by decide) (
    CollatzOneOddWords.append (block ⟨6747,7776⟩ ⟨5693,6561⟩ ⟨647732,746496⟩ "DDDDIDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6747,7776⟩ ⟨647732,746496⟩ ⟨767680,884736⟩ "IDIDIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6747,7776⟩ ⟨767680,884736⟩ ⟨40484,46656⟩ "HHHHHHCOHO" (by decide +kernel)) (
    block ⟨6747,7776⟩ ⟨40484,46656⟩ ⟨6747,7776⟩ "HHI" (by decide +kernel)))))
private theorem c2592_1563 : Covers 1563 2592 := three 1563 2592 c7776_1563 c7776_4155 c7776_6747
-- row 2427 2592 DDDDDDDDIDIDIIIICOHHOHHHHHOHHI
private theorem c2592_2427 : Covers 2427 2592 := certified 2427 2592 2048 2187 (by decide) (
    CollatzOneOddWords.append (block ⟨2427,2592⟩ ⟨2048,2187⟩ ⟨699050,746496⟩ "DDDDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2427,2592⟩ ⟨699050,746496⟩ ⟨207125,221184⟩ "IDIIIICOHH" (by decide +kernel)) (
    block ⟨2427,2592⟩ ⟨207125,221184⟩ ⟨2427,2592⟩ "OHHHHHOHHI" (by decide +kernel))))
theorem c864_699 : Covers 699 864 := three 699 864 c2592_699 c2592_1563 c2592_2427
-- row 3967 46656 ODDDDIDIDDDDIICOHOOOOHHHHHHIDDIDDDIIIIDIIICOHHHHOHHOHOOHHI
private theorem c46656_3967 : Covers 3967 46656 := certified 3967 46656 2975 34992 (by decide) (
    CollatzOneOddWords.append (block ⟨3967,46656⟩ ⟨2975,34992⟩ ⟨253892,2985984⟩ "ODDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3967,46656⟩ ⟨253892,2985984⟩ ⟨3427541,40310784⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3967,46656⟩ ⟨3427541,40310784⟩ ⟨214220,2519424⟩ "OHHHHHHIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3967,46656⟩ ⟨214220,2519424⟩ ⟨300905,3538944⟩ "IDDDIIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3967,46656⟩ ⟨300905,3538944⟩ ⟨28210,331776⟩ "IICOHHHHOH" (by decide +kernel)) (
    block ⟨3967,46656⟩ ⟨28210,331776⟩ ⟨3967,46656⟩ "HOHOOHHI" (by decide +kernel)))))))
-- row 19519 46656 DDIICOHCOHOHHH
private theorem c46656_19519 : Covers 19519 46656 := certified 19519 46656 11567 27648 (by decide) (
    CollatzOneOddWords.append (block ⟨19519,46656⟩ ⟨11567,27648⟩ ⟨104101,248832⟩ "DDIICOHCOH" (by decide +kernel)) (
    block ⟨19519,46656⟩ ⟨104101,248832⟩ ⟨19519,46656⟩ "OHHH" (by decide +kernel)))
-- row 35071 46656 OODDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHIDIICODDIDIIDIDIIDIIIICOHHOHHICOHHOHHOHHI
private theorem c46656_35071 : Covers 35071 46656 := certified 35071 46656 26303 34992 (by decide) (
    CollatzOneOddWords.append (block ⟨35071,46656⟩ ⟨26303,34992⟩ ⟨1683427,2239488⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨35071,46656⟩ ⟨1683427,2239488⟩ ⟨14381468,19131876⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨35071,46656⟩ ⟨14381468,19131876⟩ ⟨4261172,5668704⟩ "HHIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨35071,46656⟩ ⟨4261172,5668704⟩ ⟨710193,944784⟩ "HHOHHIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨35071,46656⟩ ⟨710193,944784⟩ ⟨6733682,8957952⟩ "ODDIDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨35071,46656⟩ ⟨6733682,8957952⟩ ⟨2660218,3538944⟩ "IIDIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨35071,46656⟩ ⟨2660218,3538944⟩ ⟨561140,746496⟩ "HOHHICOHHO" (by decide +kernel)) (
    block ⟨35071,46656⟩ ⟨561140,746496⟩ ⟨35071,46656⟩ "HHOHHI" (by decide +kernel)))))))))
private theorem c15552_3967 : Covers 3967 15552 := three 3967 15552 c46656_3967 c46656_19519 c46656_35071
-- row 9151 15552 ODDDDDDIIIDIIICOHHHHOHOOHHI
private theorem c15552_9151 : Covers 9151 15552 := certified 9151 15552 6863 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨9151,15552⟩ ⟨6863,11664⟩ ⟨195223,331776⟩ "ODDDDDDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9151,15552⟩ ⟨195223,331776⟩ ⟨32537,55296⟩ "DIIICOHHHH" (by decide +kernel)) (
    block ⟨9151,15552⟩ ⟨32537,55296⟩ ⟨9151,15552⟩ "OHOOHHI" (by decide +kernel))))
-- row 14335 15552 DDDDDDIICOHCOHHOOOHHICOHOHHHHIIIII
private theorem c15552_14335 : Covers 14335 15552 := certified 14335 15552 12743 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨14335,15552⟩ ⟨12743,13824⟩ ⟨1631102,1769472⟩ "DDDDDDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨14335,15552⟩ ⟨1631102,1769472⟩ ⟨774137,839808⟩ "HCOHHOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨14335,15552⟩ ⟨774137,839808⟩ ⟨72575,78732⟩ "ICOHOHHHHI" (by decide +kernel)) (
    block ⟨14335,15552⟩ ⟨72575,78732⟩ ⟨14335,15552⟩ "IIII" (by decide +kernel)))))
theorem c5184_3967 : Covers 3967 5184 := three 3967 5184 c15552_3967 c15552_9151 c15552_14335
-- row 231 5184 ODDDDIIDIDDDDIICOHOOOOHHHOHHHHIIDIDDDDDIDIDIIICOHHHHHHHOHHI
private theorem c5184_231 : Covers 231 5184 := certified 231 5184 195 4374 (by decide) (
    CollatzOneOddWords.append (block ⟨231,5184⟩ ⟨195,4374⟩ ⟨5554,124416⟩ "ODDDDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨231,5184⟩ ⟨5554,124416⟩ ⟨99971,2239488⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨231,5184⟩ ⟨99971,2239488⟩ ⟨2636,59049⟩ "OOHHHOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨231,5184⟩ ⟨2636,59049⟩ ⟨33301,746496⟩ "IIDIDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨231,5184⟩ ⟨33301,746496⟩ ⟨29600,663552⟩ "DIDIIICOHH" (by decide +kernel)) (
    block ⟨231,5184⟩ ⟨29600,663552⟩ ⟨231,5184⟩ "HHHHHOHHI" (by decide +kernel)))))))
-- row 2823 10368 DDIDIII
private theorem c10368_2823 : Covers 2823 10368 := certified 2823 10368 1787 6561 (by decide) (
    block ⟨2823,10368⟩ ⟨1787,6561⟩ ⟨2823,10368⟩ "DDIDIII" (by decide +kernel))
-- row 8007 10368 DDDIDDDIICOHCOHHHHICOHHHHIDIDIII
private theorem c10368_8007 : Covers 8007 10368 := certified 8007 10368 6757 8748 (by decide) (
    CollatzOneOddWords.append (block ⟨8007,10368⟩ ⟨6757,8748⟩ ⟨384393,497664⟩ "DDDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8007,10368⟩ ⟨384393,497664⟩ ⟨162165,209952⟩ "OHCOHHHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8007,10368⟩ ⟨162165,209952⟩ ⟨18017,23328⟩ "OHHHHIDIDI" (by decide +kernel)) (
    block ⟨8007,10368⟩ ⟨18017,23328⟩ ⟨8007,10368⟩ "II" (by decide +kernel)))))
private theorem c5184_2823 : Covers 2823 5184 := two 2823 5184 c10368_2823 c10368_8007
private theorem c2592_231 : Covers 231 2592 := two 231 2592 c5184_231 c5184_2823
-- row 1527 2592 DDIII
private theorem c2592_1527 : Covers 1527 2592 := certified 1527 2592 1289 2187 (by decide) (
    block ⟨1527,2592⟩ ⟨1289,2187⟩ ⟨1527,2592⟩ "DDIII" (by decide +kernel))
theorem c1296_231 : Covers 231 1296 := two 231 1296 c2592_231 c2592_1527
-- row 3183 13824 DDDDIDIDIDIDDDDIICOHOOOOHHHHOHHHHOOHHIDIIDIIII
private theorem c13824_3183 : Covers 3183 13824 := certified 3183 13824 2015 8748 (by decide) (
    CollatzOneOddWords.append (block ⟨3183,13824⟩ ⟨2015,8748⟩ ⟨76418,331776⟩ "DDDDIDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3183,13824⟩ ⟨76418,331776⟩ ⟨815119,3538944⟩ "IDDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3183,13824⟩ ⟨815119,3538944⟩ ⟨193432,839808⟩ "OOOOHHHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3183,13824⟩ ⟨193432,839808⟩ ⟨12089,52488⟩ "HHHOOHHIDI" (by decide +kernel)) (
    block ⟨3183,13824⟩ ⟨12089,52488⟩ ⟨3183,13824⟩ "IDIIII" (by decide +kernel))))))
-- row 10095 13824 ODDIIDIIII
private theorem c13824_10095 : Covers 10095 13824 := certified 10095 13824 9583 13122 (by decide) (
    block ⟨10095,13824⟩ ⟨9583,13122⟩ ⟨10095,13824⟩ "ODDIIDIIII" (by decide +kernel))
theorem c6912_3183 : Covers 3183 6912 := two 3183 6912 c13824_3183 c13824_10095
-- row 255 1728 OODDDDDDIICOHCOHHOOOHHIDIIIIDIDIIIICOHHOHHHHI
theorem c1728_255 : Covers 255 1728 := certified 255 1728 191 1296 (by decide) (
    CollatzOneOddWords.append (block ⟨255,1728⟩ ⟨191,1296⟩ ⟨12259,82944⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨255,1728⟩ ⟨12259,82944⟩ ⟨104732,708588⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨255,1728⟩ ⟨104732,708588⟩ ⟨9193,62208⟩ "HHIDIIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨255,1728⟩ ⟨9193,62208⟩ ⟨6128,41472⟩ "DIIIICOHHO" (by decide +kernel)) (
    block ⟨255,1728⟩ ⟨6128,41472⟩ ⟨255,1728⟩ "HHHHI" (by decide +kernel))))))
-- row 31 432 OOH
private theorem c432_31 : Covers 31 432 := certified 31 432 27 384 (by decide) (
    block ⟨31,432⟩ ⟨27,384⟩ ⟨31,432⟩ "OOH" (by decide +kernel))
-- row 175 432 OOH
private theorem c432_175 : Covers 175 432 := certified 175 432 155 384 (by decide) (
    block ⟨175,432⟩ ⟨155,384⟩ ⟨175,432⟩ "OOH" (by decide +kernel))
-- row 319 432 OOH
private theorem c432_319 : Covers 319 432 := certified 319 432 283 384 (by decide) (
    block ⟨319,432⟩ ⟨283,384⟩ ⟨319,432⟩ "OOH" (by decide +kernel))
theorem c144_31 : Covers 31 144 := three 31 144 c432_31 c432_175 c432_319
end CollatzOneOddTable

import CollatzOneOddWords

namespace CollatzOneOddTable
open CollatzOneOddWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

-- row 351 11664 DDIDIDDDDDIDIICOHOHCOHHOOHHHHHHII
private theorem c11664_351 : Covers 351 11664 := certified 351 11664 176 5832 (by decide) (
    CollatzOneOddWords.append (block ⟨351,11664⟩ ⟨176,5832⟩ ⟨20000,663552⟩ "DDIDIDDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨351,11664⟩ ⟨20000,663552⟩ ⟨59997,1990656⟩ "IDIICOHOHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨351,11664⟩ ⟨59997,1990656⟩ ⟨1582,52488⟩ "OHHOOHHHHH" (by decide +kernel)) (
    block ⟨351,11664⟩ ⟨1582,52488⟩ ⟨351,11664⟩ "HII" (by decide +kernel)))))
-- row 4239 11664 DDIDDDIIDDIICOHOOHOHHOHHICOHHII
private theorem c11664_4239 : Covers 4239 11664 := certified 4239 11664 2120 5832 (by decide) (
    CollatzOneOddWords.append (block ⟨4239,11664⟩ ⟨2120,5832⟩ ⟨80396,221184⟩ "DDIDDDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4239,11664⟩ ⟨80396,221184⟩ ⟨67834,186624⟩ "IICOHOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4239,11664⟩ ⟨67834,186624⟩ ⟨6359,17496⟩ "HOHHICOHHI" (by decide +kernel)) (
    block ⟨4239,11664⟩ ⟨6359,17496⟩ ⟨4239,11664⟩ "I" (by decide +kernel)))))
-- row 8127 34992 DDIDIDIDDIDDDIICOHCOHHHHOHHHOHCOHHII
private theorem c34992_8127 : Covers 8127 34992 := certified 8127 34992 4064 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨8127,34992⟩ ⟨4064,17496⟩ ⟨51373,221184⟩ "DDIDIDIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8127,34992⟩ ⟨51373,221184⟩ ⟨1849424,7962624⟩ "DDDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8127,34992⟩ ⟨1849424,7962624⟩ ⟨16255,69984⟩ "HHHHOHHHOH" (by decide +kernel)) (
    block ⟨8127,34992⟩ ⟨16255,69984⟩ ⟨8127,34992⟩ "COHHII" (by decide +kernel)))))
-- row 19791 34992 DDIDDDIIIDDDIICOHOOOHHOOHOHHHHII
private theorem c34992_19791 : Covers 19791 34992 := certified 19791 34992 9896 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨19791,34992⟩ ⟨9896,17496⟩ ⟨125102,221184⟩ "DDIDDDIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19791,34992⟩ ⟨125102,221184⟩ ⟨1688876,2985984⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19791,34992⟩ ⟨1688876,2985984⟩ ⟨44531,78732⟩ "HHOOHOHHHH" (by decide +kernel)) (
    block ⟨19791,34992⟩ ⟨44531,78732⟩ ⟨19791,34992⟩ "II" (by decide +kernel)))))
-- row 31455 34992 DDIDDDIDDDDIDIDIICOHOHOHOOOOHHOHHHHHHIII
private theorem c34992_31455 : Covers 31455 34992 := certified 31455 34992 15728 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨31455,34992⟩ ⟨15728,17496⟩ ⟨1789480,1990656⟩ "DDIDDDIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨31455,34992⟩ ⟨1789480,1990656⟩ ⟨6362593,7077888⟩ "DIDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨31455,34992⟩ ⟨6362593,7077888⟩ ⟨4529621,5038848⟩ "OHOHOOOOHH" (by decide +kernel)) (
    block ⟨31455,34992⟩ ⟨4529621,5038848⟩ ⟨31455,34992⟩ "OHHHHHHIII" (by decide +kernel)))))
private theorem c11664_8127 : Covers 8127 11664 := three 8127 11664 c34992_8127 c34992_19791 c34992_31455
private theorem c3888_351 : Covers 351 3888 := three 351 3888 c11664_351 c11664_4239 c11664_8127
-- row 1647 34992 DDIDIDIIDDIICOHOOHOHOHOHHI
private theorem c34992_1647 : Covers 1647 34992 := certified 1647 34992 824 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨1647,34992⟩ ⟨824,17496⟩ ⟨10412,221184⟩ "DDIDIDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1647,34992⟩ ⟨10412,221184⟩ ⟨8785,186624⟩ "IICOHOOHOH" (by decide +kernel)) (
    block ⟨1647,34992⟩ ⟨8785,186624⟩ ⟨1647,34992⟩ "OHOHHI" (by decide +kernel))))
-- row 13311 34992 ODDDDDDIDDDDIIIIDIIICOHHHHOHHOHOHOHOHHI
private theorem c34992_13311 : Covers 13311 34992 := certified 13311 34992 9983 26244 (by decide) (
    CollatzOneOddWords.append (block ⟨13311,34992⟩ ⟨9983,26244⟩ ⟨2555732,6718464⟩ "ODDDDDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13311,34992⟩ ⟨2555732,6718464⟩ ⟨1196647,3145728⟩ "DDIIIIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13311,34992⟩ ⟨1196647,3145728⟩ ⟨189314,497664⟩ "COHHHHOHHO" (by decide +kernel)) (
    block ⟨13311,34992⟩ ⟨189314,497664⟩ ⟨13311,34992⟩ "HOHOHOHHI" (by decide +kernel)))))
-- row 24975 104976 ODDDDDDIDDDDIIIIDIIIICOHHOHHOHHOHOHOHOHHI
private theorem c104976_24975 : Covers 24975 104976 := certified 24975 104976 18731 78732 (by decide) (
    CollatzOneOddWords.append (block ⟨24975,104976⟩ ⟨18731,78732⟩ ⟨4795220,20155392⟩ "ODDDDDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨24975,104976⟩ ⟨4795220,20155392⟩ ⟨2245223,9437184⟩ "DDIIIIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨24975,104976⟩ ⟨2245223,9437184⟩ ⟨473602,1990656⟩ "ICOHHOHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨24975,104976⟩ ⟨473602,1990656⟩ ⟨37463,157464⟩ "HOHOHOHOHH" (by decide +kernel)) (
    block ⟨24975,104976⟩ ⟨37463,157464⟩ ⟨24975,104976⟩ "I" (by decide +kernel))))))
-- row 59967 104976 DDIDDDIIIDDIDDDIICOHCOHHHHOHOOOHOHHHHII
private theorem c104976_59967 : Covers 59967 104976 := certified 59967 104976 29984 52488 (by decide) (
    CollatzOneOddWords.append (block ⟨59967,104976⟩ ⟨29984,52488⟩ ⟨379054,663552⟩ "DDIDDDIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨59967,104976⟩ ⟨379054,663552⟩ ⟨4043239,7077888⟩ "DIDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨59967,104976⟩ ⟨4043239,7077888⟩ ⟨1918961,3359232⟩ "COHHHHOHOO" (by decide +kernel)) (
    block ⟨59967,104976⟩ ⟨1918961,3359232⟩ ⟨59967,104976⟩ "OHOHHHHII" (by decide +kernel)))))
-- row 94959 104976 DDDDDDDDIDIIICOHHHHIDDDIICOHOOOHOHCOHOHHHHIIIDDIDIIIIIDDDIICOHOOOHHOHOHHOHHICOHHII
private theorem c104976_94959 : Covers 94959 104976 := certified 94959 104976 47480 52488 (by decide) (
    CollatzOneOddWords.append (block ⟨94959,104976⟩ ⟨47480,52488⟩ ⟨16206506,17915904⟩ "DDDDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨94959,104976⟩ ⟨16206506,17915904⟩ ⟨900361,995328⟩ "IIICOHHHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨94959,104976⟩ ⟨900361,995328⟩ ⟨16206497,17915904⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨94959,104976⟩ ⟨16206497,17915904⟩ ⟨7691756,8503056⟩ "OHOHCOHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨94959,104976⟩ ⟨7691756,8503056⟩ ⟨2025809,2239488⟩ "HHIIIDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨94959,104976⟩ ⟨2025809,2239488⟩ ⟨4268361,4718592⟩ "IIIIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨94959,104976⟩ ⟨4268361,4718592⟩ ⟨3038708,3359232⟩ "OHOOOHHOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨94959,104976⟩ ⟨3038708,3359232⟩ ⟨213659,236196⟩ "HHOHHICOHH" (by decide +kernel)) (
    block ⟨94959,104976⟩ ⟨213659,236196⟩ ⟨94959,104976⟩ "II" (by decide +kernel))))))))))
private theorem c34992_24975 : Covers 24975 34992 := three 24975 34992 c104976_24975 c104976_59967 c104976_94959
private theorem c11664_1647 : Covers 1647 11664 := three 1647 11664 c34992_1647 c34992_13311 c34992_24975
-- row 5535 34992 OODDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHHOHOHHI
private theorem c34992_5535 : Covers 5535 34992 := certified 5535 34992 3887 24576 (by decide) (
    CollatzOneOddWords.append (block ⟨5535,34992⟩ ⟨3887,24576⟩ ⟨248803,1572864⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5535,34992⟩ ⟨248803,1572864⟩ ⟨2125520,13436928⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5535,34992⟩ ⟨2125520,13436928⟩ ⟨629780,3981312⟩ "HHIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5535,34992⟩ ⟨629780,3981312⟩ ⟨16606,104976⟩ "HHOHHHOHOH" (by decide +kernel)) (
    block ⟨5535,34992⟩ ⟨16606,104976⟩ ⟨5535,34992⟩ "HI" (by decide +kernel))))))
-- row 17199 104976 DDDIDIDIDDDDDIICOHOOOOOHOHOOHHHHHHIIDDIICOHCOHOHHHHIIIICOHHII
private theorem c104976_17199 : Covers 17199 104976 := certified 17199 104976 15289 93312 (by decide) (
    CollatzOneOddWords.append (block ⟨17199,104976⟩ ⟨15289,93312⟩ ⟨579844,3538944⟩ "DDDIDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17199,104976⟩ ⟨579844,3538944⟩ ⟨10437191,63700992⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17199,104976⟩ ⟨10437191,63700992⟩ ⟨7430384,45349632⟩ "OOOHOHOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17199,104976⟩ ⟨7430384,45349632⟩ ⟨366931,2239488⟩ "HHHHIIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17199,104976⟩ ⟨366931,2239488⟩ ⟨348298,2125764⟩ "COHCOHOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17199,104976⟩ ⟨348298,2125764⟩ ⟨25799,157464⟩ "HIIIICOHHI" (by decide +kernel)) (
    block ⟨17199,104976⟩ ⟨25799,157464⟩ ⟨17199,104976⟩ "I" (by decide +kernel))))))))
-- row 52191 104976 DDIDDDIIIIDDDDIICOHCOHHOHHOHHHOHCOHHII
private theorem c104976_52191 : Covers 52191 104976 := certified 52191 104976 26096 52488 (by decide) (
    CollatzOneOddWords.append (block ⟨52191,104976⟩ ⟨26096,52488⟩ ⟨109967,221184⟩ "DDIDDDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨52191,104976⟩ ⟨109967,221184⟩ ⟨5278413,10616832⟩ "DDDDIICOHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨52191,104976⟩ ⟨5278413,10616832⟩ ⟨139177,279936⟩ "OHHOHHOHHH" (by decide +kernel)) (
    block ⟨52191,104976⟩ ⟨139177,279936⟩ ⟨52191,104976⟩ "OHCOHHII" (by decide +kernel)))))
-- row 87183 104976 ODDDDDDIDDDDIIIIDIIDIICOHOHHHHOHHOHOHOHOHHI
private theorem c104976_87183 : Covers 87183 104976 := certified 87183 104976 65387 78732 (by decide) (
    CollatzOneOddWords.append (block ⟨87183,104976⟩ ⟨65387,78732⟩ ⟨16739156,20155392⟩ "ODDDDDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨87183,104976⟩ ⟨16739156,20155392⟩ ⟨23512886,28311552⟩ "DDIIIIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨87183,104976⟩ ⟨23512886,28311552⟩ ⟨2204333,2654208⟩ "IICOHOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨87183,104976⟩ ⟨2204333,2654208⟩ ⟨523100,629856⟩ "OHHOHOHOHO" (by decide +kernel)) (
    block ⟨87183,104976⟩ ⟨523100,629856⟩ ⟨87183,104976⟩ "HHI" (by decide +kernel))))))
private theorem c34992_17199 : Covers 17199 34992 := three 17199 34992 c104976_17199 c104976_52191 c104976_87183
-- row 28863 34992 DDDDDDDDIDIIICOHHHHIDIDDDIICOHOOOHOHHOOHCOHOHHHHIIIIICOHHII
private theorem c34992_28863 : Covers 28863 34992 := certified 28863 34992 14432 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨28863,34992⟩ ⟨14432,17496⟩ ⟨4926122,5971968⟩ "DDDDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28863,34992⟩ ⟨4926122,5971968⟩ ⟨273673,331776⟩ "IIICOHHHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28863,34992⟩ ⟨273673,331776⟩ ⟨2919175,3538944⟩ "DIDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28863,34992⟩ ⟨2919175,3538944⟩ ⟨2078203,2519424⟩ "OOOHOHHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28863,34992⟩ ⟨2078203,2519424⟩ ⟨194831,236196⟩ "COHOHHHHII" (by decide +kernel)) (
    block ⟨28863,34992⟩ ⟨194831,236196⟩ ⟨28863,34992⟩ "IIICOHHII" (by decide +kernel)))))))
private theorem c11664_5535 : Covers 5535 11664 := three 5535 11664 c34992_5535 c34992_17199 c34992_28863
-- row 9423 11664 DDDDIDDIDIDDDIICOHOOOHOHHHCOHOHHHHIIIICOHHII
private theorem c11664_9423 : Covers 9423 11664 := certified 9423 11664 4712 5832 (by decide) (
    CollatzOneOddWords.append (block ⟨9423,11664⟩ ⟨4712,5832⟩ ⟨178705,221184⟩ "DDDDIDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9423,11664⟩ ⟨178705,221184⟩ ⟨3216689,3981312⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9423,11664⟩ ⟨3216689,3981312⟩ ⟨1526672,1889568⟩ "OHOHHHCOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9423,11664⟩ ⟨1526672,1889568⟩ ⟨84812,104976⟩ "HHHHIIIICO" (by decide +kernel)) (
    block ⟨9423,11664⟩ ⟨84812,104976⟩ ⟨9423,11664⟩ "HHII" (by decide +kernel))))))
private theorem c3888_1647 : Covers 1647 3888 := three 1647 3888 c11664_1647 c11664_5535 c11664_9423
-- row 2943 3888 DDIDIDIICOHOHOHCOHHII
private theorem c3888_2943 : Covers 2943 3888 := certified 2943 3888 1472 1944 (by decide) (
    CollatzOneOddWords.append (block ⟨2943,3888⟩ ⟨1472,1944⟩ ⟨20930,27648⟩ "DDIDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2943,3888⟩ ⟨20930,27648⟩ ⟨4415,5832⟩ "HOHOHCOHHI" (by decide +kernel)) (
    block ⟨2943,3888⟩ ⟨4415,5832⟩ ⟨2943,3888⟩ "I" (by decide +kernel))))
theorem c1296_351 : Covers 351 1296 := three 351 1296 c3888_351 c3888_1647 c3888_2943
-- row 55023 497664 DDDDDDDIICOHCOHHOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHICOHHII
private theorem c497664_55023 : Covers 55023 497664 := certified 55023 497664 48910 442368 (by decide) (
    CollatzOneOddWords.append (block ⟨55023,497664⟩ ⟨48910,442368⟩ ⟨8347305,75497472⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨55023,497664⟩ ⟨8347305,75497472⟩ ⟨35655389,322486272⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨55023,497664⟩ ⟨35655389,322486272⟩ ⟨2347679,21233664⟩ "OHHIDIIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨55023,497664⟩ ⟨2347679,21233664⟩ ⟨1485641,13436928⟩ "ICOHHOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨55023,497664⟩ ⟨1485641,13436928⟩ ⟨440189,3981312⟩ "IDIIIICOHH" (by decide +kernel)) (
    block ⟨55023,497664⟩ ⟨440189,3981312⟩ ⟨55023,497664⟩ "OHHICOHHII" (by decide +kernel)))))))
-- row 220911 497664 COHCOHOHHI
private theorem c497664_220911 : Covers 220911 497664 := certified 220911 497664 174547 393216 (by decide) (
    block ⟨220911,497664⟩ ⟨174547,393216⟩ ⟨220911,497664⟩ "COHCOHOHHI" (by decide +kernel))
-- row 386799 1492992 DDDDDIDIICOHOHCOHHOOOHHIDIIIICOHHOHHICOHHII
private theorem c1492992_386799 : Covers 386799 1492992 := certified 386799 1492992 343822 1327104 (by decide) (
    CollatzOneOddWords.append (block ⟨386799,1492992⟩ ⟨343822,1327104⟩ ⟨19559649,75497472⟩ "DDDDDIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨386799,1492992⟩ ⟨19559649,75497472⟩ ⟨27849581,107495424⟩ "OHOHCOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨386799,1492992⟩ ⟨27849581,107495424⟩ ⟨8251725,31850496⟩ "OHHIDIIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨386799,1492992⟩ ⟨8251725,31850496⟩ ⟨1740598,6718464⟩ "OHHOHHICOH" (by decide +kernel)) (
    block ⟨386799,1492992⟩ ⟨1740598,6718464⟩ ⟨386799,1492992⟩ "HII" (by decide +kernel))))))
-- row 884463 13436928 DDDDDDDIIIDDDIICOHOOOHHOOHOOHOOHHOHHHHOHODDIIIDIIDIIIICOHHOHHICOHHII
private theorem c13436928_884463 : Covers 884463 13436928 := certified 884463 13436928 786190 11943936 (by decide) (
    CollatzOneOddWords.append (block ⟨884463,13436928⟩ ⟨786190,11943936⟩ ⟨29816983,452984832⟩ "DDDDDDDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨884463,13436928⟩ ⟨29816983,452984832⟩ ⟨536705693,8153726976⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨884463,13436928⟩ ⟨536705693,8153726976⟩ ⟨382088333,5804752896⟩ "OHHOOHOOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨884463,13436928⟩ ⟨382088333,5804752896⟩ ⟨10074595,153055008⟩ "OHHOHHHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨884463,13436928⟩ ⟨10074595,153055008⟩ ⟨31840694,483729408⟩ "ODDIIIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨884463,13436928⟩ ⟨31840694,483729408⟩ ⟨5306782,80621568⟩ "IIIICOHHOH" (by decide +kernel)) (
    block ⟨884463,13436928⟩ ⟨5306782,80621568⟩ ⟨884463,13436928⟩ "HICOHHII" (by decide +kernel))))))))
-- row 5363439 13436928 ODDDDIIDDIICOHOOHOHHOOHOOOHHOHOHCOHODDIDDIIDIDIDIIIICOHHOHHHHHHII
private theorem c13436928_5363439 : Covers 5363439 13436928 := certified 5363439 13436928 4237779 10616832 (by decide) (
    CollatzOneOddWords.append (block ⟨5363439,13436928⟩ ⟨4237779,10616832⟩ ⟨120541277,301989888⟩ "ODDDDIIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5363439,13436928⟩ ⟨120541277,301989888⟩ ⟨76280027,191102976⟩ "ICOHOOHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5363439,13436928⟩ ⟨76280027,191102976⟩ ⟨54304825,136048896⟩ "OOHOOOHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5363439,13436928⟩ ⟨54304825,136048896⟩ ⟨733115146,1836660096⟩ "OHCOHODDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5363439,13436928⟩ ⟨733115146,1836660096⟩ ⟨1029780395,2579890176⟩ "DIIDIDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5363439,13436928⟩ ⟨1029780395,2579890176⟩ ⟨96541912,241864704⟩ "IICOHHOHHH" (by decide +kernel)) (
    block ⟨5363439,13436928⟩ ⟨96541912,241864704⟩ ⟨5363439,13436928⟩ "HHHII" (by decide +kernel))))))))
-- row 9842415 13436928 ODDIDIDDDDIICOHOOOOHHHHHOOHHHHI
private theorem c13436928_9842415 : Covers 9842415 13436928 := certified 9842415 13436928 7776723 10616832 (by decide) (
    CollatzOneOddWords.append (block ⟨9842415,13436928⟩ ⟨7776723,10616832⟩ ⟨663613712,905969664⟩ "ODDIDIDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9842415,13436928⟩ ⟨663613712,905969664⟩ ⟨1679772208,2293235712⟩ "IICOHOOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9842415,13436928⟩ ⟨1679772208,2293235712⟩ ⟨14763623,20155392⟩ "HHHHOOHHHH" (by decide +kernel)) (
    block ⟨9842415,13436928⟩ ⟨14763623,20155392⟩ ⟨9842415,13436928⟩ "I" (by decide +kernel)))))
private theorem c4478976_884463 : Covers 884463 4478976 := three 884463 4478976 c13436928_884463 c13436928_5363439 c13436928_9842415
-- row 2377455 4478976 ODDIDIICOHOHCOHOOHHHHI
private theorem c4478976_2377455 : Covers 2377455 4478976 := certified 2377455 4478976 1878483 3538944 (by decide) (
    CollatzOneOddWords.append (block ⟨2377455,4478976⟩ ⟨1878483,3538944⟩ ⟨15027865,28311552⟩ "ODDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2377455,4478976⟩ ⟨15027865,28311552⟩ ⟨7132366,13436928⟩ "OHCOHOOHHH" (by decide +kernel)) (
    block ⟨2377455,4478976⟩ ⟨7132366,13436928⟩ ⟨2377455,4478976⟩ "HI" (by decide +kernel))))
-- row 3870447 4478976 DDDDDDDIIDDIICOHOOHOHHOOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHICOHHII
private theorem c4478976_3870447 : Covers 3870447 4478976 := certified 3870447 4478976 3440398 3981312 (by decide) (
    CollatzOneOddWords.append (block ⟨3870447,4478976⟩ ⟨3440398,3981312⟩ ⟨391440838,452984832⟩ "DDDDDDDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3870447,4478976⟩ ⟨391440838,452984832⟩ ⟨1321112828,1528823808⟩ "DIICOHOOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3870447,4478976⟩ ⟨1321112828,1528823808⟩ ⟨940518803,1088391168⟩ "HHOOOOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3870447,4478976⟩ ⟨940518803,1088391168⟩ ⟨495417308,573308928⟩ "IDIIIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3870447,4478976⟩ ⟨495417308,573308928⟩ ⟨92890745,107495424⟩ "HHOOOHHIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3870447,4478976⟩ ⟨92890745,107495424⟩ ⟨11611343,13436928⟩ "IIICOHHOHH" (by decide +kernel)) (
    block ⟨3870447,4478976⟩ ⟨11611343,13436928⟩ ⟨3870447,4478976⟩ "ICOHHII" (by decide +kernel))))))))
private theorem c1492992_884463 : Covers 884463 1492992 := three 884463 1492992 c4478976_884463 c4478976_2377455 c4478976_3870447
-- row 1382127 4478976 DDIDIDIIDIIIDDDIICOHCOHHHCOHHOHHICOHHII
private theorem c4478976_1382127 : Covers 1382127 4478976 := certified 1382127 4478976 1166171 3779136 (by decide) (
    CollatzOneOddWords.append (block ⟨1382127,4478976⟩ ⟨1166171,3779136⟩ ⟨4914233,15925248⟩ "DDIDIDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1382127,4478976⟩ ⟨4914233,15925248⟩ ⟨17472823,56623104⟩ "IIDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1382127,4478976⟩ ⟨17472823,56623104⟩ ⟨16585532,53747712⟩ "COHHHCOHHO" (by decide +kernel)) (
    block ⟨1382127,4478976⟩ ⟨16585532,53747712⟩ ⟨1382127,4478976⟩ "HHICOHHII" (by decide +kernel)))))
-- row 2875119 4478976 DDDDDDIIDIIDDIICOHOOHOHOOOHCOHOHHHHHHIDIIII
private theorem c4478976_2875119 : Covers 2875119 4478976 := certified 2875119 4478976 1437560 2239488 (by decide) (
    CollatzOneOddWords.append (block ⟨2875119,4478976⟩ ⟨1437560,2239488⟩ ⟨54520793,84934656⟩ "DDDDDDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2875119,4478976⟩ ⟨54520793,84934656⟩ ⟨327124754,509607936⟩ "IDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2875119,4478976⟩ ⟨327124754,509607936⟩ ⟨465769429,725594112⟩ "HOHOOOHCOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2875119,4478976⟩ ⟨465769429,725594112⟩ ⟨9703529,15116544⟩ "OHHHHHHIDI" (by decide +kernel)) (
    block ⟨2875119,4478976⟩ ⟨9703529,15116544⟩ ⟨2875119,4478976⟩ "III" (by decide +kernel))))))
-- row 4368111 4478976 ODDIDDDIICOHCOHHHHOHHOHCOHHII
private theorem c4478976_4368111 : Covers 4368111 4478976 := certified 4368111 4478976 3451347 3538944 (by decide) (
    CollatzOneOddWords.append (block ⟨4368111,4478976⟩ ⟨3451347,3538944⟩ ⟨147257481,150994944⟩ "ODDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4368111,4478976⟩ ⟨147257481,150994944⟩ ⟨23296594,23887872⟩ "OHCOHHHHOH" (by decide +kernel)) (
    block ⟨4368111,4478976⟩ ⟨23296594,23887872⟩ ⟨4368111,4478976⟩ "HOHCOHHII" (by decide +kernel))))
private theorem c1492992_1382127 : Covers 1382127 1492992 := three 1382127 1492992 c4478976_1382127 c4478976_2875119 c4478976_4368111
private theorem c497664_386799 : Covers 386799 497664 := three 386799 497664 c1492992_386799 c1492992_884463 c1492992_1382127
theorem c165888_55023 : Covers 55023 165888 := three 55023 165888 c497664_55023 c497664_220911 c497664_386799
-- row 519 31104 DDIDIII
private theorem c31104_519 : Covers 519 31104 := certified 519 31104 329 19683 (by decide) (
    block ⟨519,31104⟩ ⟨329,19683⟩ ⟨519,31104⟩ "DDIDIII" (by decide +kernel))
-- row 16071 31104 DDDIDDDIICOHCOHHHHICOHHHHIDIDIII
private theorem c31104_16071 : Covers 16071 31104 := certified 16071 31104 13561 26244 (by decide) (
    CollatzOneOddWords.append (block ⟨16071,31104⟩ ⟨13561,26244⟩ ⟨771465,1492992⟩ "DDDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨16071,31104⟩ ⟨771465,1492992⟩ ⟨325461,629856⟩ "OHCOHHHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨16071,31104⟩ ⟨325461,629856⟩ ⟨36161,69984⟩ "OHHHHIDIDI" (by decide +kernel)) (
    block ⟨16071,31104⟩ ⟨36161,69984⟩ ⟨16071,31104⟩ "II" (by decide +kernel)))))
private theorem c15552_519 : Covers 519 15552 := two 519 15552 c31104_519 c31104_16071
-- row 8295 15552 ODDDDIIDIDDDDIICOHOOOOHHHOHHHHIICODDIDIIIDDIDDIIDIIICOHHHHOOHHOHHHHI
private theorem c15552_8295 : Covers 8295 15552 := certified 8295 15552 6999 13122 (by decide) (
    CollatzOneOddWords.append (block ⟨8295,15552⟩ ⟨6999,13122⟩ ⟨199090,373248⟩ "ODDDDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8295,15552⟩ ⟨199090,373248⟩ ⟨3583619,6718464⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8295,15552⟩ ⟨3583619,6718464⟩ ⟨94490,177147⟩ "OOHHHOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8295,15552⟩ ⟨94490,177147⟩ ⟨447947,839808⟩ "IICODDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8295,15552⟩ ⟨447947,839808⟩ ⟨1887641,3538944⟩ "IDDIDDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8295,15552⟩ ⟨1887641,3538944⟩ ⟨530900,995328⟩ "IICOHHHHOO" (by decide +kernel)) (
    block ⟨8295,15552⟩ ⟨530900,995328⟩ ⟨8295,15552⟩ "HHOHHHHI" (by decide +kernel))))))))
private theorem c7776_519 : Covers 519 7776 := two 519 7776 c15552_519 c15552_8295
-- row 3111 62208 DDIIDIII
private theorem c62208_3111 : Covers 3111 62208 := certified 3111 62208 2954 59049 (by decide) (
    block ⟨3111,62208⟩ ⟨2954,59049⟩ ⟨3111,62208⟩ "DDIIDIII" (by decide +kernel))
-- row 34215 62208 DDDIDDDIICOHCOHHHHICOHHOHHIDIIDIII
private theorem c62208_34215 : Covers 34215 62208 := certified 34215 62208 28870 52488 (by decide) (
    CollatzOneOddWords.append (block ⟨34215,62208⟩ ⟨28870,52488⟩ ⟨1642377,2985984⟩ "DDDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34215,62208⟩ ⟨1642377,2985984⟩ ⟨692877,1259712⟩ "OHCOHHHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34215,62208⟩ ⟨692877,1259712⟩ ⟨57739,104976⟩ "OHHOHHIDII" (by decide +kernel)) (
    block ⟨34215,62208⟩ ⟨57739,104976⟩ ⟨34215,62208⟩ "DIII" (by decide +kernel)))))
private theorem c31104_3111 : Covers 3111 31104 := two 3111 31104 c62208_3111 c62208_34215
-- row 18663 31104 ODDIDDDDDIICOHCOHHOOHHICOHHIDDDDIIDIIIDIDIDIIIICOHHOHHHHHHOHCOHHII
private theorem c31104_18663 : Covers 18663 31104 := certified 18663 31104 15747 26244 (by decide) (
    CollatzOneOddWords.append (block ⟨18663,31104⟩ ⟨15747,26244⟩ ⟨1343765,2239488⟩ "ODDIDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18663,31104⟩ ⟨1343765,2239488⟩ ⟨5102108,8503056⟩ "ICOHCOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18663,31104⟩ ⟨5102108,8503056⟩ ⟨2551052,4251528⟩ "HHICOHHIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18663,31104⟩ ⟨2551052,4251528⟩ ⟨3583369,5971968⟩ "DDIIDIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18663,31104⟩ ⟨3583369,5971968⟩ ⟨4246954,7077888⟩ "DIDIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18663,31104⟩ ⟨4246954,7077888⟩ ⟨37327,62208⟩ "HOHHHHHHOH" (by decide +kernel)) (
    block ⟨18663,31104⟩ ⟨37327,62208⟩ ⟨18663,31104⟩ "COHHII" (by decide +kernel))))))))
private theorem c15552_3111 : Covers 3111 15552 := two 3111 15552 c31104_3111 c31104_18663
-- row 10887 31104 DDIDIII
private theorem c31104_10887 : Covers 10887 31104 := certified 10887 31104 6890 19683 (by decide) (
    block ⟨10887,31104⟩ ⟨6890,19683⟩ ⟨10887,31104⟩ "DDIDIII" (by decide +kernel))
-- row 26439 31104 DDDIDDDIICOHCOHHHHICOHHHHIDIDIII
private theorem c31104_26439 : Covers 26439 31104 := certified 26439 31104 22309 26244 (by decide) (
    CollatzOneOddWords.append (block ⟨26439,31104⟩ ⟨22309,26244⟩ ⟨1269129,1492992⟩ "DDDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨26439,31104⟩ ⟨1269129,1492992⟩ ⟨535413,629856⟩ "OHCOHHHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨26439,31104⟩ ⟨535413,629856⟩ ⟨59489,69984⟩ "OHHHHIDIDI" (by decide +kernel)) (
    block ⟨26439,31104⟩ ⟨59489,69984⟩ ⟨26439,31104⟩ "II" (by decide +kernel)))))
private theorem c15552_10887 : Covers 10887 15552 := two 10887 15552 c31104_10887 c31104_26439
private theorem c7776_3111 : Covers 3111 7776 := two 3111 7776 c15552_3111 c15552_10887
-- row 5703 7776 DDDDDIDIDDDIDIIICOHHHHHOOHOHODDDDDDIDIIIIICOHHOOHHIDIIICOHHHHHHOOHCOHHII
private theorem c7776_5703 : Covers 5703 7776 := certified 5703 7776 3208 4374 (by decide) (
    CollatzOneOddWords.append (block ⟨5703,7776⟩ ⟨3208,4374⟩ ⟨364996,497664⟩ "DDDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5703,7776⟩ ⟨364996,497664⟩ ⟨324440,442368⟩ "DIDIIICOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5703,7776⟩ ⟨324440,442368⟩ ⟨102658,139968⟩ "HHHOOHOHOD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5703,7776⟩ ⟨102658,139968⟩ ⟨1297799,1769472⟩ "DDDDDIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5703,7776⟩ ⟨1297799,1769472⟩ ⟨365006,497664⟩ "IICOHHOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5703,7776⟩ ⟨365006,497664⟩ ⟨81112,110592⟩ "IDIIICOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5703,7776⟩ ⟨81112,110592⟩ ⟨12833,17496⟩ "HHHOOHCOHH" (by decide +kernel)) (
    block ⟨5703,7776⟩ ⟨12833,17496⟩ ⟨5703,7776⟩ "II" (by decide +kernel)))))))))
private theorem c2592_519 : Covers 519 2592 := three 519 2592 c7776_519 c7776_3111 c7776_5703
-- row 1815 2592 DDIII
private theorem c2592_1815 : Covers 1815 2592 := certified 1815 2592 1532 2187 (by decide) (
    block ⟨1815,2592⟩ ⟨1532,2187⟩ ⟨1815,2592⟩ "DDIII" (by decide +kernel))
theorem c1296_519 : Covers 519 1296 := two 519 1296 c2592_519 c2592_1815
-- row 795 6912 DDDDDDIIDIDIIIICOHHOHHHHI
private theorem c6912_795 : Covers 795 6912 := certified 795 6912 755 6561 (by decide) (
    CollatzOneOddWords.append (block ⟨795,6912⟩ ⟨755,6561⟩ ⟨28633,248832⟩ "DDDDDDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨795,6912⟩ ⟨28633,248832⟩ ⟨19088,165888⟩ "DIIIICOHHO" (by decide +kernel)) (
    block ⟨795,6912⟩ ⟨19088,165888⟩ ⟨795,6912⟩ "HHHHI" (by decide +kernel))))
-- row 4251 41472 OOODDDDDDIICOHOOOOOOHOHOOOHHHHHHIDDDDIIIDIIICOHHHHOHODDIIDDIDIIIICOHHOHHHOHHOOOOHHIDIIIIDII
private theorem c41472_4251 : Covers 4251 41472 := certified 4251 41472 3359 32768 (by decide) (
    CollatzOneOddWords.append (block ⟨4251,41472⟩ ⟨3359,32768⟩ ⟨483797,4718592⟩ "OOODDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4251,41472⟩ ⟨483797,4718592⟩ ⟨8266130,80621568⟩ "ICOHOOOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4251,41472⟩ ⟨8266130,80621568⟩ ⟨653864,6377292⟩ "HOHOOOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4251,41472⟩ ⟨653864,6377292⟩ ⟨516631,5038848⟩ "HHIDDDDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4251,41472⟩ ⟨516631,5038848⟩ ⟨86105,839808⟩ "DIIICOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4251,41472⟩ ⟨86105,839808⟩ ⟨459229,4478976⟩ "OHODDIIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4251,41472⟩ ⟨459229,4478976⟩ ⟨306152,2985984⟩ "DIIIICOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4251,41472⟩ ⟨306152,2985984⟩ ⟨72656,708588⟩ "HHHOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4251,41472⟩ ⟨72656,708588⟩ ⟨6377,62208⟩ "HHIDIIIIDI" (by decide +kernel)) (
    block ⟨4251,41472⟩ ⟨6377,62208⟩ ⟨4251,41472⟩ "I" (by decide +kernel)))))))))))
-- row 18075 124416 DDIDDDDDIDDIDIDIIICOHHHHHHHOOHOHHI
private theorem c124416_18075 : Covers 18075 124416 := certified 18075 124416 15251 104976 (by decide) (
    CollatzOneOddWords.append (block ⟨18075,124416⟩ ⟨15251,104976⟩ ⟨1735210,11943936⟩ "DDIDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18075,124416⟩ ⟨1735210,11943936⟩ ⟨8226176,56623104⟩ "DIDIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18075,124416⟩ ⟨8226176,56623104⟩ ⟨72301,497664⟩ "HHHHHHHOOH" (by decide +kernel)) (
    block ⟨18075,124416⟩ ⟨72301,497664⟩ ⟨18075,124416⟩ "OHHI" (by decide +kernel)))))
-- row 59547 124416 DDIICOHOOHOHHI
private theorem c124416_59547 : Covers 59547 124416 := certified 59547 124416 52931 110592 (by decide) (
    CollatzOneOddWords.append (block ⟨59547,124416⟩ ⟨52931,110592⟩ ⟨238189,497664⟩ "DDIICOHOOH" (by decide +kernel)) (
    block ⟨59547,124416⟩ ⟨238189,497664⟩ ⟨59547,124416⟩ "OHHI" (by decide +kernel)))
-- row 101019 124416 ODDDDIDIIDDDIDIIDIICOHOHHHHHOOHHICOHHII
private theorem c124416_101019 : Covers 101019 124416 := certified 101019 124416 85235 104976 (by decide) (
    CollatzOneOddWords.append (block ⟨101019,124416⟩ ⟨85235,104976⟩ ⟨2424470,2985984⟩ "ODDDDIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨101019,124416⟩ ⟨2424470,2985984⟩ ⟨15325041,18874368⟩ "DDIDIIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨101019,124416⟩ ⟨15325041,18874368⟩ ⟨1212236,1492992⟩ "OHOHHHHHOO" (by decide +kernel)) (
    block ⟨101019,124416⟩ ⟨1212236,1492992⟩ ⟨101019,124416⟩ "HHICOHHII" (by decide +kernel)))))
private theorem c41472_18075 : Covers 18075 41472 := three 18075 41472 c124416_18075 c124416_59547 c124416_101019
-- row 31899 41472 DDDDIICOHOOOOHODDIIIIDDDDIIDIIIIICOHHOOHHIDIIICOHHHHOHOHHI
private theorem c41472_31899 : Covers 31899 41472 := certified 31899 41472 26915 34992 (by decide) (
    CollatzOneOddWords.append (block ⟨31899,41472⟩ ⟨26915,34992⟩ ⟨645959,839808⟩ "DDDDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨31899,41472⟩ ⟨645959,839808⟩ ⟨1937879,2519424⟩ "OOOHODDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨31899,41472⟩ ⟨1937879,2519424⟩ ⟨8166203,10616832⟩ "IDDDDIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨31899,41472⟩ ⟨8166203,10616832⟩ ⟨3062326,3981312⟩ "IIICOHHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨31899,41472⟩ ⟨3062326,3981312⟩ ⟨680516,884736⟩ "HIDIIICOHH" (by decide +kernel)) (
    block ⟨31899,41472⟩ ⟨680516,884736⟩ ⟨31899,41472⟩ "HHOHOHHI" (by decide +kernel)))))))
private theorem c13824_4251 : Covers 4251 13824 := three 4251 13824 c41472_4251 c41472_18075 c41472_31899
-- row 11163 13824 ODDIIIIDII
private theorem c13824_11163 : Covers 11163 13824 := certified 11163 13824 10597 13122 (by decide) (
    block ⟨11163,13824⟩ ⟨10597,13122⟩ ⟨11163,13824⟩ "ODDIIIIDII" (by decide +kernel))
private theorem c6912_4251 : Covers 4251 6912 := two 4251 6912 c13824_4251 c13824_11163
theorem c3456_795 : Covers 795 3456 := two 795 3456 c6912_795 c6912_4251
-- row 79 1728 ODDIIII
private theorem c1728_79 : Covers 79 1728 := certified 79 1728 67 1458 (by decide) (
    block ⟨79,1728⟩ ⟨67,1458⟩ ⟨79,1728⟩ "ODDIIII" (by decide +kernel))
-- row 943 1728 DDDDDDDIICOHCOHHOOOOOOOHHIDIIIIIIIICOHHOOOOOHHIDIIIIIICOHHOOOHHIDIIII
private theorem c1728_943 : Covers 943 1728 := certified 943 1728 472 864 (by decide) (
    CollatzOneOddWords.append (block ⟨943,1728⟩ ⟨472,864⟩ ⟨80553,147456⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨943,1728⟩ ⟨80553,147456⟩ ⟨344087,629856⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨943,1728⟩ ⟨344087,629856⟩ ⟨114695,209952⟩ "OOOHHIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨943,1728⟩ ⟨114695,209952⟩ ⟨25487,46656⟩ "IIIIICOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨943,1728⟩ ⟨25487,46656⟩ ⟨19115,34992⟩ "OOOOHHIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨943,1728⟩ ⟨19115,34992⟩ ⟨9557,17496⟩ "IIIICOHHOO" (by decide +kernel)) (
    block ⟨943,1728⟩ ⟨9557,17496⟩ ⟨943,1728⟩ "OHHIDIIII" (by decide +kernel))))))))
theorem c864_79 : Covers 79 864 := two 79 864 c1728_79 c1728_943
-- row 2847 13824 ODDIDIIIII
private theorem c13824_2847 : Covers 2847 13824 := certified 2847 13824 2703 13122 (by decide) (
    block ⟨2847,13824⟩ ⟨2703,13122⟩ ⟨2847,13824⟩ "ODDIDIIIII" (by decide +kernel))
-- row 9759 13824 ODDIDIDDDIICOHCOHHHHIDIDIDIICODDIDIICOHOHOOOHOHHOHHHHOHHIDIDIIIII
private theorem c13824_9759 : Covers 9759 13824 := certified 9759 13824 8235 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨9759,13824⟩ ⟨8235,11664⟩ ⟨234245,331776⟩ "ODDIDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9759,13824⟩ ⟨234245,331776⟩ ⟨98822,139968⟩ "ICOHCOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9759,13824⟩ ⟨98822,139968⟩ ⟨468482,663552⟩ "IDIDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9759,13824⟩ ⟨468482,663552⟩ ⟨3747854,5308416⟩ "DDIDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9759,13824⟩ ⟨3747854,5308416⟩ ⟨889384,1259712⟩ "HOOOHOHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9759,13824⟩ ⟨889384,1259712⟩ ⟨74114,104976⟩ "HHHOHHIDID" (by decide +kernel)) (
    block ⟨9759,13824⟩ ⟨74114,104976⟩ ⟨9759,13824⟩ "IIIII" (by decide +kernel))))))))
theorem c6912_2847 : Covers 2847 6912 := two 2847 6912 c13824_2847 c13824_9759
-- row 207 432 DDDDIICOHODDIICOHCOHOHHHHIIIICOHHII
theorem c432_207 : Covers 207 432 := certified 207 432 104 216 (by decide) (
    CollatzOneOddWords.append (block ⟨207,432⟩ ⟨104,216⟩ ⟨2495,5184⟩ "DDDDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨207,432⟩ ⟨2495,5184⟩ ⟨22453,46656⟩ "DDIICOHCOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨207,432⟩ ⟨22453,46656⟩ ⟨1245,2592⟩ "OHHHHIIIIC" (by decide +kernel)) (
    block ⟨207,432⟩ ⟨1245,2592⟩ ⟨207,432⟩ "OHHII" (by decide +kernel)))))
-- row 27375 55296 ODDIDDDDIDIIDIICOHOHHHHIIII
theorem c55296_27375 : Covers 27375 55296 := certified 27375 55296 19489 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨27375,55296⟩ ⟨19489,39366⟩ ⟨1663082,3359232⟩ "ODDIDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨27375,55296⟩ ⟨1663082,3359232⟩ ⟨1108720,2239488⟩ "IIDIICOHOH" (by decide +kernel)) (
    block ⟨27375,55296⟩ ⟨1108720,2239488⟩ ⟨27375,55296⟩ "HHHIIII" (by decide +kernel))))
end CollatzOneOddTable

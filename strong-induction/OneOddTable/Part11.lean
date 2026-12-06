import CollatzOneOddWords

namespace CollatzOneOddTable
open CollatzOneOddWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

-- row 3255 11664 DDIDIICOHOHCOHHHCOHHII
private theorem c11664_3255 : Covers 3255 11664 := certified 3255 11664 2894 10368 (by decide) (
    CollatzOneOddWords.append (block ⟨3255,11664⟩ ⟨2894,10368⟩ ⟨23150,82944⟩ "DDIDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3255,11664⟩ ⟨23150,82944⟩ ⟨7325,26244⟩ "HCOHHHCOHH" (by decide +kernel)) (
    block ⟨3255,11664⟩ ⟨7325,26244⟩ ⟨3255,11664⟩ "II" (by decide +kernel))))
-- row 7143 34992 DDDDIIDDIICOHOOHOHHOOOHODDIIIIDDIICOHOOHOOHHHHHHIII
private theorem c34992_7143 : Covers 7143 34992 := certified 7143 34992 6350 31104 (by decide) (
    CollatzOneOddWords.append (block ⟨7143,34992⟩ ⟨6350,31104⟩ ⟨80275,393216⟩ "DDDDIIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7143,34992⟩ ⟨80275,393216⟩ ⟨114299,559872⟩ "COHOOHOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7143,34992⟩ ⟨114299,559872⟩ ⟨152399,746496⟩ "OOHODDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7143,34992⟩ ⟨152399,746496⟩ ⟨685795,3359232⟩ "DDIICOHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7143,34992⟩ ⟨685795,3359232⟩ ⟨10715,52488⟩ "OOHHHHHHII" (by decide +kernel)) (
    block ⟨7143,34992⟩ ⟨10715,52488⟩ ⟨7143,34992⟩ "I" (by decide +kernel)))))))
-- row 18807 104976 DDIDIDDIDDDIICOHCOHHHHOHHHCOHHHCOHHII
private theorem c104976_18807 : Covers 18807 104976 := certified 18807 104976 16718 93312 (by decide) (
    CollatzOneOddWords.append (block ⟨18807,104976⟩ ⟨16718,93312⟩ ⟨634036,3538944⟩ "DDIDIDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18807,104976⟩ ⟨634036,3538944⟩ ⟨1426580,7962624⟩ "DIICOHCOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨18807,104976⟩ ⟨1426580,7962624⟩ ⟨75230,419904⟩ "HHOHHHCOHH" (by decide +kernel)) (
    block ⟨18807,104976⟩ ⟨75230,419904⟩ ⟨18807,104976⟩ "HCOHHII" (by decide +kernel)))))
-- row 53799 104976 DDDDIIIDDDIICOHCOHHHCOHHHHOOHHICOHHII
private theorem c104976_53799 : Covers 53799 104976 := certified 53799 104976 47822 93312 (by decide) (
    CollatzOneOddWords.append (block ⟨53799,104976⟩ ⟨47822,93312⟩ ⟨1813688,3538944⟩ "DDDDIIIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨53799,104976⟩ ⟨1813688,3538944⟩ ⟨1020199,1990656⟩ "IICOHCOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨53799,104976⟩ ⟨1020199,1990656⟩ ⟨161399,314928⟩ "COHHHHOOHH" (by decide +kernel)) (
    block ⟨53799,104976⟩ ⟨161399,314928⟩ ⟨53799,104976⟩ "ICOHHII" (by decide +kernel)))))
-- row 88791 314928 DDDIDDDIICOHOOOHCOHOOHOOHHHHHHIII
private theorem c314928_88791 : Covers 88791 314928 := certified 88791 314928 46771 165888 (by decide) (
    CollatzOneOddWords.append (block ⟨88791,314928⟩ ⟨46771,165888⟩ ⟨2660745,9437184⟩ "DDDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨88791,314928⟩ ⟨2660745,9437184⟩ ⟨11365337,40310784⟩ "OHOOOHCOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨88791,314928⟩ ⟨11365337,40310784⟩ ⟨299672,1062882⟩ "OHOOHHHHHH" (by decide +kernel)) (
    block ⟨88791,314928⟩ ⟨299672,1062882⟩ ⟨88791,314928⟩ "III" (by decide +kernel)))))
-- row 193767 314928 DDDDIIIDIDDDIICOHOOOHOHOOHHOHOHHHHII
private theorem c314928_193767 : Covers 193767 314928 := certified 193767 314928 172238 279936 (by decide) (
    CollatzOneOddWords.append (block ⟨193767,314928⟩ ⟨172238,279936⟩ ⟨2177426,3538944⟩ "DDDDIIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨193767,314928⟩ ⟨2177426,3538944⟩ ⟨29395250,47775744⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨193767,314928⟩ ⟨29395250,47775744⟩ ⟨6975632,11337408⟩ "HOHOOHHOHO" (by decide +kernel)) (
    block ⟨193767,314928⟩ ⟨6975632,11337408⟩ ⟨193767,314928⟩ "HHHHII" (by decide +kernel)))))
-- row 298743 314928 DDIDDDDDIDIIDDIICOHOOHOHOHHOOOHHIDIIICOHHHHOOHHICOHHII
private theorem c314928_298743 : Covers 298743 314928 := certified 298743 314928 265550 279936 (by decide) (
    CollatzOneOddWords.append (block ⟨298743,314928⟩ ⟨265550,279936⟩ ⟨30213674,31850496⟩ "DDIDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨298743,314928⟩ ⟨30213674,31850496⟩ ⟨80569793,84934656⟩ "IIDDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨298743,314928⟩ ⟨80569793,84934656⟩ ⟨57358772,60466176⟩ "OHOHOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨298743,314928⟩ ⟨57358772,60466176⟩ ⟨12746392,13436928⟩ "HHIDIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨298743,314928⟩ ⟨12746392,13436928⟩ ⟨2688692,2834352⟩ "HHHOOHHICO" (by decide +kernel)) (
    block ⟨298743,314928⟩ ⟨2688692,2834352⟩ ⟨298743,314928⟩ "HHII" (by decide +kernel)))))))
private theorem c104976_88791 : Covers 88791 104976 := three 88791 104976 c314928_88791 c314928_193767 c314928_298743
private theorem c34992_18807 : Covers 18807 34992 := three 18807 34992 c104976_18807 c104976_53799 c104976_88791
-- row 30471 34992 DDIDIDDDDIICOHOOOOHHHHHHHCOHHII
private theorem c34992_30471 : Covers 30471 34992 := certified 30471 34992 27086 31104 (by decide) (
    CollatzOneOddWords.append (block ⟨30471,34992⟩ ⟨27086,31104⟩ ⟨1027253,1179648⟩ "DDIDIDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨30471,34992⟩ ⟨1027253,1179648⟩ ⟨1950176,2239488⟩ "ICOHOOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨30471,34992⟩ ⟨1950176,2239488⟩ ⟨45707,52488⟩ "HHHHHCOHHI" (by decide +kernel)) (
    block ⟨30471,34992⟩ ⟨45707,52488⟩ ⟨30471,34992⟩ "I" (by decide +kernel)))))
private theorem c11664_7143 : Covers 7143 11664 := three 7143 11664 c34992_7143 c34992_18807 c34992_30471
-- row 11031 104976 DDIDIIDDDDIICOHCOHHOHHHOHHOHCOHHII
private theorem c104976_11031 : Covers 11031 104976 := certified 11031 104976 9806 93312 (by decide) (
    CollatzOneOddWords.append (block ⟨11031,104976⟩ ⟨9806,93312⟩ ⟨371888,3538944⟩ "DDIDIIDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11031,104976⟩ ⟨371888,3538944⟩ ⟨627560,5971968⟩ "IICOHCOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11031,104976⟩ ⟨627560,5971968⟩ ⟨99284,944784⟩ "HHHOHHOHCO" (by decide +kernel)) (
    block ⟨11031,104976⟩ ⟨99284,944784⟩ ⟨11031,104976⟩ "HHII" (by decide +kernel)))))
-- row 46023 104976 DDIIDDDIDDDIICOHOOOHOOHHICOHHIDDIDIICOHOHCOHOHHHHIIIDDIDDDIIIIIDDIICOHOOHOOHOHOHOHHHHIICOHHII
private theorem c104976_46023 : Covers 46023 104976 := certified 46023 104976 30683 69984 (by decide) (
    CollatzOneOddWords.append (block ⟨46023,104976⟩ ⟨30683,69984⟩ ⟨1163668,2654208⟩ "DDIIDDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨46023,104976⟩ ⟨1163668,2654208⟩ ⟨3927379,8957952⟩ "DIICOHOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨46023,104976⟩ ⟨3927379,8957952⟩ ⟨1104575,2519424⟩ "OOHHICOHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨46023,104976⟩ ⟨1104575,2519424⟩ ⟨8836598,20155392⟩ "DDIDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨46023,104976⟩ ⟨8836598,20155392⟩ ⟨621323,1417176⟩ "HCOHOHHHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨46023,104976⟩ ⟨621323,1417176⟩ ⟨2618243,5971968⟩ "IIDDIDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨46023,104976⟩ ⟨2618243,5971968⟩ ⟨3103099,7077888⟩ "IIIDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨46023,104976⟩ ⟨3103099,7077888⟩ ⟨2209141,5038848⟩ "OOHOOHOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨46023,104976⟩ ⟨2209141,5038848⟩ ⟨207106,472392⟩ "OHHHHIICOH" (by decide +kernel)) (
    block ⟨46023,104976⟩ ⟨207106,472392⟩ ⟨46023,104976⟩ "HII" (by decide +kernel)))))))))))
-- row 81015 104976 DDDDIIIDDIICOHCOHOHHOHHOOHHICOHHII
private theorem c104976_81015 : Covers 81015 104976 := certified 81015 104976 72014 93312 (by decide) (
    CollatzOneOddWords.append (block ⟨81015,104976⟩ ⟨72014,93312⟩ ⟨910397,1179648⟩ "DDDDIIIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨81015,104976⟩ ⟨910397,1179648⟩ ⟨1152221,1492992⟩ "ICOHCOHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨81015,104976⟩ ⟨1152221,1492992⟩ ⟨729140,944784⟩ "OHHOOHHICO" (by decide +kernel)) (
    block ⟨81015,104976⟩ ⟨729140,944784⟩ ⟨81015,104976⟩ "HHII" (by decide +kernel)))))
private theorem c34992_11031 : Covers 11031 34992 := three 11031 34992 c104976_11031 c104976_46023 c104976_81015
-- row 22695 34992 DDDDDDIIIDIDDDIICOHOOOHOHOOHHICOHOHHHHIIIICOHHII
private theorem c34992_22695 : Covers 22695 34992 := certified 22695 34992 11348 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨22695,34992⟩ ⟨11348,17496⟩ ⟨430382,663552⟩ "DDDDDDIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨22695,34992⟩ ⟨430382,663552⟩ ⟨3443051,5308416⟩ "IDDDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨22695,34992⟩ ⟨3443051,5308416⟩ ⟨1089403,1679616⟩ "OOHOHOOHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨22695,34992⟩ ⟨1089403,1679616⟩ ⟨102131,157464⟩ "COHOHHHHII" (by decide +kernel)) (
    block ⟨22695,34992⟩ ⟨102131,157464⟩ ⟨22695,34992⟩ "IICOHHII" (by decide +kernel))))))
-- row 34359 34992 OOODDDDDDIICOHOOOOOOHHHOHOHHHHHHIDDDDDIIDIDIIICOHHHHHHOHCOHHII
private theorem c34992_34359 : Covers 34359 34992 := certified 34359 34992 32175 32768 (by decide) (
    CollatzOneOddWords.append (block ⟨34359,34992⟩ ⟨32175,32768⟩ ⟨4633301,4718592⟩ "OOODDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34359,34992⟩ ⟨4633301,4718592⟩ ⟨79164296,80621568⟩ "ICOHOOOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34359,34992⟩ ⟨79164296,80621568⟩ ⟨695780,708588⟩ "HHHOHOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34359,34992⟩ ⟨695780,708588⟩ ⟨1649251,1679616⟩ "HHIDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34359,34992⟩ ⟨1649251,1679616⟩ ⟨1466000,1492992⟩ "DIDIIICOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34359,34992⟩ ⟨1466000,1492992⟩ ⟨77309,78732⟩ "HHHHOHCOHH" (by decide +kernel)) (
    block ⟨34359,34992⟩ ⟨77309,78732⟩ ⟨34359,34992⟩ "II" (by decide +kernel))))))))
private theorem c11664_11031 : Covers 11031 11664 := three 11031 11664 c34992_11031 c34992_22695 c34992_34359
theorem c3888_3255 : Covers 3255 3888 := three 3255 3888 c11664_3255 c11664_7143 c11664_11031
-- row 3783 69984 DDDIDDDDIICOHOOOOHHOHOHHOOHHIDIICOHOHODDIDDDDIIDIIIIDIIICOHHHHOHHOOOHHHHI
private theorem c69984_3783 : Covers 3783 69984 := certified 3783 69984 2242 41472 (by decide) (
    CollatzOneOddWords.append (block ⟨3783,69984⟩ ⟨2242,41472⟩ ⟨85027,1572864⟩ "DDDIDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3783,69984⟩ ⟨85027,1572864⟩ ⟨363194,6718464⟩ "COHOOOOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3783,69984⟩ ⟨363194,6718464⟩ ⟨51074,944784⟩ "HOHHOOHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3783,69984⟩ ⟨51074,944784⟩ ⟨229832,4251528⟩ "IICOHOHODD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3783,69984⟩ ⟨229832,4251528⟩ ⟨968507,17915904⟩ "IDDDDIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3783,69984⟩ ⟨968507,17915904⟩ ⟨286964,5308416⟩ "IIDIIICOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3783,69984⟩ ⟨286964,5308416⟩ ⟨22700,419904⟩ "HHOHHOOOHH" (by decide +kernel)) (
    block ⟨3783,69984⟩ ⟨22700,419904⟩ ⟨3783,69984⟩ "HHI" (by decide +kernel)))))))))
-- row 27111 69984 DDDDDIDDDIIDDIDIIDIICOHOHHHHHOHHOOHOHHI
private theorem c69984_27111 : Covers 27111 69984 := certified 27111 69984 15250 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨27111,69984⟩ ⟨15250,39366⟩ ⟨1735109,4478976⟩ "DDDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨27111,69984⟩ ⟨1735109,4478976⟩ ⟨2437243,6291456⟩ "IDDIDIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨27111,69984⟩ ⟨2437243,6291456⟩ ⟨385580,995328⟩ "COHOHHHHHO" (by decide +kernel)) (
    block ⟨27111,69984⟩ ⟨385580,995328⟩ ⟨27111,69984⟩ "HHOOHOHHI" (by decide +kernel)))))
-- row 50439 69984 ODDIDDDIDIDIICOHOHOHCOHHHHOHHICOHHII
private theorem c69984_50439 : Covers 50439 69984 := certified 50439 69984 44835 62208 (by decide) (
    CollatzOneOddWords.append (block ⟨50439,69984⟩ ⟨44835,62208⟩ ⟨1275313,1769472⟩ "ODDIDDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨50439,69984⟩ ⟨1275313,1769472⟩ ⟨1434727,1990656⟩ "DIICOHOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨50439,69984⟩ ⟨1434727,1990656⟩ ⟨100879,139968⟩ "COHHHHOHHI" (by decide +kernel)) (
    block ⟨50439,69984⟩ ⟨100879,139968⟩ ⟨50439,69984⟩ "COHHII" (by decide +kernel)))))
private theorem c23328_3783 : Covers 3783 23328 := three 3783 23328 c69984_3783 c69984_27111 c69984_50439
-- row 11559 23328 DDDIICOHOOOOHHHHI
private theorem c23328_11559 : Covers 11559 23328 := certified 11559 23328 6850 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨11559,23328⟩ ⟨6850,13824⟩ ⟨123299,248832⟩ "DDDIICOHOO" (by decide +kernel)) (
    block ⟨11559,23328⟩ ⟨123299,248832⟩ ⟨11559,23328⟩ "OOHHHHI" (by decide +kernel)))
-- row 19335 69984 ODDIDDDIDIDDDIICOHOOOHOHHHHHHOHHICOHHII
private theorem c69984_19335 : Covers 19335 69984 := certified 19335 69984 17187 62208 (by decide) (
    CollatzOneOddWords.append (block ⟨19335,69984⟩ ⟨17187,62208⟩ ⟨488881,1769472⟩ "ODDIDDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19335,69984⟩ ⟨488881,1769472⟩ ⟨8799857,31850496⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19335,69984⟩ ⟨8799857,31850496⟩ ⟨232028,839808⟩ "OHOHHHHHHO" (by decide +kernel)) (
    block ⟨19335,69984⟩ ⟨232028,839808⟩ ⟨19335,69984⟩ "HHICOHHII" (by decide +kernel)))))
-- row 42663 209952 ODDDDIIDIDIDDDIICOHOOOHOHHOOOHHIDIIICOHHHHOHHICOHHII
private theorem c209952_42663 : Covers 42663 209952 := certified 42663 209952 37923 186624 (by decide) (
    CollatzOneOddWords.append (block ⟨42663,209952⟩ ⟨37923,186624⟩ ⟨1078706,5308416⟩ "ODDDDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42663,209952⟩ ⟨1078706,5308416⟩ ⟨8629643,42467328⟩ "IDDDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42663,209952⟩ ⟨8629643,42467328⟩ ⟨6143566,30233088⟩ "OOHOHHOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42663,209952⟩ ⟨6143566,30233088⟩ ⟨1365236,6718464⟩ "HIDIIICOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42663,209952⟩ ⟨1365236,6718464⟩ ⟨95993,472392⟩ "HHOHHICOHH" (by decide +kernel)) (
    block ⟨42663,209952⟩ ⟨95993,472392⟩ ⟨42663,209952⟩ "II" (by decide +kernel)))))))
-- row 112647 2519424 DDIDIII
private theorem c2519424_112647 : Covers 112647 2519424 := certified 112647 2519424 71285 1594323 (by decide) (
    block ⟨112647,2519424⟩ ⟨71285,1594323⟩ ⟨112647,2519424⟩ "DDIDIII" (by decide +kernel))
-- row 1372359 2519424 DDDIDDDIICOHCOHHHHICOHHHHIDIDIII
private theorem c2519424_1372359 : Covers 1372359 2519424 := certified 1372359 2519424 1157929 2125764 (by decide) (
    CollatzOneOddWords.append (block ⟨1372359,2519424⟩ ⟨1157929,2125764⟩ ⟨65873289,120932352⟩ "DDDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1372359,2519424⟩ ⟨65873289,120932352⟩ ⟨27790293,51018336⟩ "OHCOHHHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1372359,2519424⟩ ⟨27790293,51018336⟩ ⟨3087809,5668704⟩ "OHHHHIDIDI" (by decide +kernel)) (
    block ⟨1372359,2519424⟩ ⟨3087809,5668704⟩ ⟨1372359,2519424⟩ "II" (by decide +kernel)))))
private theorem c1259712_112647 : Covers 112647 1259712 := two 112647 1259712 c2519424_112647 c2519424_1372359
-- row 742503 1259712 ODDIDDDDDIICOHCOHHOOHHIDIIICOHHHHIDIDIICOHOHODDIDDDDIIDIIIIDIIIICOHHOHHOHHOOOHHHHI
private theorem c1259712_742503 : Covers 742503 1259712 := certified 742503 1259712 626487 1062882 (by decide) (
    CollatzOneOddWords.append (block ⟨742503,1259712⟩ ⟨626487,1062882⟩ ⟨53460245,90699264⟩ "ODDIDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨742503,1259712⟩ ⟨53460245,90699264⟩ ⟨202981868,344373768⟩ "ICOHCOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨742503,1259712⟩ ⟨202981868,344373768⟩ ⟨45107080,76527504⟩ "HHIDIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨742503,1259712⟩ ⟨45107080,76527504⟩ ⟨13365057,22674816⟩ "HHHIDIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨742503,1259712⟩ ⟨13365057,22674816⟩ ⟨120285524,204073344⟩ "OHOHODDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨742503,1259712⟩ ⟨120285524,204073344⟩ ⟨168960734,286654464⟩ "DDIIDIIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨742503,1259712⟩ ⟨168960734,286654464⟩ ⟨28160122,47775744⟩ "IIIICOHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨742503,1259712⟩ ⟨28160122,47775744⟩ ⟨2227510,3779136⟩ "HOHHOOOHHH" (by decide +kernel)) (
    block ⟨742503,1259712⟩ ⟨2227510,3779136⟩ ⟨742503,1259712⟩ "HI" (by decide +kernel))))))))))
private theorem c629856_112647 : Covers 112647 629856 := two 112647 629856 c1259712_112647 c1259712_742503
-- row 322599 629856 DDDDDIDIDIICOHOHOHCODDIDIIIDIIIDIIIIICOHHOOHHOHOHHOOHOHHI
private theorem c629856_322599 : Covers 322599 629856 := certified 322599 629856 181462 354294 (by decide) (
    CollatzOneOddWords.append (block ⟨322599,629856⟩ ⟨181462,354294⟩ ⟨6882113,13436928⟩ "DDDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨322599,629856⟩ ⟨6882113,13436928⟩ ⟨26130524,51018336⟩ "ICOHOHOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨322599,629856⟩ ⟨26130524,51018336⟩ ⟨36704603,71663616⟩ "DDIDIIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨322599,629856⟩ ⟨36704603,71663616⟩ ⟨14500582,28311552⟩ "IDIIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨322599,629856⟩ ⟨14500582,28311552⟩ ⟨1147019,2239488⟩ "HOOHHOHOHH" (by decide +kernel)) (
    block ⟨322599,629856⟩ ⟨1147019,2239488⟩ ⟨322599,629856⟩ "OOHOHHI" (by decide +kernel)))))))
-- row 532551 629856 DDDDDIDIDIIDIDDDIDIIDIICOHOHHHHHOOHOHHOOHOHHI
private theorem c629856_532551 : Covers 532551 629856 := certified 532551 629856 299560 354294 (by decide) (
    CollatzOneOddWords.append (block ⟨532551,629856⟩ ⟨299560,354294⟩ ⟨11361089,13436928⟩ "DDDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨532551,629856⟩ ⟨11361089,13436928⟩ ⟨47875531,56623104⟩ "IDIDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨532551,629856⟩ ⟨47875531,56623104⟩ ⟨17953324,21233664⟩ "DIICOHOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨532551,629856⟩ ⟨17953324,21233664⟩ ⟨4260410,5038848⟩ "HHOOHOHHOO" (by decide +kernel)) (
    block ⟨532551,629856⟩ ⟨4260410,5038848⟩ ⟨532551,629856⟩ "HOHHI" (by decide +kernel))))))
private theorem c209952_112647 : Covers 112647 209952 := three 112647 209952 c629856_112647 c629856_322599 c629856_532551
-- row 182631 209952 DDDDDIDIDIICOHOHOHCODDIDIIIDIIIDIIIICOHHOHHOHOHHOOHOHHI
private theorem c209952_182631 : Covers 182631 209952 := certified 182631 209952 102730 118098 (by decide) (
    CollatzOneOddWords.append (block ⟨182631,209952⟩ ⟨102730,118098⟩ ⟨3896129,4478976⟩ "DDDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182631,209952⟩ ⟨3896129,4478976⟩ ⟨14793116,17006112⟩ "ICOHOHOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182631,209952⟩ ⟨14793116,17006112⟩ ⟨20779355,23887872⟩ "DDIDIIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182631,209952⟩ ⟨20779355,23887872⟩ ⟨6156845,7077888⟩ "IDIIIICOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182631,209952⟩ ⟨6156845,7077888⟩ ⟨1461050,1679616⟩ "OHHOHOHHOO" (by decide +kernel)) (
    block ⟨182631,209952⟩ ⟨1461050,1679616⟩ ⟨182631,209952⟩ "HOHHI" (by decide +kernel)))))))
private theorem c69984_42663 : Covers 42663 69984 := three 42663 69984 c209952_42663 c209952_112647 c209952_182631
-- row 65991 69984 ODDDDIIDIDDDIICOHOOOHOHOHHHHHHICOHHII
private theorem c69984_65991 : Covers 65991 69984 := certified 65991 69984 58659 62208 (by decide) (
    CollatzOneOddWords.append (block ⟨65991,69984⟩ ⟨58659,62208⟩ ⟨1668530,1769472⟩ "ODDDDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨65991,69984⟩ ⟨1668530,1769472⟩ ⟨22525154,23887872⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨65991,69984⟩ ⟨22525154,23887872⟩ ⟨197975,209952⟩ "HOHOHHHHHH" (by decide +kernel)) (
    block ⟨65991,69984⟩ ⟨197975,209952⟩ ⟨65991,69984⟩ "ICOHHII" (by decide +kernel)))))
private theorem c23328_19335 : Covers 19335 23328 := three 19335 23328 c69984_19335 c69984_42663 c69984_65991
theorem c7776_3783 : Covers 3783 7776 := three 3783 7776 c23328_3783 c23328_11559 c23328_19335
-- row 2139 62208 DDDIDIICOHOHCOHHOOHHIDIIIDII
private theorem c62208_2139 : Covers 2139 62208 := certified 2139 62208 1204 34992 (by decide) (
    CollatzOneOddWords.append (block ⟨2139,62208⟩ ⟨1204,34992⟩ ⟨12841,373248⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2139,62208⟩ ⟨12841,373248⟩ ⟨6095,177147⟩ "OHCOHHOOHH" (by decide +kernel)) (
    block ⟨2139,62208⟩ ⟨6095,177147⟩ ⟨2139,62208⟩ "IDIIIDII" (by decide +kernel))))
-- row 33243 62208 DDIIIDII
private theorem c62208_33243 : Covers 33243 62208 := certified 33243 62208 31556 59049 (by decide) (
    block ⟨33243,62208⟩ ⟨31556,59049⟩ ⟨33243,62208⟩ "DDIIIDII" (by decide +kernel))
private theorem c31104_2139 : Covers 2139 31104 := two 2139 31104 c62208_2139 c62208_33243
-- row 17691 62208 DDIDDDDDIICOHCOHHOOHHOOHCOHOHHHHIIIIIDII
private theorem c62208_17691 : Covers 17691 62208 := certified 17691 62208 11795 41472 (by decide) (
    CollatzOneOddWords.append (block ⟨17691,62208⟩ ⟨11795,41472⟩ ⟨447331,1572864⟩ "DDIDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17691,62208⟩ ⟨447331,1572864⟩ ⟨1273846,4478976⟩ "COHCOHHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17691,62208⟩ ⟨1273846,4478976⟩ ⟨604580,2125764⟩ "HOOHCOHOHH" (by decide +kernel)) (
    block ⟨17691,62208⟩ ⟨604580,2125764⟩ ⟨17691,62208⟩ "HHIIIIIDII" (by decide +kernel)))))
-- row 48795 124416 DDDIDIICOHOHCOHHOOOHHIDIIIIDII
private theorem c124416_48795 : Covers 48795 124416 := certified 48795 124416 27448 69984 (by decide) (
    CollatzOneOddWords.append (block ⟨48795,124416⟩ ⟨27448,69984⟩ ⟨292777,746496⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨48795,124416⟩ ⟨292777,746496⟩ ⟨416866,1062882⟩ "OHCOHHOOOH" (by decide +kernel)) (
    block ⟨48795,124416⟩ ⟨416866,1062882⟩ ⟨48795,124416⟩ "HIDIIIIDII" (by decide +kernel))))
-- row 111003 124416 ODDIIIIDII
private theorem c124416_111003 : Covers 111003 124416 := certified 111003 124416 105367 118098 (by decide) (
    block ⟨111003,124416⟩ ⟨105367,118098⟩ ⟨111003,124416⟩ "ODDIIIIDII" (by decide +kernel))
private theorem c62208_48795 : Covers 48795 62208 := two 48795 62208 c124416_48795 c124416_111003
private theorem c31104_17691 : Covers 17691 31104 := two 17691 31104 c62208_17691 c62208_48795
private theorem c15552_2139 : Covers 2139 15552 := two 2139 15552 c31104_2139 c31104_17691
-- row 9915 31104 DDIIDII
private theorem c31104_9915 : Covers 9915 31104 := certified 9915 31104 6275 19683 (by decide) (
    block ⟨9915,31104⟩ ⟨6275,19683⟩ ⟨9915,31104⟩ "DDIIDII" (by decide +kernel))
-- row 25467 31104 DDDIDIICOHOHCOHHOHHIDIIDII
private theorem c31104_25467 : Covers 25467 31104 := certified 25467 31104 14326 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨25467,31104⟩ ⟨14326,17496⟩ ⟨152809,186624⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨25467,31104⟩ ⟨152809,186624⟩ ⟨32233,39366⟩ "OHCOHHOHHI" (by decide +kernel)) (
    block ⟨25467,31104⟩ ⟨32233,39366⟩ ⟨25467,31104⟩ "DIIDII" (by decide +kernel))))
private theorem c15552_9915 : Covers 9915 15552 := two 9915 15552 c31104_9915 c31104_25467
private theorem c7776_2139 : Covers 2139 7776 := two 2139 7776 c15552_2139 c15552_9915
-- row 4731 7776 DDDDIDDDDDDIDIIIIICOHHOOHHIDIIICOHHHHHHOOHCOHHII
private theorem c7776_4731 : Covers 4731 7776 := certified 4731 7776 3992 6561 (by decide) (
    CollatzOneOddWords.append (block ⟨4731,7776⟩ ⟨3992,6561⟩ ⟨1362592,2239488⟩ "DDDDIDDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4731,7776⟩ ⟨1362592,2239488⟩ ⟨2153228,3538944⟩ "DIDIIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4731,7776⟩ ⟨2153228,3538944⟩ ⟨179435,294912⟩ "HHOOHHIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4731,7776⟩ ⟨179435,294912⟩ ⟨12617,20736⟩ "ICOHHHHHHO" (by decide +kernel)) (
    block ⟨4731,7776⟩ ⟨12617,20736⟩ ⟨4731,7776⟩ "OHCOHHII" (by decide +kernel))))))
-- row 7323 23328 DDDDIDDDDDDIDIIIIIICOHHOOOHHIDIIIICOHHOHHHHOOHCOHHII
private theorem c23328_7323 : Covers 7323 23328 := certified 7323 23328 6179 19683 (by decide) (
    CollatzOneOddWords.append (block ⟨7323,23328⟩ ⟨6179,19683⟩ ⟨2109088,6718464⟩ "DDDDIDDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7323,23328⟩ ⟨2109088,6718464⟩ ⟨1481277,4718592⟩ "DIDIIIIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7323,23328⟩ ⟨1481277,4718592⟩ ⟨624914,1990656⟩ "OHHOOOHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7323,23328⟩ ⟨624914,1990656⟩ ⟨104152,331776⟩ "IIIICOHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7323,23328⟩ ⟨104152,331776⟩ ⟨16478,52488⟩ "HHHOOHCOHH" (by decide +kernel)) (
    block ⟨7323,23328⟩ ⟨16478,52488⟩ ⟨7323,23328⟩ "II" (by decide +kernel)))))))
-- row 15099 23328 DDIICOHCOHHOHCOHHII
private theorem c23328_15099 : Covers 15099 23328 := certified 15099 23328 8948 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨15099,23328⟩ ⟨8948,13824⟩ ⟨80530,124416⟩ "DDIICOHCOH" (by decide +kernel)) (
    block ⟨15099,23328⟩ ⟨80530,124416⟩ ⟨15099,23328⟩ "HOHCOHHII" (by decide +kernel)))
-- row 22875 69984 DDIDDDDIICOHOOOOHHOHOHHHHII
private theorem c69984_22875 : Covers 22875 69984 := certified 22875 69984 13556 41472 (by decide) (
    CollatzOneOddWords.append (block ⟨22875,69984⟩ ⟨13556,41472⟩ ⟨771177,2359296⟩ "DDIDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨22875,69984⟩ ⟨771177,2359296⟩ ⟨549013,1679616⟩ "OHOOOOHHOH" (by decide +kernel)) (
    block ⟨22875,69984⟩ ⟨549013,1679616⟩ ⟨22875,69984⟩ "OHHHHII" (by decide +kernel))))
-- row 46203 69984 DDDIDIIDDDIIIDDDDIICOHCOHHOHHOOHOHOHOHHHHIIDII
private theorem c69984_46203 : Covers 46203 69984 := certified 46203 69984 25990 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨46203,69984⟩ ⟨25990,39366⟩ ⟨985688,1492992⟩ "DDDIDIIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨46203,69984⟩ ⟨985688,1492992⟩ ⟨6230505,9437184⟩ "IIIDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨46203,69984⟩ ⟨6230505,9437184⟩ ⟨2957057,4478976⟩ "OHCOHHOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨46203,69984⟩ ⟨2957057,4478976⟩ ⟨233908,354294⟩ "OHOHOHOHHH" (by decide +kernel)) (
    block ⟨46203,69984⟩ ⟨233908,354294⟩ ⟨46203,69984⟩ "HIIDII" (by decide +kernel))))))
-- row 69531 69984 DDDDIIDDDIIDDIDIIDIICOHOHHHHHOHHOOHCOHHII
private theorem c69984_69531 : Covers 69531 69984 := certified 69531 69984 58667 59049 (by decide) (
    CollatzOneOddWords.append (block ⟨69531,69984⟩ ⟨58667,59049⟩ ⟨2224997,2239488⟩ "DDDDIIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨69531,69984⟩ ⟨2224997,2239488⟩ ⟨3125371,3145728⟩ "IDDIDIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨69531,69984⟩ ⟨3125371,3145728⟩ ⟨494444,497664⟩ "COHOHHHHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨69531,69984⟩ ⟨494444,497664⟩ ⟨104297,104976⟩ "HHOOHCOHHI" (by decide +kernel)) (
    block ⟨69531,69984⟩ ⟨104297,104976⟩ ⟨69531,69984⟩ "I" (by decide +kernel))))))
private theorem c23328_22875 : Covers 22875 23328 := three 22875 23328 c69984_22875 c69984_46203 c69984_69531
private theorem c7776_7323 : Covers 7323 7776 := three 7323 7776 c23328_7323 c23328_15099 c23328_22875
theorem c2592_2139 : Covers 2139 2592 := three 2139 2592 c7776_2139 c7776_4731 c7776_7323
-- row 2055 7776 ODDIDDDIICOHCOHHHHOHHICOHHII
private theorem c7776_2055 : Covers 2055 7776 := certified 2055 7776 1827 6912 (by decide) (
    CollatzOneOddWords.append (block ⟨2055,7776⟩ ⟨1827,6912⟩ ⟨77961,294912⟩ "ODDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2055,7776⟩ ⟨77961,294912⟩ ⟨12334,46656⟩ "OHCOHHHHOH" (by decide +kernel)) (
    block ⟨2055,7776⟩ ⟨12334,46656⟩ ⟨2055,7776⟩ "HICOHHII" (by decide +kernel))))
-- row 4647 23328 OOOOOOHOHHI
private theorem c23328_4647 : Covers 4647 23328 := certified 4647 23328 3263 16384 (by decide) (
    CollatzOneOddWords.append (block ⟨4647,23328⟩ ⟨3263,16384⟩ ⟨6971,34992⟩ "OOOOOOHOHH" (by decide +kernel)) (
    block ⟨4647,23328⟩ ⟨6971,34992⟩ ⟨4647,23328⟩ "I" (by decide +kernel)))
-- row 12423 23328 DDDDDDIDIIICOHHIDDDDIICOHOOOOHHOHHICOHOHHHHHHIDIII
private theorem c23328_12423 : Covers 12423 23328 := certified 12423 23328 6212 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨12423,23328⟩ ⟨6212,11664⟩ ⟨235595,442368⟩ "DDDDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12423,23328⟩ ⟨235595,442368⟩ ⟨1884752,3538944⟩ "ICOHHIDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12423,23328⟩ ⟨1884752,3538944⟩ ⟨4770778,8957952⟩ "IICOHOOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12423,23328⟩ ⟨4770778,8957952⟩ ⟨1006336,1889568⟩ "HOHHICOHOH" (by decide +kernel)) (
    block ⟨12423,23328⟩ ⟨1006336,1889568⟩ ⟨12423,23328⟩ "HHHHHIDIII" (by decide +kernel))))))
-- row 20199 23328 ODDIDIDDDIICOHCOHHHHHOOHHICOHHII
private theorem c23328_20199 : Covers 20199 23328 := certified 20199 23328 17955 20736 (by decide) (
    CollatzOneOddWords.append (block ⟨20199,23328⟩ ⟨17955,20736⟩ ⟨510725,589824⟩ "ODDIDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨20199,23328⟩ ⟨510725,589824⟩ ⟨215462,248832⟩ "ICOHCOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨20199,23328⟩ ⟨215462,248832⟩ ⟨45449,52488⟩ "HOOHHICOHH" (by decide +kernel)) (
    block ⟨20199,23328⟩ ⟨45449,52488⟩ ⟨20199,23328⟩ "II" (by decide +kernel)))))
private theorem c7776_4647 : Covers 4647 7776 := three 4647 7776 c23328_4647 c23328_12423 c23328_20199
-- row 7239 31104 DDDIDDDIICOHCOHHHHICOHHHHIDIDIII
private theorem c31104_7239 : Covers 7239 31104 := certified 7239 31104 6109 26244 (by decide) (
    CollatzOneOddWords.append (block ⟨7239,31104⟩ ⟨6109,26244⟩ ⟨347529,1492992⟩ "DDDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7239,31104⟩ ⟨347529,1492992⟩ ⟨146613,629856⟩ "OHCOHHHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7239,31104⟩ ⟨146613,629856⟩ ⟨16289,69984⟩ "OHHHHIDIDI" (by decide +kernel)) (
    block ⟨7239,31104⟩ ⟨16289,69984⟩ ⟨7239,31104⟩ "II" (by decide +kernel)))))
-- row 22791 31104 DDIDIII
private theorem c31104_22791 : Covers 22791 31104 := certified 22791 31104 14423 19683 (by decide) (
    block ⟨22791,31104⟩ ⟨14423,19683⟩ ⟨22791,31104⟩ "DDIDIII" (by decide +kernel))
private theorem c15552_7239 : Covers 7239 15552 := two 7239 15552 c31104_7239 c31104_22791
-- row 15015 15552 ODDIDDDDDIICOHCOHHOOHHIDIIICOHHHHIDDDIIDDIDIIDIICOHOHHHHHOHHI
private theorem c15552_15015 : Covers 15015 15552 := certified 15015 15552 12669 13122 (by decide) (
    CollatzOneOddWords.append (block ⟨15015,15552⟩ ⟨12669,13122⟩ ⟨1081109,1119744⟩ "ODDIDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15015,15552⟩ ⟨1081109,1119744⟩ ⟨4104836,4251528⟩ "ICOHCOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15015,15552⟩ ⟨4104836,4251528⟩ ⟨912184,944784⟩ "HHIDIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15015,15552⟩ ⟨912184,944784⟩ ⟨540550,559872⟩ "HHHIDDDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15015,15552⟩ ⟨540550,559872⟩ ⟨2562602,2654208⟩ "DIDIIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15015,15552⟩ ⟨2562602,2654208⟩ ⟨22523,23328⟩ "HOHHHHHOHH" (by decide +kernel)) (
    block ⟨15015,15552⟩ ⟨22523,23328⟩ ⟨15015,15552⟩ "I" (by decide +kernel))))))))
private theorem c7776_7239 : Covers 7239 7776 := two 7239 7776 c15552_7239 c15552_15015
theorem c2592_2055 : Covers 2055 2592 := three 2055 2592 c7776_2055 c7776_4647 c7776_7239
-- row 1959 11664 DDDDDIDDDIIDIIDIICOHOHHHHOOHOHOODDDDIDIDIIICOHHHHHHHOHHI
private theorem c11664_1959 : Covers 1959 11664 := certified 1959 11664 1102 6561 (by decide) (
    CollatzOneOddWords.append (block ⟨1959,11664⟩ ⟨1102,6561⟩ ⟨125381,746496⟩ "DDDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1959,11664⟩ ⟨125381,746496⟩ ⟨148597,884736⟩ "IDIIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1959,11664⟩ ⟨148597,884736⟩ ⟨11755,69984⟩ "OHHHHOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1959,11664⟩ ⟨11755,69984⟩ ⟨752354,4478976⟩ "OODDDDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1959,11664⟩ ⟨752354,4478976⟩ ⟨31348,186624⟩ "IIICOHHHHH" (by decide +kernel)) (
    block ⟨1959,11664⟩ ⟨31348,186624⟩ ⟨1959,11664⟩ "HHOHHI" (by decide +kernel)))))))
-- row 5847 23328 DDIII
private theorem c23328_5847 : Covers 5847 23328 := certified 5847 23328 4934 19683 (by decide) (
    block ⟨5847,23328⟩ ⟨4934,19683⟩ ⟨5847,23328⟩ "DDIII" (by decide +kernel))
-- row 17511 46656 ODDIDDDDDIIDIDIIICOHHHHHHOHCOHHII
private theorem c46656_17511 : Covers 17511 46656 := certified 17511 46656 14775 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨17511,46656⟩ ⟨14775,39366⟩ ⟨1260821,3359232⟩ "ODDIDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17511,46656⟩ ⟨1260821,3359232⟩ ⟨1494304,3981312⟩ "IDIDIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17511,46656⟩ ⟨1494304,3981312⟩ ⟨78802,209952⟩ "HHHHHOHCOH" (by decide +kernel)) (
    block ⟨17511,46656⟩ ⟨78802,209952⟩ ⟨17511,46656⟩ "HII" (by decide +kernel)))))
-- row 40839 93312 DDIDIII
private theorem c93312_40839 : Covers 40839 93312 := certified 40839 93312 25844 59049 (by decide) (
    block ⟨40839,93312⟩ ⟨25844,59049⟩ ⟨40839,93312⟩ "DDIDIII" (by decide +kernel))
-- row 87495 93312 DDDIDDDIICOHCOHHHHICOHHHHIDIDIII
private theorem c93312_87495 : Covers 87495 93312 := certified 87495 93312 73825 78732 (by decide) (
    CollatzOneOddWords.append (block ⟨87495,93312⟩ ⟨73825,78732⟩ ⟨4199817,4478976⟩ "DDDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨87495,93312⟩ ⟨4199817,4478976⟩ ⟨1771797,1889568⟩ "OHCOHHHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨87495,93312⟩ ⟨1771797,1889568⟩ ⟨196865,209952⟩ "OHHHHIDIDI" (by decide +kernel)) (
    block ⟨87495,93312⟩ ⟨196865,209952⟩ ⟨87495,93312⟩ "II" (by decide +kernel)))))
private theorem c46656_40839 : Covers 40839 46656 := two 40839 46656 c93312_40839 c93312_87495
private theorem c23328_17511 : Covers 17511 23328 := two 17511 23328 c46656_17511 c46656_40839
private theorem c11664_5847 : Covers 5847 11664 := two 5847 11664 c23328_5847 c23328_17511
-- row 9735 11664 DDIDDDIICOHCOHHHHOOHHICOHHII
private theorem c11664_9735 : Covers 9735 11664 := certified 9735 11664 8654 10368 (by decide) (
    CollatzOneOddWords.append (block ⟨9735,11664⟩ ⟨8654,10368⟩ ⟨369230,442368⟩ "DDIDDDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9735,11664⟩ ⟨369230,442368⟩ ⟨58414,69984⟩ "HCOHHHHOOH" (by decide +kernel)) (
    block ⟨9735,11664⟩ ⟨58414,69984⟩ ⟨9735,11664⟩ "HICOHHII" (by decide +kernel))))
theorem c3888_1959 : Covers 1959 3888 := three 1959 3888 c11664_1959 c11664_5847 c11664_9735
-- row 47 432 O
private theorem c432_47 : Covers 47 432 := certified 47 432 31 288 (by decide) (
    block ⟨47,432⟩ ⟨31,288⟩ ⟨47,432⟩ "O" (by decide +kernel))
-- row 191 432 O
private theorem c432_191 : Covers 191 432 := certified 191 432 127 288 (by decide) (
    block ⟨191,432⟩ ⟨127,288⟩ ⟨191,432⟩ "O" (by decide +kernel))
-- row 335 432 O
private theorem c432_335 : Covers 335 432 := certified 335 432 223 288 (by decide) (
    block ⟨335,432⟩ ⟨223,288⟩ ⟨335,432⟩ "O" (by decide +kernel))
private theorem c144_47 : Covers 47 144 := three 47 144 c432_47 c432_191 c432_335
-- row 95 432 O
private theorem c432_95 : Covers 95 432 := certified 95 432 63 288 (by decide) (
    block ⟨95,432⟩ ⟨63,288⟩ ⟨95,432⟩ "O" (by decide +kernel))
-- row 239 432 O
private theorem c432_239 : Covers 239 432 := certified 239 432 159 288 (by decide) (
    block ⟨239,432⟩ ⟨159,288⟩ ⟨239,432⟩ "O" (by decide +kernel))
-- row 383 432 O
private theorem c432_383 : Covers 383 432 := certified 383 432 255 288 (by decide) (
    block ⟨383,432⟩ ⟨255,288⟩ ⟨383,432⟩ "O" (by decide +kernel))
private theorem c144_95 : Covers 95 144 := three 95 144 c432_95 c432_239 c432_383
-- row 143 432 O
private theorem c432_143 : Covers 143 432 := certified 143 432 95 288 (by decide) (
    block ⟨143,432⟩ ⟨95,288⟩ ⟨143,432⟩ "O" (by decide +kernel))
-- row 287 432 O
private theorem c432_287 : Covers 287 432 := certified 287 432 191 288 (by decide) (
    block ⟨287,432⟩ ⟨191,288⟩ ⟨287,432⟩ "O" (by decide +kernel))
-- row 431 432 O
private theorem c432_431 : Covers 431 432 := certified 431 432 287 288 (by decide) (
    block ⟨431,432⟩ ⟨287,288⟩ ⟨431,432⟩ "O" (by decide +kernel))
private theorem c144_143 : Covers 143 144 := three 143 144 c432_143 c432_287 c432_431
theorem c48_47 : Covers 47 48 := three 47 48 c144_47 c144_95 c144_143
-- row 1275 2592 OOOOHCOHHII
theorem c2592_1275 : Covers 1275 2592 := certified 1275 2592 1007 2048 (by decide) (
    CollatzOneOddWords.append (block ⟨1275,2592⟩ ⟨1007,2048⟩ ⟨1913,3888⟩ "OOOOHCOHHI" (by decide +kernel)) (
    block ⟨1275,2592⟩ ⟨1913,3888⟩ ⟨1275,2592⟩ "I" (by decide +kernel)))
-- row 363 864 DIDII
theorem c864_363 : Covers 363 864 := certified 363 864 307 729 (by decide) (
    block ⟨363,864⟩ ⟨307,729⟩ ⟨363,864⟩ "DIDII" (by decide +kernel))
end CollatzOneOddTable

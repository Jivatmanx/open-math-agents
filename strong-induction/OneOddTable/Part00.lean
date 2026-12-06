import CollatzOneOddWords

namespace CollatzOneOddTable
open CollatzOneOddWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

-- row 687 6912 DDIDIIII
private theorem c6912_687 : Covers 687 6912 := certified 687 6912 653 6561 (by decide) (
    block ⟨687,6912⟩ ⟨653,6561⟩ ⟨687,6912⟩ "DDIDIIII" (by decide +kernel))
-- row 4143 6912 DIDDDIDIDIDIICOHOHOHOHCOHHHHIDIDIIII
private theorem c6912_4143 : Covers 4143 6912 := certified 4143 6912 3934 6561 (by decide) (
    CollatzOneOddWords.append (block ⟨4143,6912⟩ ⟨3934,6561⟩ ⟨49729,82944⟩ "DIDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4143,6912⟩ ⟨49729,82944⟩ ⟨55945,93312⟩ "DIICOHOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4143,6912⟩ ⟨55945,93312⟩ ⟨15734,26244⟩ "OHCOHHHHID" (by decide +kernel)) (
    block ⟨4143,6912⟩ ⟨15734,26244⟩ ⟨4143,6912⟩ "IDIIII" (by decide +kernel)))))
private theorem c3456_687 : Covers 687 3456 := two 687 3456 c6912_687 c6912_4143
-- row 2415 6912 DDDDDDDIICOHCOHHOOOOOHHIDIIIIIIDIDIIIICOHHOHHHHI
private theorem c6912_2415 : Covers 2415 6912 := certified 2415 6912 2038 5832 (by decide) (
    CollatzOneOddWords.append (block ⟨2415,6912⟩ ⟨2038,5832⟩ ⟨347817,995328⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2415,6912⟩ ⟨347817,995328⟩ ⟨1485701,4251528⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2415,6912⟩ ⟨1485701,4251528⟩ ⟨97823,279936⟩ "OHHIDIIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2415,6912⟩ ⟨97823,279936⟩ ⟨154580,442368⟩ "IDIDIIIICO" (by decide +kernel)) (
    block ⟨2415,6912⟩ ⟨154580,442368⟩ ⟨2415,6912⟩ "HHOHHHHI" (by decide +kernel))))))
-- row 5871 110592 DDDDIDIDIDIICOHODDIICOHOOOHOHHOOHHOHHICOHHIDDIDIIDIIIIIDDDDIICOHCOHHOHHIDIICOHOHHHHIIII
private theorem c110592_5871 : Covers 5871 110592 := certified 5871 110592 3716 69984 (by decide) (
    CollatzOneOddWords.append (block ⟨5871,110592⟩ ⟨3716,69984⟩ ⟨140930,2654208⟩ "DDDDIDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5871,110592⟩ ⟨140930,2654208⟩ ⟨375811,7077888⟩ "IICOHODDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5871,110592⟩ ⟨375811,7077888⟩ ⟨535091,10077696⟩ "COHOOOHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5871,110592⟩ ⟨535091,10077696⟩ ⟨338612,6377292⟩ "OOHHOHHICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5871,110592⟩ ⟨338612,6377292⟩ ⟨267542,5038848⟩ "HHIDDIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5871,110592⟩ ⟨267542,5038848⟩ ⟨375797,7077888⟩ "IIIIIDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5871,110592⟩ ⟨375797,7077888⟩ ⟨475618,8957952⟩ "ICOHCOHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5871,110592⟩ ⟨475618,8957952⟩ ⟨237808,4478976⟩ "HIDIICOHOH" (by decide +kernel)) (
    block ⟨5871,110592⟩ ⟨237808,4478976⟩ ⟨5871,110592⟩ "HHHIIII" (by decide +kernel))))))))))
-- row 61167 1769472 DDDDDIDDDIICOHOOOHOOHOOHHHHHHIDDDDIDIDDIIIIIIDIDIIIICOHHOHHHHI
private theorem c1769472_61167 : Covers 61167 1769472 := certified 61167 1769472 43546 1259712 (by decide) (
    CollatzOneOddWords.append (block ⟨61167,1769472⟩ ⟨43546,1259712⟩ ⟨4954565,143327232⟩ "DDDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨61167,1769472⟩ ⟨4954565,143327232⟩ ⟨28217798,816293376⟩ "ICOHOOOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨61167,1769472⟩ ⟨28217798,816293376⟩ ⟨330677,9565938⟩ "HOOHHHHHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨61167,1769472⟩ ⟨330677,9565938⟩ ⟨12541229,362797056⟩ "DDDDIDIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨61167,1769472⟩ ⟨12541229,362797056⟩ ⟨1957355,56623104⟩ "IIIIIDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨61167,1769472⟩ ⟨1957355,56623104⟩ ⟨183502,5308416⟩ "IICOHHOHHH" (by decide +kernel)) (
    block ⟨61167,1769472⟩ ⟨183502,5308416⟩ ⟨61167,1769472⟩ "HI" (by decide +kernel))))))))
-- row 945903 1769472 DDDDIDDDIICOHCOHHHHICOHHOOOHHIDIIIDDIIIIDIIII
private theorem c1769472_945903 : Covers 945903 1769472 := certified 945903 1769472 505052 944784 (by decide) (
    CollatzOneOddWords.append (block ⟨945903,1769472⟩ ⟨505052,944784⟩ ⟨19154563,35831808⟩ "DDDDIDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨945903,1769472⟩ ⟨19154563,35831808⟩ ⟨8080831,15116544⟩ "COHCOHHHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨945903,1769472⟩ ⟨8080831,15116544⟩ ⟨5113651,9565938⟩ "COHHOOOHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨945903,1769472⟩ ⟨5113651,9565938⟩ ⟨2394319,4478976⟩ "DIIIDDIIII" (by decide +kernel)) (
    block ⟨945903,1769472⟩ ⟨2394319,4478976⟩ ⟨945903,1769472⟩ "DIIII" (by decide +kernel))))))
private theorem c884736_61167 : Covers 61167 884736 := two 61167 884736 c1769472_61167 c1769472_945903
-- row 503535 884736 DDDDIDDDIICOHOOOHCOHOHHHHIIIIDDIIIIDIIII
private theorem c884736_503535 : Covers 503535 884736 := certified 503535 884736 268856 472392 (by decide) (
    CollatzOneOddWords.append (block ⟨503535,884736⟩ ⟨268856,472392⟩ ⟨10196611,17915904⟩ "DDDDIDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨503535,884736⟩ ⟨10196611,17915904⟩ ⟨87109333,153055008⟩ "COHOOOHCOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨503535,884736⟩ ⟨87109333,153055008⟩ ⟨3226270,5668704⟩ "OHHHHIIIID" (by decide +kernel)) (
    block ⟨503535,884736⟩ ⟨3226270,5668704⟩ ⟨503535,884736⟩ "DIIIIDIIII" (by decide +kernel)))))
private theorem c442368_61167 : Covers 61167 442368 := two 61167 442368 c884736_61167 c884736_503535
-- row 282351 1769472 DDDIIDDIIIIDIIII
private theorem c1769472_282351 : Covers 282351 1769472 := certified 282351 1769472 254404 1594323 (by decide) (
    CollatzOneOddWords.append (block ⟨282351,1769472⟩ ⟨254404,1594323⟩ ⟨1072055,6718464⟩ "DDDIIDDIII" (by decide +kernel)) (
    block ⟨282351,1769472⟩ ⟨1072055,6718464⟩ ⟨282351,1769472⟩ "IDIIII" (by decide +kernel)))
-- row 1167087 1769472 DDDIDIIDIDDDDDIDIDIICOHOHOHCOHHOOHHHOHOHHHHIDDIIDDIIIIDIIII
private theorem c1769472_1167087 : Covers 1167087 1769472 := certified 1167087 1769472 701044 1062882 (by decide) (
    CollatzOneOddWords.append (block ⟨1167087,1769472⟩ ⟨701044,1062882⟩ ⟨8862578,13436928⟩ "DDDIDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1167087,1769472⟩ ⟨8862578,13436928⟩ ⟨112040491,169869312⟩ "DDDDIDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1167087,1769472⟩ ⟨112040491,169869312⟩ ⟨319052806,483729408⟩ "COHOHOHCOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1167087,1769472⟩ ⟨319052806,483729408⟩ ⟨25237576,38263752⟩ "HOOHHHOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1167087,1769472⟩ ⟨25237576,38263752⟩ ⟨14955596,22674816⟩ "HHHIDDIIDD" (by decide +kernel)) (
    block ⟨1167087,1769472⟩ ⟨14955596,22674816⟩ ⟨1167087,1769472⟩ "IIIIDIIII" (by decide +kernel)))))))
private theorem c884736_282351 : Covers 282351 884736 := two 282351 884736 c1769472_282351 c1769472_1167087
-- row 724719 884736 DDDDIDDDIICOHCOHHHHICOHHOOHHIDIIDDIIIIDIIII
private theorem c884736_724719 : Covers 724719 884736 := certified 724719 884736 386954 472392 (by decide) (
    CollatzOneOddWords.append (block ⟨724719,884736⟩ ⟨386954,472392⟩ ⟨14675587,17915904⟩ "DDDDIDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨724719,884736⟩ ⟨14675587,17915904⟩ ⟨6191263,7558272⟩ "COHCOHHHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨724719,884736⟩ ⟨6191263,7558272⟩ ⟨5223878,6377292⟩ "COHHOOHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨724719,884736⟩ ⟨5223878,6377292⟩ ⟨2445929,2985984⟩ "IIDDIIIIDI" (by decide +kernel)) (
    block ⟨724719,884736⟩ ⟨2445929,2985984⟩ ⟨724719,884736⟩ "III" (by decide +kernel))))))
private theorem c442368_282351 : Covers 282351 442368 := two 282351 442368 c884736_282351 c884736_724719
private theorem c221184_61167 : Covers 61167 221184 := two 61167 221184 c442368_61167 c442368_282351
-- row 171759 221184 DDDDIDIDIDIICOHODDIICOHOOOHOHHOOHHOHHOHHIDDDIDIIDIIIIIDDDDIICOHCOHHOHHIDIICOHOHHHHIIII
private theorem c221184_171759 : Covers 171759 221184 := certified 171759 221184 108692 139968 (by decide) (
    CollatzOneOddWords.append (block ⟨171759,221184⟩ ⟨108692,139968⟩ ⟨4122242,5308416⟩ "DDDDIDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨171759,221184⟩ ⟨4122242,5308416⟩ ⟨10992643,14155776⟩ "IICOHODDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨171759,221184⟩ ⟨10992643,14155776⟩ ⟨15651635,20155392⟩ "COHOOOHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨171759,221184⟩ ⟨15651635,20155392⟩ ⟨1238069,1594323⟩ "OOHHOHHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨171759,221184⟩ ⟨1238069,1594323⟩ ⟨5217209,6718464⟩ "IDDDIDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨171759,221184⟩ ⟨5217209,6718464⟩ ⟨7328419,9437184⟩ "IIIIDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨171759,221184⟩ ⟨7328419,9437184⟩ ⟨6956273,8957952⟩ "COHCOHHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨171759,221184⟩ ⟨6956273,8957952⟩ ⟨3478136,4478976⟩ "IDIICOHOHH" (by decide +kernel)) (
    block ⟨171759,221184⟩ ⟨3478136,4478976⟩ ⟨171759,221184⟩ "HHIIII" (by decide +kernel))))))))))
private theorem c110592_61167 : Covers 61167 110592 := two 61167 110592 c221184_61167 c221184_171759
private theorem c55296_5871 : Covers 5871 55296 := two 5871 55296 c110592_5871 c110592_61167
-- row 33519 55296 ODDIDDDDIDIIDIICOHOHHHHIIII
private theorem c55296_33519 : Covers 33519 55296 := certified 33519 55296 23863 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨33519,55296⟩ ⟨23863,39366⟩ ⟨2036330,3359232⟩ "ODDIDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨33519,55296⟩ ⟨2036330,3359232⟩ ⟨1357552,2239488⟩ "IIDIICOHOH" (by decide +kernel)) (
    block ⟨33519,55296⟩ ⟨1357552,2239488⟩ ⟨33519,55296⟩ "HHHIIII" (by decide +kernel))))
private theorem c27648_5871 : Covers 5871 27648 := two 5871 27648 c55296_5871 c55296_33519
-- row 19695 27648 DDDDIDIDIDIICODDIDIICOHOHOOOHOHHOHHICOHOHHHHIIDDDDIDIIDIICOHOHHHHIIII
private theorem c27648_19695 : Covers 19695 27648 := certified 19695 27648 12464 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨19695,27648⟩ ⟨12464,17496⟩ ⟨472706,663552⟩ "DDDDIDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19695,27648⟩ ⟨472706,663552⟩ ⟨2240971,3145728⟩ "IICODDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19695,27648⟩ ⟨2240971,3145728⟩ ⟨9572276,13436928⟩ "COHOHOOOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19695,27648⟩ ⟨9572276,13436928⟩ ⟨2019152,2834352⟩ "HHOHHICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19695,27648⟩ ⟨2019152,2834352⟩ ⟨897392,1259712⟩ "HHHHIIDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19695,27648⟩ ⟨897392,1259712⟩ ⟨1063573,1492992⟩ "IDIIDIICOH" (by decide +kernel)) (
    block ⟨19695,27648⟩ ⟨1063573,1492992⟩ ⟨19695,27648⟩ "OHHHHIIII" (by decide +kernel))))))))
private theorem c13824_5871 : Covers 5871 13824 := two 5871 13824 c27648_5871 c27648_19695
-- row 12783 27648 DDDDDDIDIIDIICOHOHHHHIIII
private theorem c27648_12783 : Covers 12783 27648 := certified 12783 27648 9101 19683 (by decide) (
    CollatzOneOddWords.append (block ⟨12783,27648⟩ ⟨9101,19683⟩ ⟨345163,746496⟩ "DDDDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12783,27648⟩ ⟨345163,746496⟩ ⟨129436,279936⟩ "DIICOHOHHH" (by decide +kernel)) (
    block ⟨12783,27648⟩ ⟨129436,279936⟩ ⟨12783,27648⟩ "HIIII" (by decide +kernel))))
-- row 26607 110592 DDDDIIIDIIII
private theorem c110592_26607 : Covers 26607 110592 := certified 26607 110592 14207 59049 (by decide) (
    CollatzOneOddWords.append (block ⟨26607,110592⟩ ⟨14207,59049⟩ ⟨59867,248832⟩ "DDDDIIIDII" (by decide +kernel)) (
    block ⟨26607,110592⟩ ⟨59867,248832⟩ ⟨26607,110592⟩ "II" (by decide +kernel)))
-- row 81903 110592 DDDIDIICOHOHCOHHHHIDDDIIIDIIII
private theorem c110592_81903 : Covers 81903 110592 := certified 81903 110592 58309 78732 (by decide) (
    CollatzOneOddWords.append (block ⟨81903,110592⟩ ⟨58309,78732⟩ ⟨621961,839808⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨81903,110592⟩ ⟨621961,839808⟩ ⟨174926,236196⟩ "OHCOHHHHID" (by decide +kernel)) (
    block ⟨81903,110592⟩ ⟨174926,236196⟩ ⟨81903,110592⟩ "DDIIIDIIII" (by decide +kernel))))
private theorem c55296_26607 : Covers 26607 55296 := two 26607 55296 c110592_26607 c110592_81903
-- row 54255 55296 DDDIDIIDIDDDIICOHOOOHOHOHOHHHHIDDIIIDIIII
private theorem c55296_54255 : Covers 54255 55296 := certified 54255 55296 38626 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨54255,55296⟩ ⟨38626,39366⟩ ⟨488306,497664⟩ "DDDIDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨54255,55296⟩ ⟨488306,497664⟩ ⟨6592130,6718464⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨54255,55296⟩ ⟨6592130,6718464⟩ ⟨173816,177147⟩ "HOHOHOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨54255,55296⟩ ⟨173816,177147⟩ ⟨81383,82944⟩ "IDDIIIDIII" (by decide +kernel)) (
    block ⟨54255,55296⟩ ⟨81383,82944⟩ ⟨54255,55296⟩ "I" (by decide +kernel))))))
private theorem c27648_26607 : Covers 26607 27648 := two 26607 27648 c55296_26607 c55296_54255
private theorem c13824_12783 : Covers 12783 13824 := two 12783 13824 c27648_12783 c27648_26607
private theorem c6912_5871 : Covers 5871 6912 := two 5871 6912 c13824_5871 c13824_12783
private theorem c3456_2415 : Covers 2415 3456 := two 2415 3456 c6912_2415 c6912_5871
private theorem c1728_687 : Covers 687 1728 := two 687 1728 c3456_687 c3456_2415
-- row 1551 1728 ODDIIII
private theorem c1728_1551 : Covers 1551 1728 := certified 1551 1728 1309 1458 (by decide) (
    block ⟨1551,1728⟩ ⟨1309,1458⟩ ⟨1551,1728⟩ "ODDIIII" (by decide +kernel))
theorem c864_687 : Covers 687 864 := two 687 864 c1728_687 c1728_1551
-- row 159 41472 ODDIDDIIDDDDDIDIDIIIICOHHOHHHHHOHHI
private theorem c41472_159 : Covers 159 41472 := certified 159 41472 151 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨159,41472⟩ ⟨151,39366⟩ ⟨4300,1119744⟩ "ODDIDDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨159,41472⟩ ⟨4300,1119744⟩ ⟨18119,4718592⟩ "DDDIDIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨159,41472⟩ ⟨18119,4718592⟩ ⟨1274,331776⟩ "ICOHHOHHHH" (by decide +kernel)) (
    block ⟨159,41472⟩ ⟨1274,331776⟩ ⟨159,41472⟩ "HOHHI" (by decide +kernel)))))
-- row 13983 373248 DIDIICOHOHCOHOHHI
private theorem c373248_13983 : Covers 13983 373248 := certified 13983 373248 12430 331776 (by decide) (
    CollatzOneOddWords.append (block ⟨13983,373248⟩ ⟨12430,331776⟩ ⟨24859,663552⟩ "DIDIICOHOH" (by decide +kernel)) (
    block ⟨13983,373248⟩ ⟨24859,663552⟩ ⟨13983,373248⟩ "COHOHHI" (by decide +kernel)))
-- row 138399 373248 ODDDDIDIDDDIDIDIIICOHHHHHHHOHCOHOHHI
private theorem c373248_138399 : Covers 138399 373248 := certified 138399 373248 103799 279936 (by decide) (
    CollatzOneOddWords.append (block ⟨138399,373248⟩ ⟨103799,279936⟩ ⟨8857540,23887872⟩ "ODDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨138399,373248⟩ ⟨8857540,23887872⟩ ⟨41991296,113246208⟩ "DIDIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨138399,373248⟩ ⟨41991296,113246208⟩ ⟨738129,1990656⟩ "HHHHHHHOHC" (by decide +kernel)) (
    block ⟨138399,373248⟩ ⟨738129,1990656⟩ ⟨138399,373248⟩ "OHOHHI" (by decide +kernel)))))
-- row 262815 1119744 ODDIIDDDIDDDDDIIIIIDIIIICOHHOHHOHHHCOHOHHI
private theorem c1119744_262815 : Covers 262815 1119744 := certified 262815 1119744 249469 1062882 (by decide) (
    CollatzOneOddWords.append (block ⟨262815,1119744⟩ ⟨249469,1062882⟩ ⟨7096010,30233088⟩ "ODDIIDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨262815,1119744⟩ ⟨7096010,30233088⟩ ⟨29902526,127401984⟩ "DDDDIIIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨262815,1119744⟩ ⟨29902526,127401984⟩ ⟨4983754,21233664⟩ "IIIICOHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨262815,1119744⟩ ⟨4983754,21233664⟩ ⟨788446,3359232⟩ "HOHHHCOHOH" (by decide +kernel)) (
    block ⟨262815,1119744⟩ ⟨788446,3359232⟩ ⟨262815,1119744⟩ "HI" (by decide +kernel))))))
-- row 636063 3359232 DDDIIIDDIICOHCOHOHHOHHOHCOHHII
private theorem c3359232_636063 : Covers 636063 3359232 := certified 636063 3359232 565390 2985984 (by decide) (
    CollatzOneOddWords.append (block ⟨636063,3359232⟩ ⟨565390,2985984⟩ ⟨2382547,12582912⟩ "DDDIIIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨636063,3359232⟩ ⟨2382547,12582912⟩ ⟨6784676,35831808⟩ "COHCOHOHHO" (by decide +kernel)) (
    block ⟨636063,3359232⟩ ⟨6784676,35831808⟩ ⟨636063,3359232⟩ "HHOHCOHHII" (by decide +kernel))))
-- row 1755807 3359232 OODDDDIDIICOHOHOOOOHHHHHOHHI
private theorem c3359232_1755807 : Covers 1755807 3359232 := certified 1755807 3359232 1233159 2359296 (by decide) (
    CollatzOneOddWords.append (block ⟨1755807,3359232⟩ ⟨1233159,2359296⟩ ⟨26307403,50331648⟩ "OODDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1755807,3359232⟩ ⟨26307403,50331648⟩ ⟨112371664,214990848⟩ "COHOHOOOOH" (by decide +kernel)) (
    block ⟨1755807,3359232⟩ ⟨112371664,214990848⟩ ⟨1755807,3359232⟩ "HHHHOHHI" (by decide +kernel))))
-- row 2875551 3359232 ODDIICODDDDIIDDIIIDDIDIIDIIIDIICOHOHHOHHOOOHHHHHOHHI
private theorem c3359232_2875551 : Covers 2875551 3359232 := certified 2875551 3359232 2729527 3188646 (by decide) (
    CollatzOneOddWords.append (block ⟨2875551,3359232⟩ ⟨2729527,3188646⟩ ⟨262034608,306110016⟩ "ODDIICODDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2875551,3359232⟩ ⟨262034608,306110016⟩ ⟨1104211676,1289945088⟩ "DIIDDIIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2875551,3359232⟩ ⟨1104211676,1289945088⟩ ⟨517015433,603979776⟩ "IDIIDIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2875551,3359232⟩ ⟨517015433,603979776⟩ ⟨109057943,127401984⟩ "ICOHOHHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2875551,3359232⟩ ⟨109057943,127401984⟩ ⟨8626654,10077696⟩ "OOOHHHHHOH" (by decide +kernel)) (
    block ⟨2875551,3359232⟩ ⟨8626654,10077696⟩ ⟨2875551,3359232⟩ "HI" (by decide +kernel)))))))
private theorem c1119744_636063 : Covers 636063 1119744 := three 636063 1119744 c3359232_636063 c3359232_1755807 c3359232_2875551
-- row 1009311 1119744 DDDDDDIIDIDIDDDIICOHOOOHOHHOOOHHICOHOHHHHOHHIDIIIII
private theorem c1119744_1009311 : Covers 1009311 1119744 := certified 1009311 1119744 504656 559872 (by decide) (
    CollatzOneOddWords.append (block ⟨1009311,1119744⟩ ⟨504656,559872⟩ ⟨19139545,21233664⟩ "DDDDDDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1009311,1119744⟩ ⟨19139545,21233664⟩ ⟨204155143,226492416⟩ "DIDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1009311,1119744⟩ ⟨204155143,226492416⟩ ⟨436022756,483729408⟩ "OOOHOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1009311,1119744⟩ ⟨436022756,483729408⟩ ⟨30657850,34012224⟩ "HHICOHOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1009311,1119744⟩ ⟨30657850,34012224⟩ ⟨1513967,1679616⟩ "HOHHIDIIII" (by decide +kernel)) (
    block ⟨1009311,1119744⟩ ⟨1513967,1679616⟩ ⟨1009311,1119744⟩ "I" (by decide +kernel)))))))
private theorem c373248_262815 : Covers 262815 373248 := three 262815 373248 c1119744_262815 c1119744_636063 c1119744_1009311
private theorem c124416_13983 : Covers 13983 124416 := three 13983 124416 c373248_13983 c373248_138399 c373248_262815
-- row 55455 124416 DDDIICOHCOHHOHHICOHHII
private theorem c124416_55455 : Covers 55455 124416 := certified 55455 124416 49294 110592 (by decide) (
    CollatzOneOddWords.append (block ⟨55455,124416⟩ ⟨49294,110592⟩ ⟨1774580,3981312⟩ "DDDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨55455,124416⟩ ⟨1774580,3981312⟩ ⟨124775,279936⟩ "HHOHHICOHH" (by decide +kernel)) (
    block ⟨55455,124416⟩ ⟨124775,279936⟩ ⟨55455,124416⟩ "II" (by decide +kernel))))
-- row 96927 124416 ODDIDDIIDDDDDIDIDIIIIICOHHOOHHHHHOHHI
private theorem c124416_96927 : Covers 96927 124416 := certified 96927 124416 92005 118098 (by decide) (
    CollatzOneOddWords.append (block ⟨96927,124416⟩ ⟨92005,118098⟩ ⟨2617036,3359232⟩ "ODDIDDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨96927,124416⟩ ⟨2617036,3359232⟩ ⟨11028167,14155776⟩ "DDDIDIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨96927,124416⟩ ⟨11028167,14155776⟩ ⟨3101672,3981312⟩ "IICOHHOOHH" (by decide +kernel)) (
    block ⟨96927,124416⟩ ⟨3101672,3981312⟩ ⟨96927,124416⟩ "HHHOHHI" (by decide +kernel)))))
private theorem c41472_13983 : Covers 13983 41472 := three 13983 41472 c124416_13983 c124416_55455 c124416_96927
-- row 27807 124416 DDDDDDDIICOHCOHHOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHICOHHII
private theorem c124416_27807 : Covers 27807 124416 := certified 27807 124416 24718 110592 (by decide) (
    CollatzOneOddWords.append (block ⟨27807,124416⟩ ⟨24718,110592⟩ ⟨4218537,18874368⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨27807,124416⟩ ⟨4218537,18874368⟩ ⟨18019421,80621568⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨27807,124416⟩ ⟨18019421,80621568⟩ ⟨1186463,5308416⟩ "OHHIDIIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨27807,124416⟩ ⟨1186463,5308416⟩ ⟨750809,3359232⟩ "ICOHHOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨27807,124416⟩ ⟨750809,3359232⟩ ⟨222461,995328⟩ "IDIIIICOHH" (by decide +kernel)) (
    block ⟨27807,124416⟩ ⟨222461,995328⟩ ⟨27807,124416⟩ "OHHICOHHII" (by decide +kernel)))))))
-- row 69279 124416 COHCOHOHHI
private theorem c124416_69279 : Covers 69279 124416 := certified 69279 124416 54739 98304 (by decide) (
    block ⟨69279,124416⟩ ⟨54739,98304⟩ ⟨69279,124416⟩ "COHCOHOHHI" (by decide +kernel))
-- row 110751 124416 ODDIDDIIDIDDIDDIDIDIIICOHHHHHHHCOHOHHI
private theorem c124416_110751 : Covers 110751 124416 := certified 110751 124416 105127 118098 (by decide) (
    CollatzOneOddWords.append (block ⟨110751,124416⟩ ⟨105127,118098⟩ ⟨996761,1119744⟩ "ODDIDDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨110751,124416⟩ ⟨996761,1119744⟩ ⟨12601025,14155776⟩ "DDIDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨110751,124416⟩ ⟨12601025,14155776⟩ ⟨393782,442368⟩ "IICOHHHHHH" (by decide +kernel)) (
    block ⟨110751,124416⟩ ⟨393782,442368⟩ ⟨110751,124416⟩ "HCOHOHHI" (by decide +kernel)))))
private theorem c41472_27807 : Covers 27807 41472 := three 27807 41472 c124416_27807 c124416_69279 c124416_110751
theorem c13824_159 : Covers 159 13824 := three 159 13824 c41472_159 c41472_13983 c41472_27807
-- row 315 23328 DDDDDIICOHOOOOOHHHHHHII
private theorem c23328_315 : Covers 315 23328 := certified 315 23328 187 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨315,23328⟩ ⟨187,13824⟩ ⟨5983,442368⟩ "DDDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨315,23328⟩ ⟨5983,442368⟩ ⟨1420,104976⟩ "OOOOOHHHHH" (by decide +kernel)) (
    block ⟨315,23328⟩ ⟨1420,104976⟩ ⟨315,23328⟩ "HII" (by decide +kernel))))
-- row 8091 69984 CODDDDIIIDDDIICOHCOHHHCOHHHHICOHHHHICOHHII
private theorem c69984_8091 : Covers 8091 69984 := certified 8091 69984 4795 41472 (by decide) (
    CollatzOneOddWords.append (block ⟨8091,69984⟩ ⟨4795,41472⟩ ⟨204590,1769472⟩ "CODDDDIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8091,69984⟩ ⟨204590,1769472⟩ ⟨1841308,15925248⟩ "DDIICOHCOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8091,69984⟩ ⟨1841308,15925248⟩ ⟨258933,2239488⟩ "HHCOHHHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8091,69984⟩ ⟨258933,2239488⟩ ⟨18206,157464⟩ "OHHHHICOHH" (by decide +kernel)) (
    block ⟨8091,69984⟩ ⟨18206,157464⟩ ⟨8091,69984⟩ "II" (by decide +kernel))))))
-- row 31419 69984 DDDIDIICOHOHOOOHHHCOHHII
private theorem c69984_31419 : Covers 31419 69984 := certified 31419 69984 18619 41472 (by decide) (
    CollatzOneOddWords.append (block ⟨31419,69984⟩ ⟨18619,41472⟩ ⟨198601,442368⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨31419,69984⟩ ⟨198601,442368⟩ ⟨282776,629856⟩ "OHOOOHHHCO" (by decide +kernel)) (
    block ⟨31419,69984⟩ ⟨282776,629856⟩ ⟨31419,69984⟩ "HHII" (by decide +kernel))))
-- row 54747 209952 CODDDDIIDDIDDIDIICOHOHOOHHOHOHHOOOHHIDIIICOHHHHICOHHII
private theorem c209952_54747 : Covers 54747 209952 := certified 54747 209952 32443 124416 (by decide) (
    CollatzOneOddWords.append (block ⟨54747,209952⟩ ⟨32443,124416⟩ ⟨4152716,15925248⟩ "CODDDDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨54747,209952⟩ ⟨4152716,15925248⟩ ⟨14765209,56623104⟩ "IDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨54747,209952⟩ ⟨14765209,56623104⟩ ⟨3503854,13436928⟩ "OHOOHHOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨54747,209952⟩ ⟨3503854,13436928⟩ ⟨875963,3359232⟩ "HOOOHHIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨54747,209952⟩ ⟨875963,3359232⟩ ⟨492728,1889568⟩ "ICOHHHHICO" (by decide +kernel)) (
    block ⟨54747,209952⟩ ⟨492728,1889568⟩ ⟨54747,209952⟩ "HHII" (by decide +kernel)))))))
-- row 124731 209952 DDIIDDDIDDDIICOHOOOHOOHHICOHHOOHHIDIIICOHHHHICOHHII
private theorem c209952_124731 : Covers 124731 209952 := certified 124731 209952 110873 186624 (by decide) (
    CollatzOneOddWords.append (block ⟨124731,209952⟩ ⟨110873,186624⟩ ⟨4204948,7077888⟩ "DDIIDDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨124731,209952⟩ ⟨4204948,7077888⟩ ⟨14191699,23887872⟩ "DIICOHOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨124731,209952⟩ ⟨14191699,23887872⟩ ⟨8980685,15116544⟩ "OOHHICOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨124731,209952⟩ ⟨8980685,15116544⟩ ⟨5987120,10077696⟩ "OHHIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨124731,209952⟩ ⟨5987120,10077696⟩ ⟨187097,314928⟩ "HHHHICOHHI" (by decide +kernel)) (
    block ⟨124731,209952⟩ ⟨187097,314928⟩ ⟨124731,209952⟩ "I" (by decide +kernel)))))))
-- row 194715 209952 DDDIDIDDDDDDIICOHOOOOOOHHHOHOHHOHHIDIDIIICOHHHHHHI
private theorem c209952_194715 : Covers 194715 209952 := certified 194715 209952 115387 124416 (by decide) (
    CollatzOneOddWords.append (block ⟨194715,209952⟩ ⟨115387,124416⟩ ⟨13128464,14155776⟩ "DDDIDIDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨194715,209952⟩ ⟨13128464,14155776⟩ ⟨177234263,191102976⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨194715,209952⟩ ⟨177234263,191102976⟩ ⟨42058522,45349632⟩ "OOOHHHOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨194715,209952⟩ ⟨42058522,45349632⟩ ⟨6230891,6718464⟩ "HOHHIDIDII" (by decide +kernel)) (
    block ⟨194715,209952⟩ ⟨6230891,6718464⟩ ⟨194715,209952⟩ "ICOHHHHHHI" (by decide +kernel))))))
private theorem c69984_54747 : Covers 54747 69984 := three 54747 69984 c209952_54747 c209952_124731 c209952_194715
private theorem c23328_8091 : Covers 8091 23328 := three 8091 23328 c69984_8091 c69984_31419 c69984_54747
-- row 15867 23328 CODDDDIIDDIICOHOOHOHHOOOHHIDIIICOHHHHICOHHII
private theorem c23328_15867 : Covers 15867 23328 := certified 15867 23328 9403 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨15867,23328⟩ ⟨9403,13824⟩ ⟨1203596,1769472⟩ "CODDDDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15867,23328⟩ ⟨1203596,1769472⟩ ⟨1015534,1492992⟩ "IICOHOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15867,23328⟩ ⟨1015534,1492992⟩ ⟨253883,373248⟩ "HOOOHHIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15867,23328⟩ ⟨253883,373248⟩ ⟨142808,209952⟩ "ICOHHHHICO" (by decide +kernel)) (
    block ⟨15867,23328⟩ ⟨142808,209952⟩ ⟨15867,23328⟩ "HHII" (by decide +kernel))))))
theorem c7776_315 : Covers 315 7776 := three 315 7776 c23328_315 c23328_8091 c23328_15867
-- row 7071 110592 DDDDIIDIIIII
private theorem c110592_7071 : Covers 7071 110592 := certified 7071 110592 3776 59049 (by decide) (
    CollatzOneOddWords.append (block ⟨7071,110592⟩ ⟨3776,59049⟩ ⟨15911,248832⟩ "DDDDIIDIII" (by decide +kernel)) (
    block ⟨7071,110592⟩ ⟨15911,248832⟩ ⟨7071,110592⟩ "II" (by decide +kernel)))
-- row 62367 110592 ODDIDIDDDIICOHOOOHOHHHOHHOHHIDDDIIDIIIII
private theorem c110592_62367 : Covers 62367 110592 := certified 62367 110592 52623 93312 (by decide) (
    CollatzOneOddWords.append (block ⟨62367,110592⟩ ⟨52623,93312⟩ ⟨1496837,2654208⟩ "ODDIDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨62367,110592⟩ ⟨1496837,2654208⟩ ⟨2841652,5038848⟩ "ICOHOOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨62367,110592⟩ ⟨2841652,5038848⟩ ⟨133202,236196⟩ "HHOHHOHHID" (by decide +kernel)) (
    block ⟨62367,110592⟩ ⟨133202,236196⟩ ⟨62367,110592⟩ "DDIIDIIIII" (by decide +kernel)))))
private theorem c55296_7071 : Covers 7071 55296 := two 7071 55296 c110592_7071 c110592_62367
-- row 34719 165888 ODDDDIIDDDDIDDIIDIIIIICOHHOOHHIDIIICOHHHHOHCOHHII
private theorem c165888_34719 : Covers 34719 165888 := certified 34719 165888 24717 118098 (by decide) (
    CollatzOneOddWords.append (block ⟨34719,165888⟩ ⟨24717,118098⟩ ⟨2109208,10077696⟩ "ODDDDIIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34719,165888⟩ ⟨2109208,10077696⟩ ⟨2962727,14155776⟩ "DIDDIIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34719,165888⟩ ⟨2962727,14155776⟩ ⟨833267,3981312⟩ "IICOHHOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34719,165888⟩ ⟨833267,3981312⟩ ⟨185170,884736⟩ "IDIIICOHHH" (by decide +kernel)) (
    block ⟨34719,165888⟩ ⟨185170,884736⟩ ⟨34719,165888⟩ "HOHCOHHII" (by decide +kernel))))))
-- row 90015 497664 DDDDDDDIICOHCOHHOOOOOHHIDIIIIIICOHHOOOHHOHOOHHHHHODDIIDIIIII
private theorem c497664_90015 : Covers 90015 497664 := certified 90015 497664 80014 442368 (by decide) (
    CollatzOneOddWords.append (block ⟨90015,497664⟩ ⟨80014,442368⟩ ⟨13655721,75497472⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨90015,497664⟩ ⟨13655721,75497472⟩ ⟨58330205,322486272⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨90015,497664⟩ ⟨58330205,322486272⟩ ⟨3840671,21233664⟩ "OHHIDIIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨90015,497664⟩ ⟨3840671,21233664⟩ ⟨2430425,13436928⟩ "ICOHHOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨90015,497664⟩ ⟨2430425,13436928⟩ ⟨192251,1062882⟩ "OHOOHHHHHO" (by decide +kernel)) (
    block ⟨90015,497664⟩ ⟨192251,1062882⟩ ⟨90015,497664⟩ "DDIIDIIIII" (by decide +kernel)))))))
-- row 255903 497664 COHCOHOHHI
private theorem c497664_255903 : Covers 255903 497664 := certified 255903 497664 202195 393216 (by decide) (
    block ⟨255903,497664⟩ ⟨202195,393216⟩ ⟨255903,497664⟩ "COHCOHOHHI" (by decide +kernel))
-- row 421791 497664 ODDIDIDDIIDIDDIDDIDIDIIICOHHHHHHHCOHOHHI
private theorem c497664_421791 : Covers 421791 497664 := certified 421791 497664 300279 354294 (by decide) (
    CollatzOneOddWords.append (block ⟨421791,497664⟩ ⟨300279,354294⟩ ⟨2847091,3359232⟩ "ODDIDIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨421791,497664⟩ ⟨2847091,3359232⟩ ⟨35992849,42467328⟩ "DIDDIDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨421791,497664⟩ ⟨35992849,42467328⟩ ⟨5998808,7077888⟩ "DIIICOHHHH" (by decide +kernel)) (
    block ⟨421791,497664⟩ ⟨5998808,7077888⟩ ⟨421791,497664⟩ "HHHCOHOHHI" (by decide +kernel)))))
private theorem c165888_90015 : Covers 90015 165888 := three 90015 165888 c497664_90015 c497664_255903 c497664_421791
-- row 145311 165888 ODDIDIDDIIDDDDDIDIDIIIICOHHOHHHHHOHHI
private theorem c165888_145311 : Covers 145311 165888 := certified 145311 165888 103449 118098 (by decide) (
    CollatzOneOddWords.append (block ⟨145311,165888⟩ ⟨103449,118098⟩ ⟨980851,1119744⟩ "ODDIDIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨145311,165888⟩ ⟨980851,1119744⟩ ⟨37199681,42467328⟩ "DDDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨145311,165888⟩ ⟨37199681,42467328⟩ ⟨4649960,5308416⟩ "IIICOHHOHH" (by decide +kernel)) (
    block ⟨145311,165888⟩ ⟨4649960,5308416⟩ ⟨145311,165888⟩ "HHHOHHI" (by decide +kernel)))))
private theorem c55296_34719 : Covers 34719 55296 := three 34719 55296 c165888_34719 c165888_90015 c165888_145311
private theorem c27648_7071 : Covers 7071 27648 := two 7071 27648 c55296_7071 c55296_34719
-- row 20895 27648 DDDDDDIIDIIDIIIICOHHOHHICOHHII
private theorem c27648_20895 : Covers 20895 27648 := certified 20895 27648 14876 19683 (by decide) (
    CollatzOneOddWords.append (block ⟨20895,27648⟩ ⟨14876,19683⟩ ⟨564185,746496⟩ "DDDDDDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨20895,27648⟩ ⟨564185,746496⟩ ⟨167165,221184⟩ "IDIIIICOHH" (by decide +kernel)) (
    block ⟨20895,27648⟩ ⟨167165,221184⟩ ⟨20895,27648⟩ "OHHICOHHII" (by decide +kernel))))
theorem c13824_7071 : Covers 7071 13824 := two 7071 13824 c27648_7071 c27648_20895
-- row 13551 27648 DDDDIDIDIDIDDDDIICOHOOOOHHHHOHHHHODDDDIDIIICOHHHHIDIDDDIICOHOOOHOHHOOHHIDIICOHOHHHHIIDDDDIDIIDIICOHOHHHHIIII
theorem c27648_13551 : Covers 13551 27648 := certified 13551 27648 8576 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨13551,27648⟩ ⟨8576,17496⟩ ⟨325250,663552⟩ "DDDDIDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13551,27648⟩ ⟨325250,663552⟩ ⟨3469327,7077888⟩ "IDDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13551,27648⟩ ⟨3469327,7077888⟩ ⟨823288,1679616⟩ "OOOOHHHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13551,27648⟩ ⟨823288,1679616⟩ ⟨3293162,6718464⟩ "HHHODDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13551,27648⟩ ⟨3293162,6718464⟩ ⟨182953,373248⟩ "IIICOHHHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13551,27648⟩ ⟨182953,373248⟩ ⟨1951495,3981312⟩ "DIDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13551,27648⟩ ⟨1951495,3981312⟩ ⟨1389298,2834352⟩ "OOOHOHHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13551,27648⟩ ⟨1389298,2834352⟩ ⟨694648,1417176⟩ "HIDIICOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13551,27648⟩ ⟨694648,1417176⟩ ⟨411637,839808⟩ "HHHIIDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13551,27648⟩ ⟨411637,839808⟩ ⟨1097696,2239488⟩ "DIIDIICOHO" (by decide +kernel)) (
    block ⟨13551,27648⟩ ⟨1097696,2239488⟩ ⟨13551,27648⟩ "HHHHIIII" (by decide +kernel))))))))))))
-- row 3615 13824 ODDIDIDDDIICOHCOHHHHIDIDIDIDDDDIICOHOOOOHHHHOHHHCOHHHHIDIDIIIII
private theorem c13824_3615 : Covers 3615 13824 := certified 3615 13824 3051 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨3615,13824⟩ ⟨3051,11664⟩ ⟨86789,331776⟩ "ODDIDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3615,13824⟩ ⟨86789,331776⟩ ⟨36614,139968⟩ "ICOHCOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3615,13824⟩ ⟨36614,139968⟩ ⟨462856,1769472⟩ "IDIDIDIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3615,13824⟩ ⟨462856,1769472⟩ ⟨4686416,17915904⟩ "DIICOHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3615,13824⟩ ⟨4686416,17915904⟩ ⟨247136,944784⟩ "HHHHOHHHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3615,13824⟩ ⟨247136,944784⟩ ⟨12203,46656⟩ "HHHHIDIDII" (by decide +kernel)) (
    block ⟨3615,13824⟩ ⟨12203,46656⟩ ⟨3615,13824⟩ "III" (by decide +kernel))))))))
-- row 10527 13824 ODDIDIIIII
private theorem c13824_10527 : Covers 10527 13824 := certified 10527 13824 9993 13122 (by decide) (
    block ⟨10527,13824⟩ ⟨9993,13122⟩ ⟨10527,13824⟩ "ODDIDIIIII" (by decide +kernel))
theorem c6912_3615 : Covers 3615 6912 := two 3615 6912 c13824_3615 c13824_10527
-- row 15 1296 OODDDDDDIIDIDIIICOHHHHHHOHCOHHII
theorem c1296_15 : Covers 15 1296 := certified 15 1296 11 972 (by decide) (
    CollatzOneOddWords.append (block ⟨15,1296⟩ ⟨11,972⟩ ⟨739,62208⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15,1296⟩ ⟨739,62208⟩ ⟨656,55296⟩ "DIDIIICOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15,1296⟩ ⟨656,55296⟩ ⟨35,2916⟩ "HHHHOHCOHH" (by decide +kernel)) (
    block ⟨15,1296⟩ ⟨35,2916⟩ ⟨15,1296⟩ "II" (by decide +kernel)))))
-- row 783 1296 DDIDDDIICOHCOHHHHICOHHII
theorem c1296_783 : Covers 783 1296 := certified 783 1296 392 648 (by decide) (
    CollatzOneOddWords.append (block ⟨783,1296⟩ ⟨392,648⟩ ⟨16718,27648⟩ "DDIDDDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨783,1296⟩ ⟨16718,27648⟩ ⟨7052,11664⟩ "HCOHHHHICO" (by decide +kernel)) (
    block ⟨783,1296⟩ ⟨7052,11664⟩ ⟨783,1296⟩ "HHII" (by decide +kernel))))
end CollatzOneOddTable

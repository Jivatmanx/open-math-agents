import CollatzOneOddWords

namespace CollatzOneOddTable
open CollatzOneOddWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

-- row 3471 11664 ODDDDIDDDIICOHCOHHHHICODDIDIIIDIDIIIICOHHOHHHHOOHOHOODDDDIDIDIIICOHHHHHHHOHHI
private theorem c11664_3471 : Covers 3471 11664 := certified 3471 11664 2603 8748 (by decide) (
    CollatzOneOddWords.append (block ⟨3471,11664⟩ ⟨2603,8748⟩ ⟨222149,746496⟩ "ODDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3471,11664⟩ ⟨222149,746496⟩ ⟨93719,314928⟩ "ICOHCOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3471,11664⟩ ⟨93719,314928⟩ ⟨444295,1492992⟩ "ICODDIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3471,11664⟩ ⟨444295,1492992⟩ ⟨526570,1769472⟩ "DIDIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3471,11664⟩ ⟨526570,1769472⟩ ⟨41654,139968⟩ "HOHHHHOOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3471,11664⟩ ⟨41654,139968⟩ ⟨666481,2239488⟩ "HOODDDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3471,11664⟩ ⟨666481,2239488⟩ ⟨111080,373248⟩ "DIIICOHHHH" (by decide +kernel)) (
    block ⟨3471,11664⟩ ⟨111080,373248⟩ ⟨3471,11664⟩ "HHHOHHI" (by decide +kernel)))))))))
-- row 7359 69984 DDDDIDIDDIICOHCOHCOHHHCOHOHHHHIIIII
private theorem c69984_7359 : Covers 7359 69984 := certified 7359 69984 3680 34992 (by decide) (
    CollatzOneOddWords.append (block ⟨7359,69984⟩ ⟨3680,34992⟩ ⟨139565,1327104⟩ "DDDDIDIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7359,69984⟩ ⟨139565,1327104⟩ ⟨1059820,10077696⟩ "ICOHCOHCOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7359,69984⟩ ⟨1059820,10077696⟩ ⟨55889,531441⟩ "HHCOHOHHHH" (by decide +kernel)) (
    block ⟨7359,69984⟩ ⟨55889,531441⟩ ⟨7359,69984⟩ "IIIII" (by decide +kernel)))))
-- row 42351 559872 DDDDIDIDDIICOHCOHOOOHHOHOOHHOHHIDDDIDIIDIICOHOHHHHIIII
private theorem c559872_42351 : Covers 42351 559872 := certified 42351 559872 21176 279936 (by decide) (
    CollatzOneOddWords.append (block ⟨42351,559872⟩ ⟨21176,279936⟩ ⟨803117,10616832⟩ "DDDDIDIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42351,559872⟩ ⟨803117,10616832⟩ ⟨9148004,120932352⟩ "ICOHCOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42351,559872⟩ ⟨9148004,120932352⟩ ⟨723622,9565938⟩ "HHOHOOHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42351,559872⟩ ⟨723622,9565938⟩ ⟨2286998,30233088⟩ "HIDDDIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42351,559872⟩ ⟨2286998,30233088⟩ ⟨214406,2834352⟩ "IICOHOHHHH" (by decide +kernel)) (
    block ⟨42351,559872⟩ ⟨214406,2834352⟩ ⟨42351,559872⟩ "IIII" (by decide +kernel)))))))
-- row 322287 5038848 OODDDDIDIICOHOHCOHHOOHHHOOHHHHI
private theorem c5038848_322287 : Covers 322287 5038848 := certified 322287 5038848 301803 4718592 (by decide) (
    CollatzOneOddWords.append (block ⟨322287,5038848⟩ ⟨301803,4718592⟩ ⟨6438475,100663296⟩ "OODDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨322287,5038848⟩ ⟨6438475,100663296⟩ ⟨18334565,286654464⟩ "COHOHCOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨322287,5038848⟩ ⟨18334565,286654464⟩ ⟨483431,7558272⟩ "OHHHOOHHHH" (by decide +kernel)) (
    block ⟨322287,5038848⟩ ⟨483431,7558272⟩ ⟨322287,5038848⟩ "I" (by decide +kernel)))))
-- row 2001903 5038848 DDDIIDDIICOHCOHOHOOHHHHOHCOHHII
private theorem c5038848_2001903 : Covers 2001903 5038848 := certified 2001903 5038848 1581751 3981312 (by decide) (
    CollatzOneOddWords.append (block ⟨2001903,5038848⟩ ⟨1581751,3981312⟩ ⟨29994681,75497472⟩ "DDDIIDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2001903,5038848⟩ ⟨29994681,75497472⟩ ⟨42707272,107495424⟩ "OHCOHOHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2001903,5038848⟩ ⟨42707272,107495424⟩ ⟨3002855,7558272⟩ "HHHOHCOHHI" (by decide +kernel)) (
    block ⟨2001903,5038848⟩ ⟨3002855,7558272⟩ ⟨2001903,5038848⟩ "I" (by decide +kernel)))))
-- row 3681519 5038848 DDDDDDIIIIDDIICOHOOHOOHHHCOHHIDDIDIDIICOHOHOHCOHOHHOOHHOHHHHODDDDIDIIDIICOHOHHHHIIII
private theorem c5038848_3681519 : Covers 3681519 5038848 := certified 3681519 5038848 3272462 4478976 (by decide) (
    CollatzOneOddWords.append (block ⟨3681519,5038848⟩ ⟨3272462,4478976⟩ ⟨41370383,56623104⟩ "DDDDDDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3681519,5038848⟩ ⟨41370383,56623104⟩ ⟨186166723,254803968⟩ "DDIICOHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3681519,5038848⟩ ⟨186166723,254803968⟩ ⟨39269543,53747712⟩ "OOHHHCOHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3681519,5038848⟩ ⟨39269543,53747712⟩ ⟨558500162,764411904⟩ "DDIDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3681519,5038848⟩ ⟨558500162,764411904⟩ ⟨265069414,362797056⟩ "HOHOHCOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3681519,5038848⟩ ⟨265069414,362797056⟩ ⟨6989135,9565938⟩ "HOOHHOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3681519,5038848⟩ ⟨6989135,9565938⟩ ⟨198802070,272097792⟩ "ODDDDIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3681519,5038848⟩ ⟨198802070,272097792⟩ ⟨18637694,25509168⟩ "IICOHOHHHH" (by decide +kernel)) (
    block ⟨3681519,5038848⟩ ⟨18637694,25509168⟩ ⟨3681519,5038848⟩ "IIII" (by decide +kernel))))))))))
private theorem c1679616_322287 : Covers 322287 1679616 := three 322287 1679616 c5038848_322287 c5038848_2001903 c5038848_3681519
-- row 882159 1679616 DDDIDDDDDDIICOHOOOOOOHHOOOHHHHHHOHHHCOHODDIDDIIDIDIDIIIICOHHOHHHHHHII
private theorem c1679616_882159 : Covers 882159 1679616 := certified 882159 1679616 697015 1327104 (by decide) (
    CollatzOneOddWords.append (block ⟨882159,1679616⟩ ⟨697015,1327104⟩ ⟨237914432,452984832⟩ "DDDIDDDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨882159,1679616⟩ ⟨237914432,452984832⟩ ⟨1806662717,3439853568⟩ "IICOHOOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨882159,1679616⟩ ⟨1806662717,3439853568⟩ ⟨142909844,272097792⟩ "OHHOOOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨882159,1679616⟩ ⟨142909844,272097792⟩ ⟨22608785,43046721⟩ "HHOHHHCOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨882159,1679616⟩ ⟨22608785,43046721⟩ ⟨285819698,544195584⟩ "DDIDDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨882159,1679616⟩ ⟨285819698,544195584⟩ ⟨84687317,161243136⟩ "IDIIIICOHH" (by decide +kernel)) (
    block ⟨882159,1679616⟩ ⟨84687317,161243136⟩ ⟨882159,1679616⟩ "OHHHHHHII" (by decide +kernel))))))))
-- row 1442031 5038848 DDDDIDIIIDDIICOHOOHOOOOOHHOHHOHOOHHHHODDDDIDIIDIICOHOHHHHIIII
private theorem c5038848_1442031 : Covers 1442031 5038848 := certified 1442031 5038848 1281806 4478976 (by decide) (
    CollatzOneOddWords.append (block ⟨1442031,5038848⟩ ⟨1281806,4478976⟩ ⟨16204558,56623104⟩ "DDDDIDIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1442031,5038848⟩ ⟨16204558,56623104⟩ ⟨54690383,191102976⟩ "DIICOHOOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1442031,5038848⟩ ⟨54690383,191102976⟩ ⟨38934854,136048896⟩ "OOOOHHOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1442031,5038848⟩ ⟨38934854,136048896⟩ ⟨16425644,57395628⟩ "HOOHHHHODD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1442031,5038848⟩ ⟨16425644,57395628⟩ ⟨103826289,362797056⟩ "DDIDIIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1442031,5038848⟩ ⟨103826289,362797056⟩ ⟨2163047,7558272⟩ "OHOHHHHIII" (by decide +kernel)) (
    block ⟨1442031,5038848⟩ ⟨2163047,7558272⟩ ⟨1442031,5038848⟩ "I" (by decide +kernel))))))))
-- row 3121647 5038848 DDDIDDDDIDIICOHOHOOOOHHOHHOHOHHHHII
private theorem c5038848_3121647 : Covers 3121647 5038848 := certified 3121647 5038848 2466487 3981312 (by decide) (
    CollatzOneOddWords.append (block ⟨3121647,5038848⟩ ⟨2466487,3981312⟩ ⟨280631402,452984832⟩ "DDDIDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3121647,5038848⟩ ⟨280631402,452984832⟩ ⟨710348237,1146617856⟩ "IICOHOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3121647,5038848⟩ ⟨710348237,1146617856⟩ ⟨56189656,90699264⟩ "OHHOHHOHOH" (by decide +kernel)) (
    block ⟨3121647,5038848⟩ ⟨56189656,90699264⟩ ⟨3121647,5038848⟩ "HHHII" (by decide +kernel)))))
-- row 4801263 5038848 DDDDDDDDIDIIDIICOHOHHHHHOOOHOHOOHHHHI
private theorem c5038848_4801263 : Covers 4801263 5038848 := certified 4801263 5038848 2845193 2985984 (by decide) (
    CollatzOneOddWords.append (block ⟨4801263,5038848⟩ ⟨2845193,2985984⟩ ⟨971159210,1019215872⟩ "DDDDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4801263,5038848⟩ ⟨971159210,1019215872⟩ ⟨647439472,679477248⟩ "IIDIICOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4801263,5038848⟩ ⟨647439472,679477248⟩ ⟨51213475,53747712⟩ "HHHHOOOHOH" (by decide +kernel)) (
    block ⟨4801263,5038848⟩ ⟨51213475,53747712⟩ ⟨4801263,5038848⟩ "OOHHHHI" (by decide +kernel)))))
private theorem c1679616_1442031 : Covers 1442031 1679616 := three 1442031 1679616 c5038848_1442031 c5038848_3121647 c5038848_4801263
private theorem c559872_322287 : Covers 322287 559872 := three 322287 559872 c1679616_322287 c1679616_882159 c1679616_1442031
private theorem c279936_42351 : Covers 42351 279936 := two 42351 279936 c559872_42351 c559872_322287
-- row 182319 279936 DDDDIDIDDIICOHCOHOOOHHOHOOHHICOHHIDDIDIIDIICOHOHHHHIIII
private theorem c279936_182319 : Covers 182319 279936 := certified 182319 279936 91160 139968 (by decide) (
    CollatzOneOddWords.append (block ⟨182319,279936⟩ ⟨91160,139968⟩ ⟨3457325,5308416⟩ "DDDDIDIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182319,279936⟩ ⟨3457325,5308416⟩ ⟨39381092,60466176⟩ "ICOHCOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182319,279936⟩ ⟨39381092,60466176⟩ ⟨8306949,12754584⟩ "HHOHOOHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182319,279936⟩ ⟨8306949,12754584⟩ ⟨4922635,7558272⟩ "OHHIDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182319,279936⟩ ⟨4922635,7558272⟩ ⟨1845988,2834352⟩ "DIICOHOHHH" (by decide +kernel)) (
    block ⟨182319,279936⟩ ⟨1845988,2834352⟩ ⟨182319,279936⟩ "HIIII" (by decide +kernel)))))))
private theorem c139968_42351 : Covers 42351 139968 := two 42351 139968 c279936_42351 c279936_182319
-- row 112335 139968 ODDIIII
private theorem c139968_112335 : Covers 112335 139968 := certified 112335 139968 94783 118098 (by decide) (
    block ⟨112335,139968⟩ ⟨94783,118098⟩ ⟨112335,139968⟩ "ODDIIII" (by decide +kernel))
private theorem c69984_42351 : Covers 42351 69984 := two 42351 69984 c139968_42351 c139968_112335
private theorem c34992_7359 : Covers 7359 34992 := two 7359 34992 c69984_7359 c69984_42351
-- row 19023 34992 DDDIICOHOOOHHOOHHICOHHII
private theorem c34992_19023 : Covers 19023 34992 := certified 19023 34992 15031 27648 (by decide) (
    CollatzOneOddWords.append (block ⟨19023,34992⟩ ⟨15031,27648⟩ ⟨270557,497664⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19023,34992⟩ ⟨270557,497664⟩ ⟨171212,314928⟩ "OHHOOHHICO" (by decide +kernel)) (
    block ⟨19023,34992⟩ ⟨171212,314928⟩ ⟨19023,34992⟩ "HHII" (by decide +kernel))))
-- row 30687 34992 ODDDDIDDDIICOHCOHHHHICODDIDIIIDIDIIIIICOHHOOHHHHOOHOHOODDDDIDIDIIICOHHHHHHHOHHI
private theorem c34992_30687 : Covers 30687 34992 := certified 30687 34992 23015 26244 (by decide) (
    CollatzOneOddWords.append (block ⟨30687,34992⟩ ⟨23015,26244⟩ ⟨1963973,2239488⟩ "ODDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨30687,34992⟩ ⟨1963973,2239488⟩ ⟨828551,944784⟩ "ICOHCOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨30687,34992⟩ ⟨828551,944784⟩ ⟨3927943,4478976⟩ "ICODDIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨30687,34992⟩ ⟨3927943,4478976⟩ ⟨6207116,7077888⟩ "DIDIIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨30687,34992⟩ ⟨6207116,7077888⟩ ⟨490994,559872⟩ "HHOOHHHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨30687,34992⟩ ⟨490994,559872⟩ ⟨4418965,5038848⟩ "HOHOODDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨30687,34992⟩ ⟨4418965,5038848⟩ ⟨3927968,4478976⟩ "DIDIIICOHH" (by decide +kernel)) (
    block ⟨30687,34992⟩ ⟨3927968,4478976⟩ ⟨30687,34992⟩ "HHHHHOHHI" (by decide +kernel)))))))))
private theorem c11664_7359 : Covers 7359 11664 := three 7359 11664 c34992_7359 c34992_19023 c34992_30687
-- row 11247 11664 DDDDIICOHOOOOHHHOODDDDIDIDIIICOHHHHHHHOHHI
private theorem c11664_11247 : Covers 11247 11664 := certified 11247 11664 6665 6912 (by decide) (
    CollatzOneOddWords.append (block ⟨11247,11664⟩ ⟨6665,6912⟩ ⟨159959,165888⟩ "DDDDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11247,11664⟩ ⟨159959,165888⟩ ⟨607352,629856⟩ "OOOHHHOODD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11247,11664⟩ ⟨607352,629856⟩ ⟨3839061,3981312⟩ "DDIDIDIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11247,11664⟩ ⟨3839061,3981312⟩ ⟨33742,34992⟩ "OHHHHHHHOH" (by decide +kernel)) (
    block ⟨11247,11664⟩ ⟨33742,34992⟩ ⟨11247,11664⟩ "HI" (by decide +kernel))))))
theorem c3888_3471 : Covers 3471 3888 := three 3471 3888 c11664_3471 c11664_7359 c11664_11247
-- row 12607 46656 DDDIICOHOOOHHOHHI
private theorem c46656_12607 : Covers 12607 46656 := certified 12607 46656 7471 27648 (by decide) (
    CollatzOneOddWords.append (block ⟨12607,46656⟩ ⟨7471,27648⟩ ⟨134477,497664⟩ "DDDIICOHOO" (by decide +kernel)) (
    block ⟨12607,46656⟩ ⟨134477,497664⟩ ⟨12607,46656⟩ "OHHOHHI" (by decide +kernel)))
-- row 28159 46656 OODDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHIDIIDIIDDDIDIICOHOHOOOHHHODDIDDIDIDIIIIDIIICOHHHHOHHOOHHOHHI
private theorem c46656_28159 : Covers 28159 46656 := certified 28159 46656 21119 34992 (by decide) (
    CollatzOneOddWords.append (block ⟨28159,46656⟩ ⟨21119,34992⟩ ⟨1351651,2239488⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28159,46656⟩ ⟨1351651,2239488⟩ ⟨11547116,19131876⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28159,46656⟩ ⟨11547116,19131876⟩ ⟨3421364,5668704⟩ "HHIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28159,46656⟩ ⟨3421364,5668704⟩ ⟨380150,629856⟩ "HHOHHIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28159,46656⟩ ⟨380150,629856⟩ ⟨2402913,3981312⟩ "IIDDDIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28159,46656⟩ ⟨2402913,3981312⟩ ⟨570223,944784⟩ "OHOHOOOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28159,46656⟩ ⟨570223,944784⟩ ⟨16219682,26873856⟩ "ODDIDDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28159,46656⟩ ⟨16219682,26873856⟩ ⟨8543696,14155776⟩ "IIIIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28159,46656⟩ ⟨8543696,14155776⟩ ⟨225274,373248⟩ "HHHHOHHOOH" (by decide +kernel)) (
    block ⟨28159,46656⟩ ⟨225274,373248⟩ ⟨28159,46656⟩ "HOHHI" (by decide +kernel)))))))))))
-- row 43711 139968 DDDDDDDIIDIIICOHHHHIDDDIICOHOOOHHOOOHCOHOHHHHIIIII
private theorem c139968_43711 : Covers 43711 139968 := certified 43711 139968 21856 69984 (by decide) (
    CollatzOneOddWords.append (block ⟨43711,139968⟩ ⟨21856,69984⟩ ⟨2486726,7962624⟩ "DDDDDDDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨43711,139968⟩ ⟨2486726,7962624⟩ ⟨138151,442368⟩ "IIICOHHHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨43711,139968⟩ ⟨138151,442368⟩ ⟨2486717,7962624⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨43711,139968⟩ ⟨2486717,7962624⟩ ⟨3540661,11337408⟩ "OHHOOOHCOH" (by decide +kernel)) (
    block ⟨43711,139968⟩ ⟨3540661,11337408⟩ ⟨43711,139968⟩ "OHHHHIIIII" (by decide +kernel))))))
-- row 90367 139968 OODDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHIDIIDIIDDDIDIICOHOHOOOHHHODDIDDIDIDIIIIDIIIICOHHOHHOHHOOHHOHHI
private theorem c139968_90367 : Covers 90367 139968 := certified 90367 139968 67775 104976 (by decide) (
    CollatzOneOddWords.append (block ⟨90367,139968⟩ ⟨67775,104976⟩ ⟨4337635,6718464⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨90367,139968⟩ ⟨4337635,6718464⟩ ⟨37056284,57395628⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨90367,139968⟩ ⟨37056284,57395628⟩ ⟨10979636,17006112⟩ "HHIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨90367,139968⟩ ⟨10979636,17006112⟩ ⟨1219958,1889568⟩ "HHOHHIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨90367,139968⟩ ⟨1219958,1889568⟩ ⟨7711329,11943936⟩ "IIDDDIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨90367,139968⟩ ⟨7711329,11943936⟩ ⟨1829935,2834352⟩ "OHOHOOOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨90367,139968⟩ ⟨1829935,2834352⟩ ⟨52051490,80621568⟩ "ODDIDDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨90367,139968⟩ ⟨52051490,80621568⟩ ⟨12185805,18874368⟩ "IIIIDIIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨90367,139968⟩ ⟨12185805,18874368⟩ ⟨963917,1492992⟩ "OHHOHHOHHO" (by decide +kernel)) (
    block ⟨90367,139968⟩ ⟨963917,1492992⟩ ⟨90367,139968⟩ "OHHOHHI" (by decide +kernel)))))))))))
-- row 137023 419904 DDDIIDDDDIICOHCOHHOHHHHOHOOHHI
private theorem c419904_137023 : Covers 137023 419904 := certified 137023 419904 81199 248832 (by decide) (
    CollatzOneOddWords.append (block ⟨137023,419904⟩ ⟨81199,248832⟩ ⟨3079541,9437184⟩ "DDDIIDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨137023,419904⟩ ⟨3079541,9437184⟩ ⟨3897544,11943936⟩ "ICOHCOHHOH" (by decide +kernel)) (
    block ⟨137023,419904⟩ ⟨3897544,11943936⟩ ⟨137023,419904⟩ "HHHOHOOHHI" (by decide +kernel))))
-- row 276991 1259712 DDDDIDIIIIDDDIICOHOOOHHOHHOOHHOHHI
private theorem c1259712_276991 : Covers 276991 1259712 := certified 276991 1259712 184661 839808 (by decide) (
    CollatzOneOddWords.append (block ⟨276991,1259712⟩ ⟨184661,839808⟩ ⟨778159,3538944⟩ "DDDDIDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨276991,1259712⟩ ⟨778159,3538944⟩ ⟨14006861,63700992⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨276991,1259712⟩ ⟨14006861,63700992⟩ ⟨1107965,5038848⟩ "OHHOHHOOHH" (by decide +kernel)) (
    block ⟨276991,1259712⟩ ⟨1107965,5038848⟩ ⟨276991,1259712⟩ "OHHI" (by decide +kernel)))))
-- row 696895 1259712 DDDIIDDIDDDIICOHOOOHCOHHHHOHHHHH
private theorem c1259712_696895 : Covers 696895 1259712 := certified 696895 1259712 412975 746496 (by decide) (
    CollatzOneOddWords.append (block ⟨696895,1259712⟩ ⟨412975,746496⟩ ⟨15662452,28311552⟩ "DDDIIDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨696895,1259712⟩ ⟨15662452,28311552⟩ ⟨52860775,95551488⟩ "DIICOHOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨696895,1259712⟩ ⟨52860775,95551488⟩ ⟨2787580,5038848⟩ "COHHHHOHHH" (by decide +kernel)) (
    block ⟨696895,1259712⟩ ⟨2787580,5038848⟩ ⟨696895,1259712⟩ "HH" (by decide +kernel)))))
-- row 1116799 1259712 DDDDDDDIIDIIICOHHHHIDDDIIDDIICOHOOHOHHOHOOOOHCOHOHHHHIIIII
private theorem c1259712_1116799 : Covers 1116799 1259712 := certified 1116799 1259712 558400 629856 (by decide) (
    CollatzOneOddWords.append (block ⟨1116799,1259712⟩ ⟨558400,629856⟩ ⟨63533510,71663616⟩ "DDDDDDDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1116799,1259712⟩ ⟨63533510,71663616⟩ ⟨3529639,3981312⟩ "IIICOHHHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1116799,1259712⟩ ⟨3529639,3981312⟩ ⟨66932409,75497472⟩ "DDDIIDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1116799,1259712⟩ ⟨66932409,75497472⟩ ⟨15883375,17915904⟩ "OHOOHOHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1116799,1259712⟩ ⟨15883375,17915904⟩ ⟨67845592,76527504⟩ "OOOOHCOHOH" (by decide +kernel)) (
    block ⟨1116799,1259712⟩ ⟨67845592,76527504⟩ ⟨1116799,1259712⟩ "HHHIIIII" (by decide +kernel)))))))
private theorem c419904_276991 : Covers 276991 419904 := three 276991 419904 c1259712_276991 c1259712_696895 c1259712_1116799
-- row 416959 419904 DDDDIDIIIDDIICOHCOHOHHOOOHCOHHOHHIDIIDDDIDIDDIDDIIDIIICOHHHHOOHHOHHOOHHOHHI
private theorem c419904_416959 : Covers 416959 419904 := certified 416959 419904 277973 279936 (by decide) (
    CollatzOneOddWords.append (block ⟨416959,419904⟩ ⟨277973,279936⟩ ⟨3514126,3538944⟩ "DDDDIDIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨416959,419904⟩ ⟨3514126,3538944⟩ ⟨23720348,23887872⟩ "DIICOHCOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨416959,419904⟩ ⟨23720348,23887872⟩ ⟨11257901,11337408⟩ "HHOOOHCOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨416959,419904⟩ ⟨11257901,11337408⟩ ⟨20014040,20155392⟩ "OHHIDIIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨416959,419904⟩ ⟨20014040,20155392⟩ ⟨84338995,84934656⟩ "IDIDDIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨416959,419904⟩ ⟨84338995,84934656⟩ ⟨14056499,14155776⟩ "DIIICOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨416959,419904⟩ ⟨14056499,14155776⟩ ⟨3335674,3359232⟩ "OOHHOHHOOH" (by decide +kernel)) (
    block ⟨416959,419904⟩ ⟨3335674,3359232⟩ ⟨416959,419904⟩ "HOHHI" (by decide +kernel)))))))))
private theorem c139968_137023 : Covers 137023 139968 := three 137023 139968 c419904_137023 c419904_276991 c419904_416959
private theorem c46656_43711 : Covers 43711 46656 := three 43711 46656 c139968_43711 c139968_90367 c139968_137023
theorem c15552_12607 : Covers 12607 15552 := three 12607 15552 c46656_12607 c46656_28159 c46656_43711
-- row 1023 15552 DDDIICOHCOHHOHHICOHHII
private theorem c15552_1023 : Covers 1023 15552 := certified 1023 15552 910 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨1023,15552⟩ ⟨910,13824⟩ ⟨32756,497664⟩ "DDDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1023,15552⟩ ⟨32756,497664⟩ ⟨2303,34992⟩ "HHOHHICOHH" (by decide +kernel)) (
    block ⟨1023,15552⟩ ⟨2303,34992⟩ ⟨1023,15552⟩ "II" (by decide +kernel))))
-- row 6207 15552 OOOODDDDDDIDDIIDIIDIIIICOHHOHHICOHHOOOHHIDIIIICOHHOHHICOHHII
private theorem c15552_6207 : Covers 6207 15552 := certified 6207 15552 4655 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨6207,15552⟩ ⟨4655,11664⟩ ⟨1508480,3779136⟩ "OOOODDDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6207,15552⟩ ⟨1508480,3779136⟩ ⟨2118905,5308416⟩ "IDDIIDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6207,15552⟩ ⟨2118905,5308416⟩ ⟨264863,663552⟩ "IIICOHHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6207,15552⟩ ⟨264863,663552⟩ ⟨167609,419904⟩ "ICOHHOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6207,15552⟩ ⟨167609,419904⟩ ⟨49661,124416⟩ "IDIIIICOHH" (by decide +kernel)) (
    block ⟨6207,15552⟩ ⟨49661,124416⟩ ⟨6207,15552⟩ "OHHICOHHII" (by decide +kernel)))))))
-- row 11391 15552 OODDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHIDIIDDDDDIDIDIIIIICOHHOOHHHHHOHHI
private theorem c15552_11391 : Covers 11391 15552 := certified 11391 15552 8543 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨11391,15552⟩ ⟨8543,11664⟩ ⟨546787,746496⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11391,15552⟩ ⟨546787,746496⟩ ⟨4671188,6377292⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11391,15552⟩ ⟨4671188,6377292⟩ ⟨1384052,1889568⟩ "HHIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11391,15552⟩ ⟨1384052,1889568⟩ ⟨153782,209952⟩ "HHOHHIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11391,15552⟩ ⟨153782,209952⟩ ⟨1944107,2654208⟩ "DDDDIDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11391,15552⟩ ⟨1944107,2654208⟩ ⟨729040,995328⟩ "IIICOHHOOH" (by decide +kernel)) (
    block ⟨11391,15552⟩ ⟨729040,995328⟩ ⟨11391,15552⟩ "HHHHOHHI" (by decide +kernel))))))))
private theorem c5184_1023 : Covers 1023 5184 := three 1023 5184 c15552_1023 c15552_6207 c15552_11391
-- row 2751 5184 OODDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHIDIIDDDDDIDIDIIIICOHHOHHHHHOHHI
private theorem c5184_2751 : Covers 2751 5184 := certified 2751 5184 2063 3888 (by decide) (
    CollatzOneOddWords.append (block ⟨2751,5184⟩ ⟨2063,3888⟩ ⟨132067,248832⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2751,5184⟩ ⟨132067,248832⟩ ⟨1128248,2125764⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2751,5184⟩ ⟨1128248,2125764⟩ ⟨334292,629856⟩ "HHIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2751,5184⟩ ⟨334292,629856⟩ ⟨37142,69984⟩ "HHOHHIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2751,5184⟩ ⟨37142,69984⟩ ⟨469547,884736⟩ "DDDDIDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2751,5184⟩ ⟨469547,884736⟩ ⟨44020,82944⟩ "IICOHHOHHH" (by decide +kernel)) (
    block ⟨2751,5184⟩ ⟨44020,82944⟩ ⟨2751,5184⟩ "HHOHHI" (by decide +kernel))))))))
-- row 4479 15552 DDDDDDDIICOHCOHHOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHICOHHII
private theorem c15552_4479 : Covers 4479 15552 := certified 4479 15552 3982 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨4479,15552⟩ ⟨3982,13824⟩ ⟨679593,2359296⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4479,15552⟩ ⟨679593,2359296⟩ ⟨2902877,10077696⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4479,15552⟩ ⟨2902877,10077696⟩ ⟨191135,663552⟩ "OHHIDIIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4479,15552⟩ ⟨191135,663552⟩ ⟨120953,419904⟩ "ICOHHOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4479,15552⟩ ⟨120953,419904⟩ ⟨35837,124416⟩ "IDIIIICOHH" (by decide +kernel)) (
    block ⟨4479,15552⟩ ⟨35837,124416⟩ ⟨4479,15552⟩ "OHHICOHHII" (by decide +kernel)))))))
-- row 9663 15552 OODDDDDDIICOHCOHHOOOHHIDIIIIDDDIIIIDIIICOHHHHOHHOHCOHHII
private theorem c15552_9663 : Covers 9663 15552 := certified 9663 15552 7247 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨9663,15552⟩ ⟨7247,11664⟩ ⟨463843,746496⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9663,15552⟩ ⟨463843,746496⟩ ⟨3962600,6377292⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9663,15552⟩ ⟨3962600,6377292⟩ ⟨1043644,1679616⟩ "HHIDIIIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9663,15552⟩ ⟨1043644,1679616⟩ ⟨732981,1179648⟩ "DIIIIDIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9663,15552⟩ ⟨732981,1179648⟩ ⟨19327,31104⟩ "OHHHHOHHOH" (by decide +kernel)) (
    block ⟨9663,15552⟩ ⟨19327,31104⟩ ⟨9663,15552⟩ "COHHII" (by decide +kernel)))))))
-- row 14847 15552 COHCOHOHHI
private theorem c15552_14847 : Covers 14847 15552 := certified 14847 15552 11731 12288 (by decide) (
    block ⟨14847,15552⟩ ⟨11731,12288⟩ ⟨14847,15552⟩ "COHCOHOHHI" (by decide +kernel))
private theorem c5184_4479 : Covers 4479 5184 := three 4479 5184 c15552_4479 c15552_9663 c15552_14847
theorem c1728_1023 : Covers 1023 1728 := three 1023 1728 c5184_1023 c5184_2751 c5184_4479
-- row 447 3888 OODDDDDDIIDIDIIIICOHHOHHHHOHCOHHII
private theorem c3888_447 : Covers 447 3888 := certified 447 3888 335 2916 (by decide) (
    CollatzOneOddWords.append (block ⟨447,3888⟩ ⟨335,2916⟩ ⟨21475,186624⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨447,3888⟩ ⟨21475,186624⟩ ⟨25450,221184⟩ "DIDIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨447,3888⟩ ⟨25450,221184⟩ ⟨4028,34992⟩ "HOHHHHOHCO" (by decide +kernel)) (
    block ⟨447,3888⟩ ⟨4028,34992⟩ ⟨447,3888⟩ "HHII" (by decide +kernel)))))
-- row 1743 3888 DDIICOHCOHHHCOHHII
private theorem c3888_1743 : Covers 1743 3888 := certified 1743 3888 1550 3456 (by decide) (
    CollatzOneOddWords.append (block ⟨1743,3888⟩ ⟨1550,3456⟩ ⟨13948,31104⟩ "DDIICOHCOH" (by decide +kernel)) (
    block ⟨1743,3888⟩ ⟨13948,31104⟩ ⟨1743,3888⟩ "HHCOHHII" (by decide +kernel)))
-- row 3039 11664 DDDIICOHOOOHOHOODDDDIDIDIIICOHHHHHHHOHHI
private theorem c11664_3039 : Covers 3039 11664 := certified 3039 11664 1801 6912 (by decide) (
    CollatzOneOddWords.append (block ⟨3039,11664⟩ ⟨1801,6912⟩ ⟨32417,124416⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3039,11664⟩ ⟨32417,124416⟩ ⟨656480,2519424⟩ "OHOHOODDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3039,11664⟩ ⟨656480,2519424⟩ ⟨778048,2985984⟩ "IDIDIIICOH" (by decide +kernel)) (
    block ⟨3039,11664⟩ ⟨778048,2985984⟩ ⟨3039,11664⟩ "HHHHHHOHHI" (by decide +kernel)))))
-- row 6927 11664 DDDDIDIIDDIICOHCOHOHOHCOHOHHHHIIII
private theorem c11664_6927 : Covers 6927 11664 := certified 6927 11664 3464 5832 (by decide) (
    CollatzOneOddWords.append (block ⟨6927,11664⟩ ⟨3464,5832⟩ ⟨131372,221184⟩ "DDDDIDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6927,11664⟩ ⟨131372,221184⟩ ⟨221689,373248⟩ "IICOHCOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6927,11664⟩ ⟨221689,373248⟩ ⟨35072,59049⟩ "OHCOHOHHHH" (by decide +kernel)) (
    block ⟨6927,11664⟩ ⟨35072,59049⟩ ⟨6927,11664⟩ "IIII" (by decide +kernel)))))
-- row 10815 11664 DDIICOHODDIICOHCOHOHOHHOHHIDIDIDDIICOHCOHCOHHHHIDIDDDIIIDIDDDIICOHOOOHOHOOHHICOHHHHIDIDIDIDIIIIDDIICOHCOHOHHHCOHHIDDIDIICOHOHCOHOHHHHIIIDDIDIDIICOHOHOHCOHOHHHHIIII
private theorem c11664_10815 : Covers 10815 11664 := certified 10815 11664 6410 6912 (by decide) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨6410,6912⟩ ⟨153836,165888⟩ "DDIICOHODD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨153836,165888⟩ ⟨259597,279936⟩ "IICOHCOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨259597,279936⟩ ⟨64898,69984⟩ "OHHOHHIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨64898,69984⟩ ⟨778766,839808⟩ "IDDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨778766,839808⟩ ⟨97345,104976⟩ "HCOHHHHIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨97345,104976⟩ ⟨1230628,1327104⟩ "DDDIIIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨1230628,1327104⟩ ⟨4153369,4478976⟩ "DIICOHOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨4153369,4478976⟩ ⟨2628304,2834352⟩ "OHOOHHICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨2628304,2834352⟩ ⟨519169,559872⟩ "HHHIDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨519169,559872⟩ ⟨1093881,1179648⟩ "DIIIIDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨1093881,1179648⟩ ⟨1038333,1119744⟩ "OHCOHOHHHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨1038333,1119744⟩ ⟨615307,663552⟩ "OHHIDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨615307,663552⟩ ⟨1752184,1889568⟩ "COHOHCOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨1752184,1889568⟩ ⟨346106,373248⟩ "HHHIIIDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨346106,373248⟩ ⟨519158,559872⟩ "IDIICOHOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10815,11664⟩ ⟨519158,559872⟩ ⟨36503,39366⟩ "HCOHOHHHHI" (by decide +kernel)) (
    block ⟨10815,11664⟩ ⟨36503,39366⟩ ⟨10815,11664⟩ "III" (by decide +kernel))))))))))))))))))
private theorem c3888_3039 : Covers 3039 3888 := three 3039 3888 c11664_3039 c11664_6927 c11664_10815
theorem c1296_447 : Covers 447 1296 := three 447 1296 c3888_447 c3888_1743 c3888_3039
-- row 1375 3456 OOOHODDIIIII
private theorem c3456_1375 : Covers 1375 3456 := certified 1375 3456 1031 2592 (by decide) (
    CollatzOneOddWords.append (block ⟨1375,3456⟩ ⟨1031,2592⟩ ⟨3095,7776⟩ "OOOHODDIII" (by decide +kernel)) (
    block ⟨1375,3456⟩ ⟨3095,7776⟩ ⟨1375,3456⟩ "II" (by decide +kernel)))
-- row 3103 3456 DDDDDDDIICOHCOHHOOOOOOOOHHIDIIIIIIIIICOHHOOOOOOHHIDIIIIIIICOHHOOOOHHIDIIIII
private theorem c3456_3103 : Covers 3103 3456 := certified 3103 3456 1552 1728 (by decide) (
    CollatzOneOddWords.append (block ⟨3103,3456⟩ ⟨1552,1728⟩ ⟨264873,294912⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3103,3456⟩ ⟨264873,294912⟩ ⟨1131407,1259712⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3103,3456⟩ ⟨1131407,1259712⟩ ⟨848555,944784⟩ "OOOOHHIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3103,3456⟩ ⟨848555,944784⟩ ⟨111742,124416⟩ "IIIIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3103,3456⟩ ⟨111742,124416⟩ ⟨106069,118098⟩ "HOOOOOOHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3103,3456⟩ ⟨106069,118098⟩ ⟨55868,62208⟩ "DIIIIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3103,3456⟩ ⟨55868,62208⟩ ⟨23570,26244⟩ "HHOOOOHHID" (by decide +kernel)) (
    block ⟨3103,3456⟩ ⟨23570,26244⟩ ⟨3103,3456⟩ "IIIII" (by decide +kernel)))))))))
theorem c1728_1375 : Covers 1375 1728 := two 1375 1728 c3456_1375 c3456_3103
-- row 511 5184 OODDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHIDIICODDIDIIDIDIIDIICOHOHHHHHHOHHI
theorem c5184_511 : Covers 511 5184 := certified 511 5184 383 3888 (by decide) (
    CollatzOneOddWords.append (block ⟨511,5184⟩ ⟨383,3888⟩ ⟨24547,248832⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨511,5184⟩ ⟨24547,248832⟩ ⟨209708,2125764⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨511,5184⟩ ⟨209708,2125764⟩ ⟨62132,629856⟩ "HHIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨511,5184⟩ ⟨62132,629856⟩ ⟨10353,104976⟩ "HHOHHIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨511,5184⟩ ⟨10353,104976⟩ ⟨98162,995328⟩ "ODDIDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨511,5184⟩ ⟨98162,995328⟩ ⟨65440,663552⟩ "IIDIICOHOH" (by decide +kernel)) (
    block ⟨511,5184⟩ ⟨65440,663552⟩ ⟨511,5184⟩ "HHHHHOHHI" (by decide +kernel))))))))
-- row 1191 7776 ODDDDIICODDIDIICOHOHOOOHHOHHHHHHIII
theorem c7776_1191 : Covers 1191 7776 := certified 1191 7776 1059 6912 (by decide) (
    CollatzOneOddWords.append (block ⟨1191,7776⟩ ⟨1059,6912⟩ ⟨101692,663552⟩ "ODDDDIICOD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1191,7776⟩ ⟨101692,663552⟩ ⟨203383,1327104⟩ "DIDIICOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1191,7776⟩ ⟨203383,1327104⟩ ⟨16088,104976⟩ "OOOHHOHHHH" (by decide +kernel)) (
    block ⟨1191,7776⟩ ⟨16088,104976⟩ ⟨1191,7776⟩ "HHIII" (by decide +kernel)))))
-- row 123 864 DDDDDDDDIDIDIIICOHHHHHHHOHHI
theorem c864_123 : Covers 123 864 := certified 123 864 104 729 (by decide) (
    CollatzOneOddWords.append (block ⟨123,864⟩ ⟨104,729⟩ ⟨35498,248832⟩ "DDDDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨123,864⟩ ⟨35498,248832⟩ ⟨7888,55296⟩ "IDIIICOHHH" (by decide +kernel)) (
    block ⟨123,864⟩ ⟨7888,55296⟩ ⟨123,864⟩ "HHHHOHHI" (by decide +kernel))))
end CollatzOneOddTable

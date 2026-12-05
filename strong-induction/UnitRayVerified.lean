import UnitRayData.Part00
import UnitRayData.Part01
import UnitRayData.Part02
import UnitRayData.Part03
import UnitRayData.Part04
import UnitRayData.Part05
import UnitRayData.Part06
import UnitRayData.Part07

namespace UnitRayCertificate
open UnitRay
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem oktree57 : every test tree57=true := by
  change (test ⟨1437583819805294535558959853,1013949215390813606330887280001024⟩ && (every test tree28 && every test tree86))=true
  rw [oktree28,oktree86]; decide +kernel
private theorem oktree173 : every test tree173=true := by
  change (test ⟨3984285593193354003196022011,2810175793198952558509998823440384⟩ && (every test tree144 && every test tree202))=true
  rw [oktree144,oktree202]; decide +kernel
private theorem oktree115 : every test tree115=true := by
  change (test ⟨2692429504308407141129172179,1899010510398158450631602331451392⟩ && (every test tree57 && every test tree173))=true
  rw [oktree57,oktree173]; decide +kernel
private theorem oktree288 : every test tree288=true := by
  change (test ⟨6140616824051131150912978936,4331068230585369837979786096410624⟩ && (every test tree259 && every test tree317))=true
  rw [oktree259,oktree317]; decide +kernel
private theorem oktree404 : every test tree404=true := by
  change (test ⟨8509406828431508989247754042,6001810995826278560020866627796992⟩ && (every test tree375 && every test tree433))=true
  rw [oktree375,oktree433]; decide +kernel
private theorem oktree346 : every test tree346=true := by
  change (test ⟨7277768087764303586267234280,5133117902915993882050116855005184⟩ && (every test tree288 && every test tree404))=true
  rw [oktree288,oktree404]; decide +kernel
private theorem oktree230 : every test tree230=true := by
  change (test ⟨5111409137085491681987412806,3605152765834003933620932551114752⟩ && (every test tree115 && every test tree346))=true
  rw [oktree115,oktree346]; decide +kernel
private theorem oktree519 : every test tree519=true := by
  change (test ⟨10624761581848944008522725362,7493802115197206822693330195841024⟩ && (every test tree490 && every test tree548))=true
  rw [oktree490,oktree548]; decide +kernel
private theorem oktree635 : every test tree635=true := by
  change (test ⟨12764110242647263483871631102,9002716493739417840031299941695488⟩ && (every test tree606 && every test tree664))=true
  rw [oktree606,oktree664]; decide +kernel
private theorem oktree577 : every test tree577=true := by
  change (test ⟨11657577251909569294311358462,8222262344001913051789750167404544⟩ && (every test tree519 && every test tree635))=true
  rw [oktree519,oktree635]; decide +kernel
private theorem oktree750 : every test tree750=true := by
  change (test ⟨15127834361656015980884896081,10669886214802272995592651782750208⟩ && (every test tree721 && every test tree779))=true
  rw [oktree721,oktree779]; decide +kernel
private theorem oktree865 : every test tree865=true := by
  change (test ⟨17486365877864353941467037694,12333393516002869577684625251106816⟩ && (every test tree836 && every test tree894))=true
  rw [oktree836,oktree894]; decide +kernel
private theorem oktree807 : every test tree807=true := by
  change (test ⟨16154577025850442846775033097,11394063062388950703789613988708352⟩ && (every test tree750 && every test tree865))=true
  rw [oktree750,oktree865]; decide +kernel
private theorem oktree692 : every test tree692=true := by
  change (test ⟨14166348775798592011363633811,9991736153596275763591106927788032⟩ && (every test tree577 && every test tree807))=true
  rw [oktree577,oktree807]; decide +kernel
private theorem oktree461 : every test tree461=true := by
  change (test ⟨9573082681985447612903723294,6752037370304563380023474956271616⟩ && (every test tree230 && every test tree692))=true
  rw [oktree230,oktree692]; decide +kernel
private theorem oktree980 : every test tree980=true := by
  change (test ⟨19898959048584030479610920479,14035031304914384611683530170171392⟩ && (every test tree951 && every test tree1009))=true
  rw [oktree951,oktree1009]; decide +kernel
private theorem oktree1096 : every test tree1096=true := by
  change (test ⟨21833304263292910758801702886,15399353708747981646150350565015552⟩ && (every test tree1067 && every test tree1125))=true
  rw [oktree1067,oktree1125]; decide +kernel
private theorem oktree1038 : every test tree1038=true := by
  change (test ⟨21007332737671147377312970141,14816783726531035272068266529390592⟩ && (every test tree980 && every test tree1096))=true
  rw [oktree980,oktree1096]; decide +kernel
private theorem oktree1211 : every test tree1211=true := by
  change (test ⟨24231865538775664270162549621,17091094593583426055684420983062528⟩ && (every test tree1182 && every test tree1240))=true
  rw [oktree1182,oktree1240]; decide +kernel
private theorem oktree1326 : every test tree1326=true := by
  change (test ⟨26893927754055139521573148587,18968686604092929769942492058222592⟩ && (every test tree1297 && every test tree1355))=true
  rw [oktree1297,oktree1355]; decide +kernel
private theorem oktree1268 : every test tree1268=true := by
  change (test ⟨25528220485294526967743262177,18005432987478835680062599883390976⟩ && (every test tree1211 && every test tree1326))=true
  rw [oktree1211,oktree1326]; decide +kernel
private theorem oktree1153 : every test tree1153=true := by
  change (test ⟨23001341116884712568943357729,16223187446253017701294196480016384⟩ && (every test tree1038 && every test tree1268))=true
  rw [oktree1038,oktree1268]; decide +kernel
private theorem oktree1441 : every test tree1441=true := by
  change (test ⟨29111072351057214345068937177,20532471611663975528200467420020736⟩ && (every test tree1412 && every test tree1470))=true
  rw [oktree1412,oktree1470]; decide +kernel
private theorem oktree1557 : every test tree1557=true := by
  change (test ⟨31874284745546832025568176103,22481406345591620468079990587523072⟩ && (every test tree1528 && every test tree1586))=true
  rw [oktree1528,oktree1586]; decide +kernel
private theorem oktree1499 : every test tree1499=true := by
  change (test ⟨30668454822512950091924476840,21630916595004023601725595306688512⟩ && (every test tree1441 && every test tree1557))=true
  rw [oktree1441,oktree1557]; decide +kernel
private theorem oktree1672 : every test tree1672=true := by
  change (test ⟨34502011675327068853415036468,24334781169379526551941294720024576⟩ && (every test tree1643 && every test tree1701))=true
  rw [oktree1643,oktree1701]; decide +kernel
private theorem oktree1787 : every test tree1787=true := by
  change (test ⟨36843700944306786905477873628,25986409383512219027878716578463744⟩ && (every test tree1758 && every test tree1816))=true
  rw [oktree1758,oktree1816]; decide +kernel
private theorem oktree1729 : every test tree1729=true := by
  change (test ⟨35858570338740186028764198106,25291582138790573026589989410963456⟩ && (every test tree1672 && every test tree1787))=true
  rw [oktree1672,oktree1787]; decide +kernel
private theorem oktree1614 : every test tree1614=true := by
  change (test ⟨33579493394485551434343428291,23684115327043024032215957162164224⟩ && (every test tree1499 && every test tree1729))=true
  rw [oktree1499,oktree1729]; decide +kernel
private theorem oktree1383 : every test tree1383=true := by
  change (test ⟨28332697551597184022727267633,19983472307192551527182213855576064⟩ && (every test tree1153 && every test tree1614))=true
  rw [oktree1153,oktree1614]; decide +kernel
private theorem oktree922 : every test tree922=true := by
  change (test ⟨18888465034398122681818178412,13322314871461701018121475903717376⟩ && (every test tree461 && every test tree1383))=true
  rw [oktree461,oktree1383]; decide +kernel
private theorem oktree1902 : every test tree1902=true := by
  change (test ⟨39797918097168060959221840961,28070062609828769223367060340342784⟩ && (every test tree1873 && every test tree1931))=true
  rw [oktree1873,oktree1931]; decide +kernel
private theorem oktree2018 : every test tree2018=true := by
  change (test ⟨42499046327395776034090901448,29975208460788827290773320783364096⟩ && (every test tree1989 && every test tree2047))=true
  rw [oktree1989,oktree2047]; decide +kernel
private theorem oktree1960 : every test tree1960=true := by
  change (test ⟨40891273096683933455899302465,28841222126672031468967460408918016⟩ && (every test tree1902 && every test tree2018))=true
  rw [oktree1902,oktree2018]; decide +kernel
private theorem oktree2133 : every test tree2133=true := by
  change (test ⟨45383503084968047942654688212,32009658644406818986777955348250624⟩ && (every test tree2104 && every test tree2162))=true
  rw [oktree2104,oktree2162]; decide +kernel
private theorem oktree2249 : every test tree2249=true := by
  change (test ⟨47811427118320248038352264136,33722109518387430702119985881284608⟩ && (every test tree2220 && every test tree2278))=true
  rw [oktree2220,oktree2278]; decide +kernel
private theorem oktree2191 : every test tree2191=true := by
  change (test ⟨46002682233769425137886715332,32446374892506035402588392960032768⟩ && (every test tree2133 && every test tree2249))=true
  rw [oktree2133,oktree2249]; decide +kernel
private theorem oktree2075 : every test tree2075=true := by
  change (test ⟨43078872068934514258066754876,30384168166370535210105637303222272⟩ && (every test tree1960 && every test tree2191))=true
  rw [oktree1960,oktree2191]; decide +kernel
private theorem oktree2364 : every test tree2364=true := by
  change (test ⟨50369240091728327151515142481,35526172990564536048323935743246336⟩ && (every test tree2335 && every test tree2393))=true
  rw [oktree2335,oktree2393]; decide +kernel
private theorem oktree2480 : every test tree2480=true := by
  change (test ⟨53787855508110279043146297126,37937373208185859539884984116445184⟩ && (every test tree2451 && every test tree2509))=true
  rw [oktree2451,oktree2509]; decide +kernel
private theorem oktree2422 : every test tree2422=true := by
  change (test ⟨51056440970589053935486524405,36010865974957671360125199766781952⟩ && (every test tree2364 && every test tree2480))=true
  rw [oktree2364,oktree2480]; decide +kernel
private theorem oktree2595 : every test tree2595=true := by
  change (test ⟨56019553967123059672834587043,39511423270749427392182044078374912⟩ && (every test tree2566 && every test tree2624))=true
  rw [oktree2566,oktree2624]; decide +kernel
private theorem oktree2710 : every test tree2710=true := by
  change (test ⟨58222144702114428690137874314,41064943223327951056400934840041472⟩ && (every test tree2681 && every test tree2739))=true
  rw [oktree2681,oktree2739]; decide +kernel
private theorem oktree2652 : every test tree2652=true := by
  change (test ⟨57438496091912685677422339782,40512224221827380280140849737629696⟩ && (every test tree2595 && every test tree2710))=true
  rw [oktree2595,oktree2710]; decide +kernel
private theorem oktree2537 : every test tree2537=true := by
  change (test ⟨54521697462245244607865736592,38454962835562708625289947211890688⟩ && (every test tree2422 && every test tree2652))=true
  rw [oktree2422,oktree2652]; decide +kernel
private theorem oktree2306 : every test tree2306=true := by
  change (test ⟨48463731077551328540325099236,34182189187166852111368841966125056⟩ && (every test tree2075 && every test tree2537))=true
  rw [oktree2075,oktree2537]; decide +kernel
private theorem oktree2825 : every test tree2825=true := by
  change (test ⟨61336909645025900183848953701,43261833190008047203451190613377024⟩ && (every test tree2796 && every test tree2854))=true
  rw [oktree2796,oktree2854]; decide +kernel
private theorem oktree2941 : every test tree2941=true := by
  change (test ⟨64618308103401771387100132256,45576252249555802815158455954833408⟩ && (every test tree2912 && every test tree2970))=true
  rw [oktree2912,oktree2970]; decide +kernel
private theorem oktree2883 : every test tree2883=true := by
  change (test ⟨63748569491093664051136352148,44962812691183240936159981175046144⟩ && (every test tree2825 && every test tree2941))=true
  rw [oktree2825,oktree2941]; decide +kernel
private theorem oktree3056 : every test tree3056=true := by
  change (test ⟨68075254627452071913982032313,48014487966610228480166933022375936⟩ && (every test tree3027 && every test tree3085))=true
  rw [oktree3027,oktree3085]; decide +kernel
private theorem oktree3171 : every test tree3171=true := by
  change (test ⟨70751854394965441705283272814,49902333528584478619319218382831616⟩ && (every test tree3142 && every test tree3200))=true
  rw [oktree3142,oktree3200]; decide +kernel
private theorem oktree3113 : every test tree3113=true := by
  change (test ⟨68075254627452071913982032532,48014487966610228480166933022375936⟩ && (every test tree3056 && every test tree3171))=true
  rw [oktree3056,oktree3171]; decide +kernel
private theorem oktree2998 : every test tree2998=true := by
  change (test ⟨65499912789878732276405108650,46198061126243944938451051695046656⟩ && (every test tree2883 && every test tree3113))=true
  rw [oktree2883,oktree3113]; decide +kernel
private theorem oktree3286 : every test tree3286=true := by
  change (test ⟨72695596616326992810487648845,51273283780750278167053262949187584⟩ && (every test tree3257 && every test tree3315))=true
  rw [oktree3257,oktree3315]; decide +kernel
private theorem oktree3402 : every test tree3402=true := by
  change (test ⟨76584661455883580903229786380,54016298962436507040187799650172928⟩ && (every test tree3373 && every test tree3431))=true
  rw [oktree3373,oktree3431]; decide +kernel
private theorem oktree3344 : every test tree3344=true := by
  change (test ⟨75553860137592490727272713653,53289259485846804072485903614869504⟩ && (every test tree3286 && every test tree3402))=true
  rw [oktree3286,oktree3402]; decide +kernel
private theorem oktree3517 : every test tree3517=true := by
  change (test ⟨79595836194336121918443681934,56140125219657538446734120680685568⟩ && (every test tree3488 && every test tree3546))=true
  rw [oktree3488,oktree3546]; decide +kernel
private theorem oktree3632 : every test tree3632=true := by
  change (test ⟨81782546193367866911798605012,57682444253344062937934920817836032⟩ && (every test tree3603 && every test tree3661))=true
  rw [oktree3603,oktree3661]; decide +kernel
private theorem oktree3574 : every test tree3574=true := by
  change (test ⟨80681783262165418564719445766,56906059812278789309827476174667776⟩ && (every test tree3517 && every test tree3632))=true
  rw [oktree3517,oktree3632]; decide +kernel
private theorem oktree3459 : every test tree3459=true := by
  change (test ⟨76584661455883580903229786618,54016298962436507040187799650172928⟩ && (every test tree3344 && every test tree3574))=true
  rw [oktree3344,oktree3574]; decide +kernel
private theorem oktree3228 : every test tree3228=true := by
  change (test ⟨71717140677480372057528396220,50583164277581146053179978821926912⟩ && (every test tree2998 && every test tree3459))=true
  rw [oktree2998,oktree3459]; decide +kernel
private theorem oktree2767 : every test tree2767=true := by
  change (test ⟨60511337446624063923539584290,42679544859209091982370607131000832⟩ && (every test tree2306 && every test tree3228))=true
  rw [oktree2306,oktree3228]; decide +kernel
private theorem oktree1844 : every test tree1844=true := by
  change (test ⟨38292330727941790451614893202,27008149481218253520093899825086464⟩ && (every test tree922 && every test tree2767))=true
  rw [oktree922,oktree2767]; decide +kernel
private theorem oktree3747 : every test tree3747=true := by
  change (test ⟨86157744137869028516133509667,60768336332741070420211274606444544⟩ && (every test tree3718 && every test tree3776))=true
  rw [oktree3718,oktree3776]; decide +kernel
private theorem oktree3863 : every test tree3863=true := by
  change (test ⟨89545315718628137158249142163,63157640872114730752575885765771264⟩ && (every test tree3834 && every test tree3892))=true
  rw [oktree3834,oktree3892]; decide +kernel
private theorem oktree3805 : every test tree3805=true := by
  change (test ⟨86157744137869028516133509852,60768336332741070420211274606444544⟩ && (every test tree3747 && every test tree3863))=true
  rw [oktree3747,oktree3863]; decide +kernel
private theorem oktree3978 : every test tree3978=true := by
  change (test ⟨92005364467538850275773430612,64892749785012070805176785920065536⟩ && (every test tree3949 && every test tree4007))=true
  rw [oktree3949,oktree4007]; decide +kernel
private theorem oktree4094 : every test tree4094=true := by
  change (test ⟨95622854236640496076704528294,67444219036774861404239971762569216⟩ && (every test tree4065 && every test tree4123))=true
  rw [oktree4065,oktree4123]; decide +kernel
private theorem oktree4036 : every test tree4036=true := by
  change (test ⟨94335805859953922273711030438,66536444704779304825758957843775488⟩ && (every test tree3978 && every test tree4094))=true
  rw [oktree3978,oktree4094]; decide +kernel
private theorem oktree3920 : every test tree3920=true := by
  change (test ⟨90767006169936095885309376472,64019317288813637973555910696501248⟩ && (every test tree3805 && every test tree4036))=true
  rw [oktree3805,oktree4036]; decide +kernel
private theorem oktree4209 : every test tree4209=true := by
  change (test ⟨98249869184818098414607663018,69297091689365917407676577542569984⟩ && (every test tree4180 && every test tree4238))=true
  rw [oktree4180,oktree4238]; decide +kernel
private theorem oktree4325 : every test tree4325=true := by
  change (test ⟨102112881941178107870973048550,72021731949915342720250399533563904⟩ && (every test tree4296 && every test tree4354))=true
  rw [oktree4296,oktree4354]; decide +kernel
private theorem oktree4267 : every test tree4267=true := by
  change (test ⟨100738480183456654303030284963,71052345981129072096647871486492672⟩ && (every test tree4209 && every test tree4325))=true
  rw [oktree4209,oktree4325]; decide +kernel
private theorem oktree4440 : every test tree4440=true := by
  change (test ⟨106349621984460183597646911356,75009967615563366064845599305039872⟩ && (every test tree4411 && every test tree4469))=true
  rw [oktree4411,oktree4469]; decide +kernel
private theorem oktree4555 : every test tree4555=true := by
  change (test ⟨109043394924490489215731473242,76909925671125417250579894423781376⟩ && (every test tree4526 && every test tree4584))=true
  rw [oktree4526,oktree4584]; decide +kernel
private theorem oktree4497 : every test tree4497=true := by
  change (test ⟨107575711016220558086292594326,75874746416371719079769968232890368⟩ && (every test tree4440 && every test tree4555))=true
  rw [oktree4440,oktree4555]; decide +kernel
private theorem oktree4382 : every test tree4382=true := by
  change (test ⟨103506035025981206560245109780,73004343508138579655823884160073728⟩ && (every test tree4267 && every test tree4497))=true
  rw [oktree4267,oktree4497]; decide +kernel
private theorem oktree4151 : every test tree4151=true := by
  change (test ⟨96927462155102657080650198444,68364378374333704222737683932250112⟩ && (every test tree3920 && every test tree4382))=true
  rw [oktree3920,oktree4382]; decide +kernel
private theorem oktree4670 : every test tree4670=true := by
  change (test ⟨113330790206388736090909070564,79933889228770206108728855422304256⟩ && (every test tree4641 && every test tree4699))=true
  rw [oktree4641,oktree4699]; decide +kernel
private theorem oktree4786 : every test tree4786=true := by
  change (test ⟨116444289404228857380275748704,82129886446655902112801869680082944⟩ && (every test tree4757 && every test tree4815))=true
  rw [oktree4757,oktree4815]; decide +kernel
private theorem oktree4728 : every test tree4728=true := by
  change (test ⟨114876992183825371354844679616,81024448443654760560281699475259392⟩ && (every test tree4670 && every test tree4786))=true
  rw [oktree4670,oktree4786]; decide +kernel
private theorem oktree4901 : every test tree4901=true := by
  change (test ⟨121022674893248127847079168645,85359089718418183964741214262001664⟩ && (every test tree4872 && every test tree4930))=true
  rw [oktree4872,oktree4930]; decide +kernel
private theorem oktree5016 : every test tree5016=true := by
  change (test ⟨125781074479938563031614707237,88715259606372406434345277125033984⟩ && (every test tree4987 && every test tree5045))=true
  rw [oktree4987,oktree5045]; decide +kernel
private theorem oktree4958 : every test tree4958=true := by
  change (test ⟨122673819290051800367697907456,86523666380016094406902381226754048⟩ && (every test tree4901 && every test tree5016))=true
  rw [oktree4901,oktree5016]; decide +kernel
private theorem oktree4843 : every test tree4843=true := by
  change (test ⟨119643324732517706547352775278,84386213567508786822951299218169856⟩ && (every test tree4728 && every test tree4958))=true
  rw [oktree4728,oktree4958]; decide +kernel
private theorem oktree5131 : every test tree5131=true := by
  change (test ⟨129236616206803542774200264552,91152504499111605630316911909666816⟩ && (every test tree5102 && every test tree5160))=true
  rw [oktree5102,oktree5160]; decide +kernel
private theorem oktree5247 : every test tree5247=true := by
  change (test ⟨134317973577942205737373713229,94736461308172096128863828648656896⟩ && (every test tree5218 && every test tree5276))=true
  rw [oktree5218,oktree5276]; decide +kernel
private theorem oktree5189 : every test tree5189=true := by
  change (test ⟨129236616206803542774200265234,91152504499111605630316911909666816⟩ && (every test tree5131 && every test tree5247))=true
  rw [oktree5131,oktree5247]; decide +kernel
private theorem oktree5362 : every test tree5362=true := by
  change (test ⟨136150509254904143827964064945,96028975933220456960333866044751872⟩ && (every test tree5333 && every test tree5391))=true
  rw [oktree5333,oktree5391]; decide +kernel
private theorem oktree5477 : every test tree5477=true := by
  change (test ⟨143434281354960744115056792346,101166328555162292106359957643853824⟩ && (every test tree5448 && every test tree5506))=true
  rw [oktree5448,oktree5506]; decide +kernel
private theorem oktree5419 : every test tree5419=true := by
  change (test ⟨138008046701308275413660146612,97339124677518106207765178880098304⟩ && (every test tree5362 && every test tree5477))=true
  rw [oktree5362,oktree5477]; decide +kernel
private theorem oktree5304 : every test tree5304=true := by
  change (test ⟨136150509254904143827964064680,96028975933220456960333866044751872⟩ && (every test tree5189 && every test tree5419))=true
  rw [oktree5189,oktree5419]; decide +kernel
private theorem oktree5073 : every test tree5073=true := by
  change (test ⟨127497138982187328102272704376,89925625382366481872319962350092288⟩ && (every test tree4843 && every test tree5304))=true
  rw [oktree4843,oktree5304]; decide +kernel
private theorem oktree4612 : every test tree4612=true := by
  change (test ⟨110531102832920360716433620962,77959228150536657083636149735391232⟩ && (every test tree4151 && every test tree5073))=true
  rw [oktree4151,oktree5073]; decide +kernel
private theorem oktree5592 : every test tree5592=true := by
  change (test ⟨145391193232653985620975297664,102546567561500556334106525898375168⟩ && (every test tree5563 && every test tree5621))=true
  rw [oktree5563,oktree5621]; decide +kernel
private theorem oktree5708 : every test tree5708=true := by
  change (test ⟨151107720275184981454545427380,106578518971693608144971807229739008⟩ && (every test tree5679 && every test tree5737))=true
  rw [oktree5679,oktree5737]; decide +kernel
private theorem oktree5650 : every test tree5650=true := by
  change (test ⟨147374803777227147621911494506,103945637534048876111514866313854976⟩ && (every test tree5592 && every test tree5708))=true
  rw [oktree5592,oktree5708]; decide +kernel
private theorem oktree5823 : every test tree5823=true := by
  change (test ⟨153169322911767161806459572908,108032597924873014080375599300345856⟩ && (every test tree5794 && every test tree5852))=true
  rw [oktree5794,oktree5852]; decide +kernel
private theorem oktree5938 : every test tree5938=true := by
  change (test ⟨161363566524330837129438891386,113812119624557578619654952349335552⟩ && (every test tree5909 && every test tree5967))=true
  rw [oktree5909,oktree5967]; decide +kernel
private theorem oktree5880 : every test tree5880=true := by
  change (test ⟨155259052538971809840367664966,109506515262207869483735826240110592⟩ && (every test tree5823 && every test tree5938))=true
  rw [oktree5823,oktree5938]; decide +kernel
private theorem oktree5765 : every test tree5765=true := by
  change (test ⟨153169322911767161806459572757,108032597924873014080375599300345856⟩ && (every test tree5650 && every test tree5880))=true
  rw [oktree5650,oktree5880]; decide +kernel
private theorem oktree6053 : every test tree6053=true := by
  change (test ⟨163565092386735733823597209882,115364888506688125875869841635672064⟩ && (every test tree6024 && every test tree6082))=true
  rw [oktree6024,oktree6082]; decide +kernel
private theorem oktree6169 : every test tree6169=true := by
  change (test ⟨169996185309583104136363606276,119900833843155309163093283133456384⟩ && (every test tree6140 && every test tree6198))=true
  rw [oktree6140,oktree6198]; decide +kernel
private theorem oktree6111 : every test tree6111=true := by
  change (test ⟨168058661901369179018503761136,118534269812248282176546132235124736⟩ && (every test tree6053 && every test tree6169))=true
  rw [oktree6053,oktree6169]; decide +kernel
private theorem oktree6284 : every test tree6284=true := by
  change (test ⟨179090631437256274316498284210,126315281744229461505151771531542528⟩ && (every test tree6255 && every test tree6313))=true
  rw [oktree6255,oktree6313]; decide +kernel
private theorem oktree6399 : every test tree6399=true := by
  change (test ⟨181534012339872191770618753458,128038634577627275947111821393002496⟩ && (every test tree6370 && every test tree6428))=true
  rw [oktree6370,oktree6428]; decide +kernel
private theorem oktree6341 : every test tree6341=true := by
  change (test ⟨181534012339872191770618752886,128038634577627275947111821393002496⟩ && (every test tree6284 && every test tree6399))=true
  rw [oktree6284,oktree6399]; decide +kernel
private theorem oktree6226 : every test tree6226=true := by
  change (test ⟨172315488275738057032267019476,121536672665482140840422549212889088⟩ && (every test tree6111 && every test tree6341))=true
  rw [oktree6111,oktree6341]; decide +kernel
private theorem oktree5995 : every test tree5995=true := by
  change (test ⟨161363566524330837129438891508,113812119624557578619654952349335552⟩ && (every test tree5765 && every test tree6226))=true
  rw [oktree5765,oktree6226]; decide +kernel
private theorem oktree6514 : every test tree6514=true := by
  change (test ⟨191245708473280992153409056534,134888438073549722808479943525138432⟩ && (every test tree6485 && every test tree6543))=true
  rw [oktree6485,oktree6543]; decide +kernel
private theorem oktree6630 : every test tree6630=true := by
  change (test ⟨193854924310205314161300397178,136728756748667408445475367864500224⟩ && (every test tree6601 && every test tree6659))=true
  rw [oktree6601,oktree6659]; decide +kernel
private theorem oktree6572 : every test tree6572=true := by
  change (test ⟨193854924310205314161300396806,136728756748667408445475367864500224⟩ && (every test tree6514 && every test tree6630))=true
  rw [oktree6514,oktree6630]; decide +kernel
private theorem oktree6745 : every test tree6745=true := by
  change (test ⟨204225763882356215741946097044,144043463899830685440500799067127808⟩ && (every test tree6716 && every test tree6774))=true
  rw [oktree6716,oktree6774]; decide +kernel
private theorem oktree6860 : every test tree6860=true := by
  change (test ⟨212255563184896325115849818360,149707000585753435857957655148494848⟩ && (every test tree6831 && every test tree6889))=true
  rw [oktree6831,oktree6889]; decide +kernel
private theorem oktree6802 : every test tree6802=true := by
  change (test ⟨204225763882356215741946097640,144043463899830685440500799067127808⟩ && (every test tree6745 && every test tree6860))=true
  rw [oktree6745,oktree6860]; decide +kernel
private theorem oktree6687 : every test tree6687=true := by
  change (test ⟨201476960366913308606060569844,142104691962258144193295742972985344⟩ && (every test tree6572 && every test tree6802))=true
  rw [oktree6572,oktree6802]; decide +kernel
private theorem oktree6975 : every test tree6975=true := by
  change (test ⟨215151422032441116172585190022,151749492832743438159539936465780736⟩ && (every test tree6946 && every test tree7004))=true
  rw [oktree6946,oktree7004]; decide +kernel
private theorem oktree7091 : every test tree7091=true := by
  change (test ⟨226661580412777472181818141028,159867778457540412217457710844608512⟩ && (every test tree7062 && every test tree7120))=true
  rw [oktree7062,oktree7120]; decide +kernel
private theorem oktree7033 : every test tree7033=true := by
  change (test ⟨218086789848980978431462946826,153819851342250834501159788847562752⟩ && (every test tree6975 && every test tree7091))=true
  rw [oktree6975,oktree7091]; decide +kernel
private theorem oktree7206 : every test tree7206=true := by
  change (test ⟨229753984367650742709689359604,162048896887309521120563398950518784⟩ && (every test tree7177 && every test tree7235))=true
  rw [oktree7177,oktree7235]; decide +kernel
private theorem oktree7321 : every test tree7321=true := by
  change (test ⟨242045349786496255694158337200,170718179436836367929482428524003328⟩ && (every test tree7292 && every test tree7350))=true
  rw [oktree7292,oktree7350]; decide +kernel
private theorem oktree7263 : every test tree7263=true := by
  change (test ⟨238787508583008365755331045724,168420375658972615340202362042056704⟩ && (every test tree7206 && every test tree7321))=true
  rw [oktree7206,oktree7321]; decide +kernel
private theorem oktree7148 : every test tree7148=true := by
  change (test ⟨229753984367650742709689359136,162048896887309521120563398950518784⟩ && (every test tree7033 && every test tree7263))=true
  rw [oktree7033,oktree7263]; decide +kernel
private theorem oktree6917 : every test tree6917=true := by
  change (test ⟨215151422032441116172585188592,151749492832743438159539936465780736⟩ && (every test tree6687 && every test tree7148))=true
  rw [oktree6687,oktree7148]; decide +kernel
private theorem oktree6456 : every test tree6456=true := by
  change (test ⟨186521236030553108708981735392,131556197504030608828636002678472704⟩ && (every test tree5995 && every test tree6917))=true
  rw [oktree5995,oktree6917]; decide +kernel
private theorem oktree5534 : every test tree5534=true := by
  change (test ⟨143434281354960744115056792466,101166328555162292106359957643853824⟩ && (every test tree4612 && every test tree6456))=true
  rw [oktree4612,oktree6456]; decide +kernel
private theorem oktree3689 : every test tree3689=true := by
  change (test ⟨84998092654791552068181802874,59950416921577654581546641566728192⟩ && (every test tree1844 && every test tree5534))=true
  rw [oktree1844,oktree5534]; decide +kernel
theorem certified : every (check bank origin) bank=true := oktree3689
theorem target_mem : has bank origin=true := by decide +kernel
end UnitRayCertificate

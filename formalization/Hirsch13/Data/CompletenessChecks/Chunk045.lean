import Hirsch13.Certificates.FiveCases
import Hirsch13.Data.Facets

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace Hirsch13.Data
open Hirsch13.Certificates

def prefix071113TablePart0 : Array FiveWitness := #[
  .crossing ![-112957659400, 7754174768008, 4722442036, -9451769942, 124194906553253651] (-138906209502347433) 0 2,
  .crossing ![-73586209672, 12656967723784, 3073388532, -9647413990, 207193015426695131] (-230809963652860737) 0 2,
  .crossing ![3770430526524, -893958485100, -157734327518, 197129857358, 137359777717675389] (-122234270489972499) 9 0,
  .crossing ![225750728484, 627050000112, -81115348, 18739182, 19151312668971043] (-20221420590865121) 0 2,
  .crossing ![32047569683263, -12626871249622, -70498949238, 121619136143, 1033338834019000119] (-993166926663113791) 9 0,
  .crossing ![51018841617703, -20321398459606, -56718401102, 125699881807, 1639182430446639531] (-1579092976861114747) 12 0
]

def prefix071113Table : Array FiveWitness :=
  prefix071113TablePart0

def prefix071113Witness (d e : Fin 18) : FiveWitness :=
  (prefix071113Table[(Nat.choose 4 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix071113Checked : ∀ d : Fin 18, (13 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![7, 11, 13, d, e] (prefix071113Witness d e) := by decide

def prefix071114TablePart0 : Array FiveWitness := #[
  .crossing ![2230484560040, -1571631165160, 1847688140, 8354712422, 60452738470589317] (-56296921324547071) 6 0,
  .crossing ![75299452535470, -29595900305498, 77099070514, 254448112558, 2429860419072528215] (-2333892216649614275) 12 0,
  .crossing ![61752733062461, -24244960888027, 55945551194, 216982087694, 1993424474145206026] (-1914256268639550931) 12 0
]

def prefix071114Table : Array FiveWitness :=
  prefix071114TablePart0

def prefix071114Witness (d e : Fin 18) : FiveWitness :=
  (prefix071114Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix071114Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![7, 11, 14, d, e] (prefix071114Witness d e) := by decide

def prefix071115TablePart0 : Array FiveWitness := #[
  .crossing ![30860982128399, -12132460816078, 22286012162, 105485037791, 995788858482503707] (-956517528265952083) 12 0
]

def prefix071115Table : Array FiveWitness :=
  prefix071115TablePart0

def prefix071115Witness (d e : Fin 18) : FiveWitness :=
  (prefix071115Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix071115Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![7, 11, 15, d, e] (prefix071115Witness d e) := by decide

def prefix071213TablePart0 : Array FiveWitness := #[
  .crossing ![-322343386374, 497209429207, -1041295426, -4877427730, -4169876218401722] (3239666937130117) 0 4,
  .crossing ![-41107594396, 61892318577, -97756779, -650660210, -558351500026352] (439772716469069) 0 4,
  .crossing ![207486836694, -111155046739, -4159139594, 7089234250, 6347568774812474] (-5755471069719505) 9 0,
  .covered 160,
  .covered 161,
  .crossing ![46408780980234, -31565356128538, 55511656194, 492295013636, 1268993268994065323] (-1200431911777048771) 15 0
]

def prefix071213Table : Array FiveWitness :=
  prefix071213TablePart0

def prefix071213Witness (d e : Fin 18) : FiveWitness :=
  (prefix071213Table[(Nat.choose 4 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix071213Checked : ∀ d : Fin 18, (13 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![7, 12, 13, d, e] (prefix071213Witness d e) := by decide

def prefix071214TablePart0 : Array FiveWitness := #[
  .crossing ![-196855639442, -2881337619080, 866981970, 13206116382, -55685785378678275] (60465221222472053) 2 0,
  .crossing ![10163126915262, -7233934085612, 28847096546, 110878441982, 272329146502410097] (-257175492649936859) 6 0,
  .crossing ![67269267222894, -47468876064824, 137361653538, 788349794878, 1811423265185417629] (-1707931727713959131) 6 0
]

def prefix071214Table : Array FiveWitness :=
  prefix071214TablePart0

def prefix071214Witness (d e : Fin 18) : FiveWitness :=
  (prefix071214Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix071214Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![7, 12, 14, d, e] (prefix071214Witness d e) := by decide

def prefix071215TablePart0 : Array FiveWitness := #[
  .covered 162
]

def prefix071215Table : Array FiveWitness :=
  prefix071215TablePart0

def prefix071215Witness (d e : Fin 18) : FiveWitness :=
  (prefix071215Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix071215Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![7, 12, 15, d, e] (prefix071215Witness d e) := by decide

def prefix071314TablePart0 : Array FiveWitness := #[
  .crossing ![463850181896, -1685238210280, 847557420, 8009154918, -10075678661635131] (13254664597963009) 3 0,
  .crossing ![7543850677434, -6495145529681, 27820099718, 108895733786, 182814973235623384] (-170802050019357353) 4 0,
  .crossing ![25311799625712, -21398051065726, 64520188542, 389341683122, 621120191333440517] (-579281548748656861) 5 0
]

def prefix071314Table : Array FiveWitness :=
  prefix071314TablePart0

def prefix071314Witness (d e : Fin 18) : FiveWitness :=
  (prefix071314Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix071314Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![7, 13, 14, d, e] (prefix071314Witness d e) := by decide

def prefix071315TablePart0 : Array FiveWitness := #[
  .crossing ![10986707280023, -6946133606542, 8829925418, 101329335399, 309358610674823935] (-293687196408646831) 12 0
]

def prefix071315Table : Array FiveWitness :=
  prefix071315TablePart0

def prefix071315Witness (d e : Fin 18) : FiveWitness :=
  (prefix071315Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix071315Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![7, 13, 15, d, e] (prefix071315Witness d e) := by decide

def prefix071415TablePart0 : Array FiveWitness := #[
  .crossing ![11285466107306, -3799268996440, 7932304310, 23099300330, 375102535193479471] (-361151728660924297) 11 0
]

def prefix071415Table : Array FiveWitness :=
  prefix071415TablePart0

def prefix071415Witness (d e : Fin 18) : FiveWitness :=
  (prefix071415Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix071415Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![7, 14, 15, d, e] (prefix071415Witness d e) := by decide

def prefix080910TablePart0 : Array FiveWitness := #[
  .crossing ![119017879552, -3399668770141, -21403582303, -5854920235, 122139135120249657] (-116762139548913650) 4 0,
  .crossing ![93407084516, -15597479814980, -9461324714, 18842884918, 569045678681561829] (-539504699615825659) 4 0,
  .crossing ![115952283812, -19077845584532, -11906289338, 22875492454, 695987847203644581] (-659873525347263787) 4 0,
  .crossing ![29185501204, -4775539287547, -3011828431, 5709955565, 174215615120127324] (-165177256527709205) 4 0,
  .crossing ![47475676804, -86676311778, -9258107876, -4636690316, 2261921818031443] (-2603141679731007) 4 0,
  .crossing ![1579278956492, -1499485738296, -308756283538, -156748069570, 24598439347219187] (-38659178374170945) 4 0,
  .crossing ![-3829918367550, -5812473161398, 5692580966, 14676536892, 264790719790046125] (-255961376954245929) 4 0,
  .crossing ![-4591563503582, -9331092531608, -7183262864, 14032419566, 403481180180966263] (-389166515381565197) 4 0,
  .crossing ![-3443385110066, -7018252340527, -5508638941, 10492497425, 303332704865084844] (-292565216867462465) 4 0,
  .crossing ![69451201622, 12362117838, -654842046, -406440716, -1413837221309873] (1400588323529597) 0 2,
  .crossing ![8244216861210, -2320955408474, -100193630342, -53959260024, -29884374271515115] (34291525339739763) 0 1,
  .crossing ![63869484772, -5096387959972, -3170980834, 6090752654, 185477402228739393] (-175806250110431279) 4 0,
  .crossing ![57544704361, -3852429334831, -2419086952, 4585732757, 140078487102454284] (-132762706716503537) 4 0,
  .crossing ![2754909114046, 704379683766, -6153970566, -6315790876, -63345597801865501] (63567347047223929) 0 3,
  .crossing ![3300204893175, -813409672681, -8353643998, -5544225351, -15288212302624025] (18686947279359312) 0 1,
  .crossing ![11564980573, -30905582098, -15959551, 30096986, 973112595766152] (-906411186068126) 4 0,
  .crossing ![1661229788009, 473257710546, 782178723, -1585585892, -39844228759957841] (40147338063533849) 0 3,
  .crossing ![111469628858208, -26387662455748, 16094522486, -36460002054, -547616570458253537] (677766450644786583) 0 1,
  .crossing ![831536814165, 237070812924, 408131479, -785456296, -19950312071117584] (20102661076160756) 0 3,
  .crossing ![27899688996593, -6602893168739, 4485154908, -8894555935, -137110576150049252] (169709254416317955) 0 1,
  .crossing ![388138805498, -194281456818, -28052431474, -14339421004, 1036721866970903] (-2030395308541467) 4 0
]

def prefix080910Table : Array FiveWitness :=
  prefix080910TablePart0

def prefix080910Witness (d e : Fin 18) : FiveWitness :=
  (prefix080910Table[(Nat.choose 7 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix080910Checked : ∀ d : Fin 18, (10 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 9, 10, d, e] (prefix080910Witness d e) := by decide

def prefix080911TablePart0 : Array FiveWitness := #[
  .crossing ![-6167095234726, -4585872320378, 4616707279, -9215753864, 252210737467515111] (-246307809666635569) 4 0,
  .crossing ![-7426390808774, -8265790479106, -11204761369, -15842445472, 403603778286449727] (-392176804639922417) 4 0,
  .crossing ![-3729850267996, -3669417649097, -2682154481, -7123109555, 185156565074274519] (-180176216806715260) 4 0,
  .crossing ![611203145962, 287343339801, -1478915448, 624263053, -18909870646658312] (18587967034225013) 0 4,
  .crossing ![4331680300614, -1798742467073, -33916186856, -2208693589, 5624643213198376] (-1868850942061469) 0 1,
  .crossing ![22487443808, -1523565196928, -940144832, 1872409558, 55401343791754407] (-52509771882993865) 4 0,
  .crossing ![32446361912, -1317151930136, -828306748, 1649714674, 47717290291423713] (-45211627853679759) 4 0,
  .crossing ![2939707255848, 1435233480504, -2650699892, 5289171942, -92771748666568053] (91377819367426747) 0 4,
  .crossing ![98830628732756, -39239939385332, -141560306274, 282265574434, 80231483832112059] (38375352109393339) 0 1,
  .crossing ![8412340520, 2630441863960, 1661363500, -3070012874, -96295440971620701] (91329792359655539) 0 4,
  .crossing ![3557812759720, 1823218824600, 4023928940, 10107087094, -115228917744971069] (113792014887914131) 0 4,
  .crossing ![119643232584724, -46824038160644, 67299986894, 467281773762, 78970540738058483] (77038728324994627) 0 1,
  .crossing ![1787577689640, 900820230360, 743950060, 4423394934, -57373905263806749] (56607758674878451) 0 4,
  .crossing ![60114469122896, -23648602025678, -9034249794, 212240140720, 42938278802316291] (33217512154270945) 0 1,
  .crossing ![264611516894, -178018674213, -26009060776, -12729222889, 2164604414702456] (-3181339237880769) 4 0
]

def prefix080911Table : Array FiveWitness :=
  prefix080911TablePart0

def prefix080911Witness (d e : Fin 18) : FiveWitness :=
  (prefix080911Table[(Nat.choose 6 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix080911Checked : ∀ d : Fin 18, (11 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 9, 11, d, e] (prefix080911Witness d e) := by decide

def prefix080912TablePart0 : Array FiveWitness := #[
  .crossing ![528748960742, -772646794902, 715323933, 8812495000, 20911597866306913] (-19387118733054271) 4 0,
  .crossing ![3223871430434, 113082628834, -236334380, 20535752548, -48504600582251199] (49397329306053407) 0 2,
  .crossing ![2173896086662, 1190344715166, -1221202158, 6181146548, -73355120699029657] (72016628210494693) 0 4,
  .crossing ![1802963866986, -1219049453278, 1089978818, 20308497948, 19658269295765929] (-16925574533133069) 4 0,
  .crossing ![1963453130074, 3913257669956, 3067061702, -5566301446, -169731702448334205] (163742566945830391) 0 4,
  .crossing ![2932213529762, 1855056128028, 4338741714, 14207450554, -107980296478431473] (105888028578714947) 0 4,
  .crossing ![13083923163798, -9168000823588, 18303434282, 161885481270, 154493966200157317] (-133863797982985359) 4 0,
  .crossing ![1634277869610, 959548181712, 633770802, 6168643006, -57489217341061361] (56408603388041159) 0 4,
  .crossing ![7716551288406, -4921509550404, -4902415830, 73563281302, 73240772175286789] (-62280794910527407) 4 0,
  .crossing ![158370220002, -21244316019, -2679315048, -2089939807, -1433404739552032] (1460034667351393) 0 1
]

def prefix080912Table : Array FiveWitness :=
  prefix080912TablePart0

def prefix080912Witness (d e : Fin 18) : FiveWitness :=
  (prefix080912Table[(Nat.choose 5 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix080912Checked : ∀ d : Fin 18, (12 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 9, 12, d, e] (prefix080912Witness d e) := by decide

def prefix080913TablePart0 : Array FiveWitness := #[
  .crossing ![-21984854152, 2147550846952, 1347567124, -2491650374, -78226182913778763] (74151439917820709) 0 4,
  .crossing ![724418844664, 856431492456, 2226858708, 10149777626, -41377590198222139] (39834908153378101) 0 4,
  .crossing ![24762933928956, -20666578835836, 43604806994, 397125333150, 411862512378555709] (-369893948628567603) 4 0,
  .crossing ![751215347400, 530530960344, 260806924, 4233280470, -29738581971743085] (28991746619160355) 0 4,
  .crossing ![12738159421201, -6806930464999, -5478381120, 89080991297, 73593760835558214] (-56328723848482927) 4 0,
  .crossing ![6675984792286, -323661401802, -26545317374, -51035084656, -78719706140406271] (84100491638582279) 0 1
]

def prefix080913Table : Array FiveWitness :=
  prefix080913TablePart0

def prefix080913Witness (d e : Fin 18) : FiveWitness :=
  (prefix080913Table[(Nat.choose 4 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix080913Checked : ∀ d : Fin 18, (13 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 9, 13, d, e] (prefix080913Witness d e) := by decide

def prefix080914TablePart0 : Array FiveWitness := #[
  .crossing ![234330915240, 68206052280, 114536380, -199496306, -5673875349597809] (5712898395690591) 0 3,
  .crossing ![15779101414162, -3790022306572, 2426197326, -3663533358, -75546268359605705] (94017905481673243) 0 1,
  .crossing ![7949269333706, -198702139236, -3403077118, -48668957058, -99706202648308839] (107503343560982621) 0 1
]

def prefix080914Table : Array FiveWitness :=
  prefix080914TablePart0

def prefix080914Witness (d e : Fin 18) : FiveWitness :=
  (prefix080914Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix080914Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 9, 14, d, e] (prefix080914Witness d e) := by decide

def prefix080915TablePart0 : Array FiveWitness := #[
  .crossing ![3924295857330, -71536724544, 2332102626, -22305115982, -50071293911207783] (54118226190312977) 0 1
]

def prefix080915Table : Array FiveWitness :=
  prefix080915TablePart0

def prefix080915Witness (d e : Fin 18) : FiveWitness :=
  (prefix080915Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix080915Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 9, 15, d, e] (prefix080915Witness d e) := by decide

def prefix081011TablePart0 : Array FiveWitness := #[
  .crossing ![-989064041390, -532467431260, 25501511552, -31908393016, 32098401934139811] (-33430231060346261) 4 0,
  .crossing ![-1200174582094, -816811407638, 30041141122, -39196816718, 45158939673148389] (-46517962704583273) 4 0,
  .crossing ![-376297536278, 1972964174024, 21218238332, -6050731180, -66928415296947453] (63145127575936855) 0 4,
  .crossing ![-148824217950, 7077191904860, 41723540616, 15231168432, -255533965688339677] (244553961251720147) 0 4,
  .crossing ![3436961897478, -1082795826374, -104142835782, 102671135130, -4842450010107797] (13888041997955845) 0 1,
  .crossing ![10836295444, -379723465060, -453180778, 739626038, 13744168937833485] (-13004793696161555) 4 0,
  .crossing ![-1123115002, 208506470620, 123211096, -247772240, -7608582691468419] (7213976206495829) 0 4,
  .crossing ![138866734090, 16241657299940, 3706487512, -11874612416, -595563014523307629] (565358923461222779) 0 4,
  .crossing ![7910763595832, -2366474473580, -206953233154, 261912929774, -14512735177437705] (37619425380307495) 0 1,
  .crossing ![-24099634010, 4073006679198, 2525305026, -4861929390, -148597624828978199] (140889011887748503) 0 4,
  .crossing ![83438288347, 9933936338131, 2553876478, -7116961946, -364237638662181388] (345779415357342481) 0 4,
  .crossing ![2409232599799, -714503964665, -61411132448, 81029553448, -4586087202771925] (11736143125581640) 0 1,
  .crossing ![113608735706, 9891080867828, -3306763912, -10062293920, -363246555905221517] (344549841536817611) 0 4,
  .crossing ![530545371254, -217383895582, -29157926026, 5623751990, 597458833468729] (-114568639849165) 0 1,
  .crossing ![278814584663, -262427553021, -53910644290, -27205067338, 4281171841871642] (-6721715550341985) 4 0
]

def prefix081011Table : Array FiveWitness :=
  prefix081011TablePart0

def prefix081011Witness (d e : Fin 18) : FiveWitness :=
  (prefix081011Table[(Nat.choose 6 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081011Checked : ∀ d : Fin 18, (11 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 10, 11, d, e] (prefix081011Witness d e) := by decide

def prefix081012TablePart0 : Array FiveWitness := #[
  .crossing ![115991650340, 16237499979, -4137107565, 5445060010, -2033404265396681] (2361905895707768) 0 2,
  .crossing ![7711766904230, 11218856101636, -23493181256, -11680328792, -515007452781267687] (499037311512734105) 0 4,
  .crossing ![3022353125710, 4533385129710, -5819322318, -9610541356, -206954117690644429] (200185964448251089) 0 4,
  .crossing ![5379199074450, -1868123055058, -256894392214, 349124847732, 3886943412857425] (21122167683999591) 0 1,
  .crossing ![8828243459542, 17931841747922, 13631491514, -26738759266, -775437382961749269] (747943177218583645) 0 4,
  .crossing ![7282557446032, 14555987152503, 6595929039, -15814064266, -630887127674034043] (608949628505980162) 0 4,
  .crossing ![8945761777578, -3063841109738, -403995714194, 533993849586, 3627915567259853] (35278658292375123) 0 1,
  .crossing ![8038644888986, 14732067240164, -297529056, -20154931424, -647789498094294273] (625643454067617175) 0 4,
  .crossing ![30891232975026, -8970033775858, -523433262794, 94824223410, -93904730118768399] (127523114840795215) 0 1,
  .crossing ![42819679473018, -12045537909178, -515369706414, -290346183084, -155830372869287707] (178139796238296563) 0 1
]

def prefix081012Table : Array FiveWitness :=
  prefix081012TablePart0

def prefix081012Witness (d e : Fin 18) : FiveWitness :=
  (prefix081012Table[(Nat.choose 5 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081012Checked : ∀ d : Fin 18, (12 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 10, 12, d, e] (prefix081012Witness d e) := by decide

def prefix081013TablePart0 : Array FiveWitness := #[
  .crossing ![-121633860892, 9793667221402, 6054254824, -11652636794, -356443382050883763] (337861857723980639) 0 4,
  .crossing ![-17370035812, 7951729817523, 2010736599, -5633549714, -290415885909224507] (275580747376384646) 0 4,
  .crossing ![5507433625332, -1765223335240, -196878804934, 260074767414, -3851865865777955] (24164077337104065) 0 1,
  .crossing ![90945338126, 445559351996, -98486984, -509634912, -17527381413851215] (16747340416851513) 0 4,
  .crossing ![30983794224697, -7739343378963, -124495465048, 15770659561, -138077760418989130] (173673352297327061) 0 1,
  .crossing ![95938673881642, -23609230463818, -226240947278, -185618182604, -446402315646162555] (543876522754782371) 0 1
]

def prefix081013Table : Array FiveWitness :=
  prefix081013TablePart0

def prefix081013Witness (d e : Fin 18) : FiveWitness :=
  (prefix081013Table[(Nat.choose 4 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081013Checked : ∀ d : Fin 18, (13 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 10, 13, d, e] (prefix081013Witness d e) := by decide

def prefix081014TablePart0 : Array FiveWitness := #[
  .crossing ![1052458908511, 335298532000, 504543175, -1029722888, -26539488890357809] (26665402312978219) 0 3,
  .crossing ![71426222318038, -16910087260646, 9582329098, -22394617514, -350809670421730369] (434256910953522841) 0 1,
  .crossing ![57854149905199, -13669299279629, 19589759698, -33809183162, -285538965779335576] (352299309641094709) 0 1
]

def prefix081014Table : Array FiveWitness :=
  prefix081014TablePart0

def prefix081014Witness (d e : Fin 18) : FiveWitness :=
  (prefix081014Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081014Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 10, 14, d, e] (prefix081014Witness d e) := by decide

def prefix081015TablePart0 : Array FiveWitness := #[
  .crossing ![57672461416688, -13557183231052, 38538580958, -24183894256, -286633657506557495] (354156694608653369) 0 1
]

def prefix081015Table : Array FiveWitness :=
  prefix081015TablePart0

def prefix081015Witness (d e : Fin 18) : FiveWitness :=
  (prefix081015Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081015Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 10, 15, d, e] (prefix081015Witness d e) := by decide

def prefix081112TablePart0 : Array FiveWitness := #[
  .crossing ![79000510982, 32134081426, -3304972507, 4107051720, -2136179663489079] (2359246039406945) 0 3,
  .crossing ![8001022278158, 5897447761804, -12349137656, 19771897144, -325066652605326675] (317993562224610149) 0 4,
  .crossing ![2558157118438, 1900308511004, -2152349544, 4114401688, -104538865848136239] (102112124252983273) 0 4,
  .crossing ![1894461417486, -51976976592, -179585506394, 221791446104, -17390234334593571] (31971954381353109) 0 1,
  .crossing ![9348121871110, 10475561466014, 18450911978, 14942383262, -510783023541146529] (495961614612506557) 0 4,
  .crossing ![15449588679514, 17138104941242, 19766504616, 37033780510, -837409927816143123] (813994305822629035) 0 4,
  .crossing ![3945967857954, -471809669814, -292535161306, 351743587642, -26399775426666027] (50369440370830287) 0 1,
  .crossing ![8528807007886, 7972249929148, 2296298808, 17239993288, -408100210053794755] (397477185860368773) 0 4,
  .crossing ![29244790861266, -11607535098878, -349275388954, 147735549010, 23480378794741141] (11323932223096615) 0 1,
  .crossing ![22366289040234, -9315480161143, -168886108536, -19837906179, 29793919145536616] (-10891051590028459) 0 1
]

def prefix081112Table : Array FiveWitness :=
  prefix081112TablePart0

def prefix081112Witness (d e : Fin 18) : FiveWitness :=
  (prefix081112Table[(Nat.choose 5 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081112Checked : ∀ d : Fin 18, (12 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 11, 12, d, e] (prefix081112Witness d e) := by decide

def prefix081113TablePart0 : Array FiveWitness := #[
  .crossing ![-112957659400, 7754174768008, 4722442036, -9451769942, -281982931706046387] (267271628756952605) 0 4,
  .crossing ![-73586209672, 12656967723784, 3073388532, -9647413990, -461623503688430811] (438006555462265205) 0 4,
  .crossing ![3770430526524, -893958485100, -157734327518, 197129857358, -13241318926752555] (28366826154455445) 0 1,
  .crossing ![225750728484, 627050000112, -81115348, 18739182, -26015365656042255] (24945257734148177) 0 4,
  .crossing ![32047569683263, -12626871249622, -70498949238, 121619136143, 23384348679804474] (16787558676081854) 0 1,
  .crossing ![51018841617703, -20321398459606, -56718401102, 125699881807, 43168130460902022] (16921323124622762) 0 1
]

def prefix081113Table : Array FiveWitness :=
  prefix081113TablePart0

def prefix081113Witness (d e : Fin 18) : FiveWitness :=
  (prefix081113Table[(Nat.choose 4 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081113Checked : ∀ d : Fin 18, (13 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 11, 13, d, e] (prefix081113Witness d e) := by decide

def prefix081114TablePart0 : Array FiveWitness := #[
  .crossing ![2230484560040, -1571631165160, 1847688140, 8354712422, 26984117146270843] (-22828300000228597) 4 0,
  .crossing ![75299452535470, -29595900305498, 77099070514, 254448112558, 53120153838964871] (42848048583949069) 0 1,
  .crossing ![61752733062461, -24244960888027, 55945551194, 216982087694, 42846930635700334] (36321274869954761) 0 1
]

def prefix081114Table : Array FiveWitness :=
  prefix081114TablePart0

def prefix081114Witness (d e : Fin 18) : FiveWitness :=
  (prefix081114Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081114Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 11, 14, d, e] (prefix081114Witness d e) := by decide

def prefix081115TablePart0 : Array FiveWitness := #[
  .crossing ![30860982128399, -12132460816078, 22286012162, 105485037791, 21840920903286646] (17430409313264978) 0 1
]

def prefix081115Table : Array FiveWitness :=
  prefix081115TablePart0

def prefix081115Witness (d e : Fin 18) : FiveWitness :=
  (prefix081115Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081115Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 11, 15, d, e] (prefix081115Witness d e) := by decide

def prefix081213TablePart0 : Array FiveWitness := #[
  .crossing ![-322343386374, 497209429207, -1041295426, -4877427730, -13681569884128018] (12751360602856413) 0 4,
  .crossing ![-41107594396, 61892318577, -97756779, -650660210, -1690752352035983] (1572173568478700) 0 4,
  .crossing ![207486836694, -111155046739, -4159139594, 7089234250, 1360335204022966] (-768237498929997) 4 0,
  .crossing ![-1933037865982, 648244864964, -1357831656, -16289968536, 2989119623679515] (-4708553493299821) 1 0,
  .crossing ![14371893822294, -9797816069381, 20520560870, 148761136118, 159191974618878116] (-138175605156017313) 4 0,
  .crossing ![46408780980234, -31565356128538, 55511656194, 492295013636, 511788896104047901] (-443227538887031349) 4 0
]

def prefix081213Table : Array FiveWitness :=
  prefix081213TablePart0

def prefix081213Witness (d e : Fin 18) : FiveWitness :=
  (prefix081213Table[(Nat.choose 4 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081213Checked : ∀ d : Fin 18, (13 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 12, 13, d, e] (prefix081213Witness d e) := by decide

def prefix081214TablePart0 : Array FiveWitness := #[
  .crossing ![-196855639442, -2881337619080, 866981970, 13206116382, 107754826709668837] (-102975390865875059) 4 0,
  .crossing ![10163126915262, -7233934085612, 28847096546, 110878441982, 123588212056177625] (-108434558203704387) 4 0,
  .crossing ![67269267222894, -47468876064824, 137361653538, 788349794878, 804903962686547669] (-701412425215089171) 4 0
]

def prefix081214Table : Array FiveWitness :=
  prefix081214TablePart0

def prefix081214Witness (d e : Fin 18) : FiveWitness :=
  (prefix081214Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081214Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 12, 14, d, e] (prefix081214Witness d e) := by decide

def prefix081215TablePart0 : Array FiveWitness := #[
  .crossing ![37705370029710, -25213746337896, 30772553634, 381141443662, 399926418722969173] (-345258505471752067) 4 0
]

def prefix081215Table : Array FiveWitness :=
  prefix081215TablePart0

def prefix081215Witness (d e : Fin 18) : FiveWitness :=
  (prefix081215Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081215Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 12, 15, d, e] (prefix081215Witness d e) := by decide

def prefix081314TablePart0 : Array FiveWitness := #[
  .crossing ![463850181896, -1685238210280, 847557420, 8009154918, 55150445758326875] (-51971459821998997) 4 0,
  .crossing ![7543850677434, -6495145529681, 27820099718, 108895733786, 132187696765473404] (-120174773549207373) 4 0,
  .crossing ![25311799625712, -21398051065726, 64520188542, 389341683122, 430209126756602149] (-388370484171818493) 4 0
]

def prefix081314Table : Array FiveWitness :=
  prefix081314TablePart0

def prefix081314Witness (d e : Fin 18) : FiveWitness :=
  (prefix081314Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081314Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 13, 14, d, e] (prefix081314Witness d e) := by decide

def prefix081315TablePart0 : Array FiveWitness := #[
  .crossing ![10986707280023, -6946133606542, 8829925418, 101329335399, 102137201042201930] (-86465786776024826) 4 0
]

def prefix081315Table : Array FiveWitness :=
  prefix081315TablePart0

def prefix081315Witness (d e : Fin 18) : FiveWitness :=
  (prefix081315Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081315Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 13, 15, d, e] (prefix081315Witness d e) := by decide

def prefix081415TablePart0 : Array FiveWitness := #[
  .crossing ![11285466107306, -3799268996440, 7932304310, 23099300330, -14909896855188137] (28860703387743311) 0 1
]

def prefix081415Table : Array FiveWitness :=
  prefix081415TablePart0

def prefix081415Witness (d e : Fin 18) : FiveWitness :=
  (prefix081415Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix081415Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![8, 14, 15, d, e] (prefix081415Witness d e) := by decide

def prefix091011TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix091011Table : Array FiveWitness :=
  prefix091011TablePart0

def prefix091011Witness (d e : Fin 18) : FiveWitness :=
  (prefix091011Table[(Nat.choose 6 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091011Checked : ∀ d : Fin 18, (11 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 10, 11, d, e] (prefix091011Witness d e) := by decide

def prefix091012TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix091012Table : Array FiveWitness :=
  prefix091012TablePart0

def prefix091012Witness (d e : Fin 18) : FiveWitness :=
  (prefix091012Table[(Nat.choose 5 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091012Checked : ∀ d : Fin 18, (12 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 10, 12, d, e] (prefix091012Witness d e) := by decide

def prefix091013TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix091013Table : Array FiveWitness :=
  prefix091013TablePart0

def prefix091013Witness (d e : Fin 18) : FiveWitness :=
  (prefix091013Table[(Nat.choose 4 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091013Checked : ∀ d : Fin 18, (13 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 10, 13, d, e] (prefix091013Witness d e) := by decide

def prefix091014TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix091014Table : Array FiveWitness :=
  prefix091014TablePart0

def prefix091014Witness (d e : Fin 18) : FiveWitness :=
  (prefix091014Table[(Nat.choose 3 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091014Checked : ∀ d : Fin 18, (14 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 10, 14, d, e] (prefix091014Witness d e) := by decide

def prefix091015TablePart0 : Array FiveWitness := #[
  .covered 163
]

def prefix091015Table : Array FiveWitness :=
  prefix091015TablePart0

def prefix091015Witness (d e : Fin 18) : FiveWitness :=
  (prefix091015Table[(Nat.choose 2 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091015Checked : ∀ d : Fin 18, (15 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 10, 15, d, e] (prefix091015Witness d e) := by decide

def prefix091112TablePart0 : Array FiveWitness := #[
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163,
  .covered 163
]

def prefix091112Table : Array FiveWitness :=
  prefix091112TablePart0

def prefix091112Witness (d e : Fin 18) : FiveWitness :=
  (prefix091112Table[(Nat.choose 5 2 - Nat.choose (18-d.val) 2) + (e.val-d.val-1)]?).getD (.covered 0)

theorem prefix091112Checked : ∀ d : Fin 18, (12 : Fin 18) < d →
    ∀ e : Fin 18, d < e → ValidFiveCase vertices facets ![9, 11, 12, d, e] (prefix091112Witness d e) := by decide

end Hirsch13.Data

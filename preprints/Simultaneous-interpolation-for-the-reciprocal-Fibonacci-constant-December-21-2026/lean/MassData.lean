module

public import MassJoin

@[expose] public section

namespace FibonacciMass

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem checked0 : Checked 0 16 127 92139518898033245798420306939 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem checked16 : Checked 16 16 128 188858484020459899574442114 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through32 : Checked 0 32 255 92328377382053705697994749053 :=
  checked0.append checked16

theorem checked32 : Checked 32 16 128 52825160934565848472746191 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through48 : Checked 0 48 383 92381202542988271546467495244 :=
  through32.append checked32

theorem checked48 : Checked 48 16 122 20320264836249365945076864 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through64 : Checked 0 64 505 92401522807824520912412572108 :=
  through48.append checked48

theorem checked64 : Checked 64 16 118 9817743306884824669451114 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through80 : Checked 0 80 623 92411340551131405737082023222 :=
  through64.append checked64

theorem checked80 : Checked 80 16 104 5560246217743689740100929 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through96 : Checked 0 96 727 92416900797349149426822124151 :=
  through80.append checked80

theorem checked96 : Checked 96 16 104 3491120092691300384877370 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through112 : Checked 0 112 831 92420391917441840727207001521 :=
  through96.append checked96

theorem checked112 : Checked 112 16 104 2352918717821213192860566 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through128 : Checked 0 128 935 92422744836159661940399862087 :=
  through112.append checked112

theorem checked128 : Checked 128 16 104 1628796101403157688785923 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through144 : Checked 0 144 1039 92424373632261065098088648010 :=
  through128.append checked128

theorem checked144 : Checked 144 16 97 1163185890124478799586945 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through160 : Checked 0 160 1136 92425536818151189576888234955 :=
  through144.append checked144

theorem checked160 : Checked 160 16 88 859527240857937050479453 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through176 : Checked 0 176 1224 92426396345392047513938714408 :=
  through160.append checked160

theorem checked176 : Checked 176 16 88 653665020099783144624457 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through192 : Checked 0 192 1312 92427050010412147297083338865 :=
  through176.append checked176

theorem checked192 : Checked 192 16 88 508655591470103556393557 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through208 : Checked 0 208 1400 92427558666003617400639732422 :=
  through192.append checked192

theorem checked208 : Checked 208 16 88 403569261824728520771776 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through224 : Checked 0 224 1488 92427962235265442129160504198 :=
  through208.append checked208

theorem checked224 : Checked 224 16 88 325555917619096938768426 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through240 : Checked 0 240 1576 92428287791183061226099272624 :=
  through224.append checked224

theorem checked240 : Checked 240 16 88 266427174583028570803407 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through256 : Checked 0 256 1664 92428554218357644254670076031 :=
  through240.append checked240

theorem checked256 : Checked 256 16 88 220796331355069593111295 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through272 : Checked 0 272 1752 92428775014688999324263187326 :=
  through256.append checked256

theorem checked272 : Checked 272 16 88 185020582888095934887347 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through288 : Checked 0 288 1840 92428960035271887420198074673 :=
  through272.append checked272

theorem checked288 : Checked 288 16 88 156576208377926143614406 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through304 : Checked 0 304 1928 92429116611480265346341689079 :=
  through288.append checked288

theorem checked304 : Checked 304 16 88 133677095924915336519728 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through320 : Checked 0 320 2016 92429250288576190261678208807 :=
  through304.append checked304

theorem checked320 : Checked 320 16 88 115034955975449802509244 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through336 : Checked 0 336 2104 92429365323532165711480718051 :=
  through320.append checked320

theorem checked336 : Checked 336 16 88 99704654601750798423815 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through352 : Checked 0 352 2192 92429465028186767462279141866 :=
  through336.append checked336

theorem checked352 : Checked 352 16 88 86982122706659076641066 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through368 : Checked 0 368 2280 92429552010309474121355782932 :=
  through352.append checked352

theorem checked368 : Checked 368 16 88 76335557111722452857813 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through384 : Checked 0 384 2368 92429628345866585843808640745 :=
  through368.append checked368

theorem checked384 : Checked 384 16 88 67358179789239743631427 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through400 : Checked 0 400 2456 92429695704046375083552272172 :=
  through384.append checked384

theorem checked400 : Checked 400 16 88 59735242887546691896745 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through416 : Checked 0 416 2544 92429755439289262630244168917 :=
  through400.append checked400

theorem checked416 : Checked 416 16 88 53220622699810687106730 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through432 : Checked 0 432 2632 92429808659911962440931275647 :=
  through416.append checked416

theorem checked432 : Checked 432 16 88 47619977715116166972044 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through448 : Checked 0 448 2720 92429856279889677557098247691 :=
  through432.append checked432

theorem checked448 : Checked 448 16 88 42778470115466924187375 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through464 : Checked 0 464 2808 92429899058359793024022435066 :=
  through448.append checked448

theorem checked464 : Checked 464 16 88 38571705348388997455426 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through480 : Checked 0 480 2896 92429937630065141413019890492 :=
  through464.append checked464

theorem checked480 : Checked 480 16 88 34898971096451653162759 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through496 : Checked 0 496 2984 92429972529036237864673053251 :=
  through480.append checked480

theorem checked496 : Checked 496 16 88 31678139383534807819433 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through512 : Checked 0 512 3072 92430004207175621399480872684 :=
  through496.append checked496

theorem checked512 : Checked 512 16 88 28841785328677119616341 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through528 : Checked 0 528 3160 92430033048960950076600489025 :=
  through512.append checked512

theorem checked528 : Checked 528 16 88 26334205375509904084098 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through544 : Checked 0 544 3248 92430059383166325586504573123 :=
  through528.append checked528

theorem checked544 : Checked 544 16 88 24109107105038040237340 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through560 : Checked 0 560 3336 92430083492273430624544810463 :=
  through544.append checked544

theorem checked560 : Checked 560 16 88 22127805133599737084324 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through576 : Checked 0 576 3424 92430105620078564224281894787 :=
  through560.append checked560

theorem checked576 : Checked 576 16 88 20357801702746124463169 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through592 : Checked 0 592 3512 92430125977880266970406357956 :=
  through576.append checked576

theorem checked592 : Checked 592 16 88 18771662079757154575731 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through608 : Checked 0 608 3600 92430144749542346727560933687 :=
  through592.append checked592

theorem checked608 : Checked 608 16 88 17346117629545984803943 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through624 : Checked 0 624 3688 92430162095659976273545737630 :=
  through608.append checked608

theorem checked624 : Checked 624 16 88 16061345987568277499653 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through640 : Checked 0 640 3776 92430178157005963841823237283 :=
  through624.append checked624

theorem checked640 : Checked 640 16 88 14900389942936607917930 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through656 : Checked 0 656 3864 92430193057395906778431155213 :=
  through640.append checked640

theorem checked656 : Checked 656 16 88 13848685669833482763807 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through672 : Checked 0 672 3952 92430206906081576611913919020 :=
  through656.append checked656

theorem checked672 : Checked 672 16 88 12893677692186971218146 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through688 : Checked 0 688 4040 92430219799759268798885137166 :=
  through672.append checked672

theorem checked688 : Checked 688 16 88 12024503046470126223596 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through704 : Checked 0 704 4128 92430231824262315269011360762 :=
  through688.append checked688

theorem checked704 : Checked 704 16 88 11231730959828731809358 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through720 : Checked 0 720 4216 92430243055993275097743170120 :=
  through704.append checked704

theorem checked720 : Checked 720 16 88 10507147302167822302254 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through736 : Checked 0 736 4304 92430253563140577265565472374 :=
  through720.append checked720

theorem checked736 : Checked 736 16 88 9843575331357669862128 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through752 : Checked 0 752 4392 92430263406715908623235334502 :=
  through736.append checked736

theorem checked752 : Checked 752 16 88 9234725998750632192269 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through768 : Checked 0 768 4480 92430272641441907373867526771 :=
  through752.append checked752

theorem checked768 : Checked 768 16 88 8675072441922503110542 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through784 : Checked 0 784 4568 92430281316514349296370637313 :=
  through768.append checked768

theorem checked784 : Checked 784 16 88 8159744355200886445524 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through800 : Checked 0 800 4656 92430289476258704497257082837 :=
  through784.append checked784

theorem checked800 : Checked 800 16 88 7684438765080742471500 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through816 : Checked 0 816 4744 92430297160697469577999554337 :=
  through800.append checked800

theorem checked816 : Checked 816 16 88 7245344398946211731484 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through832 : Checked 0 832 4832 92430304406041868524211285821 :=
  through816.append checked816

theorem checked832 : Checked 832 16 88 6839077360906058045368 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through848 : Checked 0 848 4920 92430311245119229430269331189 :=
  through832.append checked832

theorem checked848 : Checked 848 16 88 6462626247927510852100 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through864 : Checked 0 864 5008 92430317707745477357780183289 :=
  through848.append checked848

theorem checked864 : Checked 864 16 88 6113305175734013995704 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through880 : Checked 0 880 5096 92430323821050653091794178993 :=
  through864.append checked864

theorem checked880 : Checked 880 16 88 5788713454759978745770 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through896 : Checked 0 896 5184 92430329609764107851772924763 :=
  through880.append checked880

theorem checked896 : Checked 896 16 88 5486700875485959405447 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through912 : Checked 0 912 5272 92430335096464983337732330210 :=
  through896.append checked896

theorem checked912 : Checked 912 16 88 5205337740332878575376 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through928 : Checked 0 928 5360 92430340301802723670610905586 :=
  through912.append checked912

theorem checked928 : Checked 928 16 88 4942888924276058498805 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through944 : Checked 0 944 5448 92430345244691647946669404391 :=
  through928.append checked928

theorem checked944 : Checked 944 16 88 4697791364967492952477 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through960 : Checked 0 960 5536 92430349942483012914162356868 :=
  through944.append checked944

theorem checked960 : Checked 960 16 88 4468634480569101153981 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through976 : Checked 0 976 5624 92430354411117493483263510849 :=
  through960.append checked960

theorem checked976 : Checked 976 16 88 4254143093772655485443 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through992 : Checked 0 992 5712 92430358665260587255918996292 :=
  through976.append checked976

theorem checked992 : Checked 992 16 88 4053162506852251181550 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1008 : Checked 0 1008 5800 92430362718423094108170177842 :=
  through992.append checked992

theorem checked1008 : Checked 1008 16 88 3864645427648591162627 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1024 : Checked 0 1024 5888 92430366583068521756761340469 :=
  through1008.append checked1008

theorem checked1024 : Checked 1024 16 88 3687640492193862454120 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1040 : Checked 0 1040 5976 92430370270709013950623794589 :=
  through1024.append checked1024

theorem checked1040 : Checked 1040 16 88 3521282167919319813603 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1056 : Checked 0 1056 6064 92430373791991181869943608192 :=
  through1040.append checked1040

theorem checked1056 : Checked 1056 16 88 3364781853391480402711 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1072 : Checked 0 1072 6152 92430377156773035261424010903 :=
  through1056.append checked1056

theorem checked1072 : Checked 1072 16 88 3217420017388175313012 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1088 : Checked 0 1088 6240 92430380374193052649599323915 :=
  through1072.append checked1072

theorem checked1088 : Checked 1088 16 88 3078539242739653679045 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1104 : Checked 0 1104 6328 92430383452732295389253002960 :=
  through1088.append checked1088

theorem checked1104 : Checked 1104 16 88 2947538059446008629315 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1120 : Checked 0 1120 6416 92430386400270354835261632275 :=
  through1104.append checked1104

theorem checked1120 : Checked 1120 16 88 2823865467732383417057 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1136 : Checked 0 1136 6504 92430389224135822567645049332 :=
  through1120.append checked1120

theorem checked1136 : Checked 1136 16 88 2707016065403581639196 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1152 : Checked 0 1152 6592 92430391931151887971226688528 :=
  through1136.append checked1136

theorem checked1152 : Checked 1152 16 88 2596525705509788839098 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1168 : Checked 0 1168 6680 92430394527677593481015527626 :=
  through1152.append checked1152

theorem checked1168 : Checked 1168 16 88 2491967620265278720436 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1184 : Checked 0 1184 6768 92430397019645213746294248062 :=
  through1168.append checked1168

theorem checked1184 : Checked 1184 16 88 2392948955645550139525 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1200 : Checked 0 1200 6856 92430399412594169391844387587 :=
  through1184.append checked1184

theorem checked1200 : Checked 1200 16 88 2299107668352205509213 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1216 : Checked 0 1216 6944 92430401711701837744049896800 :=
  through1200.append checked1200

theorem checked1216 : Checked 1216 16 88 2210109743067869537472 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1232 : Checked 0 1232 7032 92430403921811580811919434272 :=
  through1216.append checked1216

theorem checked1232 : Checked 1232 16 88 2125646693283124681389 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1248 : Checked 0 1248 7120 92430406047458274095044115661 :=
  through1232.append checked1232

theorem checked1248 : Checked 1248 16 88 2045433313595609962615 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1264 : Checked 0 1264 7208 92430408092891587690654078276 :=
  through1248.append checked1248

theorem checked1264 : Checked 1264 16 88 1969205655368614407603 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1280 : Checked 0 1280 7296 92430410062097243059268485879 :=
  through1264.append checked1264

theorem checked1280 : Checked 1280 16 88 1896719201085590059266 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1296 : Checked 0 1296 7384 92430411958816444144858545145 :=
  through1280.append checked1280

theorem checked1296 : Checked 1296 16 88 1827747215726270931711 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1312 : Checked 0 1312 7472 92430413786563659871129476856 :=
  through1296.append checked1296

theorem checked1312 : Checked 1312 16 88 1762079256085589678377 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1328 : Checked 0 1328 7560 92430415548642915956719155233 :=
  through1312.append checked1312

theorem checked1328 : Checked 1328 16 88 1699519821214245026051 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1344 : Checked 0 1344 7648 92430417248162737170964181284 :=
  through1328.append checked1328

theorem checked1344 : Checked 1344 16 88 1639887129127001887778 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1360 : Checked 0 1360 7736 92430418888049866297966069062 :=
  through1344.append checked1344

theorem checked1360 : Checked 1360 16 88 1583012006641889573184 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1376 : Checked 0 1376 7824 92430420471061872939855642246 :=
  through1360.append checked1360

theorem checked1376 : Checked 1376 16 88 1528736880714703892975 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1392 : Checked 0 1392 7912 92430421999798753654559535221 :=
  through1376.append checked1376

theorem checked1392 : Checked 1392 16 88 1476914860947880241955 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1408 : Checked 0 1408 8000 92430423476713614602439777176 :=
  through1392.append checked1392

theorem checked1408 : Checked 1408 16 88 1427408904105900782784 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1424 : Checked 0 1424 8088 92430424904122518708340559960 :=
  through1408.append checked1408

theorem checked1424 : Checked 1424 16 88 1380091052482350706803 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1440 : Checked 0 1440 8176 92430426284213571190691266763 :=
  through1424.append checked1424

theorem checked1440 : Checked 1440 16 88 1334841738854924155822 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1456 : Checked 0 1456 8264 92430427619055310045615422585 :=
  through1440.append checked1440

theorem checked1456 : Checked 1456 16 88 1291549151549895095681 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1472 : Checked 0 1472 8352 92430428910604461595510518266 :=
  through1456.append checked1456

theorem checked1472 : Checked 1472 16 88 1250108653830411645022 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1488 : Checked 0 1488 8440 92430430160713115425922163288 :=
  through1472.append checked1472

theorem checked1488 : Checked 1488 16 88 1210422252435172844585 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1504 : Checked 0 1504 8528 92430431371135367861095007873 :=
  through1488.append checked1488

theorem checked1504 : Checked 1504 16 88 1172398110635736920664 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem through1520 : Checked 0 1520 8616 92430432543533478496831928537 :=
  through1504.append checked1504

theorem checked1520 : Checked 1520 16 88 1135950101660657215270 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem checked_all : Checked 0 1536 8704 92430433679483580157489143807 :=
  through1520.append checked1520

end FibonacciMass

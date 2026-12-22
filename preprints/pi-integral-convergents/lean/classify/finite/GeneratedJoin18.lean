module

public import classify.finite.GeneratedJoin17

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j10526 (r : Rules) (d : Data r) : r.good 78962 81286 2551 3038 2792 :=
  r.join (g372_407_28_31 r d) (g407_434_26_28 r d) 78962 81286 (by decide +kernel)
theorem j10527 (r : Rules) (d : Data r) : r.good 77303 80903 3041 3674 3655 :=
  r.join (g434_473_23_26 r d) (g473_512_21_23 r d) 77303 80903 (by decide +kernel)
theorem j10528 (r : Rules) (d : Data r) : r.good 78962 80903 2551 3674 6447 :=
  r.join (j10526 r d) (j10527 r d) 78962 80903 (by decide +kernel)
theorem j10529 (r : Rules) (d : Data r) : r.good 79019 80796 1627 3674 11294 :=
  r.join (j10525 r d) (j10528 r d) 79019 80796 (by decide +kernel)
theorem j10530 (r : Rules) (d : Data r) : r.good 79140 80404 1237 3674 13430 :=
  r.join (j10518 r d) (j10529 r d) 79140 80404 (by decide +kernel)
theorem j10531 (r : Rules) (d : Data r) : r.good 78829 80893 3677 4638 5333 :=
  r.join (g512_576_18_21 r d) (g576_624_17_19 r d) 78829 80893 (by decide +kernel)
theorem j10532 (r : Rules) (d : Data r) : r.good 78555 83501 4639 5852 7115 :=
  r.join (g624_696_15_17 r d) (g696_768_13_15 r d) 78555 83501 (by decide +kernel)
theorem j10533 (r : Rules) (d : Data r) : r.good 78829 80893 3677 5852 12448 :=
  r.join (j10531 r d) (j10532 r d) 78829 80893 (by decide +kernel)
theorem j10534 (r : Rules) (d : Data r) : r.good 78829 80893 3677 8168 25365 :=
  r.join (j10533 r d) (j10466 r d) 78829 80893 (by decide +kernel)
theorem j10535 (r : Rules) (d : Data r) : r.good 79140 80404 1237 8168 38795 :=
  r.join (j10530 r d) (j10534 r d) 79140 80404 (by decide +kernel)
theorem j10536 (r : Rules) (d : Data r) : r.good 79140 80404 1237 17882 94598 :=
  r.join (j10535 r d) (j10471 r d) 79140 80404 (by decide +kernel)
theorem j10537 (r : Rules) (d : Data r) : r.good 79140 80404 1237 38892 215436 :=
  r.join (j10536 r d) (j10506 r d) 79140 80404 (by decide +kernel)
theorem j10538 (r : Rules) (d : Data r) : r.good 79427 144961 72481 79428 39945 :=
  r.join (j10508 r d) (g7680_7784_1_1 r d) 79427 144961 (by decide +kernel)
theorem j10539 (r : Rules) (d : Data r) : r.good 79427 122001 61001 79428 105583 :=
  r.join (j10323 r d) (j10538 r d) 79427 122001 (by decide +kernel)
theorem j10540 (r : Rules) (d : Data r) : r.good 79427 83241 38903 79428 233329 :=
  r.join (j10479 r d) (j10539 r d) 79427 83241 (by decide +kernel)
theorem j10541 (r : Rules) (d : Data r) : r.good 79427 80404 1237 79428 448765 :=
  r.join (j10537 r d) (j10540 r d) 79427 80404 (by decide +kernel)
theorem block275 (r : Rules) (d : Data r) : r.cover 79428 80402 :=
  r.finish (j10541 r d) 79428 80402 53 (by decide +kernel)
theorem j10542 (r : Rules) (d : Data r) : r.good 79620 81834 1259 1328 495 :=
  r.join (g203_210_61_64 r d) (g210_216_60_62 r d) 79620 81834 (by decide +kernel)
theorem j10543 (r : Rules) (d : Data r) : r.good 80248 81659 1361 1484 670 :=
  r.join (g216_226_56_59 r d) (g226_234_54_56 r d) 80248 81659 (by decide +kernel)
theorem j10544 (r : Rules) (d : Data r) : r.good 79509 81483 1487 1622 890 :=
  r.join (g234_245_51_54 r d) (g245_256_49_51 r d) 79509 81483 (by decide +kernel)
theorem j10545 (r : Rules) (d : Data r) : r.good 80248 81483 1361 1622 1560 :=
  r.join (j10543 r d) (j10544 r d) 80248 81483 (by decide +kernel)
theorem j10546 (r : Rules) (d : Data r) : r.good 80248 81483 1259 1622 2055 :=
  r.join (j10542 r d) (j10545 r d) 80248 81483 (by decide +kernel)
theorem j10547 (r : Rules) (d : Data r) : r.good 80212 81551 1627 1824 945 :=
  r.join (g256_264_47_50 r d) (g264_280_44_47 r d) 80212 81551 (by decide +kernel)
theorem j10548 (r : Rules) (d : Data r) : r.good 80067 81941 1831 2054 1266 :=
  r.join (g280_295_41_44 r d) (g295_309_39_41 r d) 80067 81941 (by decide +kernel)
theorem j10549 (r : Rules) (d : Data r) : r.good 80212 81551 1627 2054 2211 :=
  r.join (j10547 r d) (j10548 r d) 80212 81551 (by decide +kernel)
theorem j10550 (r : Rules) (d : Data r) : r.good 80096 81433 2143 2504 1967 :=
  r.join (g322_346_34_37 r d) (g346_367_32_34 r d) 80096 81433 (by decide +kernel)
theorem j10551 (r : Rules) (d : Data r) : r.good 80096 81433 2063 2504 2496 :=
  r.join (g309_322_37_39 r d) (j10550 r d) 80096 81433 (by decide +kernel)
theorem j10552 (r : Rules) (d : Data r) : r.good 80212 81433 1627 2504 4707 :=
  r.join (j10549 r d) (j10551 r d) 80212 81433 (by decide +kernel)
theorem j10553 (r : Rules) (d : Data r) : r.good 80130 82986 2521 2898 2279 :=
  r.join (g367_386_30_32 r d) (g386_418_27_30 r d) 80130 82986 (by decide +kernel)
theorem j10554 (r : Rules) (d : Data r) : r.good 77993 81767 3119 3674 3284 :=
  r.join (g442_477_23_26 r d) (g477_512_21_23 r d) 77993 81767 (by decide +kernel)
theorem j10555 (r : Rules) (d : Data r) : r.good 77993 81767 2903 3674 4392 :=
  r.join (g418_442_25_28 r d) (j10554 r d) 77993 81767 (by decide +kernel)
theorem j10556 (r : Rules) (d : Data r) : r.good 80130 81767 2521 3674 6671 :=
  r.join (j10553 r d) (j10555 r d) 80130 81767 (by decide +kernel)
theorem j10557 (r : Rules) (d : Data r) : r.good 80212 81433 1627 3674 11378 :=
  r.join (j10552 r d) (j10556 r d) 80212 81433 (by decide +kernel)
theorem j10558 (r : Rules) (d : Data r) : r.good 80248 81433 1259 3674 13433 :=
  r.join (j10546 r d) (j10557 r d) 80248 81433 (by decide +kernel)
theorem j10559 (r : Rules) (d : Data r) : r.good 80336 84379 4219 5852 9440 :=
  r.join (g576_672_16_19 r d) (g672_768_13_16 r d) 80336 84379 (by decide +kernel)
theorem j10560 (r : Rules) (d : Data r) : r.good 80336 84379 3677 5852 12450 :=
  r.join (g512_576_19_22 r d) (j10559 r d) 80336 84379 (by decide +kernel)
theorem j10561 (r : Rules) (d : Data r) : r.good 80336 81997 3677 8168 25367 :=
  r.join (j10560 r d) (j10466 r d) 80336 81997 (by decide +kernel)
theorem j10562 (r : Rules) (d : Data r) : r.good 80336 81433 1259 8168 38800 :=
  r.join (j10558 r d) (j10561 r d) 80336 81433 (by decide +kernel)
theorem j10563 (r : Rules) (d : Data r) : r.good 80336 81433 1259 17882 94603 :=
  r.join (j10562 r d) (j10471 r d) 80336 81433 (by decide +kernel)
theorem j10564 (r : Rules) (d : Data r) : r.good 80336 81433 1259 38892 215441 :=
  r.join (j10563 r d) (j10506 r d) 80336 81433 (by decide +kernel)
theorem j10565 (r : Rules) (d : Data r) : r.good 80387 144961 72481 80388 45548 :=
  r.join (j10508 r d) (g7680_7870_1_1 r d) 80387 144961 (by decide +kernel)
theorem j10566 (r : Rules) (d : Data r) : r.good 80387 122001 61001 80388 111186 :=
  r.join (j10323 r d) (j10565 r d) 80387 122001 (by decide +kernel)
theorem j10567 (r : Rules) (d : Data r) : r.good 80387 83241 38903 80388 238932 :=
  r.join (j10479 r d) (j10566 r d) 80387 83241 (by decide +kernel)
theorem j10568 (r : Rules) (d : Data r) : r.good 80387 81433 1259 80388 454373 :=
  r.join (j10564 r d) (j10567 r d) 80387 81433 (by decide +kernel)
theorem block276 (r : Rules) (d : Data r) : r.cover 80403 81377 :=
  r.finish (j10568 r d) 80403 81377 53 (by decide +kernel)
theorem j10569 (r : Rules) (d : Data r) : r.good 80662 83004 1277 1320 371 :=
  r.join (g204_211_62_64 r d) (g211_214_61_63 r d) 80662 83004 (by decide +kernel)
theorem j10570 (r : Rules) (d : Data r) : r.good 80313 83222 1321 1410 291 :=
  r.join (g214_217_59_62 r d) (g217_222_57_60 r d) 80313 83222 (by decide +kernel)
theorem j10571 (r : Rules) (d : Data r) : r.good 80662 83004 1277 1410 662 :=
  r.join (j10569 r d) (j10570 r d) 80662 83004 (by decide +kernel)
theorem j10572 (r : Rules) (d : Data r) : r.good 81050 82375 1471 1622 974 :=
  r.join (g231_244_52_55 r d) (g244_256_50_52 r d) 81050 82375 (by decide +kernel)
theorem j10573 (r : Rules) (d : Data r) : r.good 81050 82375 1423 1622 1351 :=
  r.join (g222_231_55_57 r d) (j10572 r d) 81050 82375 (by decide +kernel)
theorem j10574 (r : Rules) (d : Data r) : r.good 81050 82375 1277 1622 2013 :=
  r.join (j10571 r d) (j10573 r d) 81050 82375 (by decide +kernel)
theorem j10575 (r : Rules) (d : Data r) : r.good 80638 82976 1627 1754 600 :=
  r.join (g256_264_47_50 r d) (g264_272_46_48 r d) 80638 82976 (by decide +kernel)
theorem j10576 (r : Rules) (d : Data r) : r.good 80711 82672 1627 1878 1163 :=
  r.join (j10575 r d) (g272_287_43_46 r d) 80711 82672 (by decide +kernel)
theorem j10577 (r : Rules) (d : Data r) : r.good 79960 82675 1879 2100 1183 :=
  r.join (g287_302_40_43 r d) (g302_316_38_41 r d) 79960 82675 (by decide +kernel)
theorem j10578 (r : Rules) (d : Data r) : r.good 80711 82672 1627 2100 2346 :=
  r.join (j10576 r d) (j10577 r d) 80711 82672 (by decide +kernel)
theorem j10579 (r : Rules) (d : Data r) : r.good 80954 83404 2221 2550 1884 :=
  r.join (g329_352_34_37 r d) (g352_372_31_34 r d) 80954 83404 (by decide +kernel)
theorem j10580 (r : Rules) (d : Data r) : r.good 80954 83404 2111 2550 2459 :=
  r.join (g316_329_36_39 r d) (j10579 r d) 80954 83404 (by decide +kernel)
theorem j10581 (r : Rules) (d : Data r) : r.good 80954 82672 1627 2550 4805 :=
  r.join (j10578 r d) (j10580 r d) 80954 82672 (by decide +kernel)
theorem j10582 (r : Rules) (d : Data r) : r.good 81229 84089 2551 3038 2792 :=
  r.join (g372_407_29_32 r d) (g407_434_26_29 r d) 81229 84089 (by decide +kernel)
theorem j10583 (r : Rules) (d : Data r) : r.good 80806 84274 3041 3674 3655 :=
  r.join (g434_473_24_27 r d) (g473_512_22_24 r d) 80806 84274 (by decide +kernel)
theorem j10584 (r : Rules) (d : Data r) : r.good 81229 84089 2551 3674 6447 :=
  r.join (j10582 r d) (j10583 r d) 81229 84089 (by decide +kernel)
theorem j10585 (r : Rules) (d : Data r) : r.good 81229 82672 1627 3674 11252 :=
  r.join (j10581 r d) (j10584 r d) 81229 82672 (by decide +kernel)
theorem j10586 (r : Rules) (d : Data r) : r.good 81229 82375 1277 3674 13265 :=
  r.join (j10574 r d) (j10585 r d) 81229 82375 (by decide +kernel)
theorem j10587 (r : Rules) (d : Data r) : r.good 76747 83795 5857 8168 12917 :=
  r.join (g768_896_11_14 r d) (g896_1024_9_11 r d) 76747 83795 (by decide +kernel)
theorem j10588 (r : Rules) (d : Data r) : r.good 80336 83795 3677 8168 25367 :=
  r.join (j10560 r d) (j10587 r d) 80336 83795 (by decide +kernel)
theorem j10589 (r : Rules) (d : Data r) : r.good 81229 82375 1277 8168 38632 :=
  r.join (j10586 r d) (j10588 r d) 81229 82375 (by decide +kernel)
theorem j10590 (r : Rules) (d : Data r) : r.good 77466 83815 8171 12912 27334 :=
  r.join (g1024_1280_7_10 r d) (g1280_1536_6_7 r d) 77466 83815 (by decide +kernel)
theorem j10591 (r : Rules) (d : Data r) : r.good 77466 83815 8171 17882 55803 :=
  r.join (j10590 r d) (j10470 r d) 77466 83815 (by decide +kernel)
theorem j10592 (r : Rules) (d : Data r) : r.good 81229 82375 1277 17882 94435 :=
  r.join (j10589 r d) (j10591 r d) 81229 82375 (by decide +kernel)
theorem j10593 (r : Rules) (d : Data r) : r.good 68883 89454 17891 22962 29314 :=
  r.join (g2048_2304_3_4 r d) (g2304_2560_3_4 r d) 68883 89454 (by decide +kernel)
theorem j10594 (r : Rules) (d : Data r) : r.good 76749 89454 17891 28184 59293 :=
  r.join (j10593 r d) (j10473 r d) 76749 89454 (by decide +kernel)
theorem j10595 (r : Rules) (d : Data r) : r.good 77782 84602 17891 38892 120838 :=
  r.join (j10594 r d) (j10505 r d) 77782 84602 (by decide +kernel)
theorem j10596 (r : Rules) (d : Data r) : r.good 81229 82375 1277 38892 215273 :=
  r.join (j10592 r d) (j10595 r d) 81229 82375 (by decide +kernel)
theorem j10597 (r : Rules) (d : Data r) : r.good 81373 156457 78229 81374 18434 :=
  r.join (g7680_7936_1_1 r d) (g7936_7963_1_1 r d) 81373 156457 (by decide +kernel)
theorem j10598 (r : Rules) (d : Data r) : r.good 81373 144961 72481 81374 51613 :=
  r.join (j10508 r d) (j10597 r d) 81373 144961 (by decide +kernel)
theorem j10599 (r : Rules) (d : Data r) : r.good 81373 122001 61001 81374 117251 :=
  r.join (j10323 r d) (j10598 r d) 81373 122001 (by decide +kernel)
theorem j10600 (r : Rules) (d : Data r) : r.good 81373 83241 38903 81374 244997 :=
  r.join (j10479 r d) (j10599 r d) 81373 83241 (by decide +kernel)
theorem j10601 (r : Rules) (d : Data r) : r.good 81373 82375 1277 81374 460270 :=
  r.join (j10596 r d) (j10600 r d) 81373 82375 (by decide +kernel)
theorem block277 (r : Rules) (d : Data r) : r.cover 81378 82352 :=
  r.finish (j10601 r d) 81378 82352 53 (by decide +kernel)
theorem j10602 (r : Rules) (d : Data r) : r.good 82020 84927 1327 1400 208 :=
  r.join (g215_218_60_63 r d) (g218_221_58_61 r d) 82020 84927 (by decide +kernel)
theorem j10603 (r : Rules) (d : Data r) : r.good 82020 84304 1297 1400 415 :=
  r.join (g209_215_62_64 r d) (j10602 r d) 82020 84304 (by decide +kernel)
theorem j10604 (r : Rules) (d : Data r) : r.good 82115 84539 1409 1494 671 :=
  r.join (g221_230_56_59 r d) (g230_237_55_57 r d) 82115 84539 (by decide +kernel)
theorem j10605 (r : Rules) (d : Data r) : r.good 82316 84640 1549 1622 552 :=
  r.join (g242_249_52_54 r d) (g249_256_50_52 r d) 82316 84640 (by decide +kernel)
theorem j10606 (r : Rules) (d : Data r) : r.good 82316 84640 1499 1622 763 :=
  r.join (g237_242_53_56 r d) (j10605 r d) 82316 84640 (by decide +kernel)
theorem j10607 (r : Rules) (d : Data r) : r.good 82316 84539 1409 1622 1434 :=
  r.join (j10604 r d) (j10606 r d) 82316 84539 (by decide +kernel)
theorem j10608 (r : Rules) (d : Data r) : r.good 82316 84304 1297 1622 1849 :=
  r.join (j10603 r d) (j10607 r d) 82316 84304 (by decide +kernel)
theorem j10609 (r : Rules) (d : Data r) : r.good 81456 84603 1627 1754 557 :=
  r.join (g256_264_48_51 r d) (g264_272_46_49 r d) 81456 84603 (by decide +kernel)
theorem j10610 (r : Rules) (d : Data r) : r.good 82035 84431 1759 1880 649 :=
  r.join (g272_280_45_47 r d) (g280_288_43_46 r d) 82035 84431 (by decide +kernel)
theorem j10611 (r : Rules) (d : Data r) : r.good 82035 84431 1627 1880 1206 :=
  r.join (j10609 r d) (j10610 r d) 82035 84431 (by decide +kernel)
theorem j10612 (r : Rules) (d : Data r) : r.good 81959 85004 1889 2100 1140 :=
  r.join (g288_302_41_44 r d) (g302_316_39_42 r d) 81959 85004 (by decide +kernel)
theorem j10613 (r : Rules) (d : Data r) : r.good 82035 84431 1627 2100 2346 :=
  r.join (j10611 r d) (j10612 r d) 82035 84431 (by decide +kernel)
theorem j10614 (r : Rules) (d : Data r) : r.good 81568 84397 2221 2550 1884 :=
  r.join (g329_352_34_37 r d) (g352_372_32_35 r d) 81568 84397 (by decide +kernel)
theorem j10615 (r : Rules) (d : Data r) : r.good 81881 84397 2111 2550 2459 :=
  r.join (g316_329_37_39 r d) (j10614 r d) 81881 84397 (by decide +kernel)
theorem j10616 (r : Rules) (d : Data r) : r.good 82035 84397 1627 2550 4805 :=
  r.join (j10613 r d) (j10615 r d) 82035 84397 (by decide +kernel)
theorem j10617 (r : Rules) (d : Data r) : r.good 81676 86175 2551 2918 2192 :=
  r.join (g372_390_30_33 r d) (g390_421_28_31 r d) 81676 86175 (by decide +kernel)
theorem j10618 (r : Rules) (d : Data r) : r.good 81768 84698 3137 3674 3191 :=
  r.join (g444_478_24_26 r d) (g478_512_22_24 r d) 81768 84698 (by decide +kernel)
theorem j10619 (r : Rules) (d : Data r) : r.good 81768 84698 2927 3674 4254 :=
  r.join (g421_444_26_28 r d) (j10618 r d) 81768 84698 (by decide +kernel)
theorem j10620 (r : Rules) (d : Data r) : r.good 81768 84698 2551 3674 6446 :=
  r.join (j10617 r d) (j10619 r d) 81768 84698 (by decide +kernel)
theorem j10621 (r : Rules) (d : Data r) : r.good 82035 84397 1627 3674 11251 :=
  r.join (j10616 r d) (j10620 r d) 82035 84397 (by decide +kernel)
theorem j10622 (r : Rules) (d : Data r) : r.good 82316 84304 1297 3674 13100 :=
  r.join (j10608 r d) (j10621 r d) 82316 84304 (by decide +kernel)
theorem j10623 (r : Rules) (d : Data r) : r.good 81914 84379 4219 5852 9440 :=
  r.join (g576_672_16_19 r d) (g672_768_14_16 r d) 81914 84379 (by decide +kernel)
theorem j10624 (r : Rules) (d : Data r) : r.good 81914 84379 3677 5852 12450 :=
  r.join (g512_576_19_22 r d) (j10623 r d) 81914 84379 (by decide +kernel)
theorem j10625 (r : Rules) (d : Data r) : r.good 81670 87854 5857 8168 12917 :=
  r.join (g768_896_11_14 r d) (g896_1024_10_12 r d) 81670 87854 (by decide +kernel)
theorem j10626 (r : Rules) (d : Data r) : r.good 81914 84379 3677 8168 25367 :=
  r.join (j10624 r d) (j10625 r d) 81914 84379 (by decide +kernel)
theorem j10627 (r : Rules) (d : Data r) : r.good 82316 84304 1297 8168 38467 :=
  r.join (j10622 r d) (j10626 r d) 82316 84304 (by decide +kernel)
theorem j10628 (r : Rules) (d : Data r) : r.good 77466 89880 8171 12912 27334 :=
  r.join (g1024_1280_7_10 r d) (g1280_1536_6_8 r d) 77466 89880 (by decide +kernel)
theorem j10629 (r : Rules) (d : Data r) : r.good 77466 89880 8171 17882 55803 :=
  r.join (j10628 r d) (j10470 r d) 77466 89880 (by decide +kernel)
theorem j10630 (r : Rules) (d : Data r) : r.good 82316 84304 1297 17882 94270 :=
  r.join (j10627 r d) (j10629 r d) 82316 84304 (by decide +kernel)
theorem j10631 (r : Rules) (d : Data r) : r.good 81596 89454 17891 22962 29314 :=
  r.join (g2048_2304_4_4 r d) (g2304_2560_3_4 r d) 81596 89454 (by decide +kernel)
theorem j10632 (r : Rules) (d : Data r) : r.good 81596 89454 17891 28184 59293 :=
  r.join (j10631 r d) (j10473 r d) 81596 89454 (by decide +kernel)
theorem j10633 (r : Rules) (d : Data r) : r.good 81596 84602 17891 38892 120838 :=
  r.join (j10632 r d) (j10505 r d) 81596 84602 (by decide +kernel)
theorem j10634 (r : Rules) (d : Data r) : r.good 82316 84304 1297 38892 215108 :=
  r.join (j10630 r d) (j10633 r d) 82316 84304 (by decide +kernel)
theorem j10635 (r : Rules) (d : Data r) : r.good 44273 116708 38903 44274 31421 :=
  r.join (g4096_4352_1_2 r d) (g4352_4608_1_2 r d) 44273 116708 (by decide +kernel)
theorem j10636 (r : Rules) (d : Data r) : r.good 49871 88557 38903 49872 63211 :=
  r.join (j10635 r d) (j9579 r d) 49871 88557 (by decide +kernel)
theorem j10637 (r : Rules) (d : Data r) : r.good 60961 88557 38903 60962 127746 :=
  r.join (j10636 r d) (j9975 r d) 60961 88557 (by decide +kernel)
theorem j10638 (r : Rules) (d : Data r) : r.good 82351 156457 78229 82352 24179 :=
  r.join (g7680_7936_1_1 r d) (g7936_8051_1_1 r d) 82351 156457 (by decide +kernel)
theorem j10639 (r : Rules) (d : Data r) : r.good 82351 144961 72481 82352 57358 :=
  r.join (j10508 r d) (j10638 r d) 82351 144961 (by decide +kernel)
theorem j10640 (r : Rules) (d : Data r) : r.good 82351 122001 61001 82352 122996 :=
  r.join (j10323 r d) (j10639 r d) 82351 122001 (by decide +kernel)
theorem j10641 (r : Rules) (d : Data r) : r.good 82351 88557 38903 82352 250742 :=
  r.join (j10637 r d) (j10640 r d) 82351 88557 (by decide +kernel)
theorem j10642 (r : Rules) (d : Data r) : r.good 82351 84304 1297 82352 465850 :=
  r.join (j10634 r d) (j10641 r d) 82351 84304 (by decide +kernel)
theorem block278 (r : Rules) (d : Data r) : r.cover 82353 84302 :=
  r.finish (j10642 r d) 82353 84302 54 (by decide +kernel)
theorem j10643 (r : Rules) (d : Data r) : r.good 83387 87103 1361 1368 82 :=
  r.join (g216_217_61_63 r d) (g217_218_61_63 r d) 83387 87103 (by decide +kernel)
theorem j10644 (r : Rules) (d : Data r) : r.good 84241 86498 1361 1382 165 :=
  r.join (j10643 r d) (g218_220_61_62 r d) 84241 86498 (by decide +kernel)
theorem j10645 (r : Rules) (d : Data r) : r.good 83940 86737 1399 1410 82 :=
  r.join (g220_221_60_61 r d) (g221_222_59_61 r d) 83940 86737 (by decide +kernel)
theorem j10646 (r : Rules) (d : Data r) : r.good 84193 86737 1399 1428 165 :=
  r.join (j10645 r d) (g222_224_59_60 r d) 84193 86737 (by decide +kernel)
theorem j10647 (r : Rules) (d : Data r) : r.good 84241 86498 1361 1428 330 :=
  r.join (j10644 r d) (j10646 r d) 84241 86498 (by decide +kernel)
theorem j10648 (r : Rules) (d : Data r) : r.good 84241 86254 1327 1428 330 :=
  r.join (g215_216_63_64 r d) (j10647 r d) 84241 86254 (by decide +kernel)
theorem j10649 (r : Rules) (d : Data r) : r.good 83114 87168 1429 1434 82 :=
  r.join (g224_225_58_60 r d) (g225_226_58_60 r d) 83114 87168 (by decide +kernel)
theorem j10650 (r : Rules) (d : Data r) : r.good 83847 86788 1459 1472 84 :=
  r.join (g230_231_57_59 r d) (g231_232_57_58 r d) 83847 86788 (by decide +kernel)
theorem j10651 (r : Rules) (d : Data r) : r.good 84274 86339 1439 1472 251 :=
  r.join (g226_230_58_59 r d) (j10650 r d) 84274 86339 (by decide +kernel)
theorem j10652 (r : Rules) (d : Data r) : r.good 84274 86339 1429 1472 333 :=
  r.join (j10649 r d) (j10651 r d) 84274 86339 (by decide +kernel)
theorem j10653 (r : Rules) (d : Data r) : r.good 83048 87378 1481 1484 84 :=
  r.join (g232_233_56_58 r d) (g233_234_56_58 r d) 83048 87378 (by decide +kernel)
theorem j10654 (r : Rules) (d : Data r) : r.good 83272 87378 1481 1488 126 :=
  r.join (j10653 r d) (g234_235_56_58 r d) 83272 87378 (by decide +kernel)
theorem j10655 (r : Rules) (d : Data r) : r.good 83944 86361 1489 1512 168 :=
  r.join (g235_238_56_57 r d) (g238_239_55_57 r d) 83944 86361 (by decide +kernel)
theorem j10656 (r : Rules) (d : Data r) : r.good 83944 86361 1481 1512 294 :=
  r.join (j10654 r d) (j10655 r d) 83944 86361 (by decide +kernel)
theorem j10657 (r : Rules) (d : Data r) : r.good 84274 86339 1429 1512 627 :=
  r.join (j10652 r d) (j10656 r d) 84274 86339 (by decide +kernel)
theorem j10658 (r : Rules) (d : Data r) : r.good 84186 86407 1543 1568 169 :=
  r.join (g241_245_54_55 r d) (g245_246_53_55 r d) 84186 86407 (by decide +kernel)
theorem j10659 (r : Rules) (d : Data r) : r.good 84205 86407 1523 1568 253 :=
  r.join (g239_241_55_56 r d) (j10658 r d) 84205 86407 (by decide +kernel)
theorem j10660 (r : Rules) (d : Data r) : r.good 84292 86453 1597 1622 297 :=
  r.join (g249_250_52_54 r d) (g250_256_52_53 r d) 84292 86453 (by decide +kernel)
theorem j10661 (r : Rules) (d : Data r) : r.good 84292 86404 1571 1622 424 :=
  r.join (g246_249_53_54 r d) (j10660 r d) 84292 86404 (by decide +kernel)
theorem j10662 (r : Rules) (d : Data r) : r.good 84292 86404 1523 1622 677 :=
  r.join (j10659 r d) (j10661 r d) 84292 86404 (by decide +kernel)
theorem j10663 (r : Rules) (d : Data r) : r.good 84292 86339 1429 1622 1304 :=
  r.join (j10657 r d) (j10662 r d) 84292 86339 (by decide +kernel)
theorem j10664 (r : Rules) (d : Data r) : r.good 84292 86254 1327 1622 1634 :=
  r.join (j10648 r d) (j10663 r d) 84292 86254 (by decide +kernel)
theorem j10665 (r : Rules) (d : Data r) : r.good 83487 86760 1627 1638 42 :=
  r.join (g256_257_51_53 r d) (g257_258_51_52 r d) 83487 86760 (by decide +kernel)
theorem j10666 (r : Rules) (d : Data r) : r.good 83487 86760 1627 1658 84 :=
  r.join (j10665 r d) (g258_259_50_52 r d) 83487 86760 (by decide +kernel)
theorem j10667 (r : Rules) (d : Data r) : r.good 83450 86475 1663 1670 84 :=
  r.join (g259_261_50_51 r d) (g261_262_50_51 r d) 83450 86475 (by decide +kernel)
theorem j10668 (r : Rules) (d : Data r) : r.good 83487 86475 1627 1670 168 :=
  r.join (j10666 r d) (j10667 r d) 83487 86475 (by decide +kernel)
theorem j10669 (r : Rules) (d : Data r) : r.good 83741 86342 1693 1722 213 :=
  r.join (g262_266_49_50 r d) (g266_267_48_50 r d) 83741 86342 (by decide +kernel)
theorem j10670 (r : Rules) (d : Data r) : r.good 84144 86649 1723 1754 172 :=
  r.join (g267_268_48_50 r d) (g268_272_48_49 r d) 84144 86649 (by decide +kernel)
theorem j10671 (r : Rules) (d : Data r) : r.good 84144 86342 1693 1754 385 :=
  r.join (j10669 r d) (j10670 r d) 84144 86342 (by decide +kernel)
theorem j10672 (r : Rules) (d : Data r) : r.good 84144 86342 1627 1754 553 :=
  r.join (j10668 r d) (j10671 r d) 84144 86342 (by decide +kernel)
theorem j10673 (r : Rules) (d : Data r) : r.good 84083 87072 1759 1790 172 :=
  r.join (g272_273_47_49 r d) (g273_277_47_48 r d) 84083 87072 (by decide +kernel)
theorem j10674 (r : Rules) (d : Data r) : r.good 84285 86808 1847 1874 173 :=
  r.join (g281_285_45_46 r d) (g285_286_45_46 r d) 84285 86808 (by decide +kernel)
theorem j10675 (r : Rules) (d : Data r) : r.good 84285 86447 1801 1874 346 :=
  r.join (g277_281_46_47 r d) (j10674 r d) 84285 86447 (by decide +kernel)
theorem j10676 (r : Rules) (d : Data r) : r.good 84285 86447 1759 1874 518 :=
  r.join (j10673 r d) (j10675 r d) 84285 86447 (by decide +kernel)
theorem j10677 (r : Rules) (d : Data r) : r.good 84285 86342 1627 1874 1071 :=
  r.join (j10672 r d) (j10676 r d) 84285 86342 (by decide +kernel)
theorem j10678 (r : Rules) (d : Data r) : r.good 84172 86894 1907 1952 261 :=
  r.join (g290_292_44_45 r d) (g292_296_43_44 r d) 84172 86894 (by decide +kernel)
theorem j10679 (r : Rules) (d : Data r) : r.good 84172 86341 1877 1952 435 :=
  r.join (g286_290_44_45 r d) (j10678 r d) 84172 86341 (by decide +kernel)
theorem j10680 (r : Rules) (d : Data r) : r.good 84173 86645 2039 2100 395 :=
  r.join (g307_309_41_42 r d) (g309_316_40_41 r d) 84173 86645 (by decide +kernel)
theorem j10681 (r : Rules) (d : Data r) : r.good 84173 86472 2011 2100 570 :=
  r.join (g303_307_41_42 r d) (j10680 r d) 84173 86472 (by decide +kernel)
theorem j10682 (r : Rules) (d : Data r) : r.good 84173 86472 1973 2100 876 :=
  r.join (g296_303_42_43 r d) (j10681 r d) 84173 86472 (by decide +kernel)
theorem j10683 (r : Rules) (d : Data r) : r.good 84173 86341 1877 2100 1311 :=
  r.join (j10679 r d) (j10682 r d) 84173 86341 (by decide +kernel)
theorem j10684 (r : Rules) (d : Data r) : r.good 84285 86341 1627 2100 2382 :=
  r.join (j10677 r d) (j10683 r d) 84285 86341 (by decide +kernel)
theorem j10685 (r : Rules) (d : Data r) : r.good 84279 86550 2111 2162 397 :=
  r.join (g316_323_39_40 r d) (g323_325_39_40 r d) 84279 86550 (by decide +kernel)
theorem j10686 (r : Rules) (d : Data r) : r.good 83866 86306 2179 2252 400 :=
  r.join (g325_328_38_39 r d) (g328_334_37_38 r d) 83866 86306 (by decide +kernel)
theorem j10687 (r : Rules) (d : Data r) : r.good 84101 86306 2179 2274 533 :=
  r.join (j10686 r d) (g334_337_37_38 r d) 84101 86306 (by decide +kernel)
theorem j10688 (r : Rules) (d : Data r) : r.good 84279 86306 2111 2274 930 :=
  r.join (j10685 r d) (j10687 r d) 84279 86306 (by decide +kernel)
theorem j10689 (r : Rules) (d : Data r) : r.good 83965 86320 2333 2400 582 :=
  r.join (g343_354_35_36 r d) (g354_356_35_36 r d) 83965 86320 (by decide +kernel)
theorem j10690 (r : Rules) (d : Data r) : r.good 83919 86665 2503 2622 634 :=
  r.join (g366_371_33_34 r d) (g371_380_32_33 r d) 83919 86665 (by decide +kernel)
theorem j10691 (r : Rules) (d : Data r) : r.good 84218 86665 2411 2622 1084 :=
  r.join (g356_366_34_35 r d) (j10690 r d) 84218 86665 (by decide +kernel)
theorem j10692 (r : Rules) (d : Data r) : r.good 84218 86320 2333 2622 1666 :=
  r.join (j10689 r d) (j10691 r d) 84218 86320 (by decide +kernel)
theorem j10693 (r : Rules) (d : Data r) : r.good 84218 86320 2281 2622 1933 :=
  r.join (g337_343_36_37 r d) (j10692 r d) 84218 86320 (by decide +kernel)
theorem j10694 (r : Rules) (d : Data r) : r.good 84279 86306 2111 2622 2863 :=
  r.join (j10688 r d) (j10693 r d) 84279 86306 (by decide +kernel)
theorem j10695 (r : Rules) (d : Data r) : r.good 84285 86306 1627 2622 5245 :=
  r.join (j10684 r d) (j10694 r d) 84285 86306 (by decide +kernel)
theorem j10696 (r : Rules) (d : Data r) : r.good 84090 86751 2689 2804 822 :=
  r.join (g389_393_31_32 r d) (g393_408_30_31 r d) 84090 86751 (by decide +kernel)
theorem j10697 (r : Rules) (d : Data r) : r.good 84090 86751 2633 2804 1231 :=
  r.join (g380_389_31_32 r d) (j10696 r d) 84090 86751 (by decide +kernel)
theorem j10698 (r : Rules) (d : Data r) : r.good 83188 86369 2879 3080 1106 :=
  r.join (g415_428_28_29 r d) (g428_439_27_28 r d) 83188 86369 (by decide +kernel)
theorem j10699 (r : Rules) (d : Data r) : r.good 83188 86369 2819 3080 1427 :=
  r.join (g408_415_29_30 r d) (j10698 r d) 83188 86369 (by decide +kernel)
theorem j10700 (r : Rules) (d : Data r) : r.good 83188 86323 2819 3182 1891 :=
  r.join (j10699 r d) (g439_449_26_27 r d) 83188 86323 (by decide +kernel)
theorem j10701 (r : Rules) (d : Data r) : r.good 84090 86323 2633 3182 3122 :=
  r.join (j10697 r d) (j10700 r d) 84090 86323 (by decide +kernel)
theorem j10702 (r : Rules) (d : Data r) : r.good 83225 86605 3217 3414 1215 :=
  r.join (g453_468_25_26 r d) (g468_479_24_25 r d) 83225 86605 (by decide +kernel)
theorem j10703 (r : Rules) (d : Data r) : r.good 83434 86605 3187 3414 1401 :=
  r.join (g449_453_26_27 r d) (j10702 r d) 83434 86605 (by decide +kernel)
theorem j10704 (r : Rules) (d : Data r) : r.good 83976 87774 3433 3582 988 :=
  r.join (g479_488_24_25 r d) (g488_500_23_24 r d) 83976 87774 (by decide +kernel)
theorem j10705 (r : Rules) (d : Data r) : r.good 83329 87143 3583 3674 567 :=
  r.join (g500_506_23_24 r d) (g506_512_22_23 r d) 83329 87143 (by decide +kernel)
theorem j10706 (r : Rules) (d : Data r) : r.good 83976 87143 3433 3674 1555 :=
  r.join (j10704 r d) (j10705 r d) 83976 87143 (by decide +kernel)
theorem j10707 (r : Rules) (d : Data r) : r.good 83976 86605 3187 3674 2956 :=
  r.join (j10703 r d) (j10706 r d) 83976 86605 (by decide +kernel)
theorem j10708 (r : Rules) (d : Data r) : r.good 84090 86323 2633 3674 6078 :=
  r.join (j10701 r d) (j10707 r d) 84090 86323 (by decide +kernel)
theorem j10709 (r : Rules) (d : Data r) : r.good 84285 86306 1627 3674 11323 :=
  r.join (j10695 r d) (j10708 r d) 84285 86306 (by decide +kernel)
theorem j10710 (r : Rules) (d : Data r) : r.good 84292 86254 1327 3674 12957 :=
  r.join (j10664 r d) (j10709 r d) 84292 86254 (by decide +kernel)
theorem j10711 (r : Rules) (d : Data r) : r.good 83666 87882 3677 3924 1427 :=
  r.join (g512_528_22_23 r d) (g528_543_21_22 r d) 83666 87882 (by decide +kernel)
theorem j10712 (r : Rules) (d : Data r) : r.good 83666 86437 3677 4160 2817 :=
  r.join (j10711 r d) (g543_572_20_21 r d) 83666 86437 (by decide +kernel)
theorem j10713 (r : Rules) (d : Data r) : r.good 83429 87716 4177 4584 2273 :=
  r.join (g572_597_19_20 r d) (g597_619_18_19 r d) 83429 87716 (by decide +kernel)
theorem j10714 (r : Rules) (d : Data r) : r.good 83666 86437 3677 4584 5090 :=
  r.join (j10712 r d) (j10713 r d) 83666 86437 (by decide +kernel)
theorem j10715 (r : Rules) (d : Data r) : r.good 83827 87228 4591 5148 3233 :=
  r.join (g619_657_17_18 r d) (g657_685_16_17 r d) 83827 87228 (by decide +kernel)
theorem j10716 (r : Rules) (d : Data r) : r.good 82605 87600 5153 5852 4125 :=
  r.join (g685_727_15_16 r d) (g727_768_14_15 r d) 82605 87600 (by decide +kernel)
theorem j10717 (r : Rules) (d : Data r) : r.good 83827 87228 4591 5852 7358 :=
  r.join (j10715 r d) (j10716 r d) 83827 87228 (by decide +kernel)
theorem j10718 (r : Rules) (d : Data r) : r.good 83827 86437 3677 5852 12448 :=
  r.join (j10714 r d) (j10717 r d) 83827 86437 (by decide +kernel)
theorem j10719 (r : Rules) (d : Data r) : r.good 83057 87854 5857 6842 5607 :=
  r.join (g768_832_13_14 r d) (g832_880_12_13 r d) 83057 87854 (by decide +kernel)
theorem j10720 (r : Rules) (d : Data r) : r.good 82753 89140 6857 8168 7361 :=
  r.join (g880_952_11_12 r d) (g952_1024_10_11 r d) 82753 89140 (by decide +kernel)
theorem j10721 (r : Rules) (d : Data r) : r.good 83057 87854 5857 8168 12968 :=
  r.join (j10719 r d) (j10720 r d) 83057 87854 (by decide +kernel)
theorem j10722 (r : Rules) (d : Data r) : r.good 83827 86437 3677 8168 25416 :=
  r.join (j10718 r d) (j10721 r d) 83827 86437 (by decide +kernel)
theorem j10723 (r : Rules) (d : Data r) : r.good 84292 86254 1327 8168 38373 :=
  r.join (j10710 r d) (j10722 r d) 84292 86254 (by decide +kernel)
theorem j10724 (r : Rules) (d : Data r) : r.good 83871 89880 8171 10464 13497 :=
  r.join (g1024_1152_9_10 r d) (g1152_1280_8_9 r d) 83871 89880 (by decide +kernel)
theorem j10725 (r : Rules) (d : Data r) : r.good 82201 94215 10477 12912 13837 :=
  r.join (g1280_1408_7_8 r d) (g1408_1536_6_7 r d) 82201 94215 (by decide +kernel)
theorem j10726 (r : Rules) (d : Data r) : r.good 83871 89880 8171 12912 27334 :=
  r.join (j10724 r d) (j10725 r d) 83871 89880 (by decide +kernel)
theorem j10727 (r : Rules) (d : Data r) : r.good 83871 89880 8171 17882 55803 :=
  r.join (j10726 r d) (j10470 r d) 83871 89880 (by decide +kernel)
theorem j10728 (r : Rules) (d : Data r) : r.good 84292 86254 1327 17882 94176 :=
  r.join (j10723 r d) (j10727 r d) 84292 86254 (by decide +kernel)
theorem j10729 (r : Rules) (d : Data r) : r.good 66974 92612 28201 33488 30538 :=
  r.join (g3072_3328_2_3 r d) (g3328_3584_2_2 r d) 66974 92612 (by decide +kernel)
theorem j10730 (r : Rules) (d : Data r) : r.good 77782 92612 28201 38892 61545 :=
  r.join (j10729 r d) (j10504 r d) 77782 92612 (by decide +kernel)
theorem j10731 (r : Rules) (d : Data r) : r.good 81596 89454 17891 38892 120838 :=
  r.join (j10632 r d) (j10730 r d) 81596 89454 (by decide +kernel)
theorem j10732 (r : Rules) (d : Data r) : r.good 84292 86254 1327 38892 215014 :=
  r.join (j10728 r d) (j10731 r d) 84292 86254 (by decide +kernel)
theorem j10733 (r : Rules) (d : Data r) : r.good 83234 116708 38903 44274 31421 :=
  r.join (g4096_4352_2_2 r d) (g4352_4608_1_2 r d) 83234 116708 (by decide +kernel)
theorem j10734 (r : Rules) (d : Data r) : r.good 83234 88557 38903 49872 63211 :=
  r.join (j10733 r d) (j9579 r d) 83234 88557 (by decide +kernel)
theorem j10735 (r : Rules) (d : Data r) : r.good 83234 88557 38903 60962 127746 :=
  r.join (j10734 r d) (j9975 r d) 83234 88557 (by decide +kernel)
theorem j10736 (r : Rules) (d : Data r) : r.good 84047 156457 78229 84048 33397 :=
  r.join (g7680_7936_1_1 r d) (g7936_8192_1_1 r d) 84047 156457 (by decide +kernel)
theorem j10737 (r : Rules) (d : Data r) : r.good 84047 144961 72481 84048 66576 :=
  r.join (j10508 r d) (j10736 r d) 84047 144961 (by decide +kernel)
theorem j10738 (r : Rules) (d : Data r) : r.good 84047 122001 61001 84048 132214 :=
  r.join (j10323 r d) (j10737 r d) 84047 122001 (by decide +kernel)
theorem j10739 (r : Rules) (d : Data r) : r.good 84047 88557 38903 84048 259960 :=
  r.join (j10735 r d) (j10738 r d) 84047 88557 (by decide +kernel)
theorem j10740 (r : Rules) (d : Data r) : r.good 84292 86254 1327 84048 474974 :=
  r.join (j10732 r d) (j10739 r d) 84292 86254 (by decide +kernel)
theorem j10741 (r : Rules) (d : Data r) : r.good 84299 86254 1327 84300 476479 :=
  r.join (j10740 r d) (g8192_8215_1_1 r d) 84299 86254 (by decide +kernel)
theorem block279 (r : Rules) (d : Data r) : r.cover 84303 86252 :=
  r.finish (j10741 r d) 84303 86252 54 (by decide +kernel)
theorem j10742 (r : Rules) (d : Data r) : r.good 85727 88766 1409 1494 629 :=
  r.join (g221_230_59_62 r d) (g230_237_57_60 r d) 85727 88766 (by decide +kernel)
theorem j10743 (r : Rules) (d : Data r) : r.good 85913 88292 1499 1622 721 :=
  r.join (g237_242_55_58 r d) (g242_256_53_56 r d) 85913 88292 (by decide +kernel)
theorem j10744 (r : Rules) (d : Data r) : r.good 85913 88292 1409 1622 1350 :=
  r.join (j10742 r d) (j10743 r d) 85913 88292 (by decide +kernel)
theorem j10745 (r : Rules) (d : Data r) : r.good 85913 88292 1361 1622 1558 :=
  r.join (g216_221_61_64 r d) (j10744 r d) 85913 88292 (by decide +kernel)
theorem j10746 (r : Rules) (d : Data r) : r.good 86150 88350 1627 1724 428 :=
  r.join (g256_260_51_54 r d) (g260_268_50_52 r d) 86150 88350 (by decide +kernel)
theorem j10747 (r : Rules) (d : Data r) : r.good 85882 88382 1733 1868 647 :=
  r.join (g268_276_48_50 r d) (g276_284_46_49 r d) 85882 88382 (by decide +kernel)
theorem j10748 (r : Rules) (d : Data r) : r.good 86150 88350 1627 1868 1075 :=
  r.join (j10746 r d) (j10747 r d) 86150 88350 (by decide +kernel)
theorem j10749 (r : Rules) (d : Data r) : r.good 85160 88825 1931 2130 1053 :=
  r.join (g292_306_42_45 r d) (g306_319_40_43 r d) 85160 88825 (by decide +kernel)
theorem j10750 (r : Rules) (d : Data r) : r.good 86085 88825 1871 2130 1357 :=
  r.join (g284_292_45_47 r d) (j10749 r d) 86085 88825 (by decide +kernel)
theorem j10751 (r : Rules) (d : Data r) : r.good 86150 88350 1627 2130 2432 :=
  r.join (j10748 r d) (j10750 r d) 86150 88350 (by decide +kernel)
theorem j10752 (r : Rules) (d : Data r) : r.good 86148 88762 2243 2580 1930 :=
  r.join (g332_355_36_39 r d) (g355_375_33_36 r d) 86148 88762 (by decide +kernel)
theorem j10753 (r : Rules) (d : Data r) : r.good 86148 88762 2131 2580 2462 :=
  r.join (g319_332_38_41 r d) (j10752 r d) 86148 88762 (by decide +kernel)
theorem j10754 (r : Rules) (d : Data r) : r.good 86150 88350 1627 2580 4894 :=
  r.join (j10751 r d) (j10753 r d) 86150 88350 (by decide +kernel)
theorem j10755 (r : Rules) (d : Data r) : r.good 85231 89462 2591 2940 2147 :=
  r.join (g375_393_31_34 r d) (g393_423_29_32 r d) 85231 89462 (by decide +kernel)
theorem j10756 (r : Rules) (d : Data r) : r.good 85325 88675 3167 3674 3098 :=
  r.join (g446_479_25_27 r d) (g479_512_23_25 r d) 85325 88675 (by decide +kernel)
theorem j10757 (r : Rules) (d : Data r) : r.good 85401 88589 2953 3674 4116 :=
  r.join (g423_446_27_29 r d) (j10756 r d) 85401 88589 (by decide +kernel)
theorem j10758 (r : Rules) (d : Data r) : r.good 85401 88589 2591 3674 6263 :=
  r.join (j10755 r d) (j10757 r d) 85401 88589 (by decide +kernel)
theorem j10759 (r : Rules) (d : Data r) : r.good 86150 88350 1627 3674 11157 :=
  r.join (j10754 r d) (j10758 r d) 86150 88350 (by decide +kernel)
theorem j10760 (r : Rules) (d : Data r) : r.good 86150 88292 1361 3674 12715 :=
  r.join (j10745 r d) (j10759 r d) 86150 88292 (by decide +kernel)
theorem j10761 (r : Rules) (d : Data r) : r.good 85357 88598 4219 5852 9440 :=
  r.join (g576_672_17_20 r d) (g672_768_14_17 r d) 85357 88598 (by decide +kernel)
theorem j10762 (r : Rules) (d : Data r) : r.good 85357 88247 3677 5852 12450 :=
  r.join (g512_576_20_23 r d) (j10761 r d) 85357 88247 (by decide +kernel)
theorem j10763 (r : Rules) (d : Data r) : r.good 83724 90778 5857 8168 12917 :=
  r.join (g768_896_12_15 r d) (g896_1024_10_12 r d) 83724 90778 (by decide +kernel)
theorem j10764 (r : Rules) (d : Data r) : r.good 85357 88247 3677 8168 25367 :=
  r.join (j10762 r d) (j10763 r d) 85357 88247 (by decide +kernel)
theorem j10765 (r : Rules) (d : Data r) : r.good 86150 88247 1361 8168 38082 :=
  r.join (j10760 r d) (j10764 r d) 86150 88247 (by decide +kernel)
theorem j10766 (r : Rules) (d : Data r) : r.good 83704 89880 8171 12912 27334 :=
  r.join (g1024_1280_8_10 r d) (g1280_1536_6_8 r d) 83704 89880 (by decide +kernel)
theorem j10767 (r : Rules) (d : Data r) : r.good 83704 89880 8171 17882 55803 :=
  r.join (j10766 r d) (j10470 r d) 83704 89880 (by decide +kernel)
theorem j10768 (r : Rules) (d : Data r) : r.good 86150 88247 1361 17882 93885 :=
  r.join (j10765 r d) (j10767 r d) 86150 88247 (by decide +kernel)
theorem j10769 (r : Rules) (d : Data r) : r.good 84549 91851 22963 28184 29979 :=
  r.join (g2560_2816_3_3 r d) (g2816_3072_3_3 r d) 84549 91851 (by decide +kernel)
theorem j10770 (r : Rules) (d : Data r) : r.good 84549 89454 17891 28184 59293 :=
  r.join (j10631 r d) (j10769 r d) 84549 89454 (by decide +kernel)
theorem j10771 (r : Rules) (d : Data r) : r.good 84549 89454 17891 38892 120838 :=
  r.join (j10770 r d) (j10730 r d) 84549 89454 (by decide +kernel)
theorem j10772 (r : Rules) (d : Data r) : r.good 86150 88247 1361 38892 214723 :=
  r.join (j10768 r d) (j10771 r d) 86150 88247 (by decide +kernel)
theorem j10773 (r : Rules) (d : Data r) : r.good 86150 88247 1361 84048 474683 :=
  r.join (j10772 r d) (j10739 r d) 86150 88247 (by decide +kernel)
theorem j10774 (r : Rules) (d : Data r) : r.good 86249 88247 1361 86250 487260 :=
  r.join (j10773 r d) (g8192_8384_1_1 r d) 86249 88247 (by decide +kernel)
theorem block280 (r : Rules) (d : Data r) : r.cover 86253 88202 :=
  r.finish (j10774 r d) 86253 88202 54 (by decide +kernel)
theorem j10775 (r : Rules) (d : Data r) : r.good 87379 90278 1399 1482 377 :=
  r.join (g220_225_61_64 r d) (g225_233_59_62 r d) 87379 90278 (by decide +kernel)
theorem j10776 (r : Rules) (d : Data r) : r.good 87534 90421 1523 1622 637 :=
  r.join (g239_244_56_59 r d) (g244_256_54_57 r d) 87534 90421 (by decide +kernel)
theorem j10777 (r : Rules) (d : Data r) : r.good 87638 90421 1483 1622 805 :=
  r.join (g233_239_58_60 r d) (j10776 r d) 87638 90421 (by decide +kernel)
theorem j10778 (r : Rules) (d : Data r) : r.good 87638 90278 1399 1622 1182 :=
  r.join (j10775 r d) (j10777 r d) 87638 90278 (by decide +kernel)
theorem j10779 (r : Rules) (d : Data r) : r.good 88139 91111 1627 1724 428 :=
  r.join (g256_260_53_55 r d) (g260_268_51_54 r d) 88139 91111 (by decide +kernel)
theorem j10780 (r : Rules) (d : Data r) : r.good 87749 91238 1733 1868 647 :=
  r.join (g268_276_49_52 r d) (g276_284_47_50 r d) 87749 91238 (by decide +kernel)
theorem j10781 (r : Rules) (d : Data r) : r.good 88139 91111 1627 1868 1075 :=
  r.join (j10779 r d) (j10780 r d) 88139 91111 (by decide +kernel)
theorem j10782 (r : Rules) (d : Data r) : r.good 87289 90756 1931 2130 1053 :=
  r.join (g292_306_43_46 r d) (g306_319_41_44 r d) 87289 90756 (by decide +kernel)
theorem j10783 (r : Rules) (d : Data r) : r.good 87998 90756 1871 2130 1357 :=
  r.join (g284_292_46_48 r d) (j10782 r d) 87998 90756 (by decide +kernel)
theorem j10784 (r : Rules) (d : Data r) : r.good 88139 90756 1627 2130 2432 :=
  r.join (j10781 r d) (j10783 r d) 88139 90756 (by decide +kernel)
theorem j10785 (r : Rules) (d : Data r) : r.good 87321 91632 2131 2334 1067 :=
  r.join (g319_332_39_42 r d) (g332_344_37_40 r d) 87321 91632 (by decide +kernel)
theorem j10786 (r : Rules) (d : Data r) : r.good 87747 91220 2339 2660 1759 :=
  r.join (g344_365_35_38 r d) (g365_384_33_36 r d) 87747 91220 (by decide +kernel)
theorem j10787 (r : Rules) (d : Data r) : r.good 87747 91220 2131 2660 2826 :=
  r.join (j10785 r d) (j10786 r d) 87747 91220 (by decide +kernel)
theorem j10788 (r : Rules) (d : Data r) : r.good 88139 90756 1627 2660 5258 :=
  r.join (j10784 r d) (j10787 r d) 88139 90756 (by decide +kernel)
theorem j10789 (r : Rules) (d : Data r) : r.good 86370 90541 2663 3084 2525 :=
  r.join (g384_416_30_33 r d) (g416_440_28_31 r d) 86370 90541 (by decide +kernel)
theorem j10790 (r : Rules) (d : Data r) : r.good 88152 91556 3089 3674 3283 :=
  r.join (g440_476_26_29 r d) (g476_512_24_26 r d) 88152 91556 (by decide +kernel)
theorem j10791 (r : Rules) (d : Data r) : r.good 88152 90541 2663 3674 5808 :=
  r.join (j10789 r d) (j10790 r d) 88152 90541 (by decide +kernel)
theorem j10792 (r : Rules) (d : Data r) : r.good 88152 90541 1627 3674 11066 :=
  r.join (j10788 r d) (j10791 r d) 88152 90541 (by decide +kernel)
theorem j10793 (r : Rules) (d : Data r) : r.good 88152 90278 1399 3674 12248 :=
  r.join (j10778 r d) (j10792 r d) 88152 90278 (by decide +kernel)
theorem j10794 (r : Rules) (d : Data r) : r.good 86438 90412 3677 4422 4168 :=
  r.join (g512_544_22_24 r d) (g544_600_19_22 r d) 86438 90412 (by decide +kernel)
theorem j10795 (r : Rules) (d : Data r) : r.good 87765 92645 4423 5852 8281 :=
  r.join (g600_684_17_20 r d) (g684_768_15_17 r d) 87765 92645 (by decide +kernel)
theorem j10796 (r : Rules) (d : Data r) : r.good 87765 90412 3677 5852 12449 :=
  r.join (j10794 r d) (j10795 r d) 87765 90412 (by decide +kernel)
theorem j10797 (r : Rules) (d : Data r) : r.good 87765 90412 3677 8168 25366 :=
  r.join (j10796 r d) (j10763 r d) 87765 90412 (by decide +kernel)
theorem j10798 (r : Rules) (d : Data r) : r.good 88152 90278 1399 8168 37614 :=
  r.join (j10793 r d) (j10797 r d) 88152 90278 (by decide +kernel)
theorem j10799 (r : Rules) (d : Data r) : r.good 83704 94292 8171 12912 27334 :=
  r.join (g1024_1280_8_11 r d) (g1280_1536_6_8 r d) 83704 94292 (by decide +kernel)
theorem j10800 (r : Rules) (d : Data r) : r.good 83704 90418 8171 17882 55803 :=
  r.join (j10799 r d) (j10470 r d) 83704 90418 (by decide +kernel)
theorem j10801 (r : Rules) (d : Data r) : r.good 88152 90278 1399 17882 93417 :=
  r.join (j10798 r d) (j10800 r d) 88152 90278 (by decide +kernel)
theorem j10802 (r : Rules) (d : Data r) : r.good 81596 102034 17891 22962 29314 :=
  r.join (g2048_2304_4_5 r d) (g2304_2560_3_4 r d) 81596 102034 (by decide +kernel)
theorem j10803 (r : Rules) (d : Data r) : r.good 84549 91851 17891 28184 59293 :=
  r.join (j10802 r d) (j10769 r d) 84549 91851 (by decide +kernel)
theorem j10804 (r : Rules) (d : Data r) : r.good 84549 91851 17891 38892 120838 :=
  r.join (j10803 r d) (j10730 r d) 84549 91851 (by decide +kernel)
theorem j10805 (r : Rules) (d : Data r) : r.good 88152 90278 1399 38892 214255 :=
  r.join (j10801 r d) (j10804 r d) 88152 90278 (by decide +kernel)
theorem j10806 (r : Rules) (d : Data r) : r.good 49871 94297 44279 49872 31790 :=
  r.join (g4608_4864_1_2 r d) (g4864_5120_1_1 r d) 49871 94297 (by decide +kernel)
theorem j10807 (r : Rules) (d : Data r) : r.good 83234 94297 38903 49872 63211 :=
  r.join (j10733 r d) (j10806 r d) 83234 94297 (by decide +kernel)
theorem j10808 (r : Rules) (d : Data r) : r.good 83234 94297 38903 60962 127746 :=
  r.join (j10807 r d) (j9975 r d) 83234 94297 (by decide +kernel)
theorem j10809 (r : Rules) (d : Data r) : r.good 84047 94297 38903 84048 259960 :=
  r.join (j10808 r d) (j10738 r d) 84047 94297 (by decide +kernel)
theorem j10810 (r : Rules) (d : Data r) : r.good 88152 90278 1399 84048 474215 :=
  r.join (j10805 r d) (j10809 r d) 88152 90278 (by decide +kernel)
theorem j10811 (r : Rules) (d : Data r) : r.good 88177 168105 84053 88178 23737 :=
  r.join (g8192_8448_1_1 r d) (g8448_8554_1_1 r d) 88177 168105 (by decide +kernel)
theorem j10812 (r : Rules) (d : Data r) : r.good 88177 90278 1399 88178 497952 :=
  r.join (j10810 r d) (j10811 r d) 88177 90278 (by decide +kernel)
theorem block281 (r : Rules) (d : Data r) : r.cover 88203 90152 :=
  r.finish (j10812 r d) 88203 90152 54 (by decide +kernel)
theorem j10813 (r : Rules) (d : Data r) : r.good 89940 92494 1423 1500 503 :=
  r.join (g222_231_61_64 r d) (g231_238_60_62 r d) 89940 92494 (by decide +kernel)
theorem j10814 (r : Rules) (d : Data r) : r.good 89547 92170 1511 1622 679 :=
  r.join (g238_247_57_60 r d) (g247_256_55_58 r d) 89547 92170 (by decide +kernel)
theorem j10815 (r : Rules) (d : Data r) : r.good 89940 92170 1423 1622 1182 :=
  r.join (j10813 r d) (j10814 r d) 89940 92170 (by decide +kernel)
theorem j10816 (r : Rules) (d : Data r) : r.good 89941 92738 1627 1754 557 :=
  r.join (g256_264_53_56 r d) (g264_272_51_54 r d) 89941 92738 (by decide +kernel)
theorem j10817 (r : Rules) (d : Data r) : r.good 89327 93226 1759 1880 606 :=
  r.join (g272_280_49_52 r d) (g280_288_47_50 r d) 89327 93226 (by decide +kernel)
theorem j10818 (r : Rules) (d : Data r) : r.good 89941 92738 1627 1880 1163 :=
  r.join (j10816 r d) (j10817 r d) 89941 92738 (by decide +kernel)
theorem j10819 (r : Rules) (d : Data r) : r.good 89955 92137 1889 2100 1140 :=
  r.join (g288_302_45_48 r d) (g302_316_42_45 r d) 89955 92137 (by decide +kernel)
theorem j10820 (r : Rules) (d : Data r) : r.good 89955 92137 1627 2100 2303 :=
  r.join (j10818 r d) (j10819 r d) 89955 92137 (by decide +kernel)
theorem j10821 (r : Rules) (d : Data r) : r.good 89583 92883 2111 2298 976 :=
  r.join (g316_329_40_43 r d) (g329_341_39_41 r d) 89583 92883 (by decide +kernel)
theorem j10822 (r : Rules) (d : Data r) : r.good 89998 92359 2309 2648 1802 :=
  r.join (g341_363_36_39 r d) (g363_382_34_37 r d) 89998 92359 (by decide +kernel)
theorem j10823 (r : Rules) (d : Data r) : r.good 89998 92359 2111 2648 2778 :=
  r.join (j10821 r d) (j10822 r d) 89998 92359 (by decide +kernel)
theorem j10824 (r : Rules) (d : Data r) : r.good 89998 92137 1627 2648 5081 :=
  r.join (j10820 r d) (j10823 r d) 89998 92137 (by decide +kernel)
theorem j10825 (r : Rules) (d : Data r) : r.good 89407 92127 2657 3084 2662 :=
  r.join (g382_415_31_34 r d) (g415_440_29_31 r d) 89407 92127 (by decide +kernel)
theorem j10826 (r : Rules) (d : Data r) : r.good 88152 92669 3089 3674 3283 :=
  r.join (g440_476_26_29 r d) (g476_512_24_27 r d) 88152 92669 (by decide +kernel)
theorem j10827 (r : Rules) (d : Data r) : r.good 89407 92127 2657 3674 5945 :=
  r.join (j10825 r d) (j10826 r d) 89407 92127 (by decide +kernel)
theorem j10828 (r : Rules) (d : Data r) : r.good 89998 92127 1627 3674 11026 :=
  r.join (j10824 r d) (j10827 r d) 89998 92127 (by decide +kernel)
theorem j10829 (r : Rules) (d : Data r) : r.good 89998 92127 1423 3674 12208 :=
  r.join (j10815 r d) (j10828 r d) 89998 92127 (by decide +kernel)
theorem j10830 (r : Rules) (d : Data r) : r.good 88420 94343 3677 4422 4168 :=
  r.join (g512_544_22_25 r d) (g544_600_20_23 r d) 88420 94343 (by decide +kernel)
theorem j10831 (r : Rules) (d : Data r) : r.good 88420 92645 3677 5852 12449 :=
  r.join (j10830 r d) (j10795 r d) 88420 92645 (by decide +kernel)
theorem j10832 (r : Rules) (d : Data r) : r.good 89837 93711 5857 8168 12969 :=
  r.join (g768_896_12_15 r d) (g896_1024_11_13 r d) 89837 93711 (by decide +kernel)
theorem j10833 (r : Rules) (d : Data r) : r.good 89837 92645 3677 8168 25418 :=
  r.join (j10831 r d) (j10832 r d) 89837 92645 (by decide +kernel)
theorem j10834 (r : Rules) (d : Data r) : r.good 89998 92127 1423 8168 37626 :=
  r.join (j10829 r d) (j10833 r d) 89998 92127 (by decide +kernel)
theorem j10835 (r : Rules) (d : Data r) : r.good 89405 92153 12917 17882 28469 :=
  r.join (g1536_1792_5_7 r d) (g1792_2048_5_5 r d) 89405 92153 (by decide +kernel)
theorem j10836 (r : Rules) (d : Data r) : r.good 89405 92153 8171 17882 55803 :=
  r.join (j10799 r d) (j10835 r d) 89405 92153 (by decide +kernel)
theorem j10837 (r : Rules) (d : Data r) : r.good 89998 92127 1423 17882 93429 :=
  r.join (j10834 r d) (j10836 r d) 89998 92127 (by decide +kernel)
theorem j10838 (r : Rules) (d : Data r) : r.good 84549 102355 22963 28184 29979 :=
  r.join (g2560_2816_3_4 r d) (g2816_3072_3_3 r d) 84549 102355 (by decide +kernel)
theorem j10839 (r : Rules) (d : Data r) : r.good 84549 102034 17891 28184 59293 :=
  r.join (j10802 r d) (j10838 r d) 84549 102034 (by decide +kernel)
theorem j10840 (r : Rules) (d : Data r) : r.good 84549 92612 17891 38892 120838 :=
  r.join (j10839 r d) (j10730 r d) 84549 92612 (by decide +kernel)
theorem j10841 (r : Rules) (d : Data r) : r.good 89998 92127 1423 38892 214267 :=
  r.join (j10837 r d) (j10840 r d) 89998 92127 (by decide +kernel)
theorem j10842 (r : Rules) (d : Data r) : r.good 88546 116708 38903 44274 31421 :=
  r.join (g4096_4352_2_2 r d) (g4352_4608_2_2 r d) 88546 116708 (by decide +kernel)
theorem j10843 (r : Rules) (d : Data r) : r.good 88546 94297 38903 49872 63211 :=
  r.join (j10842 r d) (j10806 r d) 88546 94297 (by decide +kernel)
theorem j10844 (r : Rules) (d : Data r) : r.good 88546 94297 38903 60962 127746 :=
  r.join (j10843 r d) (j9975 r d) 88546 94297 (by decide +kernel)
theorem j10845 (r : Rules) (d : Data r) : r.good 88546 94297 38903 84048 259960 :=
  r.join (j10844 r d) (j10738 r d) 88546 94297 (by decide +kernel)
theorem j10846 (r : Rules) (d : Data r) : r.good 89998 92127 1423 84048 474227 :=
  r.join (j10841 r d) (j10845 r d) 89998 92127 (by decide +kernel)
theorem j10847 (r : Rules) (d : Data r) : r.good 89909 168105 84053 89910 33603 :=
  r.join (g8192_8448_1_1 r d) (g8448_8704_1_1 r d) 89909 168105 (by decide +kernel)
theorem j10848 (r : Rules) (d : Data r) : r.good 90149 168105 84053 90150 35248 :=
  r.join (j10847 r d) (g8704_8729_1_1 r d) 90149 168105 (by decide +kernel)
theorem j10849 (r : Rules) (d : Data r) : r.good 90149 92127 1423 90150 509475 :=
  r.join (j10846 r d) (j10848 r d) 90149 92127 (by decide +kernel)
theorem block282 (r : Rules) (d : Data r) : r.cover 90153 92102 :=
  r.finish (j10849 r d) 90153 92102 54 (by decide +kernel)
theorem j10850 (r : Rules) (d : Data r) : r.good 91814 94122 1543 1622 637 :=
  r.join (g241_249_58_60 r d) (g249_256_56_58 r d) 91814 94122 (by decide +kernel)
theorem j10851 (r : Rules) (d : Data r) : r.good 91860 94122 1489 1622 805 :=
  r.join (g235_241_60_63 r d) (j10850 r d) 91860 94122 (by decide +kernel)
theorem j10852 (r : Rules) (d : Data r) : r.good 91860 94054 1447 1622 1057 :=
  r.join (g227_235_61_64 r d) (j10851 r d) 91860 94054 (by decide +kernel)
theorem j10853 (r : Rules) (d : Data r) : r.good 91638 94365 1627 1754 600 :=
  r.join (g256_264_54_57 r d) (g264_272_52_55 r d) 91638 94365 (by decide +kernel)
theorem j10854 (r : Rules) (d : Data r) : r.good 92071 94985 1759 1880 606 :=
  r.join (g272_280_50_53 r d) (g280_288_49_51 r d) 92071 94985 (by decide +kernel)
theorem j10855 (r : Rules) (d : Data r) : r.good 92071 94365 1627 1880 1206 :=
  r.join (j10853 r d) (j10854 r d) 92071 94365 (by decide +kernel)
theorem j10856 (r : Rules) (d : Data r) : r.good 91954 94140 1889 2100 1140 :=
  r.join (g288_302_46_49 r d) (g302_316_43_46 r d) 91954 94140 (by decide +kernel)
theorem j10857 (r : Rules) (d : Data r) : r.good 92071 94140 1627 2100 2346 :=
  r.join (j10855 r d) (j10856 r d) 92071 94140 (by decide +kernel)
theorem j10858 (r : Rules) (d : Data r) : r.good 91880 94994 2111 2298 976 :=
  r.join (g316_329_41_44 r d) (g329_341_40_42 r d) 91880 94994 (by decide +kernel)
theorem j10859 (r : Rules) (d : Data r) : r.good 91836 94668 2309 2552 1393 :=
  r.join (g341_363_37_40 r d) (g363_373_36_38 r d) 91836 94668 (by decide +kernel)
theorem j10860 (r : Rules) (d : Data r) : r.good 91880 94668 2111 2552 2369 :=
  r.join (j10858 r d) (j10859 r d) 91880 94668 (by decide +kernel)
theorem j10861 (r : Rules) (d : Data r) : r.good 92071 94140 1627 2552 4715 :=
  r.join (j10857 r d) (j10860 r d) 92071 94140 (by decide +kernel)
theorem j10862 (r : Rules) (d : Data r) : r.good 91562 94464 2557 2928 2238 :=
  r.join (g373_391_34_36 r d) (g391_422_31_34 r d) 91562 94464 (by decide +kernel)
theorem j10863 (r : Rules) (d : Data r) : r.good 91825 94889 3163 3674 3097 :=
  r.join (g445_479_26_29 r d) (g479_512_25_27 r d) 91825 94889 (by decide +kernel)
theorem j10864 (r : Rules) (d : Data r) : r.good 91825 94889 2939 3674 4068 :=
  r.join (g422_445_29_32 r d) (j10863 r d) 91825 94889 (by decide +kernel)
theorem j10865 (r : Rules) (d : Data r) : r.good 91825 94464 2557 3674 6306 :=
  r.join (j10862 r d) (j10864 r d) 91825 94464 (by decide +kernel)
theorem j10866 (r : Rules) (d : Data r) : r.good 92071 94140 1627 3674 11021 :=
  r.join (j10861 r d) (j10865 r d) 92071 94140 (by decide +kernel)
theorem j10867 (r : Rules) (d : Data r) : r.good 92071 94054 1447 3674 12078 :=
  r.join (j10852 r d) (j10866 r d) 92071 94054 (by decide +kernel)
theorem j10868 (r : Rules) (d : Data r) : r.good 90367 94343 3677 4422 4168 :=
  r.join (g512_544_23_25 r d) (g544_600_20_23 r d) 90367 94343 (by decide +kernel)
theorem j10869 (r : Rules) (d : Data r) : r.good 90661 95779 4789 5852 6237 :=
  r.join (g642_705_17_19 r d) (g705_768_15_17 r d) 90661 95779 (by decide +kernel)
theorem j10870 (r : Rules) (d : Data r) : r.good 90953 95779 4423 5852 8281 :=
  r.join (g600_642_19_21 r d) (j10869 r d) 90953 95779 (by decide +kernel)
theorem j10871 (r : Rules) (d : Data r) : r.good 90953 94343 3677 5852 12449 :=
  r.join (j10868 r d) (j10870 r d) 90953 94343 (by decide +kernel)
theorem j10872 (r : Rules) (d : Data r) : r.good 90701 97761 5857 8168 12969 :=
  r.join (g768_896_13_16 r d) (g896_1024_11_13 r d) 90701 97761 (by decide +kernel)
theorem j10873 (r : Rules) (d : Data r) : r.good 90953 94343 3677 8168 25418 :=
  r.join (j10871 r d) (j10872 r d) 90953 94343 (by decide +kernel)
theorem j10874 (r : Rules) (d : Data r) : r.good 92071 94054 1447 8168 37496 :=
  r.join (j10867 r d) (j10873 r d) 92071 94054 (by decide +kernel)
theorem j10875 (r : Rules) (d : Data r) : r.good 90377 94292 8171 12912 27334 :=
  r.join (g1024_1280_8_11 r d) (g1280_1536_7_8 r d) 90377 94292 (by decide +kernel)
theorem j10876 (r : Rules) (d : Data r) : r.good 92094 103335 12917 17882 28469 :=
  r.join (g1536_1792_6_7 r d) (g1792_2048_5_6 r d) 92094 103335 (by decide +kernel)
theorem j10877 (r : Rules) (d : Data r) : r.good 92094 94292 8171 17882 55803 :=
  r.join (j10875 r d) (j10876 r d) 92094 94292 (by decide +kernel)
theorem j10878 (r : Rules) (d : Data r) : r.good 92094 94054 1447 17882 93299 :=
  r.join (j10874 r d) (j10877 r d) 92094 94054 (by decide +kernel)
theorem j10879 (r : Rules) (d : Data r) : r.good 91844 102034 17891 22962 29314 :=
  r.join (g2048_2304_4_5 r d) (g2304_2560_4_4 r d) 91844 102034 (by decide +kernel)
theorem j10880 (r : Rules) (d : Data r) : r.good 91844 102034 17891 28184 59293 :=
  r.join (j10879 r d) (j10838 r d) 91844 102034 (by decide +kernel)
theorem j10881 (r : Rules) (d : Data r) : r.good 66974 112803 28201 33488 30538 :=
  r.join (g3072_3328_2_3 r d) (g3328_3584_2_3 r d) 66974 112803 (by decide +kernel)
theorem j10882 (r : Rules) (d : Data r) : r.good 77782 100478 28201 38892 61545 :=
  r.join (j10881 r d) (j10504 r d) 77782 100478 (by decide +kernel)
theorem j10883 (r : Rules) (d : Data r) : r.good 91844 100478 17891 38892 120838 :=
  r.join (j10880 r d) (j10882 r d) 91844 100478 (by decide +kernel)
theorem j10884 (r : Rules) (d : Data r) : r.good 92094 94054 1447 38892 214137 :=
  r.join (j10878 r d) (j10883 r d) 92094 94054 (by decide +kernel)
theorem j10885 (r : Rules) (d : Data r) : r.good 92094 94054 1447 84048 474097 :=
  r.join (j10884 r d) (j10845 r d) 92094 94054 (by decide +kernel)
theorem j10886 (r : Rules) (d : Data r) : r.good 92083 168105 84053 92084 46056 :=
  r.join (j10847 r d) (g8704_8893_1_1 r d) 92083 168105 (by decide +kernel)
theorem j10887 (r : Rules) (d : Data r) : r.good 92094 94054 1447 92084 520153 :=
  r.join (j10885 r d) (j10886 r d) 92094 94054 (by decide +kernel)
theorem block283 (r : Rules) (d : Data r) : r.cover 92103 94052 :=
  r.finish (j10887 r d) 92103 94052 54 (by decide +kernel)
theorem j10888 (r : Rules) (d : Data r) : r.good 94018 96285 1511 1622 722 :=
  r.join (g238_243_60_63 r d) (g243_256_58_61 r d) 94018 96285 (by decide +kernel)
theorem j10889 (r : Rules) (d : Data r) : r.good 94018 96264 1481 1622 890 :=
  r.join (g232_238_62_64 r d) (j10888 r d) 94018 96264 (by decide +kernel)
theorem j10890 (r : Rules) (d : Data r) : r.good 93128 96685 1627 1724 428 :=
  r.join (g256_260_56_59 r d) (g260_268_54_57 r d) 93128 96685 (by decide +kernel)
theorem j10891 (r : Rules) (d : Data r) : r.good 93350 96605 1733 1868 648 :=
  r.join (g268_276_52_55 r d) (g276_284_50_53 r d) 93350 96605 (by decide +kernel)
theorem j10892 (r : Rules) (d : Data r) : r.good 93350 96605 1627 1868 1076 :=
  r.join (j10890 r d) (j10891 r d) 93350 96605 (by decide +kernel)
theorem j10893 (r : Rules) (d : Data r) : r.good 93676 96549 1931 2130 1141 :=
  r.join (g292_306_46_49 r d) (g306_319_44_47 r d) 93676 96549 (by decide +kernel)
theorem j10894 (r : Rules) (d : Data r) : r.good 93737 96549 1871 2130 1402 :=
  r.join (g284_292_49_51 r d) (j10893 r d) 93737 96549 (by decide +kernel)
theorem j10895 (r : Rules) (d : Data r) : r.good 93737 96549 1627 2130 2478 :=
  r.join (j10892 r d) (j10894 r d) 93737 96549 (by decide +kernel)
theorem j10896 (r : Rules) (d : Data r) : r.good 94038 96448 2131 2394 1560 :=
  r.join (g319_332_42_45 r d) (g332_355_39_42 r d) 94038 96448 (by decide +kernel)
theorem j10897 (r : Rules) (d : Data r) : r.good 93974 96602 2399 2660 1311 :=
  r.join (g355_365_38_40 r d) (g365_384_35_38 r d) 93974 96602 (by decide +kernel)
theorem j10898 (r : Rules) (d : Data r) : r.good 94038 96448 2131 2660 2871 :=
  r.join (j10896 r d) (j10897 r d) 94038 96448 (by decide +kernel)
theorem j10899 (r : Rules) (d : Data r) : r.good 94038 96448 1627 2660 5349 :=
  r.join (j10895 r d) (j10898 r d) 94038 96448 (by decide +kernel)
theorem j10900 (r : Rules) (d : Data r) : r.good 93466 96354 2663 2972 1970 :=
  r.join (g384_400_34_36 r d) (g400_428_31_34 r d) 93466 96354 (by decide +kernel)
theorem j10901 (r : Rules) (d : Data r) : r.good 93123 96795 3187 3674 2911 :=
  r.join (g449_481_27_30 r d) (g481_512_25_27 r d) 93123 96795 (by decide +kernel)
theorem j10902 (r : Rules) (d : Data r) : r.good 93123 96795 2999 3674 3791 :=
  r.join (g428_449_29_32 r d) (j10901 r d) 93123 96795 (by decide +kernel)
theorem j10903 (r : Rules) (d : Data r) : r.good 93466 96354 2663 3674 5761 :=
  r.join (j10900 r d) (j10902 r d) 93466 96354 (by decide +kernel)
theorem j10904 (r : Rules) (d : Data r) : r.good 94038 96354 1627 3674 11110 :=
  r.join (j10899 r d) (j10903 r d) 94038 96354 (by decide +kernel)
theorem j10905 (r : Rules) (d : Data r) : r.good 94038 96264 1481 3674 12000 :=
  r.join (j10889 r d) (j10904 r d) 94038 96264 (by decide +kernel)
theorem j10906 (r : Rules) (d : Data r) : r.good 92841 98274 3677 4422 4168 :=
  r.join (g512_544_23_26 r d) (g544_600_21_24 r d) 92841 98274 (by decide +kernel)
theorem j10907 (r : Rules) (d : Data r) : r.good 93616 97305 4423 5852 8281 :=
  r.join (g600_684_18_21 r d) (g684_768_16_18 r d) 93616 97305 (by decide +kernel)
theorem j10908 (r : Rules) (d : Data r) : r.good 93616 97305 3677 5852 12449 :=
  r.join (j10906 r d) (j10907 r d) 93616 97305 (by decide +kernel)
theorem j10909 (r : Rules) (d : Data r) : r.good 93616 97305 3677 8168 25418 :=
  r.join (j10908 r d) (j10872 r d) 93616 97305 (by decide +kernel)
theorem j10910 (r : Rules) (d : Data r) : r.good 94038 96264 1481 8168 37418 :=
  r.join (j10905 r d) (j10909 r d) 94038 96264 (by decide +kernel)
theorem j10911 (r : Rules) (d : Data r) : r.good 90377 98051 8171 12912 27334 :=
  r.join (g1024_1280_8_11 r d) (g1280_1536_7_9 r d) 90377 98051 (by decide +kernel)
theorem j10912 (r : Rules) (d : Data r) : r.good 92094 98051 8171 17882 55803 :=
  r.join (j10911 r d) (j10876 r d) 92094 98051 (by decide +kernel)
theorem j10913 (r : Rules) (d : Data r) : r.good 94038 96264 1481 17882 93221 :=
  r.join (j10910 r d) (j10912 r d) 94038 96264 (by decide +kernel)
theorem j10914 (r : Rules) (d : Data r) : r.good 92607 112803 28201 33488 30538 :=
  r.join (g3072_3328_3_3 r d) (g3328_3584_2_3 r d) 92607 112803 (by decide +kernel)
theorem j10915 (r : Rules) (d : Data r) : r.good 92607 100478 28201 38892 61545 :=
  r.join (j10914 r d) (j10504 r d) 92607 100478 (by decide +kernel)
theorem j10916 (r : Rules) (d : Data r) : r.good 92607 100478 17891 38892 120838 :=
  r.join (j10880 r d) (j10915 r d) 92607 100478 (by decide +kernel)
theorem j10917 (r : Rules) (d : Data r) : r.good 94038 96264 1481 38892 214059 :=
  r.join (j10913 r d) (j10916 r d) 94038 96264 (by decide +kernel)
theorem j10918 (r : Rules) (d : Data r) : r.good 49871 132836 44279 49872 31790 :=
  r.join (g4608_4864_1_2 r d) (g4864_5120_1_2 r d) 49871 132836 (by decide +kernel)
theorem j10919 (r : Rules) (d : Data r) : r.good 88546 116708 38903 49872 63211 :=
  r.join (j10842 r d) (j10918 r d) 88546 116708 (by decide +kernel)
theorem j10920 (r : Rules) (d : Data r) : r.good 88546 99753 38903 60962 127746 :=
  r.join (j10919 r d) (j9975 r d) 88546 99753 (by decide +kernel)
theorem j10921 (r : Rules) (d : Data r) : r.good 88546 99753 38903 84048 259960 :=
  r.join (j10920 r d) (j10738 r d) 88546 99753 (by decide +kernel)
theorem j10922 (r : Rules) (d : Data r) : r.good 94038 96264 1481 84048 474019 :=
  r.join (j10917 r d) (j10921 r d) 94038 96264 (by decide +kernel)
theorem j10923 (r : Rules) (d : Data r) : r.good 94049 179833 89917 94050 24336 :=
  r.join (g8704_8960_1_1 r d) (g8960_9073_1_1 r d) 94049 179833 (by decide +kernel)
theorem j10924 (r : Rules) (d : Data r) : r.good 94049 168105 84053 94050 57939 :=
  r.join (j10847 r d) (j10923 r d) 94049 168105 (by decide +kernel)
theorem j10925 (r : Rules) (d : Data r) : r.good 94049 96264 1481 94050 531958 :=
  r.join (j10922 r d) (j10924 r d) 94049 96264 (by decide +kernel)
theorem block284 (r : Rules) (d : Data r) : r.cover 94053 96002 :=
  r.finish (j10925 r d) 94053 96002 54 (by decide +kernel)
theorem j10926 (r : Rules) (d : Data r) : r.good 95831 98214 1511 1622 764 :=
  r.join (g238_247_61_64 r d) (g247_256_59_62 r d) 95831 98214 (by decide +kernel)
theorem j10927 (r : Rules) (d : Data r) : r.good 94791 98352 1627 1724 428 :=
  r.join (g256_260_57_60 r d) (g260_268_55_58 r d) 94791 98352 (by decide +kernel)
theorem j10928 (r : Rules) (d : Data r) : r.good 95217 98394 1733 1868 648 :=
  r.join (g268_276_53_56 r d) (g276_284_51_54 r d) 95217 98394 (by decide +kernel)
theorem j10929 (r : Rules) (d : Data r) : r.good 95217 98352 1627 1868 1076 :=
  r.join (j10927 r d) (j10928 r d) 95217 98352 (by decide +kernel)
theorem j10930 (r : Rules) (d : Data r) : r.good 95805 98480 1931 2130 1097 :=
  r.join (g292_306_47_50 r d) (g306_319_45_48 r d) 95805 98480 (by decide +kernel)
theorem j10931 (r : Rules) (d : Data r) : r.good 95805 98480 1871 2130 1314 :=
  r.join (g284_292_50_52 r d) (j10930 r d) 95805 98480 (by decide +kernel)
theorem j10932 (r : Rules) (d : Data r) : r.good 95805 98352 1627 2130 2390 :=
  r.join (j10929 r d) (j10931 r d) 95805 98352 (by decide +kernel)
theorem j10933 (r : Rules) (d : Data r) : r.good 95720 98358 2243 2580 1841 :=
  r.join (g332_355_40_43 r d) (g355_375_37_40 r d) 95720 98358 (by decide +kernel)
theorem j10934 (r : Rules) (d : Data r) : r.good 95720 98025 2131 2580 2417 :=
  r.join (g319_332_42_45 r d) (j10933 r d) 95720 98025 (by decide +kernel)
theorem j10935 (r : Rules) (d : Data r) : r.good 95805 98025 1627 2580 4807 :=
  r.join (j10932 r d) (j10934 r d) 95805 98025 (by decide +kernel)
theorem j10936 (r : Rules) (d : Data r) : r.good 95302 98664 2711 3038 1837 :=
  r.join (g393_408_34_36 r d) (g408_434_31_34 r d) 95302 98664 (by decide +kernel)
theorem j10937 (r : Rules) (d : Data r) : r.good 95302 98457 2591 3038 2655 :=
  r.join (g375_393_35_37 r d) (j10936 r d) 95302 98457 (by decide +kernel)
theorem j10938 (r : Rules) (d : Data r) : r.good 95498 99850 3221 3674 2678 :=
  r.join (g454_483_27_30 r d) (g483_512_26_28 r d) 95498 99850 (by decide +kernel)
theorem j10939 (r : Rules) (d : Data r) : r.good 95498 99850 3041 3674 3514 :=
  r.join (g434_454_29_32 r d) (j10938 r d) 95498 99850 (by decide +kernel)
theorem j10940 (r : Rules) (d : Data r) : r.good 95498 98457 2591 3674 6169 :=
  r.join (j10937 r d) (j10939 r d) 95498 98457 (by decide +kernel)
theorem j10941 (r : Rules) (d : Data r) : r.good 95805 98025 1627 3674 10976 :=
  r.join (j10935 r d) (j10940 r d) 95805 98025 (by decide +kernel)
theorem j10942 (r : Rules) (d : Data r) : r.good 95831 98025 1511 3674 11740 :=
  r.join (j10926 r d) (j10941 r d) 95831 98025 (by decide +kernel)
theorem j10943 (r : Rules) (d : Data r) : r.good 94296 98274 3677 4422 4215 :=
  r.join (g512_544_24_26 r d) (g544_600_21_24 r d) 94296 98274 (by decide +kernel)
theorem j10944 (r : Rules) (d : Data r) : r.good 95994 100568 4789 5852 6237 :=
  r.join (g642_705_18_20 r d) (g705_768_16_18 r d) 95994 100568 (by decide +kernel)
theorem j10945 (r : Rules) (d : Data r) : r.good 95994 100568 4423 5852 8281 :=
  r.join (g600_642_20_22 r d) (j10944 r d) 95994 100568 (by decide +kernel)
theorem j10946 (r : Rules) (d : Data r) : r.good 95994 98274 3677 5852 12496 :=
  r.join (j10943 r d) (j10945 r d) 95994 98274 (by decide +kernel)
theorem j10947 (r : Rules) (d : Data r) : r.good 90701 99568 5857 8168 12917 :=
  r.join (g768_896_13_16 r d) (g896_1024_11_14 r d) 90701 99568 (by decide +kernel)
theorem j10948 (r : Rules) (d : Data r) : r.good 95994 98274 3677 8168 25413 :=
  r.join (j10946 r d) (j10947 r d) 95994 98274 (by decide +kernel)
theorem j10949 (r : Rules) (d : Data r) : r.good 95994 98025 1511 8168 37153 :=
  r.join (j10942 r d) (j10948 r d) 95994 98025 (by decide +kernel)
theorem j10950 (r : Rules) (d : Data r) : r.good 94167 98051 8171 12912 27334 :=
  r.join (g1024_1280_9_11 r d) (g1280_1536_7_9 r d) 94167 98051 (by decide +kernel)
theorem j10951 (r : Rules) (d : Data r) : r.good 94167 98051 8171 17882 55803 :=
  r.join (j10950 r d) (j10876 r d) 94167 98051 (by decide +kernel)
theorem j10952 (r : Rules) (d : Data r) : r.good 95994 98025 1511 17882 92956 :=
  r.join (j10949 r d) (j10951 r d) 95994 98025 (by decide +kernel)
theorem j10953 (r : Rules) (d : Data r) : r.good 95994 98025 1511 38892 213794 :=
  r.join (j10952 r d) (j10916 r d) 95994 98025 (by decide +kernel)
theorem j10954 (r : Rules) (d : Data r) : r.good 94294 132836 44279 49872 31790 :=
  r.join (g4608_4864_2_2 r d) (g4864_5120_1_2 r d) 94294 132836 (by decide +kernel)
theorem j10955 (r : Rules) (d : Data r) : r.good 94294 116708 38903 49872 63211 :=
  r.join (j10842 r d) (j10954 r d) 94294 116708 (by decide +kernel)
theorem j10956 (r : Rules) (d : Data r) : r.good 94294 99753 38903 60962 127746 :=
  r.join (j10955 r d) (j9975 r d) 94294 99753 (by decide +kernel)
theorem j10957 (r : Rules) (d : Data r) : r.good 94294 99753 38903 84048 259960 :=
  r.join (j10956 r d) (j10738 r d) 94294 99753 (by decide +kernel)
theorem j10958 (r : Rules) (d : Data r) : r.good 95994 98025 1511 84048 473754 :=
  r.join (j10953 r d) (j10957 r d) 95994 98025 (by decide +kernel)
theorem j10959 (r : Rules) (d : Data r) : r.good 95617 179833 89917 95618 33794 :=
  r.join (g8704_8960_1_1 r d) (g8960_9216_1_1 r d) 95617 179833 (by decide +kernel)
theorem j10960 (r : Rules) (d : Data r) : r.good 95617 168105 84053 95618 67397 :=
  r.join (j10847 r d) (j10959 r d) 95617 168105 (by decide +kernel)
theorem j10961 (r : Rules) (d : Data r) : r.good 96001 168105 84053 96002 69779 :=
  r.join (j10960 r d) (g9216_9252_1_1 r d) 96001 168105 (by decide +kernel)
theorem j10962 (r : Rules) (d : Data r) : r.good 96001 98025 1511 96002 543533 :=
  r.join (j10958 r d) (j10961 r d) 96001 98025 (by decide +kernel)
theorem block285 (r : Rules) (d : Data r) : r.cover 96003 97952 :=
  r.finish (j10962 r d) 96003 97952 54 (by decide +kernel)
theorem j10963 (r : Rules) (d : Data r) : r.good 97260 100294 1543 1622 637 :=
  r.join (g241_249_61_64 r d) (g249_256_60_62 r d) 97260 100294 (by decide +kernel)
theorem j10964 (r : Rules) (d : Data r) : r.good 96488 100019 1627 1724 428 :=
  r.join (g256_260_58_61 r d) (g260_268_56_59 r d) 96488 100019 (by decide +kernel)
theorem j10965 (r : Rules) (d : Data r) : r.good 97084 100183 1733 1868 648 :=
  r.join (g268_276_54_57 r d) (g276_284_52_55 r d) 97084 100183 (by decide +kernel)
theorem j10966 (r : Rules) (d : Data r) : r.good 97084 100019 1627 1868 1076 :=
  r.join (j10964 r d) (j10965 r d) 97084 100019 (by decide +kernel)
theorem j10967 (r : Rules) (d : Data r) : r.good 97934 100411 1931 2130 1097 :=
  r.join (g292_306_48_51 r d) (g306_319_46_49 r d) 97934 100411 (by decide +kernel)
theorem j10968 (r : Rules) (d : Data r) : r.good 97934 100411 1871 2130 1314 :=
  r.join (g284_292_51_53 r d) (j10967 r d) 97934 100411 (by decide +kernel)
theorem j10969 (r : Rules) (d : Data r) : r.good 97934 100019 1627 2130 2390 :=
  r.join (j10966 r d) (j10968 r d) 97934 100019 (by decide +kernel)
theorem j10970 (r : Rules) (d : Data r) : r.good 96277 100156 2131 2334 1067 :=
  r.join (g319_332_43_46 r d) (g332_344_41_44 r d) 96277 100156 (by decide +kernel)
theorem j10971 (r : Rules) (d : Data r) : r.good 96447 100576 2339 2580 1395 :=
  r.join (g344_365_39_42 r d) (g365_375_37_40 r d) 96447 100576 (by decide +kernel)
theorem j10972 (r : Rules) (d : Data r) : r.good 96447 100156 2131 2580 2462 :=
  r.join (j10970 r d) (j10971 r d) 96447 100156 (by decide +kernel)
theorem j10973 (r : Rules) (d : Data r) : r.good 97934 100019 1627 2580 4852 :=
  r.join (j10969 r d) (j10972 r d) 97934 100019 (by decide +kernel)
theorem j10974 (r : Rules) (d : Data r) : r.good 97452 100306 2591 2940 2147 :=
  r.join (g375_393_36_38 r d) (g393_423_33_36 r d) 97452 100306 (by decide +kernel)
theorem j10975 (r : Rules) (d : Data r) : r.good 95564 101343 3167 3674 3051 :=
  r.join (g446_479_28_31 r d) (g479_512_26_29 r d) 95564 101343 (by decide +kernel)
theorem j10976 (r : Rules) (d : Data r) : r.good 95564 100401 2953 3674 4069 :=
  r.join (g423_446_30_33 r d) (j10975 r d) 95564 100401 (by decide +kernel)
theorem j10977 (r : Rules) (d : Data r) : r.good 97452 100306 2591 3674 6216 :=
  r.join (j10974 r d) (j10976 r d) 97452 100306 (by decide +kernel)
theorem j10978 (r : Rules) (d : Data r) : r.good 97934 100019 1627 3674 11068 :=
  r.join (j10973 r d) (j10977 r d) 97934 100019 (by decide +kernel)
theorem j10979 (r : Rules) (d : Data r) : r.good 97934 100019 1543 3674 11705 :=
  r.join (j10963 r d) (j10978 r d) 97934 100019 (by decide +kernel)
theorem j10980 (r : Rules) (d : Data r) : r.good 97262 102205 3677 4422 4168 :=
  r.join (g512_544_24_27 r d) (g544_600_22_25 r d) 97262 102205 (by decide +kernel)
theorem j10981 (r : Rules) (d : Data r) : r.good 97261 101728 4423 5852 8281 :=
  r.join (g600_684_19_22 r d) (g684_768_16_19 r d) 97261 101728 (by decide +kernel)
theorem j10982 (r : Rules) (d : Data r) : r.good 97262 101728 3677 5852 12449 :=
  r.join (j10980 r d) (j10981 r d) 97262 101728 (by decide +kernel)
theorem j10983 (r : Rules) (d : Data r) : r.good 97678 104744 5857 8168 12917 :=
  r.join (g768_896_14_17 r d) (g896_1024_11_14 r d) 97678 104744 (by decide +kernel)
theorem j10984 (r : Rules) (d : Data r) : r.good 97678 101728 3677 8168 25366 :=
  r.join (j10982 r d) (j10983 r d) 97678 101728 (by decide +kernel)
theorem j10985 (r : Rules) (d : Data r) : r.good 97934 100019 1543 8168 37071 :=
  r.join (j10979 r d) (j10984 r d) 97934 100019 (by decide +kernel)
theorem j10986 (r : Rules) (d : Data r) : r.good 94167 104769 8171 12912 27281 :=
  r.join (g1024_1280_9_12 r d) (g1280_1536_7_9 r d) 94167 104769 (by decide +kernel)
theorem j10987 (r : Rules) (d : Data r) : r.good 94167 103335 8171 17882 55750 :=
  r.join (j10986 r d) (j10876 r d) 94167 103335 (by decide +kernel)
theorem j10988 (r : Rules) (d : Data r) : r.good 97934 100019 1543 17882 92821 :=
  r.join (j10985 r d) (j10987 r d) 97934 100019 (by decide +kernel)
theorem j10989 (r : Rules) (d : Data r) : r.good 97934 100019 1543 38892 213659 :=
  r.join (j10988 r d) (j10916 r d) 97934 100019 (by decide +kernel)
theorem j10990 (r : Rules) (d : Data r) : r.good 55501 105381 49877 55502 32120 :=
  r.join (g5120_5376_1_2 r d) (g5376_5632_1_1 r d) 55501 105381 (by decide +kernel)
theorem j10991 (r : Rules) (d : Data r) : r.good 60961 105381 49877 60962 64535 :=
  r.join (j10990 r d) (j9974 r d) 60961 105381 (by decide +kernel)
theorem j10992 (r : Rules) (d : Data r) : r.good 94294 105381 38903 60962 127746 :=
  r.join (j10955 r d) (j10991 r d) 94294 105381 (by decide +kernel)
theorem j10993 (r : Rules) (d : Data r) : r.good 94294 105381 38903 84048 259960 :=
  r.join (j10992 r d) (j10738 r d) 94294 105381 (by decide +kernel)
theorem j10994 (r : Rules) (d : Data r) : r.good 97934 100019 1543 84048 473619 :=
  r.join (j10989 r d) (j10993 r d) 97934 100019 (by decide +kernel)
theorem j10995 (r : Rules) (d : Data r) : r.good 97943 168105 84053 97944 80448 :=
  r.join (j10960 r d) (g9216_9413_1_1 r d) 97943 168105 (by decide +kernel)
theorem j10996 (r : Rules) (d : Data r) : r.good 97943 100019 1543 97944 554067 :=
  r.join (j10994 r d) (j10995 r d) 97943 100019 (by decide +kernel)
theorem block286 (r : Rules) (d : Data r) : r.cover 97953 99902 :=
  r.finish (j10996 r d) 97953 99902 54 (by decide +kernel)
theorem j10997 (r : Rules) (d : Data r) : r.good 99780 102500 1627 1698 341 :=
  r.join (g256_260_60_62 r d) (g260_264_58_61 r d) 99780 102500 (by decide +kernel)
theorem j10998 (r : Rules) (d : Data r) : r.good 99780 101939 1627 1754 685 :=
  r.join (j10997 r d) (g264_272_56_59 r d) 99780 101939 (by decide +kernel)
theorem j10999 (r : Rules) (d : Data r) : r.good 99587 102021 1759 1880 649 :=
  r.join (g272_280_54_57 r d) (g280_288_53_55 r d) 99587 102021 (by decide +kernel)
theorem j11000 (r : Rules) (d : Data r) : r.good 99780 101939 1627 1880 1334 :=
  r.join (j10998 r d) (j10999 r d) 99780 101939 (by decide +kernel)
theorem j11001 (r : Rules) (d : Data r) : r.good 99399 102005 1889 2000 480 :=
  r.join (g288_295_51_53 r d) (g295_302_49_52 r d) 99399 102005 (by decide +kernel)
theorem j11002 (r : Rules) (d : Data r) : r.good 99399 102005 1889 2100 1096 :=
  r.join (j11001 r d) (g302_316_47_50 r d) 99399 102005 (by decide +kernel)
theorem j11003 (r : Rules) (d : Data r) : r.good 99780 101939 1627 2100 2430 :=
  r.join (j11000 r d) (j11002 r d) 99780 101939 (by decide +kernel)
theorem j11004 (r : Rules) (d : Data r) : r.good 99585 102165 2111 2298 1021 :=
  r.join (g316_329_45_48 r d) (g329_341_43_45 r d) 99585 102165 (by decide +kernel)
theorem j11005 (r : Rules) (d : Data r) : r.good 99411 102468 2309 2550 1393 :=
  r.join (g341_352_41_44 r d) (g352_372_39_42 r d) 99411 102468 (by decide +kernel)
theorem j11006 (r : Rules) (d : Data r) : r.good 99585 102165 2111 2550 2414 :=
  r.join (j11004 r d) (j11005 r d) 99585 102165 (by decide +kernel)
theorem j11007 (r : Rules) (d : Data r) : r.good 99780 101939 1627 2550 4844 :=
  r.join (j11003 r d) (j11006 r d) 99780 101939 (by decide +kernel)
theorem j11008 (r : Rules) (d : Data r) : r.good 99493 102039 2551 2918 2192 :=
  r.join (g372_390_37_39 r d) (g390_421_34_37 r d) 99493 102039 (by decide +kernel)
theorem j11009 (r : Rules) (d : Data r) : r.good 99171 102389 3137 3674 3097 :=
  r.join (g444_478_29_32 r d) (g478_512_27_29 r d) 99171 102389 (by decide +kernel)
theorem j11010 (r : Rules) (d : Data r) : r.good 99872 102389 2927 3674 4160 :=
  r.join (g421_444_32_34 r d) (j11009 r d) 99872 102389 (by decide +kernel)
theorem j11011 (r : Rules) (d : Data r) : r.good 99872 102039 2551 3674 6352 :=
  r.join (j11008 r d) (j11010 r d) 99872 102039 (by decide +kernel)
theorem j11012 (r : Rules) (d : Data r) : r.good 99872 101939 1627 3674 11196 :=
  r.join (j11007 r d) (j11011 r d) 99872 101939 (by decide +kernel)
theorem j11013 (r : Rules) (d : Data r) : r.good 99872 101854 1567 3674 11664 :=
  r.join (g245_256_61_64 r d) (j11012 r d) 99872 101854 (by decide +kernel)
theorem j11014 (r : Rules) (d : Data r) : r.good 98225 102205 3677 4422 4168 :=
  r.join (g512_544_25_27 r d) (g544_600_22_25 r d) 98225 102205 (by decide +kernel)
theorem j11015 (r : Rules) (d : Data r) : r.good 99467 105357 4789 5852 6237 :=
  r.join (g642_705_18_21 r d) (g705_768_17_19 r d) 99467 105357 (by decide +kernel)
theorem j11016 (r : Rules) (d : Data r) : r.good 99467 105357 4423 5852 8281 :=
  r.join (g600_642_20_23 r d) (j11015 r d) 99467 105357 (by decide +kernel)
theorem j11017 (r : Rules) (d : Data r) : r.good 99467 102205 3677 5852 12449 :=
  r.join (j11014 r d) (j11016 r d) 99467 102205 (by decide +kernel)
theorem j11018 (r : Rules) (d : Data r) : r.good 98004 104744 5857 8168 12917 :=
  r.join (g768_896_14_17 r d) (g896_1024_12_14 r d) 98004 104744 (by decide +kernel)
theorem j11019 (r : Rules) (d : Data r) : r.good 99467 102205 3677 8168 25366 :=
  r.join (j11017 r d) (j11018 r d) 99467 102205 (by decide +kernel)
theorem j11020 (r : Rules) (d : Data r) : r.good 99872 101854 1567 8168 37030 :=
  r.join (j11013 r d) (j11019 r d) 99872 101854 (by decide +kernel)
theorem j11021 (r : Rules) (d : Data r) : r.good 99872 101854 1567 17882 92780 :=
  r.join (j11020 r d) (j10987 r d) 99872 101854 (by decide +kernel)
theorem j11022 (r : Rules) (d : Data r) : r.good 77782 108572 33493 38892 31007 :=
  r.join (g3584_3840_2_3 r d) (g3840_4096_2_2 r d) 77782 108572 (by decide +kernel)
theorem j11023 (r : Rules) (d : Data r) : r.good 92607 108572 28201 38892 61545 :=
  r.join (j10914 r d) (j11022 r d) 92607 108572 (by decide +kernel)
theorem j11024 (r : Rules) (d : Data r) : r.good 92607 102034 17891 38892 120838 :=
  r.join (j10880 r d) (j11023 r d) 92607 102034 (by decide +kernel)
theorem j11025 (r : Rules) (d : Data r) : r.good 99872 101854 1567 38892 213618 :=
  r.join (j11021 r d) (j11024 r d) 99872 101854 (by decide +kernel)
theorem j11026 (r : Rules) (d : Data r) : r.good 99742 132836 44279 49872 31790 :=
  r.join (g4608_4864_2_2 r d) (g4864_5120_2_2 r d) 99742 132836 (by decide +kernel)
theorem j11027 (r : Rules) (d : Data r) : r.good 99742 116708 38903 49872 63211 :=
  r.join (j10842 r d) (j11026 r d) 99742 116708 (by decide +kernel)
theorem j11028 (r : Rules) (d : Data r) : r.good 99742 105381 38903 60962 127746 :=
  r.join (j11027 r d) (j10991 r d) 99742 105381 (by decide +kernel)
theorem j11029 (r : Rules) (d : Data r) : r.good 99742 105381 38903 84048 259960 :=
  r.join (j11028 r d) (j10738 r d) 99742 105381 (by decide +kernel)
theorem j11030 (r : Rules) (d : Data r) : r.good 99872 101854 1567 84048 473578 :=
  r.join (j11025 r d) (j11029 r d) 99872 101854 (by decide +kernel)
theorem j11031 (r : Rules) (d : Data r) : r.good 99901 191241 95621 99902 24401 :=
  r.join (g9216_9472_1_1 r d) (g9472_9584_1_1 r d) 99901 191241 (by decide +kernel)
theorem j11032 (r : Rules) (d : Data r) : r.good 99901 168105 84053 99902 91798 :=
  r.join (j10960 r d) (j11031 r d) 99901 168105 (by decide +kernel)
theorem j11033 (r : Rules) (d : Data r) : r.good 99901 101854 1567 99902 565376 :=
  r.join (j11030 r d) (j11032 r d) 99901 101854 (by decide +kernel)
theorem block287 (r : Rules) (d : Data r) : r.cover 99903 101853 :=
  r.finish (j11033 r d) 99903 101853 54 (by decide +kernel)
theorem j11034 (r : Rules) (d : Data r) : r.good 101820 104127 1627 1754 643 :=
  r.join (g256_264_60_63 r d) (g264_272_58_61 r d) 101820 104127 (by decide +kernel)
theorem j11035 (r : Rules) (d : Data r) : r.good 100265 105539 1759 1824 301 :=
  r.join (g272_276_56_59 r d) (g276_280_55_58 r d) 100265 105539 (by decide +kernel)
theorem j11036 (r : Rules) (d : Data r) : r.good 101466 104366 1759 1880 648 :=
  r.join (j11035 r d) (g280_288_54_56 r d) 101466 104366 (by decide +kernel)
theorem j11037 (r : Rules) (d : Data r) : r.good 101820 104127 1627 1880 1291 :=
  r.join (j11034 r d) (j11036 r d) 101820 104127 (by decide +kernel)
theorem j11038 (r : Rules) (d : Data r) : r.good 101348 103894 1889 2000 523 :=
  r.join (g288_295_52_54 r d) (g295_302_50_53 r d) 101348 103894 (by decide +kernel)
theorem j11039 (r : Rules) (d : Data r) : r.good 101348 103894 1889 2100 1139 :=
  r.join (j11038 r d) (g302_316_48_51 r d) 101348 103894 (by decide +kernel)
theorem j11040 (r : Rules) (d : Data r) : r.good 101820 103894 1627 2100 2430 :=
  r.join (j11037 r d) (j11039 r d) 101820 103894 (by decide +kernel)
theorem j11041 (r : Rules) (d : Data r) : r.good 101798 104386 2111 2298 1021 :=
  r.join (g316_329_46_49 r d) (g329_341_44_46 r d) 101798 104386 (by decide +kernel)
theorem j11042 (r : Rules) (d : Data r) : r.good 100819 103904 2309 2552 1438 :=
  r.join (g341_363_41_44 r d) (g363_373_39_42 r d) 100819 103904 (by decide +kernel)
theorem j11043 (r : Rules) (d : Data r) : r.good 101798 103904 2111 2552 2459 :=
  r.join (j11041 r d) (j11042 r d) 101798 103904 (by decide +kernel)
theorem j11044 (r : Rules) (d : Data r) : r.good 101820 103894 1627 2552 4889 :=
  r.join (j11040 r d) (j11043 r d) 101820 103894 (by decide +kernel)
theorem j11045 (r : Rules) (d : Data r) : r.good 100836 105260 2699 2918 1328 :=
  r.join (g391_407_36_38 r d) (g407_421_34_37 r d) 100836 105260 (by decide +kernel)
theorem j11046 (r : Rules) (d : Data r) : r.good 100836 104836 2557 2918 2146 :=
  r.join (g373_391_37_40 r d) (j11045 r d) 100836 104836 (by decide +kernel)
theorem j11047 (r : Rules) (d : Data r) : r.good 101239 104969 3299 3674 2352 :=
  r.join (g461_487_29_31 r d) (g487_512_27_29 r d) 101239 104969 (by decide +kernel)
theorem j11048 (r : Rules) (d : Data r) : r.good 101401 104969 3137 3674 3097 :=
  r.join (g444_461_31_33 r d) (j11047 r d) 101401 104969 (by decide +kernel)
theorem j11049 (r : Rules) (d : Data r) : r.good 101401 104969 2927 3674 4160 :=
  r.join (g421_444_32_35 r d) (j11048 r d) 101401 104969 (by decide +kernel)
theorem j11050 (r : Rules) (d : Data r) : r.good 101401 104836 2557 3674 6306 :=
  r.join (j11046 r d) (j11049 r d) 101401 104836 (by decide +kernel)
theorem j11051 (r : Rules) (d : Data r) : r.good 101820 103894 1627 3674 11195 :=
  r.join (j11044 r d) (j11050 r d) 101820 103894 (by decide +kernel)
theorem j11052 (r : Rules) (d : Data r) : r.good 101820 103804 1597 3674 11493 :=
  r.join (g249_256_62_64 r d) (j11051 r d) 101820 103804 (by decide +kernel)
theorem j11053 (r : Rules) (d : Data r) : r.good 101683 106136 3677 4422 4168 :=
  r.join (g512_544_25_28 r d) (g544_600_23_26 r d) 101683 106136 (by decide +kernel)
theorem j11054 (r : Rules) (d : Data r) : r.good 101327 105357 4789 5852 6237 :=
  r.join (g642_705_19_21 r d) (g705_768_17_19 r d) 101327 105357 (by decide +kernel)
theorem j11055 (r : Rules) (d : Data r) : r.good 101327 105357 4423 5852 8281 :=
  r.join (g600_642_21_23 r d) (j11054 r d) 101327 105357 (by decide +kernel)
theorem j11056 (r : Rules) (d : Data r) : r.good 101683 105357 3677 5852 12449 :=
  r.join (j11053 r d) (j11055 r d) 101683 105357 (by decide +kernel)
theorem j11057 (r : Rules) (d : Data r) : r.good 101683 104744 3677 8168 25366 :=
  r.join (j11056 r d) (j11018 r d) 101683 104744 (by decide +kernel)
theorem j11058 (r : Rules) (d : Data r) : r.good 101820 103804 1597 8168 36859 :=
  r.join (j11052 r d) (j11057 r d) 101820 103804 (by decide +kernel)
theorem j11059 (r : Rules) (d : Data r) : r.good 92094 107512 12917 17882 28469 :=
  r.join (g1536_1792_6_8 r d) (g1792_2048_5_6 r d) 92094 107512 (by decide +kernel)
theorem j11060 (r : Rules) (d : Data r) : r.good 94167 104769 8171 17882 55750 :=
  r.join (j10986 r d) (j11059 r d) 94167 104769 (by decide +kernel)
theorem j11061 (r : Rules) (d : Data r) : r.good 101820 103804 1597 17882 92609 :=
  r.join (j11058 r d) (j11060 r d) 101820 103804 (by decide +kernel)
theorem j11062 (r : Rules) (d : Data r) : r.good 91844 107345 17891 22962 29314 :=
  r.join (g2048_2304_4_5 r d) (g2304_2560_4_5 r d) 91844 107345 (by decide +kernel)
theorem j11063 (r : Rules) (d : Data r) : r.good 84549 114814 22963 28184 29979 :=
  r.join (g2560_2816_3_4 r d) (g2816_3072_3_4 r d) 84549 114814 (by decide +kernel)
theorem j11064 (r : Rules) (d : Data r) : r.good 91844 107345 17891 28184 59293 :=
  r.join (j11062 r d) (j11063 r d) 91844 107345 (by decide +kernel)
theorem j11065 (r : Rules) (d : Data r) : r.good 100461 112803 28201 33488 30538 :=
  r.join (g3072_3328_3_3 r d) (g3328_3584_3_3 r d) 100461 112803 (by decide +kernel)
theorem j11066 (r : Rules) (d : Data r) : r.good 100461 108572 28201 38892 61545 :=
  r.join (j11065 r d) (j11022 r d) 100461 108572 (by decide +kernel)
theorem j11067 (r : Rules) (d : Data r) : r.good 100461 107345 17891 38892 120838 :=
  r.join (j11064 r d) (j11066 r d) 100461 107345 (by decide +kernel)
theorem j11068 (r : Rules) (d : Data r) : r.good 101820 103804 1597 38892 213447 :=
  r.join (j11061 r d) (j11067 r d) 101820 103804 (by decide +kernel)
theorem j11069 (r : Rules) (d : Data r) : r.good 101820 103804 1597 84048 473407 :=
  r.join (j11068 r d) (j11029 r d) 101820 103804 (by decide +kernel)
theorem j11070 (r : Rules) (d : Data r) : r.good 101581 191241 95621 101582 33975 :=
  r.join (g9216_9472_1_1 r d) (g9472_9728_1_1 r d) 101581 191241 (by decide +kernel)
theorem j11071 (r : Rules) (d : Data r) : r.good 101839 191241 95621 101840 35505 :=
  r.join (j11070 r d) (g9728_9751_1_1 r d) 101839 191241 (by decide +kernel)
theorem j11072 (r : Rules) (d : Data r) : r.good 101839 168105 84053 101840 102902 :=
  r.join (j10960 r d) (j11071 r d) 101839 168105 (by decide +kernel)
theorem j11073 (r : Rules) (d : Data r) : r.good 101839 103804 1597 101840 576309 :=
  r.join (j11069 r d) (j11072 r d) 101839 103804 (by decide +kernel)
theorem block288 (r : Rules) (d : Data r) : r.cover 101854 103803 :=
  r.finish (j11073 r d) 101854 103803 54 (by decide +kernel)
theorem j11074 (r : Rules) (d : Data r) : r.good 103517 105754 1627 1754 643 :=
  r.join (g256_264_61_64 r d) (g264_272_59_62 r d) 103517 105754 (by decide +kernel)
theorem j11075 (r : Rules) (d : Data r) : r.good 103646 107298 1759 1824 301 :=
  r.join (g272_276_58_60 r d) (g276_280_56_59 r d) 103646 107298 (by decide +kernel)
theorem j11076 (r : Rules) (d : Data r) : r.good 103646 106197 1759 1880 648 :=
  r.join (j11075 r d) (g280_288_55_57 r d) 103646 106197 (by decide +kernel)
theorem j11077 (r : Rules) (d : Data r) : r.good 103646 105754 1627 1880 1291 :=
  r.join (j11074 r d) (j11076 r d) 103646 105754 (by decide +kernel)
theorem j11078 (r : Rules) (d : Data r) : r.good 103297 105783 1889 2000 523 :=
  r.join (g288_295_53_55 r d) (g295_302_51_54 r d) 103297 105783 (by decide +kernel)
theorem j11079 (r : Rules) (d : Data r) : r.good 103297 105783 1889 2100 1139 :=
  r.join (j11078 r d) (g302_316_49_52 r d) 103297 105783 (by decide +kernel)
theorem j11080 (r : Rules) (d : Data r) : r.good 103646 105754 1627 2100 2430 :=
  r.join (j11077 r d) (j11079 r d) 103646 105754 (by decide +kernel)
theorem j11081 (r : Rules) (d : Data r) : r.good 102864 107649 2111 2214 530 :=
  r.join (g316_323_48_50 r d) (g323_329_46_49 r d) 102864 107649 (by decide +kernel)
theorem j11082 (r : Rules) (d : Data r) : r.good 103278 106080 2309 2648 1847 :=
  r.join (g341_363_42_45 r d) (g363_382_39_42 r d) 103278 106080 (by decide +kernel)
theorem j11083 (r : Rules) (d : Data r) : r.good 103365 106080 2221 2648 2381 :=
  r.join (g329_341_45_47 r d) (j11082 r d) 103365 106080 (by decide +kernel)
theorem j11084 (r : Rules) (d : Data r) : r.good 103365 106080 2111 2648 2911 :=
  r.join (j11081 r d) (j11083 r d) 103365 106080 (by decide +kernel)
theorem j11085 (r : Rules) (d : Data r) : r.good 103646 105754 1627 2648 5341 :=
  r.join (j11080 r d) (j11084 r d) 103646 105754 (by decide +kernel)
theorem j11086 (r : Rules) (d : Data r) : r.good 102996 106279 2657 3084 2616 :=
  r.join (g382_415_36_39 r d) (g415_440_33_36 r d) 102996 106279 (by decide +kernel)
theorem j11087 (r : Rules) (d : Data r) : r.good 102844 107480 3257 3674 2492 :=
  r.join (g458_485_29_32 r d) (g485_512_28_30 r d) 102844 107480 (by decide +kernel)
theorem j11088 (r : Rules) (d : Data r) : r.good 102844 107480 3089 3674 3283 :=
  r.join (g440_458_31_34 r d) (j11087 r d) 102844 107480 (by decide +kernel)
theorem j11089 (r : Rules) (d : Data r) : r.good 102996 106279 2657 3674 5899 :=
  r.join (j11086 r d) (j11088 r d) 102996 106279 (by decide +kernel)
theorem j11090 (r : Rules) (d : Data r) : r.good 103646 105754 1627 3674 11240 :=
  r.join (j11085 r d) (j11089 r d) 103646 105754 (by decide +kernel)
theorem j11091 (r : Rules) (d : Data r) : r.good 102154 106136 3677 4422 4168 :=
  r.join (g512_544_26_28 r d) (g544_600_23_26 r d) 102154 106136 (by decide +kernel)
theorem j11092 (r : Rules) (d : Data r) : r.good 102380 106151 4423 5852 8281 :=
  r.join (g600_684_20_23 r d) (g684_768_17_20 r d) 102380 106151 (by decide +kernel)
theorem j11093 (r : Rules) (d : Data r) : r.good 102380 106136 3677 5852 12449 :=
  r.join (j11091 r d) (j11092 r d) 102380 106136 (by decide +kernel)
theorem j11094 (r : Rules) (d : Data r) : r.good 101962 108748 6397 8168 9696 :=
  r.join (g832_928_14_16 r d) (g928_1024_12_14 r d) 101962 108748 (by decide +kernel)
theorem j11095 (r : Rules) (d : Data r) : r.good 102224 108748 5857 8168 12917 :=
  r.join (g768_832_16_18 r d) (j11094 r d) 102224 108748 (by decide +kernel)
theorem j11096 (r : Rules) (d : Data r) : r.good 102380 106136 3677 8168 25366 :=
  r.join (j11093 r d) (j11095 r d) 102380 106136 (by decide +kernel)
theorem j11097 (r : Rules) (d : Data r) : r.good 103646 105754 1627 8168 36606 :=
  r.join (j11090 r d) (j11096 r d) 103646 105754 (by decide +kernel)
theorem j11098 (r : Rules) (d : Data r) : r.good 103288 106222 8171 12912 27281 :=
  r.join (g1024_1280_9_12 r d) (g1280_1536_8_10 r d) 103288 106222 (by decide +kernel)
theorem j11099 (r : Rules) (d : Data r) : r.good 103288 106222 8171 17882 55750 :=
  r.join (j11098 r d) (j11059 r d) 103288 106222 (by decide +kernel)
theorem j11100 (r : Rules) (d : Data r) : r.good 103646 105754 1627 17882 92356 :=
  r.join (j11097 r d) (j11099 r d) 103646 105754 (by decide +kernel)
theorem j11101 (r : Rules) (d : Data r) : r.good 101995 107345 17891 22962 29314 :=
  r.join (g2048_2304_5_5 r d) (g2304_2560_4_5 r d) 101995 107345 (by decide +kernel)
theorem j11102 (r : Rules) (d : Data r) : r.good 102332 114814 22963 28184 29979 :=
  r.join (g2560_2816_4_4 r d) (g2816_3072_3_4 r d) 102332 114814 (by decide +kernel)
theorem j11103 (r : Rules) (d : Data r) : r.good 102332 107345 17891 28184 59293 :=
  r.join (j11101 r d) (j11102 r d) 102332 107345 (by decide +kernel)
theorem j11104 (r : Rules) (d : Data r) : r.good 102332 107345 17891 38892 120838 :=
  r.join (j11103 r d) (j11066 r d) 102332 107345 (by decide +kernel)
theorem j11105 (r : Rules) (d : Data r) : r.good 103646 105754 1627 38892 213194 :=
  r.join (j11100 r d) (j11104 r d) 103646 105754 (by decide +kernel)
theorem j11106 (r : Rules) (d : Data r) : r.good 55501 149630 49877 55502 32120 :=
  r.join (g5120_5376_1_2 r d) (g5376_5632_1_2 r d) 55501 149630 (by decide +kernel)
theorem j11107 (r : Rules) (d : Data r) : r.good 60961 111021 49877 60962 64535 :=
  r.join (j11106 r d) (j9974 r d) 60961 111021 (by decide +kernel)
theorem j11108 (r : Rules) (d : Data r) : r.good 99742 111021 38903 60962 127746 :=
  r.join (j11027 r d) (j11107 r d) 99742 111021 (by decide +kernel)
theorem j11109 (r : Rules) (d : Data r) : r.good 99742 111021 38903 84048 259960 :=
  r.join (j11108 r d) (j10738 r d) 99742 111021 (by decide +kernel)
theorem j11110 (r : Rules) (d : Data r) : r.good 103646 105754 1627 84048 473154 :=
  r.join (j11105 r d) (j11109 r d) 103646 105754 (by decide +kernel)
theorem j11111 (r : Rules) (d : Data r) : r.good 103801 191241 95621 103802 46293 :=
  r.join (j11070 r d) (g9728_9913_1_1 r d) 103801 191241 (by decide +kernel)
end PiIntegral.Bulk

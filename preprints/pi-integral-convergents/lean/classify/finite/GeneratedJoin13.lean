module

public import classify.finite.GeneratedJoin12

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j7621 (r : Rules) (d : Data r) : r.good 20920 21603 491 570 290 :=
  r.join (g92_98_40_43 r d) (g98_103_36_39 r d) 20920 21603 (by decide +kernel)
theorem j7622 (r : Rules) (d : Data r) : r.good 20896 21635 601 720 710 :=
  r.join (g108_118_32_35 r d) (g118_127_29_32 r d) 20896 21635 (by decide +kernel)
theorem j7623 (r : Rules) (d : Data r) : r.good 20896 21635 571 720 856 :=
  r.join (g103_108_34_37 r d) (j7622 r d) 20896 21635 (by decide +kernel)
theorem j7624 (r : Rules) (d : Data r) : r.good 20920 21603 491 720 1146 :=
  r.join (j7621 r d) (j7623 r d) 20920 21603 (by decide +kernel)
theorem j7625 (r : Rules) (d : Data r) : r.good 20920 21183 331 720 1904 :=
  r.join (j7620 r d) (j7624 r d) 20920 21183 (by decide +kernel)
theorem j7626 (r : Rules) (d : Data r) : r.good 20643 21191 787 984 1134 :=
  r.join (g136_151_23_26 r d) (g151_165_21_23 r d) 20643 21191 (by decide +kernel)
theorem j7627 (r : Rules) (d : Data r) : r.good 20871 21191 727 984 1477 :=
  r.join (g127_136_27_29 r d) (j7626 r d) 20871 21191 (by decide +kernel)
theorem j7628 (r : Rules) (d : Data r) : r.good 20871 21191 727 1622 5119 :=
  r.join (j7627 r d) (j7606 r d) 20871 21191 (by decide +kernel)
theorem j7629 (r : Rules) (d : Data r) : r.good 20920 21183 331 1622 7023 :=
  r.join (j7625 r d) (j7628 r d) 20920 21183 (by decide +kernel)
theorem j7630 (r : Rules) (d : Data r) : r.good 20669 22667 1627 2334 3765 :=
  r.join (g256_288_11_13 r d) (g288_344_8_11 r d) 20669 22667 (by decide +kernel)
theorem j7631 (r : Rules) (d : Data r) : r.good 20797 23389 2339 3674 7752 :=
  r.join (g344_428_7_9 r d) (g428_512_5_7 r d) 20797 23389 (by decide +kernel)
theorem j7632 (r : Rules) (d : Data r) : r.good 20797 22667 1627 3674 11517 :=
  r.join (j7630 r d) (j7631 r d) 20797 22667 (by decide +kernel)
theorem j7633 (r : Rules) (d : Data r) : r.good 20920 21183 331 3674 18540 :=
  r.join (j7629 r d) (j7632 r d) 20920 21183 (by decide +kernel)
theorem j7634 (r : Rules) (d : Data r) : r.good 20920 21183 331 8168 44111 :=
  r.join (j7633 r d) (j7289 r d) 20920 21183 (by decide +kernel)
theorem j7635 (r : Rules) (d : Data r) : r.good 20926 24512 8171 12912 27334 :=
  r.join (g1024_1280_2_2 r d) (g1280_1536_1_2 r d) 20926 24512 (by decide +kernel)
theorem j7636 (r : Rules) (d : Data r) : r.good 20926 24512 8171 17882 55803 :=
  r.join (j7635 r d) (j7266 r d) 20926 24512 (by decide +kernel)
theorem j7637 (r : Rules) (d : Data r) : r.good 20926 21183 331 17882 99914 :=
  r.join (j7634 r d) (j7636 r d) 20926 21183 (by decide +kernel)
theorem j7638 (r : Rules) (d : Data r) : r.good 20921 35781 17891 20922 17317 :=
  r.join (g2048_2304_1_1 r d) (g2304_2352_1_1 r d) 20921 35781 (by decide +kernel)
theorem j7639 (r : Rules) (d : Data r) : r.good 20926 21183 331 20922 117231 :=
  r.join (j7637 r d) (j7638 r d) 20926 21183 (by decide +kernel)
theorem block180 (r : Rules) (d : Data r) : r.cover 20926 21169 :=
  r.finish (j7639 r d) 20926 21169 48 (by decide +kernel)
theorem j7640 (r : Rules) (d : Data r) : r.good 21167 21514 331 360 134 :=
  r.join (g65_68_61_64 r d) (g68_71_58_61 r d) 21167 21514 (by decide +kernel)
theorem j7641 (r : Rules) (d : Data r) : r.good 21041 21447 383 420 207 :=
  r.join (g74_77_53_55 r d) (g77_80_50_53 r d) 21041 21447 (by decide +kernel)
theorem j7642 (r : Rules) (d : Data r) : r.good 21041 21447 367 420 309 :=
  r.join (g71_74_55_58 r d) (j7641 r d) 21041 21447 (by decide +kernel)
theorem j7643 (r : Rules) (d : Data r) : r.good 21167 21447 331 420 443 :=
  r.join (j7640 r d) (j7642 r d) 21167 21447 (by decide +kernel)
theorem j7644 (r : Rules) (d : Data r) : r.good 21103 21470 421 488 176 :=
  r.join (g80_86_47_50 r d) (g86_92_43_46 r d) 21103 21470 (by decide +kernel)
theorem j7645 (r : Rules) (d : Data r) : r.good 21167 21447 331 488 619 :=
  r.join (j7643 r d) (j7644 r d) 21167 21447 (by decide +kernel)
theorem j7646 (r : Rules) (d : Data r) : r.good 21053 21603 491 570 290 :=
  r.join (g92_98_40_43 r d) (g98_103_37_39 r d) 21053 21603 (by decide +kernel)
theorem j7647 (r : Rules) (d : Data r) : r.good 21046 21453 571 678 631 :=
  r.join (g103_113_34_37 r d) (g113_122_31_33 r d) 21046 21453 (by decide +kernel)
theorem j7648 (r : Rules) (d : Data r) : r.good 21053 21453 491 678 921 :=
  r.join (j7646 r d) (j7647 r d) 21053 21453 (by decide +kernel)
theorem j7649 (r : Rules) (d : Data r) : r.good 21167 21447 331 678 1540 :=
  r.join (j7645 r d) (j7648 r d) 21167 21447 (by decide +kernel)
theorem j7650 (r : Rules) (d : Data r) : r.good 21034 21778 751 908 891 :=
  r.join (g131_139_26_28 r d) (g139_154_23_26 r d) 21034 21778 (by decide +kernel)
theorem j7651 (r : Rules) (d : Data r) : r.good 21034 21778 683 908 1232 :=
  r.join (g122_131_28_31 r d) (j7650 r d) 21034 21778 (by decide +kernel)
theorem j7652 (r : Rules) (d : Data r) : r.good 20937 21863 911 1154 1360 :=
  r.join (g154_167_21_23 r d) (g167_190_18_21 r d) 20937 21863 (by decide +kernel)
theorem j7653 (r : Rules) (d : Data r) : r.good 21073 21912 1163 1622 2757 :=
  r.join (g190_207_16_18 r d) (g207_256_13_16 r d) 21073 21912 (by decide +kernel)
theorem j7654 (r : Rules) (d : Data r) : r.good 21073 21863 911 1622 4117 :=
  r.join (j7652 r d) (j7653 r d) 21073 21863 (by decide +kernel)
theorem j7655 (r : Rules) (d : Data r) : r.good 21073 21778 683 1622 5349 :=
  r.join (j7651 r d) (j7654 r d) 21073 21778 (by decide +kernel)
theorem j7656 (r : Rules) (d : Data r) : r.good 21167 21447 331 1622 6889 :=
  r.join (j7649 r d) (j7655 r d) 21167 21447 (by decide +kernel)
theorem j7657 (r : Rules) (d : Data r) : r.good 20997 22667 1627 2334 3765 :=
  r.join (g256_288_11_13 r d) (g288_344_9_11 r d) 20997 22667 (by decide +kernel)
theorem j7658 (r : Rules) (d : Data r) : r.good 20997 22667 1627 3674 11517 :=
  r.join (j7657 r d) (j7631 r d) 20997 22667 (by decide +kernel)
theorem j7659 (r : Rules) (d : Data r) : r.good 21167 21447 331 3674 18406 :=
  r.join (j7656 r d) (j7658 r d) 21167 21447 (by decide +kernel)
theorem j7660 (r : Rules) (d : Data r) : r.good 21167 21447 331 8168 43977 :=
  r.join (j7659 r d) (j7289 r d) 21167 21447 (by decide +kernel)
theorem j7661 (r : Rules) (d : Data r) : r.good 21167 21447 331 17882 99780 :=
  r.join (j7660 r d) (j7636 r d) 21167 21447 (by decide +kernel)
theorem j7662 (r : Rules) (d : Data r) : r.good 21169 35781 17891 21170 18868 :=
  r.join (g2048_2304_1_1 r d) (g2304_2379_1_1 r d) 21169 35781 (by decide +kernel)
theorem j7663 (r : Rules) (d : Data r) : r.good 21169 21447 331 21170 118648 :=
  r.join (j7661 r d) (j7662 r d) 21169 21447 (by decide +kernel)
theorem block181 (r : Rules) (d : Data r) : r.cover 21170 21413 :=
  r.finish (j7663 r d) 21170 21413 48 (by decide +kernel)
theorem j7664 (r : Rules) (d : Data r) : r.good 21289 21885 337 368 134 :=
  r.join (g66_69_61_64 r d) (g69_72_58_61 r d) 21289 21885 (by decide +kernel)
theorem j7665 (r : Rules) (d : Data r) : r.good 21253 21783 373 402 171 :=
  r.join (g72_75_55_58 r d) (g75_78_53_55 r d) 21253 21783 (by decide +kernel)
theorem j7666 (r : Rules) (d : Data r) : r.good 21289 21783 337 402 305 :=
  r.join (j7664 r d) (j7665 r d) 21289 21783 (by decide +kernel)
theorem j7667 (r : Rules) (d : Data r) : r.good 21072 21676 409 440 174 :=
  r.join (g78_81_50_52 r d) (g81_84_48_50 r d) 21072 21676 (by decide +kernel)
theorem j7668 (r : Rules) (d : Data r) : r.good 21378 21706 443 510 283 :=
  r.join (g84_90_45_48 r d) (g90_96_42_45 r d) 21378 21706 (by decide +kernel)
theorem j7669 (r : Rules) (d : Data r) : r.good 21378 21676 409 510 457 :=
  r.join (j7667 r d) (j7668 r d) 21378 21676 (by decide +kernel)
theorem j7670 (r : Rules) (d : Data r) : r.good 21378 21676 337 510 762 :=
  r.join (j7666 r d) (j7669 r d) 21378 21676 (by decide +kernel)
theorem j7671 (r : Rules) (d : Data r) : r.good 21166 21881 521 588 364 :=
  r.join (g96_101_38_41 r d) (g101_106_36_38 r d) 21166 21881 (by decide +kernel)
theorem j7672 (r : Rules) (d : Data r) : r.good 21219 21940 593 702 671 :=
  r.join (g106_116_33_36 r d) (g116_125_30_33 r d) 21219 21940 (by decide +kernel)
theorem j7673 (r : Rules) (d : Data r) : r.good 21219 21881 521 702 1035 :=
  r.join (j7671 r d) (j7672 r d) 21219 21881 (by decide +kernel)
theorem j7674 (r : Rules) (d : Data r) : r.good 21378 21676 337 702 1797 :=
  r.join (j7670 r d) (j7673 r d) 21378 21676 (by decide +kernel)
theorem j7675 (r : Rules) (d : Data r) : r.good 21398 22300 769 930 894 :=
  r.join (g134_142_26_28 r d) (g142_157_23_26 r d) 21398 22300 (by decide +kernel)
theorem j7676 (r : Rules) (d : Data r) : r.good 21398 21978 709 930 1236 :=
  r.join (g125_134_28_30 r d) (j7675 r d) 21398 21978 (by decide +kernel)
theorem j7677 (r : Rules) (d : Data r) : r.good 21399 22461 937 1172 1323 :=
  r.join (g157_170_21_23 r d) (g170_192_18_21 r d) 21399 22461 (by decide +kernel)
theorem j7678 (r : Rules) (d : Data r) : r.good 21405 22438 1181 1622 2633 :=
  r.join (g192_224_15_18 r d) (g224_256_13_15 r d) 21405 22438 (by decide +kernel)
theorem j7679 (r : Rules) (d : Data r) : r.good 21405 22438 937 1622 3956 :=
  r.join (j7677 r d) (j7678 r d) 21405 22438 (by decide +kernel)
theorem j7680 (r : Rules) (d : Data r) : r.good 21405 21978 709 1622 5192 :=
  r.join (j7676 r d) (j7679 r d) 21405 21978 (by decide +kernel)
theorem j7681 (r : Rules) (d : Data r) : r.good 21405 21676 337 1622 6989 :=
  r.join (j7674 r d) (j7680 r d) 21405 21676 (by decide +kernel)
theorem j7682 (r : Rules) (d : Data r) : r.good 20153 23095 2137 3674 8820 :=
  r.join (g320_416_7_10 r d) (g416_512_5_7 r d) 20153 23095 (by decide +kernel)
theorem j7683 (r : Rules) (d : Data r) : r.good 21310 22777 1627 3674 11517 :=
  r.join (g256_320_10_13 r d) (j7682 r d) 21310 22777 (by decide +kernel)
theorem j7684 (r : Rules) (d : Data r) : r.good 21405 21676 337 3674 18506 :=
  r.join (j7681 r d) (j7683 r d) 21405 21676 (by decide +kernel)
theorem j7685 (r : Rules) (d : Data r) : r.good 21405 21676 337 8168 44077 :=
  r.join (j7684 r d) (j7289 r d) 21405 21676 (by decide +kernel)
theorem j7686 (r : Rules) (d : Data r) : r.good 21405 21676 337 17882 99880 :=
  r.join (j7685 r d) (j7636 r d) 21405 21676 (by decide +kernel)
theorem j7687 (r : Rules) (d : Data r) : r.good 21407 35781 17891 21408 20248 :=
  r.join (g2048_2304_1_1 r d) (g2304_2403_1_1 r d) 21407 35781 (by decide +kernel)
theorem j7688 (r : Rules) (d : Data r) : r.good 21407 21676 337 21408 120128 :=
  r.join (j7686 r d) (j7687 r d) 21407 21676 (by decide +kernel)
theorem block182 (r : Rules) (d : Data r) : r.cover 21414 21657 :=
  r.finish (j7688 r d) 21414 21657 48 (by decide +kernel)
theorem j7689 (r : Rules) (d : Data r) : r.good 21653 21904 337 368 100 :=
  r.join (g66_69_62_64 r d) (g69_72_59_62 r d) 21653 21904 (by decide +kernel)
theorem j7690 (r : Rules) (d : Data r) : r.good 21654 22006 373 402 171 :=
  r.join (g72_75_56_58 r d) (g75_78_54_56 r d) 21654 22006 (by decide +kernel)
theorem j7691 (r : Rules) (d : Data r) : r.good 21654 21904 337 402 271 :=
  r.join (j7689 r d) (j7690 r d) 21654 21904 (by decide +kernel)
theorem j7692 (r : Rules) (d : Data r) : r.good 21604 21980 431 492 247 :=
  r.join (g81_87_47_50 r d) (g87_93_44_47 r d) 21604 21980 (by decide +kernel)
theorem j7693 (r : Rules) (d : Data r) : r.good 21604 21980 409 492 351 :=
  r.join (g78_81_51_53 r d) (j7692 r d) 21604 21980 (by decide +kernel)
theorem j7694 (r : Rules) (d : Data r) : r.good 21654 21904 337 492 622 :=
  r.join (j7691 r d) (j7693 r d) 21654 21904 (by decide +kernel)
theorem j7695 (r : Rules) (d : Data r) : r.good 21640 21955 499 572 326 :=
  r.join (g93_99_40_43 r d) (g99_104_37_40 r d) 21640 21955 (by decide +kernel)
theorem j7696 (r : Rules) (d : Data r) : r.good 21454 21925 577 684 594 :=
  r.join (g104_114_34_37 r d) (g114_123_31_34 r d) 21454 21925 (by decide +kernel)
theorem j7697 (r : Rules) (d : Data r) : r.good 21640 21925 499 684 920 :=
  r.join (j7695 r d) (j7696 r d) 21640 21925 (by decide +kernel)
theorem j7698 (r : Rules) (d : Data r) : r.good 21654 21904 337 684 1542 :=
  r.join (j7694 r d) (j7697 r d) 21654 21904 (by decide +kernel)
theorem j7699 (r : Rules) (d : Data r) : r.good 21475 21952 757 968 1168 :=
  r.join (g132_148_25_28 r d) (g148_162_22_25 r d) 21475 21952 (by decide +kernel)
theorem j7700 (r : Rules) (d : Data r) : r.good 21475 21952 691 968 1509 :=
  r.join (g123_132_28_31 r d) (j7699 r d) 21475 21952 (by decide +kernel)
theorem j7701 (r : Rules) (d : Data r) : r.good 21073 22985 1277 1622 2183 :=
  r.join (g204_230_14_17 r d) (g230_256_13_15 r d) 21073 22985 (by decide +kernel)
theorem j7702 (r : Rules) (d : Data r) : r.good 21403 22459 1123 1622 2918 :=
  r.join (g186_204_17_19 r d) (j7701 r d) 21403 22459 (by decide +kernel)
theorem j7703 (r : Rules) (d : Data r) : r.good 21403 22332 971 1622 3720 :=
  r.join (g162_186_19_22 r d) (j7702 r d) 21403 22332 (by decide +kernel)
theorem j7704 (r : Rules) (d : Data r) : r.good 21475 21952 691 1622 5229 :=
  r.join (j7700 r d) (j7703 r d) 21475 21952 (by decide +kernel)
theorem j7705 (r : Rules) (d : Data r) : r.good 21654 21904 337 1622 6771 :=
  r.join (j7698 r d) (j7704 r d) 21654 21904 (by decide +kernel)
theorem j7706 (r : Rules) (d : Data r) : r.good 21654 21904 337 3674 18288 :=
  r.join (j7705 r d) (j7683 r d) 21654 21904 (by decide +kernel)
theorem j7707 (r : Rules) (d : Data r) : r.good 21654 21904 337 8168 43859 :=
  r.join (j7706 r d) (j7289 r d) 21654 21904 (by decide +kernel)
theorem j7708 (r : Rules) (d : Data r) : r.good 21654 21904 337 17882 99662 :=
  r.join (j7707 r d) (j7636 r d) 21654 21904 (by decide +kernel)
theorem j7709 (r : Rules) (d : Data r) : r.good 21649 35781 17891 21650 21803 :=
  r.join (g2048_2304_1_1 r d) (g2304_2430_1_1 r d) 21649 35781 (by decide +kernel)
theorem j7710 (r : Rules) (d : Data r) : r.good 21654 21904 337 21650 121465 :=
  r.join (j7708 r d) (j7709 r d) 21654 21904 (by decide +kernel)
theorem block183 (r : Rules) (d : Data r) : r.cover 21658 21900 :=
  r.finish (j7710 r d) 21658 21900 48 (by decide +kernel)
theorem j7711 (r : Rules) (d : Data r) : r.good 21784 22231 379 410 171 :=
  r.join (g73_76_56_58 r d) (g76_79_53_55 r d) 21784 22231 (by decide +kernel)
theorem j7712 (r : Rules) (d : Data r) : r.good 21784 22231 359 410 204 :=
  r.join (g70_73_58_61 r d) (j7711 r d) 21784 22231 (by decide +kernel)
theorem j7713 (r : Rules) (d : Data r) : r.good 21886 22207 347 410 271 :=
  r.join (g67_70_62_63 r d) (j7712 r d) 21886 22207 (by decide +kernel)
theorem j7714 (r : Rules) (d : Data r) : r.good 21667 22223 449 480 140 :=
  r.join (g85_88_47_49 r d) (g88_91_45_47 r d) 21667 22223 (by decide +kernel)
theorem j7715 (r : Rules) (d : Data r) : r.good 21707 22206 419 480 279 :=
  r.join (g79_85_49_52 r d) (j7714 r d) 21707 22206 (by decide +kernel)
theorem j7716 (r : Rules) (d : Data r) : r.good 21886 22206 347 480 550 :=
  r.join (j7713 r d) (j7715 r d) 21886 22206 (by decide +kernel)
theorem j7717 (r : Rules) (d : Data r) : r.good 21882 22401 487 548 251 :=
  r.join (g91_97_42_45 r d) (g97_100_40_42 r d) 21882 22401 (by decide +kernel)
theorem j7718 (r : Rules) (d : Data r) : r.good 21852 22279 557 662 702 :=
  r.join (g100_110_36_39 r d) (g110_120_33_36 r d) 21852 22279 (by decide +kernel)
theorem j7719 (r : Rules) (d : Data r) : r.good 21882 22279 487 662 953 :=
  r.join (j7717 r d) (j7718 r d) 21882 22279 (by decide +kernel)
theorem j7720 (r : Rules) (d : Data r) : r.good 21886 22206 347 662 1503 :=
  r.join (j7716 r d) (j7719 r d) 21886 22206 (by decide +kernel)
theorem j7721 (r : Rules) (d : Data r) : r.good 21814 22169 739 942 1163 :=
  r.join (g129_145_26_29 r d) (g145_159_23_25 r d) 21814 22169 (by decide +kernel)
theorem j7722 (r : Rules) (d : Data r) : r.good 21814 22169 673 942 1503 :=
  r.join (g120_129_29_32 r d) (j7721 r d) 21814 22169 (by decide +kernel)
theorem j7723 (r : Rules) (d : Data r) : r.good 21435 22552 1187 1622 2592 :=
  r.join (g193_225_15_18 r d) (g225_256_13_15 r d) 21435 22552 (by decide +kernel)
theorem j7724 (r : Rules) (d : Data r) : r.good 21435 22552 1033 1622 3400 :=
  r.join (g172_193_18_21 r d) (j7723 r d) 21435 22552 (by decide +kernel)
theorem j7725 (r : Rules) (d : Data r) : r.good 21651 22552 947 1622 3877 :=
  r.join (g159_172_21_23 r d) (j7724 r d) 21651 22552 (by decide +kernel)
theorem j7726 (r : Rules) (d : Data r) : r.good 21814 22169 673 1622 5380 :=
  r.join (j7722 r d) (j7725 r d) 21814 22169 (by decide +kernel)
theorem j7727 (r : Rules) (d : Data r) : r.good 21886 22169 347 1622 6883 :=
  r.join (j7720 r d) (j7726 r d) 21886 22169 (by decide +kernel)
theorem j7728 (r : Rules) (d : Data r) : r.good 21886 22169 347 3674 18400 :=
  r.join (j7727 r d) (j7683 r d) 21886 22169 (by decide +kernel)
theorem j7729 (r : Rules) (d : Data r) : r.good 17553 23427 3677 8168 25571 :=
  r.join (g512_768_3_6 r d) (g768_1024_2_3 r d) 17553 23427 (by decide +kernel)
theorem j7730 (r : Rules) (d : Data r) : r.good 21886 22169 347 8168 43971 :=
  r.join (j7728 r d) (j7729 r d) 21886 22169 (by decide +kernel)
theorem j7731 (r : Rules) (d : Data r) : r.good 21886 22169 347 17882 99774 :=
  r.join (j7730 r d) (j7636 r d) 21886 22169 (by decide +kernel)
theorem j7732 (r : Rules) (d : Data r) : r.good 21893 35781 17891 21894 23244 :=
  r.join (g2048_2304_1_1 r d) (g2304_2455_1_1 r d) 21893 35781 (by decide +kernel)
theorem j7733 (r : Rules) (d : Data r) : r.good 21893 22169 347 21894 123018 :=
  r.join (j7731 r d) (j7732 r d) 21893 22169 (by decide +kernel)
theorem block184 (r : Rules) (d : Data r) : r.cover 21901 22144 :=
  r.finish (j7733 r d) 21901 22144 48 (by decide +kernel)
theorem j7734 (r : Rules) (d : Data r) : r.good 22086 22628 379 410 171 :=
  r.join (g73_76_56_59 r d) (g76_79_54_56 r d) 22086 22628 (by decide +kernel)
theorem j7735 (r : Rules) (d : Data r) : r.good 22086 22616 359 410 171 :=
  r.join (g70_73_59_62 r d) (j7734 r d) 22086 22616 (by decide +kernel)
theorem j7736 (r : Rules) (d : Data r) : r.good 22086 22554 347 410 238 :=
  r.join (g67_70_62_64 r d) (j7735 r d) 22086 22554 (by decide +kernel)
theorem j7737 (r : Rules) (d : Data r) : r.good 22128 22515 433 480 176 :=
  r.join (g82_88_48_51 r d) (g88_91_46_48 r d) 22128 22515 (by decide +kernel)
theorem j7738 (r : Rules) (d : Data r) : r.good 22128 22515 419 480 280 :=
  r.join (g79_82_51_53 r d) (j7737 r d) 22128 22515 (by decide +kernel)
theorem j7739 (r : Rules) (d : Data r) : r.good 22128 22515 347 480 518 :=
  r.join (j7736 r d) (j7738 r d) 22128 22515 (by decide +kernel)
theorem j7740 (r : Rules) (d : Data r) : r.good 21957 22401 487 564 324 :=
  r.join (g91_97_42_45 r d) (g97_102_39_42 r d) 21957 22401 (by decide +kernel)
theorem j7741 (r : Rules) (d : Data r) : r.good 21998 22761 599 710 634 :=
  r.join (g107_117_34_37 r d) (g117_126_31_34 r d) 21998 22761 (by decide +kernel)
theorem j7742 (r : Rules) (d : Data r) : r.good 21998 22759 569 710 817 :=
  r.join (g102_107_37_39 r d) (j7741 r d) 21998 22759 (by decide +kernel)
theorem j7743 (r : Rules) (d : Data r) : r.good 21998 22401 487 710 1141 :=
  r.join (j7740 r d) (j7742 r d) 21998 22401 (by decide +kernel)
theorem j7744 (r : Rules) (d : Data r) : r.good 22128 22401 347 710 1659 :=
  r.join (j7739 r d) (j7743 r d) 22128 22401 (by decide +kernel)
theorem j7745 (r : Rules) (d : Data r) : r.good 22025 22416 773 984 1172 :=
  r.join (g135_151_25_28 r d) (g151_165_22_25 r d) 22025 22416 (by decide +kernel)
theorem j7746 (r : Rules) (d : Data r) : r.good 22025 22416 719 984 1515 :=
  r.join (g126_135_28_31 r d) (j7745 r d) 22025 22416 (by decide +kernel)
theorem j7747 (r : Rules) (d : Data r) : r.good 21885 23021 1279 1622 2142 :=
  r.join (g205_231_15_17 r d) (g231_256_13_15 r d) 21885 23021 (by decide +kernel)
theorem j7748 (r : Rules) (d : Data r) : r.good 21885 23019 1151 1622 2838 :=
  r.join (g188_205_17_19 r d) (j7747 r d) 21885 23019 (by decide +kernel)
theorem j7749 (r : Rules) (d : Data r) : r.good 21885 22792 991 1622 3602 :=
  r.join (g165_188_19_22 r d) (j7748 r d) 21885 22792 (by decide +kernel)
theorem j7750 (r : Rules) (d : Data r) : r.good 22025 22416 719 1622 5117 :=
  r.join (j7746 r d) (j7749 r d) 22025 22416 (by decide +kernel)
theorem j7751 (r : Rules) (d : Data r) : r.good 22128 22401 347 1622 6776 :=
  r.join (j7744 r d) (j7750 r d) 22128 22401 (by decide +kernel)
theorem j7752 (r : Rules) (d : Data r) : r.good 22038 23095 2137 3674 8820 :=
  r.join (g320_416_7_10 r d) (g416_512_6_7 r d) 22038 23095 (by decide +kernel)
theorem j7753 (r : Rules) (d : Data r) : r.good 22038 22777 1627 3674 11517 :=
  r.join (g256_320_10_13 r d) (j7752 r d) 22038 22777 (by decide +kernel)
theorem j7754 (r : Rules) (d : Data r) : r.good 22128 22401 347 3674 18293 :=
  r.join (j7751 r d) (j7753 r d) 22128 22401 (by decide +kernel)
theorem j7755 (r : Rules) (d : Data r) : r.good 22128 22401 347 8168 43864 :=
  r.join (j7754 r d) (j7729 r d) 22128 22401 (by decide +kernel)
theorem j7756 (r : Rules) (d : Data r) : r.good 22128 22401 347 17882 99667 :=
  r.join (j7755 r d) (j7636 r d) 22128 22401 (by decide +kernel)
theorem j7757 (r : Rules) (d : Data r) : r.good 22133 35781 17891 22134 24744 :=
  r.join (g2048_2304_1_1 r d) (g2304_2481_1_1 r d) 22133 35781 (by decide +kernel)
theorem j7758 (r : Rules) (d : Data r) : r.good 22133 22401 347 22134 124411 :=
  r.join (j7756 r d) (j7757 r d) 22133 22401 (by decide +kernel)
theorem block185 (r : Rules) (d : Data r) : r.cover 22145 22388 :=
  r.finish (j7758 r d) 22145 22388 48 (by decide +kernel)
theorem j7759 (r : Rules) (d : Data r) : r.good 22232 22856 383 420 137 :=
  r.join (g74_77_56_59 r d) (g77_80_53_56 r d) 22232 22856 (by decide +kernel)
theorem j7760 (r : Rules) (d : Data r) : r.good 22361 22753 367 420 171 :=
  r.join (g71_74_59_61 r d) (j7759 r d) 22361 22753 (by decide +kernel)
theorem j7761 (r : Rules) (d : Data r) : r.good 22361 22684 349 420 204 :=
  r.join (g68_71_62_64 r d) (j7760 r d) 22361 22684 (by decide +kernel)
theorem j7762 (r : Rules) (d : Data r) : r.good 22132 22882 467 504 106 :=
  r.join (g89_92_45_48 r d) (g92_95_44_46 r d) 22132 22882 (by decide +kernel)
theorem j7763 (r : Rules) (d : Data r) : r.good 22224 22827 439 504 282 :=
  r.join (g83_89_48_51 r d) (j7762 r d) 22224 22827 (by decide +kernel)
theorem j7764 (r : Rules) (d : Data r) : r.good 22224 22733 421 504 386 :=
  r.join (g80_83_51_53 r d) (j7763 r d) 22224 22733 (by decide +kernel)
theorem j7765 (r : Rules) (d : Data r) : r.good 22361 22684 349 504 590 :=
  r.join (j7761 r d) (j7764 r d) 22361 22684 (by decide +kernel)
theorem j7766 (r : Rules) (d : Data r) : r.good 22191 22721 509 570 290 :=
  r.join (g95_98_42_44 r d) (g98_103_39_41 r d) 22191 22721 (by decide +kernel)
theorem j7767 (r : Rules) (d : Data r) : r.good 22341 22715 571 678 668 :=
  r.join (g103_113_36_39 r d) (g113_122_33_35 r d) 22341 22715 (by decide +kernel)
theorem j7768 (r : Rules) (d : Data r) : r.good 22341 22715 509 678 958 :=
  r.join (j7766 r d) (j7767 r d) 22341 22715 (by decide +kernel)
theorem j7769 (r : Rules) (d : Data r) : r.good 22361 22684 349 678 1548 :=
  r.join (j7765 r d) (j7768 r d) 22361 22684 (by decide +kernel)
theorem j7770 (r : Rules) (d : Data r) : r.good 22290 23221 683 810 648 :=
  r.join (g122_131_30_33 r d) (g131_139_27_30 r d) 22290 23221 (by decide +kernel)
theorem j7771 (r : Rules) (d : Data r) : r.good 21934 22707 811 998 1098 :=
  r.join (g139_154_24_27 r d) (g154_167_22_24 r d) 21934 22707 (by decide +kernel)
theorem j7772 (r : Rules) (d : Data r) : r.good 22290 22707 683 998 1746 :=
  r.join (j7770 r d) (j7771 r d) 22290 22707 (by decide +kernel)
theorem j7773 (r : Rules) (d : Data r) : r.good 22065 23201 1289 1622 2059 :=
  r.join (g207_232_15_17 r d) (g232_256_13_15 r d) 22065 23201 (by decide +kernel)
theorem j7774 (r : Rules) (d : Data r) : r.good 22065 23201 1163 1622 2756 :=
  r.join (g190_207_17_19 r d) (j7773 r d) 22065 23201 (by decide +kernel)
theorem j7775 (r : Rules) (d : Data r) : r.good 22065 23201 1009 1622 3521 :=
  r.join (g167_190_19_22 r d) (j7774 r d) 22065 23201 (by decide +kernel)
theorem j7776 (r : Rules) (d : Data r) : r.good 22290 22707 683 1622 5267 :=
  r.join (j7772 r d) (j7775 r d) 22290 22707 (by decide +kernel)
theorem j7777 (r : Rules) (d : Data r) : r.good 22361 22684 349 1622 6815 :=
  r.join (j7769 r d) (j7776 r d) 22361 22684 (by decide +kernel)
theorem j7778 (r : Rules) (d : Data r) : r.good 22361 22684 349 3674 18332 :=
  r.join (j7777 r d) (j7753 r d) 22361 22684 (by decide +kernel)
theorem j7779 (r : Rules) (d : Data r) : r.good 22361 22684 349 8168 43903 :=
  r.join (j7778 r d) (j7729 r d) 22361 22684 (by decide +kernel)
theorem j7780 (r : Rules) (d : Data r) : r.good 22361 22684 349 17882 99706 :=
  r.join (j7779 r d) (j7636 r d) 22361 22684 (by decide +kernel)
theorem j7781 (r : Rules) (d : Data r) : r.good 22381 35781 17891 22382 26073 :=
  r.join (g2048_2304_1_1 r d) (g2304_2504_1_1 r d) 22381 35781 (by decide +kernel)
theorem j7782 (r : Rules) (d : Data r) : r.good 22381 22684 349 22382 125779 :=
  r.join (j7780 r d) (j7781 r d) 22381 22684 (by decide +kernel)
theorem block186 (r : Rules) (d : Data r) : r.cover 22389 22632 :=
  r.finish (j7782 r d) 22389 22632 48 (by decide +kernel)
theorem j7783 (r : Rules) (d : Data r) : r.good 22597 22950 373 402 137 :=
  r.join (g72_75_59_61 r d) (g75_78_56_58 r d) 22597 22950 (by decide +kernel)
theorem j7784 (r : Rules) (d : Data r) : r.good 22597 22944 353 402 204 :=
  r.join (g69_72_61_64 r d) (j7783 r d) 22597 22944 (by decide +kernel)
theorem j7785 (r : Rules) (d : Data r) : r.good 22389 22903 409 440 174 :=
  r.join (g78_81_53_55 r d) (g81_84_51_53 r d) 22389 22903 (by decide +kernel)
theorem j7786 (r : Rules) (d : Data r) : r.good 22416 22991 443 510 247 :=
  r.join (g84_90_48_51 r d) (g90_96_44_47 r d) 22416 22991 (by decide +kernel)
theorem j7787 (r : Rules) (d : Data r) : r.good 22416 22903 409 510 421 :=
  r.join (j7785 r d) (j7786 r d) 22416 22903 (by decide +kernel)
theorem j7788 (r : Rules) (d : Data r) : r.good 22597 22903 353 510 625 :=
  r.join (j7784 r d) (j7787 r d) 22597 22903 (by decide +kernel)
theorem j7789 (r : Rules) (d : Data r) : r.good 22306 22923 521 588 328 :=
  r.join (g96_101_40_43 r d) (g101_106_38_40 r d) 22306 22923 (by decide +kernel)
theorem j7790 (r : Rules) (d : Data r) : r.good 22505 23126 593 702 595 :=
  r.join (g106_116_35_38 r d) (g116_125_32_35 r d) 22505 23126 (by decide +kernel)
theorem j7791 (r : Rules) (d : Data r) : r.good 22505 22923 521 702 923 :=
  r.join (j7789 r d) (j7790 r d) 22505 22923 (by decide +kernel)
theorem j7792 (r : Rules) (d : Data r) : r.good 22597 22903 353 702 1548 :=
  r.join (j7788 r d) (j7791 r d) 22597 22903 (by decide +kernel)
theorem j7793 (r : Rules) (d : Data r) : r.good 22221 23069 709 824 650 :=
  r.join (g125_134_29_32 r d) (g134_142_27_29 r d) 22221 23069 (by decide +kernel)
theorem j7794 (r : Rules) (d : Data r) : r.good 22418 23155 827 1020 1062 :=
  r.join (g142_157_24_27 r d) (g157_170_22_24 r d) 22418 23155 (by decide +kernel)
theorem j7795 (r : Rules) (d : Data r) : r.good 22418 23069 709 1020 1712 :=
  r.join (j7793 r d) (j7794 r d) 22418 23069 (by decide +kernel)
theorem j7796 (r : Rules) (d : Data r) : r.good 22065 23237 1291 1622 2018 :=
  r.join (g208_232_15_17 r d) (g232_256_13_15 r d) 22065 23237 (by decide +kernel)
theorem j7797 (r : Rules) (d : Data r) : r.good 22065 23237 1181 1622 2675 :=
  r.join (g192_208_17_19 r d) (j7796 r d) 22065 23237 (by decide +kernel)
theorem j7798 (r : Rules) (d : Data r) : r.good 22249 23237 1021 1622 3441 :=
  r.join (g170_192_19_22 r d) (j7797 r d) 22249 23237 (by decide +kernel)
theorem j7799 (r : Rules) (d : Data r) : r.good 22418 23069 709 1622 5153 :=
  r.join (j7795 r d) (j7798 r d) 22418 23069 (by decide +kernel)
theorem j7800 (r : Rules) (d : Data r) : r.good 22597 22903 353 1622 6701 :=
  r.join (j7792 r d) (j7799 r d) 22597 22903 (by decide +kernel)
theorem j7801 (r : Rules) (d : Data r) : r.good 22548 24404 1627 2334 3765 :=
  r.join (g256_288_12_14 r d) (g288_344_9_12 r d) 22548 24404 (by decide +kernel)
theorem j7802 (r : Rules) (d : Data r) : r.good 22548 23389 1627 3674 11518 :=
  r.join (j7801 r d) (g344_512_6_9 r d) 22548 23389 (by decide +kernel)
theorem j7803 (r : Rules) (d : Data r) : r.good 22597 22903 353 3674 18219 :=
  r.join (j7800 r d) (j7802 r d) 22597 22903 (by decide +kernel)
theorem j7804 (r : Rules) (d : Data r) : r.good 22597 22903 353 8168 43790 :=
  r.join (j7803 r d) (j7729 r d) 22597 22903 (by decide +kernel)
theorem j7805 (r : Rules) (d : Data r) : r.good 22597 22903 353 17882 99593 :=
  r.join (j7804 r d) (j7636 r d) 22597 22903 (by decide +kernel)
theorem j7806 (r : Rules) (d : Data r) : r.good 22621 35781 17891 22622 27345 :=
  r.join (g2048_2304_1_1 r d) (g2304_2526_1_1 r d) 22621 35781 (by decide +kernel)
theorem j7807 (r : Rules) (d : Data r) : r.good 22621 22903 353 22622 126938 :=
  r.join (j7805 r d) (j7806 r d) 22621 22903 (by decide +kernel)
theorem block187 (r : Rules) (d : Data r) : r.cover 22633 22875 :=
  r.finish (j7807 r d) 22633 22875 48 (by decide +kernel)
theorem j7808 (r : Rules) (d : Data r) : r.good 22562 23422 379 410 171 :=
  r.join (g73_76_58_61 r d) (g76_79_55_58 r d) 22562 23422 (by decide +kernel)
theorem j7809 (r : Rules) (d : Data r) : r.good 22753 23334 359 410 239 :=
  r.join (g70_73_61_64 r d) (j7808 r d) 22753 23334 (by decide +kernel)
theorem j7810 (r : Rules) (d : Data r) : r.good 22843 23381 419 444 104 :=
  r.join (g79_82_53_55 r d) (g82_85_51_53 r d) 22843 23381 (by decide +kernel)
theorem j7811 (r : Rules) (d : Data r) : r.good 22513 23149 463 500 106 :=
  r.join (g88_91_47_49 r d) (g91_94_45_47 r d) 22513 23149 (by decide +kernel)
theorem j7812 (r : Rules) (d : Data r) : r.good 22589 23149 449 500 211 :=
  r.join (g85_88_49_51 r d) (j7811 r d) 22589 23149 (by decide +kernel)
theorem j7813 (r : Rules) (d : Data r) : r.good 22843 23149 419 500 315 :=
  r.join (j7810 r d) (j7812 r d) 22843 23149 (by decide +kernel)
theorem j7814 (r : Rules) (d : Data r) : r.good 22843 23149 359 500 554 :=
  r.join (j7809 r d) (j7813 r d) 22843 23149 (by decide +kernel)
theorem j7815 (r : Rules) (d : Data r) : r.good 22427 23137 503 548 108 :=
  r.join (g94_97_43_45 r d) (g97_100_41_44 r d) 22427 23137 (by decide +kernel)
theorem j7816 (r : Rules) (d : Data r) : r.good 22503 23393 557 608 330 :=
  r.join (g100_105_39_41 r d) (g105_110_37_39 r d) 22503 23393 (by decide +kernel)
theorem j7817 (r : Rules) (d : Data r) : r.good 22503 23293 557 662 665 :=
  r.join (j7816 r d) (g110_120_34_37 r d) 22503 23293 (by decide +kernel)
theorem j7818 (r : Rules) (d : Data r) : r.good 22503 23137 503 662 773 :=
  r.join (j7815 r d) (j7817 r d) 22503 23137 (by decide +kernel)
theorem j7819 (r : Rules) (d : Data r) : r.good 22843 23137 359 662 1327 :=
  r.join (j7814 r d) (j7818 r d) 22843 23137 (by decide +kernel)
theorem j7820 (r : Rules) (d : Data r) : r.good 22823 23554 673 788 608 :=
  r.join (g120_129_31_34 r d) (g129_137_29_31 r d) 22823 23554 (by decide +kernel)
theorem j7821 (r : Rules) (d : Data r) : r.good 22653 23883 797 942 857 :=
  r.join (g137_145_27_29 r d) (g145_159_24_27 r d) 22653 23883 (by decide +kernel)
theorem j7822 (r : Rules) (d : Data r) : r.good 22823 23554 673 942 1465 :=
  r.join (j7820 r d) (j7821 r d) 22823 23554 (by decide +kernel)
theorem j7823 (r : Rules) (d : Data r) : r.good 22864 23739 1187 1622 2592 :=
  r.join (g193_225_16_19 r d) (g225_256_14_16 r d) 22864 23739 (by decide +kernel)
theorem j7824 (r : Rules) (d : Data r) : r.good 22864 23739 1033 1622 3319 :=
  r.join (g172_193_19_22 r d) (j7823 r d) 22864 23739 (by decide +kernel)
theorem j7825 (r : Rules) (d : Data r) : r.good 22864 23674 947 1622 3796 :=
  r.join (g159_172_22_24 r d) (j7824 r d) 22864 23674 (by decide +kernel)
theorem j7826 (r : Rules) (d : Data r) : r.good 22864 23554 673 1622 5261 :=
  r.join (j7822 r d) (j7825 r d) 22864 23554 (by decide +kernel)
theorem j7827 (r : Rules) (d : Data r) : r.good 22864 23137 359 1622 6588 :=
  r.join (j7819 r d) (j7826 r d) 22864 23137 (by decide +kernel)
theorem j7828 (r : Rules) (d : Data r) : r.good 22864 23137 359 3674 18106 :=
  r.join (j7827 r d) (j7802 r d) 22864 23137 (by decide +kernel)
theorem j7829 (r : Rules) (d : Data r) : r.good 22864 23137 359 8168 43677 :=
  r.join (j7828 r d) (j7729 r d) 22864 23137 (by decide +kernel)
theorem j7830 (r : Rules) (d : Data r) : r.good 22864 23137 359 17882 99480 :=
  r.join (j7829 r d) (j7636 r d) 22864 23137 (by decide +kernel)
theorem j7831 (r : Rules) (d : Data r) : r.good 22871 35781 17891 22872 28909 :=
  r.join (g2048_2304_1_1 r d) (g2304_2553_1_1 r d) 22871 35781 (by decide +kernel)
theorem j7832 (r : Rules) (d : Data r) : r.good 22871 23137 359 22872 128389 :=
  r.join (j7830 r d) (j7831 r d) 22871 23137 (by decide +kernel)
theorem block188 (r : Rules) (d : Data r) : r.cover 22876 23119 :=
  r.finish (j7832 r d) 22876 23119 48 (by decide +kernel)
theorem j7833 (r : Rules) (d : Data r) : r.good 23045 23658 383 420 137 :=
  r.join (g74_77_58_61 r d) (g77_80_55_58 r d) 23045 23658 (by decide +kernel)
theorem j7834 (r : Rules) (d : Data r) : r.good 23119 23487 367 420 239 :=
  r.join (g71_74_61_63 r d) (j7833 r d) 23119 23487 (by decide +kernel)
theorem j7835 (r : Rules) (d : Data r) : r.good 22949 23575 421 450 139 :=
  r.join (g80_83_53_55 r d) (g83_86_51_53 r d) 22949 23575 (by decide +kernel)
theorem j7836 (r : Rules) (d : Data r) : r.good 22889 23763 457 488 141 :=
  r.join (g86_89_49_51 r d) (g89_92_47_50 r d) 22889 23763 (by decide +kernel)
theorem j7837 (r : Rules) (d : Data r) : r.good 22949 23575 421 488 280 :=
  r.join (j7835 r d) (j7836 r d) 22949 23575 (by decide +kernel)
theorem j7838 (r : Rules) (d : Data r) : r.good 23119 23487 367 488 519 :=
  r.join (j7834 r d) (j7837 r d) 23119 23487 (by decide +kernel)
theorem j7839 (r : Rules) (d : Data r) : r.good 23012 23567 491 570 216 :=
  r.join (g92_98_44_47 r d) (g98_103_40_43 r d) 23012 23567 (by decide +kernel)
theorem j7840 (r : Rules) (d : Data r) : r.good 23018 23410 571 678 667 :=
  r.join (g103_113_37_40 r d) (g113_122_34_37 r d) 23018 23410 (by decide +kernel)
theorem j7841 (r : Rules) (d : Data r) : r.good 23018 23410 491 678 883 :=
  r.join (j7839 r d) (j7840 r d) 23018 23410 (by decide +kernel)
theorem j7842 (r : Rules) (d : Data r) : r.good 23119 23410 367 678 1402 :=
  r.join (j7838 r d) (j7841 r d) 23119 23410 (by decide +kernel)
theorem j7843 (r : Rules) (d : Data r) : r.good 23033 23904 683 810 610 :=
  r.join (g122_131_31_34 r d) (g131_139_28_31 r d) 23033 23904 (by decide +kernel)
theorem j7844 (r : Rules) (d : Data r) : r.good 22931 23518 811 998 1098 :=
  r.join (g139_154_25_28 r d) (g154_167_23_25 r d) 22931 23518 (by decide +kernel)
theorem j7845 (r : Rules) (d : Data r) : r.good 23033 23518 683 998 1708 :=
  r.join (j7843 r d) (j7844 r d) 23033 23518 (by decide +kernel)
theorem j7846 (r : Rules) (d : Data r) : r.good 22694 23695 1289 1622 2017 :=
  r.join (g207_232_15_18 r d) (g232_256_14_15 r d) 22694 23695 (by decide +kernel)
theorem j7847 (r : Rules) (d : Data r) : r.good 23094 23695 1163 1622 2673 :=
  r.join (g190_207_18_20 r d) (j7846 r d) 23094 23695 (by decide +kernel)
theorem j7848 (r : Rules) (d : Data r) : r.good 23094 23695 1009 1622 3438 :=
  r.join (g167_190_20_23 r d) (j7847 r d) 23094 23695 (by decide +kernel)
theorem j7849 (r : Rules) (d : Data r) : r.good 23094 23518 683 1622 5146 :=
  r.join (j7845 r d) (j7848 r d) 23094 23518 (by decide +kernel)
theorem j7850 (r : Rules) (d : Data r) : r.good 23119 23410 367 1622 6548 :=
  r.join (j7842 r d) (j7849 r d) 23119 23410 (by decide +kernel)
theorem j7851 (r : Rules) (d : Data r) : r.good 23119 23389 367 3674 18066 :=
  r.join (j7850 r d) (j7802 r d) 23119 23389 (by decide +kernel)
theorem j7852 (r : Rules) (d : Data r) : r.good 23119 23389 367 8168 43637 :=
  r.join (j7851 r d) (j7729 r d) 23119 23389 (by decide +kernel)
theorem j7853 (r : Rules) (d : Data r) : r.good 23119 23389 367 17882 99440 :=
  r.join (j7852 r d) (j7636 r d) 23119 23389 (by decide +kernel)
theorem j7854 (r : Rules) (d : Data r) : r.good 22961 35781 17891 22962 29314 :=
  r.join (g2048_2304_1_1 r d) (g2304_2560_1_1 r d) 22961 35781 (by decide +kernel)
theorem j7855 (r : Rules) (d : Data r) : r.good 23117 35781 17891 23118 30473 :=
  r.join (j7854 r d) (g2560_2580_1_1 r d) 23117 35781 (by decide +kernel)
theorem j7856 (r : Rules) (d : Data r) : r.good 23119 23389 367 23118 129913 :=
  r.join (j7853 r d) (j7855 r d) 23119 23389 (by decide +kernel)
theorem block189 (r : Rules) (d : Data r) : r.cover 23120 23363 :=
  r.finish (j7856 r d) 23120 23363 48 (by decide +kernel)
theorem j7857 (r : Rules) (d : Data r) : r.good 23119 23658 367 420 239 :=
  r.join (g71_74_61_64 r d) (j7833 r d) 23119 23658 (by decide +kernel)
theorem j7858 (r : Rules) (d : Data r) : r.good 23138 23816 467 504 106 :=
  r.join (g89_92_47_50 r d) (g92_95_46_48 r d) 23138 23816 (by decide +kernel)
theorem j7859 (r : Rules) (d : Data r) : r.good 23150 23705 439 504 282 :=
  r.join (g83_89_50_53 r d) (j7858 r d) 23150 23705 (by decide +kernel)
theorem j7860 (r : Rules) (d : Data r) : r.good 23150 23705 421 504 351 :=
  r.join (g80_83_53_56 r d) (j7859 r d) 23150 23705 (by decide +kernel)
theorem j7861 (r : Rules) (d : Data r) : r.good 23150 23658 367 504 590 :=
  r.join (j7857 r d) (j7860 r d) 23150 23658 (by decide +kernel)
theorem j7862 (r : Rules) (d : Data r) : r.good 23329 23803 509 570 217 :=
  r.join (g95_98_44_46 r d) (g98_103_41_43 r d) 23329 23803 (by decide +kernel)
theorem j7863 (r : Rules) (d : Data r) : r.good 23018 23977 601 678 484 :=
  r.join (g108_113_37_39 r d) (g113_122_34_37 r d) 23018 23977 (by decide +kernel)
theorem j7864 (r : Rules) (d : Data r) : r.good 23361 23977 571 678 631 :=
  r.join (g103_108_39_41 r d) (j7863 r d) 23361 23977 (by decide +kernel)
theorem j7865 (r : Rules) (d : Data r) : r.good 23361 23803 509 678 848 :=
  r.join (j7862 r d) (j7864 r d) 23361 23803 (by decide +kernel)
theorem j7866 (r : Rules) (d : Data r) : r.good 23361 23658 367 678 1438 :=
  r.join (j7861 r d) (j7865 r d) 23361 23658 (by decide +kernel)
theorem j7867 (r : Rules) (d : Data r) : r.good 23139 24051 811 954 860 :=
  r.join (g139_147_27_29 r d) (g147_161_24_27 r d) 23139 24051 (by decide +kernel)
theorem j7868 (r : Rules) (d : Data r) : r.good 23139 23904 683 954 1470 :=
  r.join (j7843 r d) (j7867 r d) 23139 23904 (by decide +kernel)
theorem j7869 (r : Rules) (d : Data r) : r.good 23248 23920 1259 1622 2182 :=
  r.join (g203_230_16_18 r d) (g230_256_14_16 r d) 23248 23920 (by decide +kernel)
theorem j7870 (r : Rules) (d : Data r) : r.good 23248 23920 1117 1622 2917 :=
  r.join (g185_203_18_21 r d) (j7869 r d) 23248 23920 (by decide +kernel)
theorem j7871 (r : Rules) (d : Data r) : r.good 23289 23920 967 1622 3758 :=
  r.join (g161_185_21_24 r d) (j7870 r d) 23289 23920 (by decide +kernel)
theorem j7872 (r : Rules) (d : Data r) : r.good 23289 23904 683 1622 5228 :=
  r.join (j7868 r d) (j7871 r d) 23289 23904 (by decide +kernel)
theorem j7873 (r : Rules) (d : Data r) : r.good 23361 23658 367 1622 6666 :=
  r.join (j7866 r d) (j7872 r d) 23361 23658 (by decide +kernel)
theorem j7874 (r : Rules) (d : Data r) : r.good 23330 24404 1627 2334 3765 :=
  r.join (g256_288_12_14 r d) (g288_344_10_12 r d) 23330 24404 (by decide +kernel)
theorem j7875 (r : Rules) (d : Data r) : r.good 22038 23991 2339 3674 7752 :=
  r.join (g344_428_7_10 r d) (g428_512_6_7 r d) 22038 23991 (by decide +kernel)
theorem j7876 (r : Rules) (d : Data r) : r.good 23330 23991 1627 3674 11517 :=
  r.join (j7874 r d) (j7875 r d) 23330 23991 (by decide +kernel)
theorem j7877 (r : Rules) (d : Data r) : r.good 23361 23658 367 3674 18183 :=
  r.join (j7873 r d) (j7876 r d) 23361 23658 (by decide +kernel)
theorem j7878 (r : Rules) (d : Data r) : r.good 17553 25738 3677 8168 25571 :=
  r.join (g512_768_3_6 r d) (g768_1024_2_4 r d) 17553 25738 (by decide +kernel)
theorem j7879 (r : Rules) (d : Data r) : r.good 23361 23658 367 8168 43754 :=
  r.join (j7877 r d) (j7878 r d) 23361 23658 (by decide +kernel)
theorem j7880 (r : Rules) (d : Data r) : r.good 23361 23658 367 17882 99557 :=
  r.join (j7879 r d) (j7636 r d) 23361 23658 (by decide +kernel)
theorem j7881 (r : Rules) (d : Data r) : r.good 23357 35781 17891 23358 31807 :=
  r.join (j7854 r d) (g2560_2603_1_1 r d) 23357 35781 (by decide +kernel)
theorem j7882 (r : Rules) (d : Data r) : r.good 23361 23658 367 23358 131364 :=
  r.join (j7880 r d) (j7881 r d) 23361 23658 (by decide +kernel)
theorem block190 (r : Rules) (d : Data r) : r.cover 23364 23607 :=
  r.finish (j7882 r d) 23364 23607 48 (by decide +kernel)
theorem j7883 (r : Rules) (d : Data r) : r.good 23464 24059 383 420 137 :=
  r.join (g74_77_59_62 r d) (g77_80_56_59 r d) 23464 24059 (by decide +kernel)
theorem j7884 (r : Rules) (d : Data r) : r.good 23498 23854 367 420 239 :=
  r.join (g71_74_62_64 r d) (j7883 r d) 23498 23854 (by decide +kernel)
theorem j7885 (r : Rules) (d : Data r) : r.good 23382 23996 421 450 139 :=
  r.join (g80_83_54_56 r d) (g83_86_52_54 r d) 23382 23996 (by decide +kernel)
theorem j7886 (r : Rules) (d : Data r) : r.good 23376 24220 457 488 212 :=
  r.join (g86_89_50_52 r d) (g89_92_48_51 r d) 23376 24220 (by decide +kernel)
theorem j7887 (r : Rules) (d : Data r) : r.good 23382 23996 421 488 351 :=
  r.join (j7885 r d) (j7886 r d) 23382 23996 (by decide +kernel)
theorem j7888 (r : Rules) (d : Data r) : r.good 23498 23854 367 488 590 :=
  r.join (j7884 r d) (j7887 r d) 23498 23854 (by decide +kernel)
theorem j7889 (r : Rules) (d : Data r) : r.good 23535 24058 491 570 216 :=
  r.join (g92_98_45_48 r d) (g98_103_41_44 r d) 23535 24058 (by decide +kernel)
theorem j7890 (r : Rules) (d : Data r) : r.good 23522 23977 571 678 631 :=
  r.join (g103_113_38_41 r d) (g113_122_34_37 r d) 23522 23977 (by decide +kernel)
theorem j7891 (r : Rules) (d : Data r) : r.good 23535 23977 491 678 847 :=
  r.join (j7889 r d) (j7890 r d) 23535 23977 (by decide +kernel)
theorem j7892 (r : Rules) (d : Data r) : r.good 23535 23854 367 678 1437 :=
  r.join (j7888 r d) (j7891 r d) 23535 23854 (by decide +kernel)
theorem j7893 (r : Rules) (d : Data r) : r.good 23461 23904 683 810 610 :=
  r.join (g122_131_31_34 r d) (g131_139_29_31 r d) 23461 23904 (by decide +kernel)
theorem j7894 (r : Rules) (d : Data r) : r.good 23582 24329 811 998 1098 :=
  r.join (g139_154_26_29 r d) (g154_167_23_26 r d) 23582 24329 (by decide +kernel)
theorem j7895 (r : Rules) (d : Data r) : r.good 23582 23904 683 998 1708 :=
  r.join (j7893 r d) (j7894 r d) 23582 23904 (by decide +kernel)
theorem j7896 (r : Rules) (d : Data r) : r.good 23536 24490 1289 1622 2017 :=
  r.join (g207_232_16_18 r d) (g232_256_14_16 r d) 23536 24490 (by decide +kernel)
theorem j7897 (r : Rules) (d : Data r) : r.good 23536 24422 1163 1622 2673 :=
  r.join (g190_207_18_20 r d) (j7896 r d) 23536 24422 (by decide +kernel)
theorem j7898 (r : Rules) (d : Data r) : r.good 23536 24215 1009 1622 3438 :=
  r.join (g167_190_20_23 r d) (j7897 r d) 23536 24215 (by decide +kernel)
theorem j7899 (r : Rules) (d : Data r) : r.good 23582 23904 683 1622 5146 :=
  r.join (j7895 r d) (j7898 r d) 23582 23904 (by decide +kernel)
theorem j7900 (r : Rules) (d : Data r) : r.good 23582 23854 367 1622 6583 :=
  r.join (j7892 r d) (j7899 r d) 23582 23854 (by decide +kernel)
theorem j7901 (r : Rules) (d : Data r) : r.good 23032 25643 2137 3674 8820 :=
  r.join (g320_416_8_11 r d) (g416_512_6_8 r d) 23032 25643 (by decide +kernel)
theorem j7902 (r : Rules) (d : Data r) : r.good 23441 24404 1627 3674 11605 :=
  r.join (g256_320_11_14 r d) (j7901 r d) 23441 24404 (by decide +kernel)
theorem j7903 (r : Rules) (d : Data r) : r.good 23582 23854 367 3674 18188 :=
  r.join (j7900 r d) (j7902 r d) 23582 23854 (by decide +kernel)
theorem j7904 (r : Rules) (d : Data r) : r.good 23404 25738 3677 8168 25571 :=
  r.join (g512_768_4_6 r d) (g768_1024_2_4 r d) 23404 25738 (by decide +kernel)
theorem j7905 (r : Rules) (d : Data r) : r.good 23582 23854 367 8168 43759 :=
  r.join (j7903 r d) (j7904 r d) 23582 23854 (by decide +kernel)
theorem j7906 (r : Rules) (d : Data r) : r.good 23582 23854 367 17882 99562 :=
  r.join (j7905 r d) (j7636 r d) 23582 23854 (by decide +kernel)
theorem j7907 (r : Rules) (d : Data r) : r.good 23603 35781 17891 23604 33085 :=
  r.join (j7854 r d) (g2560_2625_1_1 r d) 23603 35781 (by decide +kernel)
theorem j7908 (r : Rules) (d : Data r) : r.good 23603 23854 367 23604 132647 :=
  r.join (j7906 r d) (j7907 r d) 23603 23854 (by decide +kernel)
theorem block191 (r : Rules) (d : Data r) : r.cover 23608 23850 :=
  r.finish (j7908 r d) 23608 23850 48 (by decide +kernel)
theorem j7909 (r : Rules) (d : Data r) : r.good 23746 24117 373 402 171 :=
  r.join (g72_75_62_64 r d) (g75_78_59_61 r d) 23746 24117 (by decide +kernel)
theorem j7910 (r : Rules) (d : Data r) : r.good 23764 24130 409 458 209 :=
  r.join (g78_81_56_58 r d) (g81_87_52_55 r d) 23764 24130 (by decide +kernel)
theorem j7911 (r : Rules) (d : Data r) : r.good 23568 24428 479 510 178 :=
  r.join (g90_93_48_50 r d) (g93_96_46_48 r d) 23568 24428 (by decide +kernel)
theorem j7912 (r : Rules) (d : Data r) : r.good 23817 24428 461 510 284 :=
  r.join (g87_90_51_52 r d) (j7911 r d) 23817 24428 (by decide +kernel)
theorem j7913 (r : Rules) (d : Data r) : r.good 23817 24130 409 510 493 :=
  r.join (j7910 r d) (j7912 r d) 23817 24130 (by decide +kernel)
theorem j7914 (r : Rules) (d : Data r) : r.good 23817 24117 373 510 664 :=
  r.join (j7909 r d) (j7913 r d) 23817 24117 (by decide +kernel)
theorem j7915 (r : Rules) (d : Data r) : r.good 23804 24486 521 572 217 :=
  r.join (g96_99_44_46 r d) (g99_104_41_44 r d) 23804 24486 (by decide +kernel)
theorem j7916 (r : Rules) (d : Data r) : r.good 23804 24233 521 602 401 :=
  r.join (j7915 r d) (g104_109_39_41 r d) 23804 24233 (by decide +kernel)
theorem j7917 (r : Rules) (d : Data r) : r.good 23724 24279 607 692 446 :=
  r.join (g109_119_36_39 r d) (g119_124_34_36 r d) 23724 24279 (by decide +kernel)
theorem j7918 (r : Rules) (d : Data r) : r.good 23804 24233 521 692 847 :=
  r.join (j7916 r d) (j7917 r d) 23804 24233 (by decide +kernel)
theorem j7919 (r : Rules) (d : Data r) : r.good 23817 24117 373 692 1511 :=
  r.join (j7914 r d) (j7918 r d) 23817 24117 (by decide +kernel)
theorem j7920 (r : Rules) (d : Data r) : r.good 23809 24351 701 822 650 :=
  r.join (g124_133_31_34 r d) (g133_141_29_31 r d) 23809 24351 (by decide +kernel)
theorem j7921 (r : Rules) (d : Data r) : r.good 23304 24555 823 972 862 :=
  r.join (g141_149_27_29 r d) (g149_163_24_27 r d) 23304 24555 (by decide +kernel)
theorem j7922 (r : Rules) (d : Data r) : r.good 23809 24351 701 972 1512 :=
  r.join (j7920 r d) (j7921 r d) 23809 24351 (by decide +kernel)
theorem j7923 (r : Rules) (d : Data r) : r.good 23344 24300 1279 1622 2100 :=
  r.join (g205_231_16_18 r d) (g231_256_14_16 r d) 23344 24300 (by decide +kernel)
theorem j7924 (r : Rules) (d : Data r) : r.good 23344 24300 1129 1622 2795 :=
  r.join (g187_205_18_21 r d) (j7923 r d) 23344 24300 (by decide +kernel)
theorem j7925 (r : Rules) (d : Data r) : r.good 23583 24300 977 1622 3638 :=
  r.join (g163_187_21_24 r d) (j7924 r d) 23583 24300 (by decide +kernel)
theorem j7926 (r : Rules) (d : Data r) : r.good 23809 24300 701 1622 5150 :=
  r.join (j7922 r d) (j7925 r d) 23809 24300 (by decide +kernel)
theorem j7927 (r : Rules) (d : Data r) : r.good 23817 24117 373 1622 6661 :=
  r.join (j7919 r d) (j7926 r d) 23817 24117 (by decide +kernel)
theorem j7928 (r : Rules) (d : Data r) : r.good 23817 24117 373 3674 18266 :=
  r.join (j7927 r d) (j7902 r d) 23817 24117 (by decide +kernel)
theorem j7929 (r : Rules) (d : Data r) : r.good 23817 24117 373 8168 43837 :=
  r.join (j7928 r d) (j7904 r d) 23817 24117 (by decide +kernel)
theorem j7930 (r : Rules) (d : Data r) : r.good 23817 24117 373 17882 99640 :=
  r.join (j7929 r d) (j7636 r d) 23817 24117 (by decide +kernel)
theorem j7931 (r : Rules) (d : Data r) : r.good 23833 35781 17891 23834 34597 :=
  r.join (j7854 r d) (g2560_2651_1_1 r d) 23833 35781 (by decide +kernel)
theorem j7932 (r : Rules) (d : Data r) : r.good 23833 24117 373 23834 134237 :=
  r.join (j7930 r d) (j7931 r d) 23833 24117 (by decide +kernel)
theorem block192 (r : Rules) (d : Data r) : r.cover 23851 24094 :=
  r.finish (j7932 r d) 23851 24094 48 (by decide +kernel)
theorem j7933 (r : Rules) (d : Data r) : r.good 23729 24613 379 410 137 :=
  r.join (g73_76_61_64 r d) (g76_79_58_61 r d) 23729 24613 (by decide +kernel)
theorem j7934 (r : Rules) (d : Data r) : r.good 23922 24680 419 444 104 :=
  r.join (g79_82_55_58 r d) (g82_85_54_56 r d) 23922 24680 (by decide +kernel)
theorem j7935 (r : Rules) (d : Data r) : r.good 23972 24538 449 480 211 :=
  r.join (g85_88_52_54 r d) (g88_91_50_52 r d) 23972 24538 (by decide +kernel)
theorem j7936 (r : Rules) (d : Data r) : r.good 23972 24538 419 480 315 :=
  r.join (j7934 r d) (j7935 r d) 23972 24538 (by decide +kernel)
theorem j7937 (r : Rules) (d : Data r) : r.good 23972 24538 379 480 452 :=
  r.join (j7933 r d) (j7936 r d) 23972 24538 (by decide +kernel)
theorem j7938 (r : Rules) (d : Data r) : r.good 24068 24507 523 578 254 :=
  r.join (g97_100_44_46 r d) (g100_105_41_43 r d) 24068 24507 (by decide +kernel)
theorem j7939 (r : Rules) (d : Data r) : r.good 24068 24349 487 578 397 :=
  r.join (g91_97_46_49 r d) (j7938 r d) 24068 24349 (by decide +kernel)
theorem j7940 (r : Rules) (d : Data r) : r.good 23834 24519 613 702 410 :=
  r.join (g110_120_36_39 r d) (g120_125_34_36 r d) 23834 24519 (by decide +kernel)
theorem j7941 (r : Rules) (d : Data r) : r.good 23834 24519 587 702 594 :=
  r.join (g105_110_39_41 r d) (j7940 r d) 23834 24519 (by decide +kernel)
theorem j7942 (r : Rules) (d : Data r) : r.good 24068 24349 487 702 991 :=
  r.join (j7939 r d) (j7941 r d) 24068 24349 (by decide +kernel)
theorem j7943 (r : Rules) (d : Data r) : r.good 24068 24349 379 702 1443 :=
  r.join (j7937 r d) (j7942 r d) 24068 24349 (by decide +kernel)
theorem j7944 (r : Rules) (d : Data r) : r.good 23867 24607 709 824 650 :=
  r.join (g125_134_31_34 r d) (g134_142_29_31 r d) 23867 24607 (by decide +kernel)
theorem j7945 (r : Rules) (d : Data r) : r.good 23679 24667 827 978 863 :=
  r.join (g142_150_27_29 r d) (g150_164_24_27 r d) 23679 24667 (by decide +kernel)
theorem j7946 (r : Rules) (d : Data r) : r.good 23867 24607 709 978 1513 :=
  r.join (j7944 r d) (j7945 r d) 23867 24607 (by decide +kernel)
theorem j7947 (r : Rules) (d : Data r) : r.good 23344 25006 1279 1622 2100 :=
  r.join (g205_231_16_19 r d) (g231_256_14_16 r d) 23344 25006 (by decide +kernel)
theorem j7948 (r : Rules) (d : Data r) : r.good 23344 24837 1129 1622 2795 :=
  r.join (g187_205_18_21 r d) (j7947 r d) 23344 24837 (by decide +kernel)
theorem j7949 (r : Rules) (d : Data r) : r.good 23583 24574 983 1622 3598 :=
  r.join (g164_187_21_24 r d) (j7948 r d) 23583 24574 (by decide +kernel)
theorem j7950 (r : Rules) (d : Data r) : r.good 23867 24574 709 1622 5111 :=
  r.join (j7946 r d) (j7949 r d) 23867 24574 (by decide +kernel)
theorem j7951 (r : Rules) (d : Data r) : r.good 24068 24349 379 1622 6554 :=
  r.join (j7943 r d) (j7950 r d) 24068 24349 (by decide +kernel)
theorem j7952 (r : Rules) (d : Data r) : r.good 24068 24349 379 3674 18159 :=
  r.join (j7951 r d) (j7902 r d) 24068 24349 (by decide +kernel)
theorem j7953 (r : Rules) (d : Data r) : r.good 24068 24349 379 8168 43730 :=
  r.join (j7952 r d) (j7904 r d) 24068 24349 (by decide +kernel)
theorem j7954 (r : Rules) (d : Data r) : r.good 24068 24349 379 17882 99533 :=
  r.join (j7953 r d) (j7636 r d) 24068 24349 (by decide +kernel)
theorem j7955 (r : Rules) (d : Data r) : r.good 24091 35781 17891 24092 36226 :=
  r.join (j7854 r d) (g2560_2679_1_1 r d) 24091 35781 (by decide +kernel)
theorem j7956 (r : Rules) (d : Data r) : r.good 24091 24349 379 24092 135759 :=
  r.join (j7954 r d) (j7955 r d) 24091 24349 (by decide +kernel)
theorem block193 (r : Rules) (d : Data r) : r.cover 24095 24338 :=
  r.finish (j7956 r d) 24095 24338 48 (by decide +kernel)
theorem j7957 (r : Rules) (d : Data r) : r.good 24129 24894 383 390 68 :=
  r.join (g74_75_63_64 r d) (g75_76_62_63 r d) 24129 24894 (by decide +kernel)
theorem j7958 (r : Rules) (d : Data r) : r.good 24217 24861 397 402 68 :=
  r.join (g76_77_61_62 r d) (g77_78_60_61 r d) 24217 24861 (by decide +kernel)
theorem j7959 (r : Rules) (d : Data r) : r.good 24302 24948 409 420 68 :=
  r.join (g78_79_59_60 r d) (g79_80_58_59 r d) 24302 24948 (by decide +kernel)
theorem j7960 (r : Rules) (d : Data r) : r.good 24302 24861 397 420 136 :=
  r.join (j7958 r d) (j7959 r d) 24302 24861 (by decide +kernel)
theorem j7961 (r : Rules) (d : Data r) : r.good 24302 24861 383 420 204 :=
  r.join (j7957 r d) (j7960 r d) 24302 24861 (by decide +kernel)
theorem j7962 (r : Rules) (d : Data r) : r.good 24248 24997 431 440 105 :=
  r.join (g81_83_56_57 r d) (g83_84_55_56 r d) 24248 24997 (by decide +kernel)
theorem j7963 (r : Rules) (d : Data r) : r.good 24248 24838 421 440 139 :=
  r.join (g80_81_57_58 r d) (j7962 r d) 24248 24838 (by decide +kernel)
theorem j7964 (r : Rules) (d : Data r) : r.good 24246 25143 443 450 35 :=
  r.join (g84_85_54_56 r d) (g85_86_54_55 r d) 24246 25143 (by decide +kernel)
theorem j7965 (r : Rules) (d : Data r) : r.good 24246 25134 443 458 70 :=
  r.join (j7964 r d) (g86_87_53_54 r d) 24246 25134 (by decide +kernel)
theorem j7966 (r : Rules) (d : Data r) : r.good 24248 24838 421 458 209 :=
  r.join (j7963 r d) (j7965 r d) 24248 24838 (by decide +kernel)
theorem j7967 (r : Rules) (d : Data r) : r.good 24284 24893 461 480 141 :=
  r.join (g87_90_52_53 r d) (g90_91_50_51 r d) 24284 24893 (by decide +kernel)
theorem j7968 (r : Rules) (d : Data r) : r.good 24144 24940 499 510 70 :=
  r.join (g93_95_48_49 r d) (g95_96_47_48 r d) 24144 24940 (by decide +kernel)
theorem j7969 (r : Rules) (d : Data r) : r.good 24144 24836 487 510 141 :=
  r.join (g91_93_49_50 r d) (j7968 r d) 24144 24836 (by decide +kernel)
theorem j7970 (r : Rules) (d : Data r) : r.good 24284 24836 461 510 282 :=
  r.join (j7967 r d) (j7969 r d) 24284 24836 (by decide +kernel)
theorem j7971 (r : Rules) (d : Data r) : r.good 24284 24836 421 510 491 :=
  r.join (j7966 r d) (j7970 r d) 24284 24836 (by decide +kernel)
theorem j7972 (r : Rules) (d : Data r) : r.good 24302 24836 383 510 695 :=
  r.join (j7961 r d) (j7971 r d) 24302 24836 (by decide +kernel)
theorem j7973 (r : Rules) (d : Data r) : r.good 24068 24885 521 548 108 :=
  r.join (g96_98_46_47 r d) (g98_100_44_45 r d) 24068 24885 (by decide +kernel)
theorem j7974 (r : Rules) (d : Data r) : r.good 24209 24885 521 564 181 :=
  r.join (j7973 r d) (g100_102_43_44 r d) 24209 24885 (by decide +kernel)
theorem j7975 (r : Rules) (d : Data r) : r.good 24313 25157 587 608 183 :=
  r.join (g105_107_41_42 r d) (g107_110_40_41 r d) 24313 25157 (by decide +kernel)
theorem j7976 (r : Rules) (d : Data r) : r.good 24313 25035 569 608 256 :=
  r.join (g102_105_42_43 r d) (j7975 r d) 24313 25035 (by decide +kernel)
theorem j7977 (r : Rules) (d : Data r) : r.good 24313 24885 521 608 437 :=
  r.join (j7974 r d) (j7976 r d) 24313 24885 (by decide +kernel)
theorem j7978 (r : Rules) (d : Data r) : r.good 23978 24998 631 648 148 :=
  r.join (g113_114_38_39 r d) (g114_117_37_38 r d) 23978 24998 (by decide +kernel)
theorem j7979 (r : Rules) (d : Data r) : r.good 24141 24998 613 648 259 :=
  r.join (g110_113_39_40 r d) (j7978 r d) 24141 24998 (by decide +kernel)
theorem j7980 (r : Rules) (d : Data r) : r.good 24185 25048 677 710 112 :=
  r.join (g121_124_35_36 r d) (g124_126_34_35 r d) 24185 25048 (by decide +kernel)
theorem j7981 (r : Rules) (d : Data r) : r.good 24228 25041 659 710 187 :=
  r.join (g118_121_36_37 r d) (j7980 r d) 24228 25041 (by decide +kernel)
theorem j7982 (r : Rules) (d : Data r) : r.good 24228 25041 653 710 224 :=
  r.join (g117_118_37_38 r d) (j7981 r d) 24228 25041 (by decide +kernel)
theorem j7983 (r : Rules) (d : Data r) : r.good 24228 24998 613 710 483 :=
  r.join (j7979 r d) (j7982 r d) 24228 24998 (by decide +kernel)
theorem j7984 (r : Rules) (d : Data r) : r.good 24313 24885 521 710 920 :=
  r.join (j7977 r d) (j7983 r d) 24313 24885 (by decide +kernel)
theorem j7985 (r : Rules) (d : Data r) : r.good 24313 24836 383 710 1615 :=
  r.join (j7972 r d) (j7984 r d) 24313 24836 (by decide +kernel)
theorem j7986 (r : Rules) (d : Data r) : r.good 24224 25125 719 758 266 :=
  r.join (g126_129_33_34 r d) (g129_133_32_33 r d) 24224 25125 (by decide +kernel)
theorem j7987 (r : Rules) (d : Data r) : r.good 23963 25112 761 774 114 :=
  r.join (g133_135_31_32 r d) (g135_136_31_32 r d) 23963 25112 (by decide +kernel)
theorem j7988 (r : Rules) (d : Data r) : r.good 24330 25112 761 812 268 :=
  r.join (j7987 r d) (g136_140_30_31 r d) 24330 25112 (by decide +kernel)
theorem j7989 (r : Rules) (d : Data r) : r.good 24330 25112 719 812 534 :=
  r.join (j7986 r d) (j7988 r d) 24330 25112 (by decide +kernel)
theorem j7990 (r : Rules) (d : Data r) : r.good 24052 25026 839 884 311 :=
  r.join (g144_148_28_29 r d) (g148_152_27_28 r d) 24052 25026 (by decide +kernel)
theorem j7991 (r : Rules) (d : Data r) : r.good 24052 24835 839 920 468 :=
  r.join (j7990 r d) (g152_156_26_27 r d) 24052 24835 (by decide +kernel)
theorem j7992 (r : Rules) (d : Data r) : r.good 24052 24835 821 920 623 :=
  r.join (g140_144_29_30 r d) (j7991 r d) 24052 24835 (by decide +kernel)
theorem j7993 (r : Rules) (d : Data r) : r.good 24275 24835 821 972 899 :=
  r.join (j7992 r d) (g156_163_25_26 r d) 24275 24835 (by decide +kernel)
theorem j7994 (r : Rules) (d : Data r) : r.good 24330 24835 719 972 1433 :=
  r.join (j7989 r d) (j7993 r d) 24330 24835 (by decide +kernel)
theorem j7995 (r : Rules) (d : Data r) : r.good 24312 25401 977 1050 439 :=
  r.join (g163_169_24_25 r d) (g169_175_23_24 r d) 24312 25401 (by decide +kernel)
theorem j7996 (r : Rules) (d : Data r) : r.good 24171 25138 1093 1152 323 :=
  r.join (g181_186_21_22 r d) (g186_189_21_22 r d) 24171 25138 (by decide +kernel)
theorem j7997 (r : Rules) (d : Data r) : r.good 24171 25138 1051 1152 564 :=
  r.join (g175_181_22_23 r d) (j7996 r d) 24171 25138 (by decide +kernel)
theorem j7998 (r : Rules) (d : Data r) : r.good 24312 25138 977 1152 1003 :=
  r.join (j7995 r d) (j7997 r d) 24312 25138 (by decide +kernel)
theorem j7999 (r : Rules) (d : Data r) : r.good 23886 24979 1193 1328 906 :=
  r.join (g194_202_19_20 r d) (g202_216_18_19 r d) 23886 24979 (by decide +kernel)
theorem j8000 (r : Rules) (d : Data r) : r.good 23886 24979 1153 1328 1109 :=
  r.join (g189_194_20_21 r d) (j7999 r d) 23886 24979 (by decide +kernel)
theorem j8001 (r : Rules) (d : Data r) : r.good 24315 25361 1409 1622 1478 :=
  r.join (g221_239_16_17 r d) (g239_256_15_16 r d) 24315 25361 (by decide +kernel)
theorem j8002 (r : Rules) (d : Data r) : r.good 24315 25361 1361 1622 1686 :=
  r.join (g216_221_17_18 r d) (j8001 r d) 24315 25361 (by decide +kernel)
theorem j8003 (r : Rules) (d : Data r) : r.good 24315 24979 1153 1622 2795 :=
  r.join (j8000 r d) (j8002 r d) 24315 24979 (by decide +kernel)
theorem j8004 (r : Rules) (d : Data r) : r.good 24315 24979 977 1622 3798 :=
  r.join (j7998 r d) (j8003 r d) 24315 24979 (by decide +kernel)
theorem j8005 (r : Rules) (d : Data r) : r.good 24330 24835 719 1622 5231 :=
  r.join (j7994 r d) (j8004 r d) 24330 24835 (by decide +kernel)
theorem j8006 (r : Rules) (d : Data r) : r.good 24330 24835 383 1622 6846 :=
  r.join (j7985 r d) (j8005 r d) 24330 24835 (by decide +kernel)
theorem j8007 (r : Rules) (d : Data r) : r.good 23758 25484 1627 1824 1031 :=
  r.join (g256_264_14_15 r d) (g264_280_13_14 r d) 23758 25484 (by decide +kernel)
theorem j8008 (r : Rules) (d : Data r) : r.good 23758 25484 1627 1950 1683 :=
  r.join (j8007 r d) (g280_295_12_13 r d) 23758 25484 (by decide +kernel)
theorem j8009 (r : Rules) (d : Data r) : r.good 23573 25362 1951 2348 2301 :=
  r.join (g295_323_11_12 r d) (g323_347_10_11 r d) 23573 25362 (by decide +kernel)
theorem j8010 (r : Rules) (d : Data r) : r.good 23758 25362 1627 2348 3984 :=
  r.join (j8008 r d) (j8009 r d) 23758 25362 (by decide +kernel)
theorem j8011 (r : Rules) (d : Data r) : r.good 24183 25860 2351 2910 3316 :=
  r.join (g347_389_9_10 r d) (g389_420_8_9 r d) 24183 25860 (by decide +kernel)
theorem j8012 (r : Rules) (d : Data r) : r.good 23233 26252 2917 3674 4301 :=
  r.join (g420_466_7_8 r d) (g466_512_6_7 r d) 23233 26252 (by decide +kernel)
theorem j8013 (r : Rules) (d : Data r) : r.good 24183 25860 2351 3674 7617 :=
  r.join (j8011 r d) (j8012 r d) 24183 25860 (by decide +kernel)
theorem j8014 (r : Rules) (d : Data r) : r.good 24183 25362 1627 3674 11601 :=
  r.join (j8010 r d) (j8013 r d) 24183 25362 (by decide +kernel)
theorem j8015 (r : Rules) (d : Data r) : r.good 24330 24835 383 3674 18447 :=
  r.join (j8006 r d) (j8014 r d) 24330 24835 (by decide +kernel)
theorem j8016 (r : Rules) (d : Data r) : r.good 23795 25738 3677 5852 12497 :=
  r.join (g512_640_5_6 r d) (g640_768_4_5 r d) 23795 25738 (by decide +kernel)
theorem j8017 (r : Rules) (d : Data r) : r.good 20931 27931 5857 8168 13072 :=
  r.join (g768_896_3_4 r d) (g896_1024_2_3 r d) 20931 27931 (by decide +kernel)
theorem j8018 (r : Rules) (d : Data r) : r.good 23795 25738 3677 8168 25569 :=
  r.join (j8016 r d) (j8017 r d) 23795 25738 (by decide +kernel)
theorem j8019 (r : Rules) (d : Data r) : r.good 24330 24835 383 8168 44016 :=
  r.join (j8015 r d) (j8018 r d) 24330 24835 (by decide +kernel)
theorem j8020 (r : Rules) (d : Data r) : r.good 20926 31430 8171 12912 27334 :=
  r.join (g1024_1280_2_3 r d) (g1280_1536_1_2 r d) 20926 31430 (by decide +kernel)
theorem j8021 (r : Rules) (d : Data r) : r.good 20926 25833 8171 17882 55803 :=
  r.join (j8020 r d) (j7266 r d) 20926 25833 (by decide +kernel)
theorem j8022 (r : Rules) (d : Data r) : r.good 24330 24835 383 17882 99819 :=
  r.join (j8019 r d) (j8021 r d) 24330 24835 (by decide +kernel)
theorem j8023 (r : Rules) (d : Data r) : r.good 24337 35781 17891 24338 37566 :=
  r.join (j7854 r d) (g2560_2702_1_1 r d) 24337 35781 (by decide +kernel)
theorem j8024 (r : Rules) (d : Data r) : r.good 24337 24835 383 24338 137385 :=
  r.join (j8022 r d) (j8023 r d) 24337 24835 (by decide +kernel)
theorem block194 (r : Rules) (d : Data r) : r.cover 24339 24825 :=
  r.finish (j8024 r d) 24339 24825 48 (by decide +kernel)
theorem j8025 (r : Rules) (d : Data r) : r.good 24584 25357 409 440 174 :=
  r.join (g78_81_58_61 r d) (g81_84_56_58 r d) 24584 25357 (by decide +kernel)
theorem j8026 (r : Rules) (d : Data r) : r.good 24550 25386 479 510 178 :=
  r.join (g90_93_50_52 r d) (g93_96_48_50 r d) 24550 25386 (by decide +kernel)
theorem j8027 (r : Rules) (d : Data r) : r.good 24751 25250 443 510 354 :=
  r.join (g84_90_53_56 r d) (j8026 r d) 24751 25250 (by decide +kernel)
theorem j8028 (r : Rules) (d : Data r) : r.good 24751 25250 409 510 528 :=
  r.join (j8025 r d) (j8027 r d) 24751 25250 (by decide +kernel)
theorem j8029 (r : Rules) (d : Data r) : r.good 24751 25250 389 510 597 :=
  r.join (g75_78_61_64 r d) (j8028 r d) 24751 25250 (by decide +kernel)
theorem j8030 (r : Rules) (d : Data r) : r.good 24553 25161 521 572 218 :=
  r.join (g96_99_45_48 r d) (g99_104_43_45 r d) 24553 25161 (by decide +kernel)
theorem j8031 (r : Rules) (d : Data r) : r.good 24641 25161 521 602 402 :=
  r.join (j8030 r d) (g104_109_41_43 r d) 24641 25161 (by decide +kernel)
theorem j8032 (r : Rules) (d : Data r) : r.good 24609 25493 607 684 409 :=
  r.join (g109_114_39_41 r d) (g114_123_36_39 r d) 24609 25493 (by decide +kernel)
theorem j8033 (r : Rules) (d : Data r) : r.good 24641 25161 521 684 811 :=
  r.join (j8031 r d) (j8032 r d) 24641 25161 (by decide +kernel)
theorem j8034 (r : Rules) (d : Data r) : r.good 24751 25161 389 684 1408 :=
  r.join (j8029 r d) (j8033 r d) 24751 25161 (by decide +kernel)
theorem j8035 (r : Rules) (d : Data r) : r.good 24783 25566 691 812 535 :=
  r.join (g123_132_33_36 r d) (g132_140_30_33 r d) 24783 25566 (by decide +kernel)
theorem j8036 (r : Rules) (d : Data r) : r.good 24597 25450 821 1010 1060 :=
  r.join (g140_155_27_30 r d) (g155_168_24_27 r d) 24597 25450 (by decide +kernel)
theorem j8037 (r : Rules) (d : Data r) : r.good 24783 25450 691 1010 1595 :=
  r.join (j8035 r d) (j8036 r d) 24783 25450 (by decide +kernel)
theorem j8038 (r : Rules) (d : Data r) : r.good 24315 25176 1289 1622 2017 :=
  r.join (g207_232_16_19 r d) (g232_256_15_16 r d) 24315 25176 (by decide +kernel)
theorem j8039 (r : Rules) (d : Data r) : r.good 24377 25176 1163 1622 2673 :=
  r.join (g190_207_19_21 r d) (j8038 r d) 24377 25176 (by decide +kernel)
theorem j8040 (r : Rules) (d : Data r) : r.good 24377 25176 1013 1622 3398 :=
  r.join (g168_190_21_24 r d) (j8039 r d) 24377 25176 (by decide +kernel)
theorem j8041 (r : Rules) (d : Data r) : r.good 24783 25176 691 1622 4993 :=
  r.join (j8037 r d) (j8040 r d) 24783 25176 (by decide +kernel)
theorem j8042 (r : Rules) (d : Data r) : r.good 24783 25161 389 1622 6401 :=
  r.join (j8034 r d) (j8041 r d) 24783 25161 (by decide +kernel)
theorem j8043 (r : Rules) (d : Data r) : r.good 24427 26031 1627 2334 3765 :=
  r.join (g256_288_13_15 r d) (g288_344_10_13 r d) 24427 26031 (by decide +kernel)
theorem j8044 (r : Rules) (d : Data r) : r.good 23768 25728 2339 3674 7752 :=
  r.join (g344_428_8_10 r d) (g428_512_6_8 r d) 23768 25728 (by decide +kernel)
theorem j8045 (r : Rules) (d : Data r) : r.good 24427 25728 1627 3674 11517 :=
  r.join (j8043 r d) (j8044 r d) 24427 25728 (by decide +kernel)
theorem j8046 (r : Rules) (d : Data r) : r.good 24783 25161 389 3674 17918 :=
  r.join (j8042 r d) (j8045 r d) 24783 25161 (by decide +kernel)
theorem j8047 (r : Rules) (d : Data r) : r.good 24501 25738 3677 8168 25571 :=
  r.join (g512_768_4_6 r d) (g768_1024_3_4 r d) 24501 25738 (by decide +kernel)
theorem j8048 (r : Rules) (d : Data r) : r.good 24783 25161 389 8168 43489 :=
  r.join (j8046 r d) (j8047 r d) 24783 25161 (by decide +kernel)
theorem j8049 (r : Rules) (d : Data r) : r.good 24783 25161 389 17882 99292 :=
  r.join (j8048 r d) (j8021 r d) 24783 25161 (by decide +kernel)
theorem j8050 (r : Rules) (d : Data r) : r.good 24821 35781 17891 24822 40016 :=
  r.join (j7854 r d) (g2560_2744_1_1 r d) 24821 35781 (by decide +kernel)
theorem j8051 (r : Rules) (d : Data r) : r.good 24821 25161 389 24822 139308 :=
  r.join (j8049 r d) (j8050 r d) 24821 25161 (by decide +kernel)
theorem block195 (r : Rules) (d : Data r) : r.cover 24826 25069 :=
  r.finish (j8051 r d) 24826 25069 48 (by decide +kernel)
theorem j8052 (r : Rules) (d : Data r) : r.good 24998 25546 419 444 209 :=
  r.join (g79_82_58_60 r d) (g82_85_56_58 r d) 24998 25546 (by decide +kernel)
theorem j8053 (r : Rules) (d : Data r) : r.good 24908 25464 449 480 211 :=
  r.join (g85_88_54_56 r d) (g88_91_52_54 r d) 24908 25464 (by decide +kernel)
theorem j8054 (r : Rules) (d : Data r) : r.good 24998 25464 419 480 420 :=
  r.join (j8052 r d) (j8053 r d) 24998 25464 (by decide +kernel)
theorem j8055 (r : Rules) (d : Data r) : r.good 24998 25407 397 480 454 :=
  r.join (g76_79_61_63 r d) (j8054 r d) 24998 25407 (by decide +kernel)
theorem j8056 (r : Rules) (d : Data r) : r.good 24811 25621 523 578 290 :=
  r.join (g97_100_45_48 r d) (g100_105_43_45 r d) 24811 25621 (by decide +kernel)
theorem j8057 (r : Rules) (d : Data r) : r.good 25008 25323 487 578 469 :=
  r.join (g91_97_48_51 r d) (j8056 r d) 25008 25323 (by decide +kernel)
theorem j8058 (r : Rules) (d : Data r) : r.good 24999 25719 613 692 410 :=
  r.join (g110_115_39_41 r d) (g115_124_36_39 r d) 24999 25719 (by decide +kernel)
theorem j8059 (r : Rules) (d : Data r) : r.good 24999 25719 587 692 594 :=
  r.join (g105_110_41_43 r d) (j8058 r d) 24999 25719 (by decide +kernel)
theorem j8060 (r : Rules) (d : Data r) : r.good 25008 25323 487 692 1063 :=
  r.join (j8057 r d) (j8059 r d) 25008 25323 (by decide +kernel)
theorem j8061 (r : Rules) (d : Data r) : r.good 25008 25323 397 692 1517 :=
  r.join (j8055 r d) (j8060 r d) 25008 25323 (by decide +kernel)
theorem j8062 (r : Rules) (d : Data r) : r.good 24981 25873 701 822 573 :=
  r.join (g124_133_33_36 r d) (g133_141_30_33 r d) 24981 25873 (by decide +kernel)
theorem j8063 (r : Rules) (d : Data r) : r.good 24813 25512 823 1014 1061 :=
  r.join (g141_156_27_30 r d) (g156_169_24_27 r d) 24813 25512 (by decide +kernel)
theorem j8064 (r : Rules) (d : Data r) : r.good 24981 25512 701 1014 1634 :=
  r.join (j8062 r d) (j8063 r d) 24981 25512 (by decide +kernel)
theorem j8065 (r : Rules) (d : Data r) : r.good 25007 25819 1291 1622 1976 :=
  r.join (g208_232_17_19 r d) (g232_256_15_17 r d) 25007 25819 (by decide +kernel)
theorem j8066 (r : Rules) (d : Data r) : r.good 25007 25761 1171 1622 2632 :=
  r.join (g191_208_19_21 r d) (j8065 r d) 25007 25761 (by decide +kernel)
theorem j8067 (r : Rules) (d : Data r) : r.good 25007 25474 1019 1622 3397 :=
  r.join (g169_191_21_24 r d) (j8066 r d) 25007 25474 (by decide +kernel)
theorem j8068 (r : Rules) (d : Data r) : r.good 25007 25474 701 1622 5031 :=
  r.join (j8064 r d) (j8067 r d) 25007 25474 (by decide +kernel)
theorem j8069 (r : Rules) (d : Data r) : r.good 25008 25323 397 1622 6548 :=
  r.join (j8061 r d) (j8068 r d) 25008 25323 (by decide +kernel)
theorem j8070 (r : Rules) (d : Data r) : r.good 25008 25323 397 3674 18065 :=
  r.join (j8069 r d) (j8045 r d) 25008 25323 (by decide +kernel)
theorem j8071 (r : Rules) (d : Data r) : r.good 25008 25323 397 8168 43636 :=
  r.join (j8070 r d) (j8047 r d) 25008 25323 (by decide +kernel)
theorem j8072 (r : Rules) (d : Data r) : r.good 25008 25323 397 17882 99439 :=
  r.join (j8071 r d) (j8021 r d) 25008 25323 (by decide +kernel)
theorem j8073 (r : Rules) (d : Data r) : r.good 25057 35781 17891 25058 41302 :=
  r.join (j7854 r d) (g2560_2766_1_1 r d) 25057 35781 (by decide +kernel)
theorem j8074 (r : Rules) (d : Data r) : r.good 25057 25323 397 25058 140741 :=
  r.join (j8072 r d) (j8073 r d) 25057 25323 (by decide +kernel)
theorem block196 (r : Rules) (d : Data r) : r.cover 25070 25313 :=
  r.finish (j8074 r d) 25070 25313 48 (by decide +kernel)
theorem j8075 (r : Rules) (d : Data r) : r.good 25251 25558 419 462 315 :=
  r.join (g79_85_57_60 r d) (g85_88_54_56 r d) 25251 25558 (by decide +kernel)
theorem j8076 (r : Rules) (d : Data r) : r.good 24950 25810 463 500 213 :=
  r.join (g88_91_52_55 r d) (g91_94_50_52 r d) 24950 25810 (by decide +kernel)
theorem j8077 (r : Rules) (d : Data r) : r.good 25251 25558 419 500 528 :=
  r.join (j8075 r d) (j8076 r d) 25251 25558 (by decide +kernel)
theorem j8078 (r : Rules) (d : Data r) : r.good 25251 25558 397 500 562 :=
  r.join (g76_79_61_64 r d) (j8077 r d) 25251 25558 (by decide +kernel)
theorem j8079 (r : Rules) (d : Data r) : r.good 25162 25626 503 548 215 :=
  r.join (g94_97_48_50 r d) (g97_100_46_48 r d) 25162 25626 (by decide +kernel)
theorem j8080 (r : Rules) (d : Data r) : r.good 24887 25621 557 608 366 :=
  r.join (g100_105_43_45 r d) (g105_110_41_43 r d) 24887 25621 (by decide +kernel)
theorem j8081 (r : Rules) (d : Data r) : r.good 25118 25621 557 662 701 :=
  r.join (j8080 r d) (g110_120_38_41 r d) 25118 25621 (by decide +kernel)
theorem j8082 (r : Rules) (d : Data r) : r.good 25162 25621 503 662 916 :=
  r.join (j8079 r d) (j8081 r d) 25162 25621 (by decide +kernel)
theorem j8083 (r : Rules) (d : Data r) : r.good 25251 25558 397 662 1478 :=
  r.join (j8078 r d) (j8082 r d) 25251 25558 (by decide +kernel)
theorem j8084 (r : Rules) (d : Data r) : r.good 25184 25573 673 788 456 :=
  r.join (g120_129_34_37 r d) (g129_137_32_34 r d) 25184 25573 (by decide +kernel)
theorem j8085 (r : Rules) (d : Data r) : r.good 25170 25589 797 942 857 :=
  r.join (g137_145_30_32 r d) (g145_159_26_29 r d) 25170 25589 (by decide +kernel)
theorem j8086 (r : Rules) (d : Data r) : r.good 25184 25573 673 942 1313 :=
  r.join (j8084 r d) (j8085 r d) 25184 25573 (by decide +kernel)
theorem j8087 (r : Rules) (d : Data r) : r.good 24801 25824 1033 1292 1343 :=
  r.join (g172_193_21_24 r d) (g193_209_19_21 r d) 24801 25824 (by decide +kernel)
theorem j8088 (r : Rules) (d : Data r) : r.good 25177 25939 1297 1622 1935 :=
  r.join (g209_233_17_19 r d) (g233_256_15_17 r d) 25177 25939 (by decide +kernel)
theorem j8089 (r : Rules) (d : Data r) : r.good 25177 25824 1033 1622 3278 :=
  r.join (j8087 r d) (j8088 r d) 25177 25824 (by decide +kernel)
theorem j8090 (r : Rules) (d : Data r) : r.good 25177 25568 947 1622 3795 :=
  r.join (g159_172_24_26 r d) (j8089 r d) 25177 25568 (by decide +kernel)
theorem j8091 (r : Rules) (d : Data r) : r.good 25184 25568 673 1622 5108 :=
  r.join (j8086 r d) (j8090 r d) 25184 25568 (by decide +kernel)
theorem j8092 (r : Rules) (d : Data r) : r.good 25251 25558 397 1622 6586 :=
  r.join (j8083 r d) (j8091 r d) 25251 25558 (by decide +kernel)
theorem j8093 (r : Rules) (d : Data r) : r.good 25251 25558 397 3674 18103 :=
  r.join (j8092 r d) (j8045 r d) 25251 25558 (by decide +kernel)
theorem j8094 (r : Rules) (d : Data r) : r.good 25251 25558 397 8168 43674 :=
  r.join (j8093 r d) (j8047 r d) 25251 25558 (by decide +kernel)
theorem j8095 (r : Rules) (d : Data r) : r.good 25251 25558 397 17882 99477 :=
  r.join (j8094 r d) (j8021 r d) 25251 25558 (by decide +kernel)
theorem j8096 (r : Rules) (d : Data r) : r.good 25309 35781 17891 25310 42764 :=
  r.join (j7854 r d) (g2560_2791_1_1 r d) 25309 35781 (by decide +kernel)
theorem j8097 (r : Rules) (d : Data r) : r.good 25309 25558 397 25310 142241 :=
  r.join (j8095 r d) (j8096 r d) 25309 25558 (by decide +kernel)
theorem block197 (r : Rules) (d : Data r) : r.cover 25314 25557 :=
  r.finish (j8097 r d) 25314 25557 48 (by decide +kernel)
theorem j8098 (r : Rules) (d : Data r) : r.good 25429 25977 419 444 209 :=
  r.join (g79_82_59_61 r d) (g82_85_57_59 r d) 25429 25977 (by decide +kernel)
theorem j8099 (r : Rules) (d : Data r) : r.good 25387 25927 449 480 211 :=
  r.join (g85_88_55_57 r d) (g88_91_53_55 r d) 25387 25927 (by decide +kernel)
theorem j8100 (r : Rules) (d : Data r) : r.good 25429 25927 419 480 420 :=
  r.join (j8098 r d) (j8099 r d) 25429 25927 (by decide +kernel)
theorem j8101 (r : Rules) (d : Data r) : r.good 25429 25804 397 480 454 :=
  r.join (g76_79_62_64 r d) (j8100 r d) 25429 25804 (by decide +kernel)
theorem j8102 (r : Rules) (d : Data r) : r.good 25388 26149 523 578 290 :=
  r.join (g97_100_46_49 r d) (g100_105_44_46 r d) 25388 26149 (by decide +kernel)
theorem j8103 (r : Rules) (d : Data r) : r.good 25529 25810 487 578 505 :=
  r.join (g91_97_49_52 r d) (j8102 r d) 25529 25810 (by decide +kernel)
theorem j8104 (r : Rules) (d : Data r) : r.good 25236 26246 643 702 299 :=
  r.join (g115_120_38_40 r d) (g120_125_36_38 r d) 25236 26246 (by decide +kernel)
theorem j8105 (r : Rules) (d : Data r) : r.good 25236 26246 613 702 484 :=
  r.join (g110_115_39_42 r d) (j8104 r d) 25236 26246 (by decide +kernel)
theorem j8106 (r : Rules) (d : Data r) : r.good 25494 25827 587 702 668 :=
  r.join (g105_110_42_43 r d) (j8105 r d) 25494 25827 (by decide +kernel)
theorem j8107 (r : Rules) (d : Data r) : r.good 25529 25810 487 702 1173 :=
  r.join (j8103 r d) (j8106 r d) 25529 25810 (by decide +kernel)
theorem j8108 (r : Rules) (d : Data r) : r.good 25529 25804 397 702 1627 :=
  r.join (j8101 r d) (j8107 r d) 25529 25804 (by decide +kernel)
theorem j8109 (r : Rules) (d : Data r) : r.good 25513 26145 709 824 574 :=
  r.join (g125_134_33_36 r d) (g134_142_31_33 r d) 25513 26145 (by decide +kernel)
theorem j8110 (r : Rules) (d : Data r) : r.good 25433 26429 827 978 863 :=
  r.join (g142_150_29_31 r d) (g150_164_26_29 r d) 25433 26429 (by decide +kernel)
theorem j8111 (r : Rules) (d : Data r) : r.good 25513 26145 709 978 1437 :=
  r.join (j8109 r d) (j8110 r d) 25513 26145 (by decide +kernel)
theorem j8112 (r : Rules) (d : Data r) : r.good 25221 26524 1061 1302 1305 :=
  r.join (g176_196_21_24 r d) (g196_211_19_21 r d) 25221 26524 (by decide +kernel)
theorem j8113 (r : Rules) (d : Data r) : r.good 25211 26059 1303 1622 1852 :=
  r.join (g211_234_17_19 r d) (g234_256_15_17 r d) 25211 26059 (by decide +kernel)
theorem j8114 (r : Rules) (d : Data r) : r.good 25221 26059 1061 1622 3157 :=
  r.join (j8112 r d) (j8113 r d) 25221 26059 (by decide +kernel)
theorem j8115 (r : Rules) (d : Data r) : r.good 25224 26059 983 1622 3636 :=
  r.join (g164_176_24_26 r d) (j8114 r d) 25224 26059 (by decide +kernel)
theorem j8116 (r : Rules) (d : Data r) : r.good 25513 26059 709 1622 5073 :=
  r.join (j8111 r d) (j8115 r d) 25513 26059 (by decide +kernel)
theorem j8117 (r : Rules) (d : Data r) : r.good 25529 25804 397 1622 6700 :=
  r.join (j8108 r d) (j8116 r d) 25529 25804 (by decide +kernel)
theorem j8118 (r : Rules) (d : Data r) : r.good 23768 26990 2339 3674 7752 :=
  r.join (g344_428_8_11 r d) (g428_512_6_8 r d) 23768 26990 (by decide +kernel)
theorem j8119 (r : Rules) (d : Data r) : r.good 24427 26031 1627 3674 11517 :=
  r.join (j8043 r d) (j8118 r d) 24427 26031 (by decide +kernel)
theorem j8120 (r : Rules) (d : Data r) : r.good 25529 25804 397 3674 18217 :=
  r.join (j8117 r d) (j8119 r d) 25529 25804 (by decide +kernel)
theorem j8121 (r : Rules) (d : Data r) : r.good 24501 29284 3677 8168 25571 :=
  r.join (g512_768_4_7 r d) (g768_1024_3_4 r d) 24501 29284 (by decide +kernel)
theorem j8122 (r : Rules) (d : Data r) : r.good 25529 25804 397 8168 43788 :=
  r.join (j8120 r d) (j8121 r d) 25529 25804 (by decide +kernel)
theorem j8123 (r : Rules) (d : Data r) : r.good 25529 25804 397 17882 99591 :=
  r.join (j8122 r d) (j8021 r d) 25529 25804 (by decide +kernel)
theorem j8124 (r : Rules) (d : Data r) : r.good 25541 35781 17891 25542 43993 :=
  r.join (j7854 r d) (g2560_2812_1_1 r d) 25541 35781 (by decide +kernel)
theorem j8125 (r : Rules) (d : Data r) : r.good 25541 25804 397 25542 143584 :=
  r.join (j8123 r d) (j8124 r d) 25541 25804 (by decide +kernel)
theorem block198 (r : Rules) (d : Data r) : r.cover 25558 25800 :=
  r.finish (j8125 r d) 25558 25800 48 (by decide +kernel)
theorem j8126 (r : Rules) (d : Data r) : r.good 25593 26101 421 450 209 :=
  r.join (g80_83_59_61 r d) (g83_86_57_59 r d) 25593 26101 (by decide +kernel)
theorem j8127 (r : Rules) (d : Data r) : r.good 25653 26151 467 504 177 :=
  r.join (g89_92_52_55 r d) (g92_95_51_53 r d) 25653 26151 (by decide +kernel)
theorem j8128 (r : Rules) (d : Data r) : r.good 25653 26048 457 504 283 :=
  r.join (g86_89_55_56 r d) (j8127 r d) 25653 26048 (by decide +kernel)
theorem j8129 (r : Rules) (d : Data r) : r.good 25653 26048 421 504 492 :=
  r.join (j8126 r d) (j8128 r d) 25653 26048 (by decide +kernel)
theorem j8130 (r : Rules) (d : Data r) : r.good 25653 26048 401 504 526 :=
  r.join (g77_80_61_64 r d) (j8129 r d) 25653 26048 (by decide +kernel)
theorem j8131 (r : Rules) (d : Data r) : r.good 25757 26265 541 600 365 :=
  r.join (g98_103_45_48 r d) (g103_108_43_45 r d) 25757 26265 (by decide +kernel)
theorem j8132 (r : Rules) (d : Data r) : r.good 25757 26265 509 600 473 :=
  r.join (g95_98_49_51 r d) (j8131 r d) 25757 26265 (by decide +kernel)
theorem j8133 (r : Rules) (d : Data r) : r.good 25726 26501 631 720 336 :=
  r.join (g113_122_38_41 r d) (g122_127_35_38 r d) 25726 26501 (by decide +kernel)
theorem j8134 (r : Rules) (d : Data r) : r.good 25726 26443 601 720 521 :=
  r.join (g108_113_41_43 r d) (j8133 r d) 25726 26443 (by decide +kernel)
theorem j8135 (r : Rules) (d : Data r) : r.good 25757 26265 509 720 994 :=
  r.join (j8132 r d) (j8134 r d) 25757 26265 (by decide +kernel)
theorem j8136 (r : Rules) (d : Data r) : r.good 25757 26048 401 720 1520 :=
  r.join (j8130 r d) (j8135 r d) 25757 26048 (by decide +kernel)
theorem j8137 (r : Rules) (d : Data r) : r.good 25699 26171 727 830 576 :=
  r.join (g127_136_33_35 r d) (g136_144_31_33 r d) 25699 26171 (by decide +kernel)
theorem j8138 (r : Rules) (d : Data r) : r.good 25558 26489 839 984 825 :=
  r.join (g144_151_29_31 r d) (g151_165_26_29 r d) 25558 26489 (by decide +kernel)
theorem j8139 (r : Rules) (d : Data r) : r.good 25699 26171 727 984 1401 :=
  r.join (j8137 r d) (j8138 r d) 25699 26171 (by decide +kernel)
theorem j8140 (r : Rules) (d : Data r) : r.good 25473 26574 1063 1304 1306 :=
  r.join (g177_197_21_24 r d) (g197_212_19_21 r d) 25473 26574 (by decide +kernel)
theorem j8141 (r : Rules) (d : Data r) : r.good 25211 26139 1307 1622 1811 :=
  r.join (g212_234_17_19 r d) (g234_256_15_17 r d) 25211 26139 (by decide +kernel)
theorem j8142 (r : Rules) (d : Data r) : r.good 25473 26139 1063 1622 3117 :=
  r.join (j8140 r d) (j8141 r d) 25473 26139 (by decide +kernel)
theorem j8143 (r : Rules) (d : Data r) : r.good 25473 26139 991 1622 3597 :=
  r.join (g165_177_24_26 r d) (j8142 r d) 25473 26139 (by decide +kernel)
theorem j8144 (r : Rules) (d : Data r) : r.good 25699 26139 727 1622 4998 :=
  r.join (j8139 r d) (j8143 r d) 25699 26139 (by decide +kernel)
theorem j8145 (r : Rules) (d : Data r) : r.good 25757 26048 401 1622 6518 :=
  r.join (j8136 r d) (j8144 r d) 25757 26048 (by decide +kernel)
theorem j8146 (r : Rules) (d : Data r) : r.good 25663 26445 1627 2334 3853 :=
  r.join (g256_288_13_16 r d) (g288_344_11_13 r d) 25663 26445 (by decide +kernel)
theorem j8147 (r : Rules) (d : Data r) : r.good 25711 26990 2339 3674 7752 :=
  r.join (g344_428_8_11 r d) (g428_512_7_8 r d) 25711 26990 (by decide +kernel)
theorem j8148 (r : Rules) (d : Data r) : r.good 25711 26445 1627 3674 11605 :=
  r.join (j8146 r d) (j8147 r d) 25711 26445 (by decide +kernel)
theorem j8149 (r : Rules) (d : Data r) : r.good 25757 26048 401 3674 18123 :=
  r.join (j8145 r d) (j8148 r d) 25757 26048 (by decide +kernel)
theorem j8150 (r : Rules) (d : Data r) : r.good 25757 26048 401 8168 43694 :=
  r.join (j8149 r d) (j8121 r d) 25757 26048 (by decide +kernel)
theorem j8151 (r : Rules) (d : Data r) : r.good 17881 30717 12917 17882 28469 :=
  r.join (g1536_1792_1_2 r d) (g1792_2048_1_1 r d) 17881 30717 (by decide +kernel)
theorem j8152 (r : Rules) (d : Data r) : r.good 20926 30717 8171 17882 55803 :=
  r.join (j8020 r d) (j8151 r d) 20926 30717 (by decide +kernel)
theorem j8153 (r : Rules) (d : Data r) : r.good 25757 26048 401 17882 99497 :=
  r.join (j8150 r d) (j8152 r d) 25757 26048 (by decide +kernel)
theorem j8154 (r : Rules) (d : Data r) : r.good 25801 45925 22963 25802 16319 :=
  r.join (g2560_2816_1_1 r d) (g2816_2840_1_1 r d) 25801 45925 (by decide +kernel)
theorem j8155 (r : Rules) (d : Data r) : r.good 25801 35781 17891 25802 45633 :=
  r.join (j7854 r d) (j8154 r d) 25801 35781 (by decide +kernel)
theorem j8156 (r : Rules) (d : Data r) : r.good 25801 26048 401 25802 145130 :=
  r.join (j8153 r d) (j8155 r d) 25801 26048 (by decide +kernel)
theorem block199 (r : Rules) (d : Data r) : r.cover 25801 26044 :=
  r.finish (j8156 r d) 25801 26044 49 (by decide +kernel)
theorem j8157 (r : Rules) (d : Data r) : r.good 25901 26290 409 440 139 :=
  r.join (g78_81_61_64 r d) (g81_84_59_60 r d) 25901 26290 (by decide +kernel)
theorem j8158 (r : Rules) (d : Data r) : r.good 25959 26344 461 510 284 :=
  r.join (g87_90_55_57 r d) (g90_96_51_54 r d) 25959 26344 (by decide +kernel)
theorem j8159 (r : Rules) (d : Data r) : r.good 25959 26344 443 510 389 :=
  r.join (g84_87_56_59 r d) (j8158 r d) 25959 26344 (by decide +kernel)
theorem j8160 (r : Rules) (d : Data r) : r.good 25959 26290 409 510 528 :=
  r.join (j8157 r d) (j8159 r d) 25959 26290 (by decide +kernel)
theorem j8161 (r : Rules) (d : Data r) : r.good 25968 26570 521 572 290 :=
  r.join (g96_99_48_50 r d) (g99_104_45_48 r d) 25968 26570 (by decide +kernel)
theorem j8162 (r : Rules) (d : Data r) : r.good 25968 26541 521 602 474 :=
  r.join (j8161 r d) (g104_109_43_45 r d) 25968 26541 (by decide +kernel)
theorem j8163 (r : Rules) (d : Data r) : r.good 25954 26921 641 728 337 :=
  r.join (g114_123_38_41 r d) (g123_128_35_38 r d) 25954 26921 (by decide +kernel)
theorem j8164 (r : Rules) (d : Data r) : r.good 25954 26707 607 728 522 :=
  r.join (g109_114_41_43 r d) (j8163 r d) 25954 26707 (by decide +kernel)
theorem j8165 (r : Rules) (d : Data r) : r.good 25968 26541 521 728 996 :=
  r.join (j8162 r d) (j8164 r d) 25968 26541 (by decide +kernel)
theorem j8166 (r : Rules) (d : Data r) : r.good 25968 26290 409 728 1524 :=
  r.join (j8160 r d) (j8165 r d) 25968 26290 (by decide +kernel)
theorem j8167 (r : Rules) (d : Data r) : r.good 25699 26387 733 830 576 :=
  r.join (g128_136_33_35 r d) (g136_144_31_33 r d) 25699 26387 (by decide +kernel)
theorem j8168 (r : Rules) (d : Data r) : r.good 25699 26387 733 882 849 :=
  r.join (j8167 r d) (g144_151_29_31 r d) 25699 26387 (by decide +kernel)
theorem j8169 (r : Rules) (d : Data r) : r.good 25967 26489 883 1130 1396 :=
  r.join (g151_165_26_29 r d) (g165_188_23_26 r d) 25967 26489 (by decide +kernel)
theorem j8170 (r : Rules) (d : Data r) : r.good 25967 26387 733 1130 2245 :=
  r.join (j8168 r d) (j8169 r d) 25967 26387 (by decide +kernel)
theorem j8171 (r : Rules) (d : Data r) : r.good 25936 26477 1279 1622 2100 :=
  r.join (g205_231_17_20 r d) (g231_256_16_17 r d) 25936 26477 (by decide +kernel)
theorem j8172 (r : Rules) (d : Data r) : r.good 25936 26472 1151 1622 2714 :=
  r.join (g188_205_20_22 r d) (j8171 r d) 25936 26472 (by decide +kernel)
theorem j8173 (r : Rules) (d : Data r) : r.good 25967 26387 733 1622 4959 :=
  r.join (j8170 r d) (j8172 r d) 25967 26387 (by decide +kernel)
theorem j8174 (r : Rules) (d : Data r) : r.good 25968 26290 409 1622 6483 :=
  r.join (j8166 r d) (j8173 r d) 25968 26290 (by decide +kernel)
theorem j8175 (r : Rules) (d : Data r) : r.good 25968 26290 409 3674 18088 :=
  r.join (j8174 r d) (j8148 r d) 25968 26290 (by decide +kernel)
theorem j8176 (r : Rules) (d : Data r) : r.good 25968 26290 409 8168 43659 :=
  r.join (j8175 r d) (j8121 r d) 25968 26290 (by decide +kernel)
theorem j8177 (r : Rules) (d : Data r) : r.good 25822 31430 8171 12912 27334 :=
  r.join (g1024_1280_2_3 r d) (g1280_1536_2_2 r d) 25822 31430 (by decide +kernel)
theorem j8178 (r : Rules) (d : Data r) : r.good 25822 30717 8171 17882 55803 :=
  r.join (j8177 r d) (j8151 r d) 25822 30717 (by decide +kernel)
theorem j8179 (r : Rules) (d : Data r) : r.good 25968 26290 409 17882 99462 :=
  r.join (j8176 r d) (j8178 r d) 25968 26290 (by decide +kernel)
theorem j8180 (r : Rules) (d : Data r) : r.good 26041 45925 22963 26042 17726 :=
  r.join (g2560_2816_1_1 r d) (g2816_2864_1_1 r d) 26041 45925 (by decide +kernel)
theorem j8181 (r : Rules) (d : Data r) : r.good 26041 35781 17891 26042 47040 :=
  r.join (j7854 r d) (j8180 r d) 26041 35781 (by decide +kernel)
theorem j8182 (r : Rules) (d : Data r) : r.good 26041 26290 409 26042 146502 :=
  r.join (j8179 r d) (j8181 r d) 26041 26290 (by decide +kernel)
theorem block200 (r : Rules) (d : Data r) : r.cover 26045 26288 :=
  r.finish (j8182 r d) 26045 26288 49 (by decide +kernel)
theorem j8183 (r : Rules) (d : Data r) : r.good 26102 26815 419 432 69 :=
  r.join (g79_81_62_63 r d) (g81_82_60_62 r d) 26102 26815 (by decide +kernel)
theorem j8184 (r : Rules) (d : Data r) : r.good 26137 26778 439 450 105 :=
  r.join (g83_85_59_60 r d) (g85_86_58_59 r d) 26137 26778 (by decide +kernel)
theorem j8185 (r : Rules) (d : Data r) : r.good 26137 26778 433 450 140 :=
  r.join (g82_83_60_61 r d) (j8184 r d) 26137 26778 (by decide +kernel)
theorem j8186 (r : Rules) (d : Data r) : r.good 26137 26778 419 450 209 :=
  r.join (j8183 r d) (j8185 r d) 26137 26778 (by decide +kernel)
theorem j8187 (r : Rules) (d : Data r) : r.good 26152 26823 463 480 105 :=
  r.join (g88_90_56_57 r d) (g90_91_54_55 r d) 26152 26823 (by decide +kernel)
theorem j8188 (r : Rules) (d : Data r) : r.good 26156 26945 499 510 70 :=
  r.join (g93_95_52_53 r d) (g95_96_51_52 r d) 26156 26945 (by decide +kernel)
theorem j8189 (r : Rules) (d : Data r) : r.good 26156 26784 487 510 141 :=
  r.join (g91_93_53_54 r d) (j8188 r d) 26156 26784 (by decide +kernel)
theorem j8190 (r : Rules) (d : Data r) : r.good 26156 26784 463 510 246 :=
  r.join (j8187 r d) (j8189 r d) 26156 26784 (by decide +kernel)
theorem j8191 (r : Rules) (d : Data r) : r.good 26277 26784 457 510 316 :=
  r.join (g86_88_57_58 r d) (j8190 r d) 26277 26784 (by decide +kernel)
theorem j8192 (r : Rules) (d : Data r) : r.good 26277 26778 419 510 525 :=
  r.join (j8186 r d) (j8191 r d) 26277 26778 (by decide +kernel)
theorem j8193 (r : Rules) (d : Data r) : r.good 26256 27049 521 548 144 :=
  r.join (g96_98_50_51 r d) (g98_100_48_49 r d) 26256 27049 (by decide +kernel)
theorem j8194 (r : Rules) (d : Data r) : r.good 26266 27023 557 572 145 :=
  r.join (g100_101_47_48 r d) (g101_104_46_47 r d) 26266 27023 (by decide +kernel)
theorem j8195 (r : Rules) (d : Data r) : r.good 26266 27023 521 572 289 :=
  r.join (j8193 r d) (j8194 r d) 26266 27023 (by decide +kernel)
theorem j8196 (r : Rules) (d : Data r) : r.good 26092 27001 577 594 109 :=
  r.join (g104_105_45_46 r d) (g105_107_44_45 r d) 26092 27001 (by decide +kernel)
theorem j8197 (r : Rules) (d : Data r) : r.good 26101 26954 577 608 219 :=
  r.join (j8196 r d) (g107_110_43_44 r d) 26101 26954 (by decide +kernel)
theorem j8198 (r : Rules) (d : Data r) : r.good 26266 26954 521 608 508 :=
  r.join (j8195 r d) (j8197 r d) 26266 26954 (by decide +kernel)
theorem j8199 (r : Rules) (d : Data r) : r.good 26281 27005 631 654 148 :=
  r.join (g113_115_41_42 r d) (g115_118_40_41 r d) 26281 27005 (by decide +kernel)
end PiIntegral.Bulk

module

public import classify.finite.GeneratedJoin19

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j11696 (r : Rules) (d : Data r) : r.good 132658 138557 3299 3674 2399 :=
  r.join (g461_487_38_41 r d) (g487_512_36_39 r d) 132658 138557 (by decide +kernel)
theorem j11697 (r : Rules) (d : Data r) : r.good 134111 137323 3121 3674 3237 :=
  r.join (g443_461_41_43 r d) (j11696 r d) 134111 137323 (by decide +kernel)
theorem j11698 (r : Rules) (d : Data r) : r.good 134117 137098 2917 3674 4161 :=
  r.join (g420_443_43_46 r d) (j11697 r d) 134117 137098 (by decide +kernel)
theorem j11699 (r : Rules) (d : Data r) : r.good 134450 137098 2551 3674 6259 :=
  r.join (j11695 r d) (j11698 r d) 134450 137098 (by decide +kernel)
theorem j11700 (r : Rules) (d : Data r) : r.good 134993 137098 2111 3674 8536 :=
  r.join (j11693 r d) (j11699 r d) 134993 137098 (by decide +kernel)
theorem j11701 (r : Rules) (d : Data r) : r.good 133586 137584 3677 4160 2864 :=
  r.join (g512_544_34_37 r d) (g544_572_32_34 r d) 133586 137584 (by decide +kernel)
theorem j11702 (r : Rules) (d : Data r) : r.good 133586 137584 3677 4598 5235 :=
  r.join (j11701 r d) (g572_621_29_32 r d) 133586 137584 (by decide +kernel)
theorem j11703 (r : Rules) (d : Data r) : r.good 134573 138235 4937 5852 5454 :=
  r.join (g658_713_24_27 r d) (g713_768_23_25 r d) 134573 138235 (by decide +kernel)
theorem j11704 (r : Rules) (d : Data r) : r.good 134573 138089 4603 5852 7262 :=
  r.join (g621_658_27_29 r d) (j11703 r d) 134573 138089 (by decide +kernel)
theorem j11705 (r : Rules) (d : Data r) : r.good 134573 137584 3677 5852 12497 :=
  r.join (j11702 r d) (j11704 r d) 134573 137584 (by decide +kernel)
theorem j11706 (r : Rules) (d : Data r) : r.good 134169 138642 5857 8168 12971 :=
  r.join (g768_832_21_23 r d) (j11667 r d) 134169 138642 (by decide +kernel)
theorem j11707 (r : Rules) (d : Data r) : r.good 134573 137584 3677 8168 25468 :=
  r.join (j11705 r d) (j11706 r d) 134573 137584 (by decide +kernel)
theorem j11708 (r : Rules) (d : Data r) : r.good 134993 137098 2111 8168 34004 :=
  r.join (j11700 r d) (j11707 r d) 134993 137098 (by decide +kernel)
theorem j11709 (r : Rules) (d : Data r) : r.good 130466 138906 8171 12912 27228 :=
  r.join (j11634 r d) (g1280_1536_10_13 r d) 130466 138906 (by decide +kernel)
theorem j11710 (r : Rules) (d : Data r) : r.good 130466 138230 8171 17882 55697 :=
  r.join (j11709 r d) (j11597 r d) 130466 138230 (by decide +kernel)
theorem j11711 (r : Rules) (d : Data r) : r.good 134993 137098 2111 17882 89701 :=
  r.join (j11708 r d) (j11710 r d) 134993 137098 (by decide +kernel)
theorem j11712 (r : Rules) (d : Data r) : r.good 133948 141004 28201 33488 30538 :=
  r.join (g3072_3328_4_4 r d) (g3328_3584_4_4 r d) 133948 141004 (by decide +kernel)
theorem j11713 (r : Rules) (d : Data r) : r.good 133948 141004 28201 38892 61545 :=
  r.join (j11712 r d) (j11672 r d) 133948 141004 (by decide +kernel)
theorem j11714 (r : Rules) (d : Data r) : r.good 133948 137777 17891 38892 120838 :=
  r.join (j11601 r d) (j11713 r d) 133948 137777 (by decide +kernel)
theorem j11715 (r : Rules) (d : Data r) : r.good 134993 137098 2111 38892 210539 :=
  r.join (j11711 r d) (j11714 r d) 134993 137098 (by decide +kernel)
theorem j11716 (r : Rules) (d : Data r) : r.good 133594 183002 61001 66798 32692 :=
  r.join (g6144_6400_2_2 r d) (g6400_6656_2_2 r d) 133594 183002 (by decide +kernel)
theorem j11717 (r : Rules) (d : Data r) : r.good 133594 139477 61001 72470 65638 :=
  r.join (j11716 r d) (j11679 r d) 133594 139477 (by decide +kernel)
theorem j11718 (r : Rules) (d : Data r) : r.good 133594 139477 61001 84048 132214 :=
  r.join (j11717 r d) (j10737 r d) 133594 139477 (by decide +kernel)
theorem j11719 (r : Rules) (d : Data r) : r.good 133594 139477 38903 84048 259960 :=
  r.join (j11678 r d) (j11718 r d) 133594 139477 (by decide +kernel)
theorem j11720 (r : Rules) (d : Data r) : r.good 134993 137098 2111 84048 470499 :=
  r.join (j11715 r d) (j11719 r d) 134993 137098 (by decide +kernel)
theorem j11721 (r : Rules) (d : Data r) : r.good 134999 263121 131561 135000 19543 :=
  r.join (g12288_12544_1_1 r d) (g12544_12575_1_1 r d) 134999 263121 (by decide +kernel)
theorem j11722 (r : Rules) (d : Data r) : r.good 134999 168105 84053 135000 293214 :=
  r.join (j11687 r d) (j11721 r d) 134999 168105 (by decide +kernel)
theorem j11723 (r : Rules) (d : Data r) : r.good 134999 137098 2111 135000 763713 :=
  r.join (j11720 r d) (j11722 r d) 134999 137098 (by decide +kernel)
theorem block305 (r : Rules) (d : Data r) : r.cover 135005 136954 :=
  r.finish (j11723 r d) 135005 136954 56 (by decide +kernel)
theorem j11724 (r : Rules) (d : Data r) : r.good 136579 138904 2137 2334 1023 :=
  r.join (g320_332_61_64 r d) (g332_344_58_61 r d) 136579 138904 (by decide +kernel)
theorem j11725 (r : Rules) (d : Data r) : r.good 136687 139141 2399 2580 812 :=
  r.join (g355_365_55_57 r d) (g365_375_53_56 r d) 136687 139141 (by decide +kernel)
theorem j11726 (r : Rules) (d : Data r) : r.good 136687 139141 2339 2580 1305 :=
  r.join (g344_355_57_59 r d) (j11725 r d) 136687 139141 (by decide +kernel)
theorem j11727 (r : Rules) (d : Data r) : r.good 136687 138904 2137 2580 2328 :=
  r.join (j11724 r d) (j11726 r d) 136687 138904 (by decide +kernel)
theorem j11728 (r : Rules) (d : Data r) : r.good 135350 139913 2591 2804 1458 :=
  r.join (g375_393_50_53 r d) (g393_408_48_51 r d) 135350 139913 (by decide +kernel)
theorem j11729 (r : Rules) (d : Data r) : r.good 136035 140495 2819 3024 1058 :=
  r.join (g408_421_46_49 r d) (g421_433_45_47 r d) 136035 140495 (by decide +kernel)
theorem j11730 (r : Rules) (d : Data r) : r.good 136035 139913 2591 3024 2516 :=
  r.join (j11728 r d) (j11729 r d) 136035 139913 (by decide +kernel)
theorem j11731 (r : Rules) (d : Data r) : r.good 136489 139701 3037 3330 1582 :=
  r.join (g433_453_42_45 r d) (g453_468_41_43 r d) 136489 139701 (by decide +kernel)
theorem j11732 (r : Rules) (d : Data r) : r.good 135901 139901 3331 3674 2072 :=
  r.join (g468_490_38_41 r d) (g490_512_37_39 r d) 135901 139901 (by decide +kernel)
theorem j11733 (r : Rules) (d : Data r) : r.good 136489 139701 3037 3674 3654 :=
  r.join (j11731 r d) (j11732 r d) 136489 139701 (by decide +kernel)
theorem j11734 (r : Rules) (d : Data r) : r.good 136489 139701 2591 3674 6170 :=
  r.join (j11730 r d) (j11733 r d) 136489 139701 (by decide +kernel)
theorem j11735 (r : Rules) (d : Data r) : r.good 136687 138904 2137 3674 8498 :=
  r.join (j11727 r d) (j11734 r d) 136687 138904 (by decide +kernel)
theorem j11736 (r : Rules) (d : Data r) : r.good 133586 139725 3677 4160 2864 :=
  r.join (g512_544_34_37 r d) (g544_572_32_35 r d) 133586 139725 (by decide +kernel)
theorem j11737 (r : Rules) (d : Data r) : r.good 136121 140703 4177 4760 3297 :=
  r.join (g572_597_31_33 r d) (g597_640_28_31 r d) 136121 140703 (by decide +kernel)
theorem j11738 (r : Rules) (d : Data r) : r.good 136121 139725 3677 4760 6161 :=
  r.join (j11736 r d) (j11737 r d) 136121 139725 (by decide +kernel)
theorem j11739 (r : Rules) (d : Data r) : r.good 136225 140643 5023 5852 4765 :=
  r.join (g672_720_25_27 r d) (g720_768_23_25 r d) 136225 140643 (by decide +kernel)
theorem j11740 (r : Rules) (d : Data r) : r.good 136225 140643 4783 5852 6334 :=
  r.join (g640_672_27_29 r d) (j11739 r d) 136225 140643 (by decide +kernel)
theorem j11741 (r : Rules) (d : Data r) : r.good 136225 139725 3677 5852 12495 :=
  r.join (j11738 r d) (j11740 r d) 136225 139725 (by decide +kernel)
theorem j11742 (r : Rules) (d : Data r) : r.good 131094 140733 6397 8168 9748 :=
  r.join (g832_928_18_21 r d) (g928_1024_16_19 r d) 131094 140733 (by decide +kernel)
theorem j11743 (r : Rules) (d : Data r) : r.good 134169 140567 5857 8168 12919 :=
  r.join (g768_832_21_23 r d) (j11742 r d) 134169 140567 (by decide +kernel)
theorem j11744 (r : Rules) (d : Data r) : r.good 136225 139725 3677 8168 25414 :=
  r.join (j11741 r d) (j11743 r d) 136225 139725 (by decide +kernel)
theorem j11745 (r : Rules) (d : Data r) : r.good 136687 138904 2137 8168 33912 :=
  r.join (j11735 r d) (j11744 r d) 136687 138904 (by decide +kernel)
theorem j11746 (r : Rules) (d : Data r) : r.good 136019 138906 8171 12912 27282 :=
  r.join (g1024_1280_13_16 r d) (g1280_1536_10_13 r d) 136019 138906 (by decide +kernel)
theorem j11747 (r : Rules) (d : Data r) : r.good 125167 142086 12917 17882 28469 :=
  r.join (g1536_1792_8_10 r d) (g1792_2048_7_9 r d) 125167 142086 (by decide +kernel)
theorem j11748 (r : Rules) (d : Data r) : r.good 136019 138906 8171 17882 55751 :=
  r.join (j11746 r d) (j11747 r d) 136019 138906 (by decide +kernel)
theorem j11749 (r : Rules) (d : Data r) : r.good 136687 138904 2137 17882 89663 :=
  r.join (j11745 r d) (j11748 r d) 136687 138904 (by decide +kernel)
theorem j11750 (r : Rules) (d : Data r) : r.good 127915 153533 22963 28184 29979 :=
  r.join (g2560_2816_5_6 r d) (g2816_3072_4_5 r d) 127915 153533 (by decide +kernel)
theorem j11751 (r : Rules) (d : Data r) : r.good 127915 142848 17891 28184 59293 :=
  r.join (j11476 r d) (j11750 r d) 127915 142848 (by decide +kernel)
theorem j11752 (r : Rules) (d : Data r) : r.good 133948 141004 17891 38892 120838 :=
  r.join (j11751 r d) (j11713 r d) 133948 141004 (by decide +kernel)
theorem j11753 (r : Rules) (d : Data r) : r.good 136687 138904 2137 38892 210501 :=
  r.join (j11749 r d) (j11752 r d) 136687 138904 (by decide +kernel)
theorem j11754 (r : Rules) (d : Data r) : r.good 136687 138904 2137 84048 470461 :=
  r.join (j11753 r d) (j11719 r d) 136687 138904 (by decide +kernel)
theorem j11755 (r : Rules) (d : Data r) : r.good 136951 263121 131561 136952 31684 :=
  r.join (g12288_12544_1_1 r d) (g12544_12753_1_1 r d) 136951 263121 (by decide +kernel)
theorem j11756 (r : Rules) (d : Data r) : r.good 136951 168105 84053 136952 305355 :=
  r.join (j11687 r d) (j11755 r d) 136951 168105 (by decide +kernel)
theorem j11757 (r : Rules) (d : Data r) : r.good 136951 138904 2137 136952 775816 :=
  r.join (j11754 r d) (j11756 r d) 136951 138904 (by decide +kernel)
theorem block306 (r : Rules) (d : Data r) : r.cover 136955 138904 :=
  r.finish (j11757 r d) 136955 138904 56 (by decide +kernel)
theorem j11758 (r : Rules) (d : Data r) : r.good 138709 141421 2179 2352 980 :=
  r.join (g325_337_61_64 r d) (g337_348_59_61 r d) 138709 141421 (by decide +kernel)
theorem j11759 (r : Rules) (d : Data r) : r.good 138277 141345 2437 2610 812 :=
  r.join (g359_369_54_57 r d) (g369_378_53_55 r d) 138277 141345 (by decide +kernel)
theorem j11760 (r : Rules) (d : Data r) : r.good 138277 141345 2357 2610 1305 :=
  r.join (g348_359_57_59 r d) (j11759 r d) 138277 141345 (by decide +kernel)
theorem j11761 (r : Rules) (d : Data r) : r.good 138709 141345 2179 2610 2285 :=
  r.join (j11758 r d) (j11760 r d) 138709 141345 (by decide +kernel)
theorem j11762 (r : Rules) (d : Data r) : r.good 138817 141387 2719 2940 1237 :=
  r.join (g395_410_49_51 r d) (g410_423_47_49 r d) 138817 141387 (by decide +kernel)
theorem j11763 (r : Rules) (d : Data r) : r.good 138817 141317 2617 2940 1965 :=
  r.join (g378_395_51_53 r d) (j11762 r d) 138817 141317 (by decide +kernel)
theorem j11764 (r : Rules) (d : Data r) : r.good 138520 142075 3229 3674 2632 :=
  r.join (g455_484_40_43 r d) (g484_512_37_40 r d) 138520 142075 (by decide +kernel)
theorem j11765 (r : Rules) (d : Data r) : r.good 138520 142075 3049 3674 3514 :=
  r.join (g435_455_43_46 r d) (j11764 r d) 138520 142075 (by decide +kernel)
theorem j11766 (r : Rules) (d : Data r) : r.good 138520 141743 2953 3674 3975 :=
  r.join (g423_435_45_47 r d) (j11765 r d) 138520 141743 (by decide +kernel)
theorem j11767 (r : Rules) (d : Data r) : r.good 138817 141317 2617 3674 5940 :=
  r.join (j11763 r d) (j11766 r d) 138817 141317 (by decide +kernel)
theorem j11768 (r : Rules) (d : Data r) : r.good 138817 141317 2179 3674 8225 :=
  r.join (j11761 r d) (j11767 r d) 138817 141317 (by decide +kernel)
theorem j11769 (r : Rules) (d : Data r) : r.good 137515 141515 3677 4160 2864 :=
  r.join (g512_544_35_38 r d) (g544_572_33_35 r d) 137515 141515 (by decide +kernel)
theorem j11770 (r : Rules) (d : Data r) : r.good 137910 141515 3677 4598 5235 :=
  r.join (j11769 r d) (g572_621_30_33 r d) 137910 141515 (by decide +kernel)
theorem j11771 (r : Rules) (d : Data r) : r.good 135325 143172 4937 5852 5404 :=
  r.join (g658_713_25_28 r d) (g713_768_23_26 r d) 135325 143172 (by decide +kernel)
theorem j11772 (r : Rules) (d : Data r) : r.good 138124 142692 4603 5852 7163 :=
  r.join (g621_658_28_30 r d) (j11771 r d) 138124 142692 (by decide +kernel)
theorem j11773 (r : Rules) (d : Data r) : r.good 138124 141515 3677 5852 12398 :=
  r.join (j11770 r d) (j11772 r d) 138124 141515 (by decide +kernel)
theorem j11774 (r : Rules) (d : Data r) : r.good 138839 145939 6397 8168 9799 :=
  r.join (g832_928_19_22 r d) (g928_1024_17_19 r d) 138839 145939 (by decide +kernel)
theorem j11775 (r : Rules) (d : Data r) : r.good 138839 145939 5857 8168 12970 :=
  r.join (g768_832_21_24 r d) (j11774 r d) 138839 145939 (by decide +kernel)
theorem j11776 (r : Rules) (d : Data r) : r.good 138839 141515 3677 8168 25368 :=
  r.join (j11773 r d) (j11775 r d) 138839 141515 (by decide +kernel)
theorem j11777 (r : Rules) (d : Data r) : r.good 138839 141317 2179 8168 33593 :=
  r.join (j11768 r d) (j11776 r d) 138839 141317 (by decide +kernel)
theorem j11778 (r : Rules) (d : Data r) : r.good 136019 147077 8171 10464 13444 :=
  r.join (g1024_1152_14_17 r d) (g1152_1280_13_15 r d) 136019 147077 (by decide +kernel)
theorem j11779 (r : Rules) (d : Data r) : r.good 136019 146677 8171 12912 27281 :=
  r.join (j11778 r d) (g1280_1536_10_13 r d) 136019 146677 (by decide +kernel)
theorem j11780 (r : Rules) (d : Data r) : r.good 138141 142086 12917 17882 28469 :=
  r.join (g1536_1792_9_10 r d) (g1792_2048_7_9 r d) 138141 142086 (by decide +kernel)
theorem j11781 (r : Rules) (d : Data r) : r.good 138141 142086 8171 17882 55750 :=
  r.join (j11779 r d) (j11780 r d) 138141 142086 (by decide +kernel)
theorem j11782 (r : Rules) (d : Data r) : r.good 138839 141317 2179 17882 89343 :=
  r.join (j11777 r d) (j11781 r d) 138839 141317 (by decide +kernel)
theorem j11783 (r : Rules) (d : Data r) : r.good 137766 142848 17891 22962 29314 :=
  r.join (g2048_2304_6_7 r d) (g2304_2560_6_6 r d) 137766 142848 (by decide +kernel)
theorem j11784 (r : Rules) (d : Data r) : r.good 137766 142848 17891 28184 59293 :=
  r.join (j11783 r d) (j11750 r d) 137766 142848 (by decide +kernel)
theorem j11785 (r : Rules) (d : Data r) : r.good 137766 141004 17891 38892 120838 :=
  r.join (j11784 r d) (j11713 r d) 137766 141004 (by decide +kernel)
theorem j11786 (r : Rules) (d : Data r) : r.good 138839 141004 2179 38892 210181 :=
  r.join (j11782 r d) (j11785 r d) 138839 141004 (by decide +kernel)
theorem j11787 (r : Rules) (d : Data r) : r.good 72469 200426 66809 72470 32946 :=
  r.join (g6656_6912_1_2 r d) (g6912_7168_1_2 r d) 72469 200426 (by decide +kernel)
theorem j11788 (r : Rules) (d : Data r) : r.good 133594 183002 61001 72470 65638 :=
  r.join (j11716 r d) (j11787 r d) 133594 183002 (by decide +kernel)
theorem j11789 (r : Rules) (d : Data r) : r.good 133594 144961 61001 84048 132214 :=
  r.join (j11788 r d) (j10737 r d) 133594 144961 (by decide +kernel)
theorem j11790 (r : Rules) (d : Data r) : r.good 133594 141446 38903 84048 259960 :=
  r.join (j11678 r d) (j11789 r d) 133594 141446 (by decide +kernel)
theorem j11791 (r : Rules) (d : Data r) : r.good 138839 141004 2179 84048 470141 :=
  r.join (j11786 r d) (j11790 r d) 138839 141004 (by decide +kernel)
theorem j11792 (r : Rules) (d : Data r) : r.good 137483 263121 131561 137484 34893 :=
  r.join (g12288_12544_1_1 r d) (g12544_12800_1_1 r d) 137483 263121 (by decide +kernel)
theorem j11793 (r : Rules) (d : Data r) : r.good 138899 263121 131561 138900 43021 :=
  r.join (j11792 r d) (g12800_12919_1_1 r d) 138899 263121 (by decide +kernel)
theorem j11794 (r : Rules) (d : Data r) : r.good 138899 168105 84053 138900 316692 :=
  r.join (j11687 r d) (j11793 r d) 138899 168105 (by decide +kernel)
theorem j11795 (r : Rules) (d : Data r) : r.good 138899 141004 2179 138900 786833 :=
  r.join (j11791 r d) (j11794 r d) 138899 141004 (by decide +kernel)
theorem block307 (r : Rules) (d : Data r) : r.cover 138905 140854 :=
  r.finish (j11795 r d) 138905 140854 56 (by decide +kernel)
theorem j11796 (r : Rules) (d : Data r) : r.good 139141 143194 2203 2358 981 :=
  r.join (g326_338_61_64 r d) (g338_349_59_62 r d) 139141 143194 (by decide +kernel)
theorem j11797 (r : Rules) (d : Data r) : r.good 139645 144018 2441 2618 813 :=
  r.join (g360_370_55_58 r d) (g370_379_53_56 r d) 139645 144018 (by decide +kernel)
theorem j11798 (r : Rules) (d : Data r) : r.good 139645 144018 2371 2618 1307 :=
  r.join (g349_360_57_60 r d) (j11797 r d) 139645 144018 (by decide +kernel)
theorem j11799 (r : Rules) (d : Data r) : r.good 139645 143194 2203 2618 2288 :=
  r.join (j11796 r d) (j11798 r d) 139645 143194 (by decide +kernel)
theorem j11800 (r : Rules) (d : Data r) : r.good 139013 144154 2621 2838 1460 :=
  r.join (g379_396_51_54 r d) (g396_411_49_52 r d) 139013 144154 (by decide +kernel)
theorem j11801 (r : Rules) (d : Data r) : r.good 139886 144892 2843 3042 1060 :=
  r.join (g411_424_47_50 r d) (g424_435_46_48 r d) 139886 144892 (by decide +kernel)
theorem j11802 (r : Rules) (d : Data r) : r.good 139886 144154 2621 3042 2520 :=
  r.join (j11800 r d) (j11801 r d) 139886 144154 (by decide +kernel)
theorem j11803 (r : Rules) (d : Data r) : r.good 140406 143302 3049 3344 1583 :=
  r.join (g435_455_43_46 r d) (g455_470_42_44 r d) 140406 143302 (by decide +kernel)
theorem j11804 (r : Rules) (d : Data r) : r.good 139574 143920 3347 3674 1930 :=
  r.join (g470_491_39_42 r d) (g491_512_38_40 r d) 139574 143920 (by decide +kernel)
theorem j11805 (r : Rules) (d : Data r) : r.good 140406 143302 3049 3674 3513 :=
  r.join (j11803 r d) (j11804 r d) 140406 143302 (by decide +kernel)
theorem j11806 (r : Rules) (d : Data r) : r.good 140406 143302 2621 3674 6033 :=
  r.join (j11802 r d) (j11805 r d) 140406 143302 (by decide +kernel)
theorem j11807 (r : Rules) (d : Data r) : r.good 140406 143194 2203 3674 8321 :=
  r.join (j11799 r d) (j11806 r d) 140406 143194 (by decide +kernel)
theorem j11808 (r : Rules) (d : Data r) : r.good 137515 143402 3677 4160 2864 :=
  r.join (g512_544_35_38 r d) (g544_572_33_36 r d) 137515 143402 (by decide +kernel)
theorem j11809 (r : Rules) (d : Data r) : r.good 140512 145100 4177 4760 3297 :=
  r.join (g572_597_32_34 r d) (g597_640_29_32 r d) 140512 145100 (by decide +kernel)
theorem j11810 (r : Rules) (d : Data r) : r.good 140512 143402 3677 4760 6161 :=
  r.join (j11808 r d) (j11809 r d) 140512 143402 (by decide +kernel)
theorem j11811 (r : Rules) (d : Data r) : r.good 140424 143489 4783 5852 6285 :=
  r.join (g640_704_26_29 r d) (g704_768_24_26 r d) 140424 143489 (by decide +kernel)
theorem j11812 (r : Rules) (d : Data r) : r.good 140512 143402 3677 5852 12446 :=
  r.join (j11810 r d) (j11811 r d) 140512 143402 (by decide +kernel)
theorem j11813 (r : Rules) (d : Data r) : r.good 140558 145939 5857 8168 12970 :=
  r.join (g768_832_22_24 r d) (j11774 r d) 140558 145939 (by decide +kernel)
theorem j11814 (r : Rules) (d : Data r) : r.good 140558 143402 3677 8168 25416 :=
  r.join (j11812 r d) (j11813 r d) 140558 143402 (by decide +kernel)
theorem j11815 (r : Rules) (d : Data r) : r.good 140558 143194 2203 8168 33737 :=
  r.join (j11807 r d) (j11814 r d) 140558 143194 (by decide +kernel)
theorem j11816 (r : Rules) (d : Data r) : r.good 139785 147077 8171 10464 13444 :=
  r.join (g1024_1152_15_17 r d) (g1152_1280_13_15 r d) 139785 147077 (by decide +kernel)
theorem j11817 (r : Rules) (d : Data r) : r.good 139785 146677 8171 12912 27281 :=
  r.join (j11816 r d) (g1280_1536_10_13 r d) 139785 146677 (by decide +kernel)
theorem j11818 (r : Rules) (d : Data r) : r.good 138141 153589 12917 17882 28469 :=
  r.join (g1536_1792_9_11 r d) (g1792_2048_7_9 r d) 138141 153589 (by decide +kernel)
theorem j11819 (r : Rules) (d : Data r) : r.good 139785 146677 8171 17882 55750 :=
  r.join (j11817 r d) (j11818 r d) 139785 146677 (by decide +kernel)
theorem j11820 (r : Rules) (d : Data r) : r.good 140558 143194 2203 17882 89487 :=
  r.join (j11815 r d) (j11819 r d) 140558 143194 (by decide +kernel)
theorem j11821 (r : Rules) (d : Data r) : r.good 133948 154354 28201 33488 30538 :=
  r.join (g3072_3328_4_5 r d) (g3328_3584_4_4 r d) 133948 154354 (by decide +kernel)
theorem j11822 (r : Rules) (d : Data r) : r.good 133948 144763 28201 38892 61545 :=
  r.join (j11821 r d) (j11672 r d) 133948 144763 (by decide +kernel)
theorem j11823 (r : Rules) (d : Data r) : r.good 137766 142848 17891 38892 120838 :=
  r.join (j11784 r d) (j11822 r d) 137766 142848 (by decide +kernel)
theorem j11824 (r : Rules) (d : Data r) : r.good 140558 142848 2203 38892 210325 :=
  r.join (j11820 r d) (j11823 r d) 140558 142848 (by decide +kernel)
theorem j11825 (r : Rules) (d : Data r) : r.good 99742 177115 44279 49872 31790 :=
  r.join (g4608_4864_2_3 r d) (g4864_5120_2_3 r d) 99742 177115 (by decide +kernel)
theorem j11826 (r : Rules) (d : Data r) : r.good 132819 155611 38903 49872 63211 :=
  r.join (j11676 r d) (j11825 r d) 132819 155611 (by decide +kernel)
theorem j11827 (r : Rules) (d : Data r) : r.good 132819 149630 38903 60962 127746 :=
  r.join (j11826 r d) (j11485 r d) 132819 149630 (by decide +kernel)
theorem j11828 (r : Rules) (d : Data r) : r.good 139474 200426 66809 72470 32946 :=
  r.join (g6656_6912_2_2 r d) (g6912_7168_1_2 r d) 139474 200426 (by decide +kernel)
theorem j11829 (r : Rules) (d : Data r) : r.good 139474 183002 61001 72470 65638 :=
  r.join (j11716 r d) (j11828 r d) 139474 183002 (by decide +kernel)
theorem j11830 (r : Rules) (d : Data r) : r.good 139474 144961 61001 84048 132214 :=
  r.join (j11829 r d) (j10737 r d) 139474 144961 (by decide +kernel)
theorem j11831 (r : Rules) (d : Data r) : r.good 139474 144961 38903 84048 259960 :=
  r.join (j11827 r d) (j11830 r d) 139474 144961 (by decide +kernel)
theorem j11832 (r : Rules) (d : Data r) : r.good 140558 142848 2203 84048 470285 :=
  r.join (j11824 r d) (j11831 r d) 140558 142848 (by decide +kernel)
theorem j11833 (r : Rules) (d : Data r) : r.good 140839 274981 137491 140840 19410 :=
  r.join (g12800_13056_1_1 r d) (g13056_13084_1_1 r d) 140839 274981 (by decide +kernel)
theorem j11834 (r : Rules) (d : Data r) : r.good 140839 263121 131561 140840 54303 :=
  r.join (j11792 r d) (j11833 r d) 140839 263121 (by decide +kernel)
theorem j11835 (r : Rules) (d : Data r) : r.good 140839 168105 84053 140840 327974 :=
  r.join (j11687 r d) (j11834 r d) 140839 168105 (by decide +kernel)
theorem j11836 (r : Rules) (d : Data r) : r.good 140839 142848 2203 140840 798259 :=
  r.join (j11832 r d) (j11835 r d) 140839 142848 (by decide +kernel)
theorem block308 (r : Rules) (d : Data r) : r.cover 140855 142804 :=
  r.finish (j11836 r d) 140855 142804 56 (by decide +kernel)
theorem j11837 (r : Rules) (d : Data r) : r.good 142622 145552 2389 2552 855 :=
  r.join (g353_363_58_60 r d) (g363_373_55_58 r d) 142622 145552 (by decide +kernel)
theorem j11838 (r : Rules) (d : Data r) : r.good 142622 145552 2311 2552 1347 :=
  r.join (g342_353_59_62 r d) (j11837 r d) 142622 145552 (by decide +kernel)
theorem j11839 (r : Rules) (d : Data r) : r.good 142622 145404 2237 2552 1882 :=
  r.join (g330_342_61_64 r d) (j11838 r d) 142622 145404 (by decide +kernel)
theorem j11840 (r : Rules) (d : Data r) : r.good 140050 145745 2699 2918 1374 :=
  r.join (g391_407_50_53 r d) (g407_421_48_51 r d) 140050 145745 (by decide +kernel)
theorem j11841 (r : Rules) (d : Data r) : r.good 142729 145745 2557 2918 2192 :=
  r.join (g373_391_53_56 r d) (j11840 r d) 142729 145745 (by decide +kernel)
theorem j11842 (r : Rules) (d : Data r) : r.good 141901 144764 3217 3674 2678 :=
  r.join (g453_483_41_44 r d) (g483_512_38_41 r d) 141901 144764 (by decide +kernel)
theorem j11843 (r : Rules) (d : Data r) : r.good 141901 144764 3037 3674 3513 :=
  r.join (g433_453_44_47 r d) (j11842 r d) 141901 144764 (by decide +kernel)
theorem j11844 (r : Rules) (d : Data r) : r.good 142081 144764 2927 3674 4066 :=
  r.join (g421_433_47_49 r d) (j11843 r d) 142081 144764 (by decide +kernel)
theorem j11845 (r : Rules) (d : Data r) : r.good 142729 144764 2557 3674 6258 :=
  r.join (j11841 r d) (j11844 r d) 142729 144764 (by decide +kernel)
theorem j11846 (r : Rules) (d : Data r) : r.good 142729 144764 2237 3674 8140 :=
  r.join (j11839 r d) (j11845 r d) 142729 144764 (by decide +kernel)
theorem j11847 (r : Rules) (d : Data r) : r.good 141444 145446 3677 4160 2864 :=
  r.join (g512_544_36_39 r d) (g544_572_34_36 r d) 141444 145446 (by decide +kernel)
theorem j11848 (r : Rules) (d : Data r) : r.good 142507 145446 3677 4598 5235 :=
  r.join (j11847 r d) (g572_621_31_34 r d) 142507 145446 (by decide +kernel)
theorem j11849 (r : Rules) (d : Data r) : r.good 140738 146258 4937 5852 5404 :=
  r.join (g658_713_26_29 r d) (g713_768_24_26 r d) 140738 146258 (by decide +kernel)
theorem j11850 (r : Rules) (d : Data r) : r.good 140738 146258 4603 5852 7163 :=
  r.join (g621_658_28_31 r d) (j11849 r d) 140738 146258 (by decide +kernel)
theorem j11851 (r : Rules) (d : Data r) : r.good 142507 145446 3677 5852 12398 :=
  r.join (j11848 r d) (j11850 r d) 142507 145446 (by decide +kernel)
theorem j11852 (r : Rules) (d : Data r) : r.good 142507 145446 3677 8168 25368 :=
  r.join (j11851 r d) (j11813 r d) 142507 145446 (by decide +kernel)
theorem j11853 (r : Rules) (d : Data r) : r.good 142729 144764 2237 8168 33508 :=
  r.join (j11846 r d) (j11852 r d) 142729 144764 (by decide +kernel)
theorem j11854 (r : Rules) (d : Data r) : r.good 142021 146677 8171 12912 27281 :=
  r.join (j11816 r d) (g1280_1536_11_13 r d) 142021 146677 (by decide +kernel)
theorem j11855 (r : Rules) (d : Data r) : r.good 142021 146677 8171 17882 55750 :=
  r.join (j11854 r d) (j11818 r d) 142021 146677 (by decide +kernel)
theorem j11856 (r : Rules) (d : Data r) : r.good 142729 144764 2237 17882 89258 :=
  r.join (j11853 r d) (j11855 r d) 142729 144764 (by decide +kernel)
theorem j11857 (r : Rules) (d : Data r) : r.good 142793 161018 17891 22962 29314 :=
  r.join (g2048_2304_7_8 r d) (g2304_2560_6_7 r d) 142793 161018 (by decide +kernel)
theorem j11858 (r : Rules) (d : Data r) : r.good 140915 153533 22963 28184 29979 :=
  r.join (g2560_2816_5_6 r d) (g2816_3072_5_5 r d) 140915 153533 (by decide +kernel)
theorem j11859 (r : Rules) (d : Data r) : r.good 142793 153533 17891 28184 59293 :=
  r.join (j11857 r d) (j11858 r d) 142793 153533 (by decide +kernel)
theorem j11860 (r : Rules) (d : Data r) : r.good 142793 144763 17891 38892 120838 :=
  r.join (j11859 r d) (j11822 r d) 142793 144763 (by decide +kernel)
theorem j11861 (r : Rules) (d : Data r) : r.good 142793 144763 2237 38892 210096 :=
  r.join (j11856 r d) (j11860 r d) 142793 144763 (by decide +kernel)
theorem j11862 (r : Rules) (d : Data r) : r.good 141441 177115 44279 49872 31790 :=
  r.join (g4608_4864_3_3 r d) (g4864_5120_2_3 r d) 141441 177115 (by decide +kernel)
theorem j11863 (r : Rules) (d : Data r) : r.good 141441 155611 38903 49872 63211 :=
  r.join (j11676 r d) (j11862 r d) 141441 155611 (by decide +kernel)
theorem j11864 (r : Rules) (d : Data r) : r.good 141441 149630 38903 60962 127746 :=
  r.join (j11863 r d) (j11485 r d) 141441 149630 (by decide +kernel)
theorem j11865 (r : Rules) (d : Data r) : r.good 141441 144961 38903 84048 259960 :=
  r.join (j11864 r d) (j11830 r d) 141441 144961 (by decide +kernel)
theorem j11866 (r : Rules) (d : Data r) : r.good 142793 144763 2237 84048 470056 :=
  r.join (j11861 r d) (j11865 r d) 142793 144763 (by decide +kernel)
theorem j11867 (r : Rules) (d : Data r) : r.good 142799 274981 137491 142800 30637 :=
  r.join (g12800_13056_1_1 r d) (g13056_13248_1_1 r d) 142799 274981 (by decide +kernel)
theorem j11868 (r : Rules) (d : Data r) : r.good 142799 263121 131561 142800 65530 :=
  r.join (j11792 r d) (j11867 r d) 142799 263121 (by decide +kernel)
theorem j11869 (r : Rules) (d : Data r) : r.good 142799 168105 84053 142800 339201 :=
  r.join (j11687 r d) (j11868 r d) 142799 168105 (by decide +kernel)
theorem j11870 (r : Rules) (d : Data r) : r.good 142799 144763 2237 142800 809257 :=
  r.join (j11866 r d) (j11869 r d) 142799 144763 (by decide +kernel)
theorem block309 (r : Rules) (d : Data r) : r.cover 142805 144754 :=
  r.finish (j11870 r d) 142805 144754 56 (by decide +kernel)
theorem j11871 (r : Rules) (d : Data r) : r.good 142671 147436 2417 2594 857 :=
  r.join (g357_367_57_60 r d) (g367_377_55_58 r d) 142671 147436 (by decide +kernel)
theorem j11872 (r : Rules) (d : Data r) : r.good 144660 147436 2347 2594 1350 :=
  r.join (g346_357_60_62 r d) (j11871 r d) 144660 147436 (by decide +kernel)
theorem j11873 (r : Rules) (d : Data r) : r.good 144660 147354 2267 2594 1886 :=
  r.join (g334_346_61_64 r d) (j11872 r d) 144660 147354 (by decide +kernel)
theorem j11874 (r : Rules) (d : Data r) : r.good 143769 147315 2713 2928 1282 :=
  r.join (g394_409_51_54 r d) (g409_422_49_51 r d) 143769 147315 (by decide +kernel)
theorem j11875 (r : Rules) (d : Data r) : r.good 143769 147315 2609 2928 2055 :=
  r.join (g377_394_53_56 r d) (j11874 r d) 143769 147315 (by decide +kernel)
theorem j11876 (r : Rules) (d : Data r) : r.good 143247 146957 3301 3674 2258 :=
  r.join (g462_487_41_44 r d) (g487_512_39_41 r d) 143247 146957 (by decide +kernel)
theorem j11877 (r : Rules) (d : Data r) : r.good 143247 146957 3163 3674 3050 :=
  r.join (g445_462_43_46 r d) (j11876 r d) 143247 146957 (by decide +kernel)
theorem j11878 (r : Rules) (d : Data r) : r.good 144302 146949 2939 3674 4067 :=
  r.join (g422_445_46_49 r d) (j11877 r d) 144302 146949 (by decide +kernel)
theorem j11879 (r : Rules) (d : Data r) : r.good 144302 146949 2609 3674 6122 :=
  r.join (j11875 r d) (j11878 r d) 144302 146949 (by decide +kernel)
theorem j11880 (r : Rules) (d : Data r) : r.good 144660 146949 2267 3674 8008 :=
  r.join (j11873 r d) (j11879 r d) 144660 146949 (by decide +kernel)
theorem j11881 (r : Rules) (d : Data r) : r.good 141444 147079 3677 4160 2864 :=
  r.join (g512_544_36_39 r d) (g544_572_34_37 r d) 141444 147079 (by decide +kernel)
theorem j11882 (r : Rules) (d : Data r) : r.good 142770 149497 4177 4760 3297 :=
  r.join (g572_597_32_35 r d) (g597_640_30_33 r d) 142770 149497 (by decide +kernel)
theorem j11883 (r : Rules) (d : Data r) : r.good 142770 147079 3677 4760 6161 :=
  r.join (j11881 r d) (j11882 r d) 142770 147079 (by decide +kernel)
theorem j11884 (r : Rules) (d : Data r) : r.good 143721 148272 4783 5852 6236 :=
  r.join (g640_704_27_30 r d) (g704_768_24_27 r d) 143721 148272 (by decide +kernel)
theorem j11885 (r : Rules) (d : Data r) : r.good 143721 147079 3677 5852 12397 :=
  r.join (j11883 r d) (j11884 r d) 143721 147079 (by decide +kernel)
theorem j11886 (r : Rules) (d : Data r) : r.good 138839 147130 6397 8168 9799 :=
  r.join (g832_928_19_22 r d) (g928_1024_17_20 r d) 138839 147130 (by decide +kernel)
theorem j11887 (r : Rules) (d : Data r) : r.good 140558 147130 5857 8168 12970 :=
  r.join (g768_832_22_25 r d) (j11886 r d) 140558 147130 (by decide +kernel)
theorem j11888 (r : Rules) (d : Data r) : r.good 143721 147079 3677 8168 25367 :=
  r.join (j11885 r d) (j11887 r d) 143721 147079 (by decide +kernel)
theorem j11889 (r : Rules) (d : Data r) : r.good 144660 146949 2267 8168 33375 :=
  r.join (j11880 r d) (j11888 r d) 144660 146949 (by decide +kernel)
theorem j11890 (r : Rules) (d : Data r) : r.good 142021 147077 8171 12912 27281 :=
  r.join (j11816 r d) (g1280_1536_11_14 r d) 142021 147077 (by decide +kernel)
theorem j11891 (r : Rules) (d : Data r) : r.good 143048 153589 12917 17882 28469 :=
  r.join (g1536_1792_9_11 r d) (g1792_2048_8_9 r d) 143048 153589 (by decide +kernel)
theorem j11892 (r : Rules) (d : Data r) : r.good 143048 147077 8171 17882 55750 :=
  r.join (j11890 r d) (j11891 r d) 143048 147077 (by decide +kernel)
theorem j11893 (r : Rules) (d : Data r) : r.good 144660 146949 2267 17882 89125 :=
  r.join (j11889 r d) (j11892 r d) 144660 146949 (by decide +kernel)
theorem j11894 (r : Rules) (d : Data r) : r.good 144748 167464 33493 38892 31007 :=
  r.join (g3584_3840_4_4 r d) (g3840_4096_3_4 r d) 144748 167464 (by decide +kernel)
theorem j11895 (r : Rules) (d : Data r) : r.good 144748 154354 28201 38892 61545 :=
  r.join (j11821 r d) (j11894 r d) 144748 154354 (by decide +kernel)
theorem j11896 (r : Rules) (d : Data r) : r.good 144748 153533 17891 38892 120838 :=
  r.join (j11859 r d) (j11895 r d) 144748 153533 (by decide +kernel)
theorem j11897 (r : Rules) (d : Data r) : r.good 144748 146949 2267 38892 209963 :=
  r.join (j11893 r d) (j11896 r d) 144748 146949 (by decide +kernel)
theorem j11898 (r : Rules) (d : Data r) : r.good 78203 150733 72481 78204 33179 :=
  r.join (g7168_7424_1_2 r d) (g7424_7680_1_1 r d) 78203 150733 (by decide +kernel)
theorem j11899 (r : Rules) (d : Data r) : r.good 84047 150733 72481 84048 66576 :=
  r.join (j11898 r d) (j10736 r d) 84047 150733 (by decide +kernel)
theorem j11900 (r : Rules) (d : Data r) : r.good 139474 150733 61001 84048 132214 :=
  r.join (j11829 r d) (j11899 r d) 139474 150733 (by decide +kernel)
theorem j11901 (r : Rules) (d : Data r) : r.good 141441 149630 38903 84048 259960 :=
  r.join (j11864 r d) (j11900 r d) 141441 149630 (by decide +kernel)
theorem j11902 (r : Rules) (d : Data r) : r.good 144748 146949 2267 84048 469923 :=
  r.join (j11897 r d) (j11901 r d) 144748 146949 (by decide +kernel)
theorem j11903 (r : Rules) (d : Data r) : r.good 143617 274981 137491 143618 35021 :=
  r.join (g12800_13056_1_1 r d) (g13056_13312_1_1 r d) 143617 274981 (by decide +kernel)
theorem j11904 (r : Rules) (d : Data r) : r.good 143617 263121 131561 143618 69914 :=
  r.join (j11792 r d) (j11903 r d) 143617 263121 (by decide +kernel)
theorem j11905 (r : Rules) (d : Data r) : r.good 144751 263121 131561 144752 76015 :=
  r.join (j11904 r d) (g13312_13401_1_1 r d) 144751 263121 (by decide +kernel)
theorem j11906 (r : Rules) (d : Data r) : r.good 144751 168105 84053 144752 349686 :=
  r.join (j11687 r d) (j11905 r d) 144751 168105 (by decide +kernel)
theorem j11907 (r : Rules) (d : Data r) : r.good 144751 146949 2267 144752 819609 :=
  r.join (j11902 r d) (j11906 r d) 144751 146949 (by decide +kernel)
theorem block310 (r : Rules) (d : Data r) : r.cover 144755 146704 :=
  r.finish (j11907 r d) 144755 146704 56 (by decide +kernel)
theorem j11908 (r : Rules) (d : Data r) : r.good 146552 148900 2441 2618 813 :=
  r.join (g360_370_57_60 r d) (g370_379_56_58 r d) 146552 148900 (by decide +kernel)
theorem j11909 (r : Rules) (d : Data r) : r.good 146552 148900 2371 2618 1307 :=
  r.join (g349_360_60_62 r d) (j11908 r d) 146552 148900 (by decide +kernel)
theorem j11910 (r : Rules) (d : Data r) : r.good 146552 148654 2287 2618 1799 :=
  r.join (g338_349_62_64 r d) (j11909 r d) 146552 148654 (by decide +kernel)
theorem j11911 (r : Rules) (d : Data r) : r.good 144687 149396 2621 2838 1460 :=
  r.join (g379_396_53_56 r d) (g396_411_51_54 r d) 144687 149396 (by decide +kernel)
theorem j11912 (r : Rules) (d : Data r) : r.good 145968 150678 2843 3042 1105 :=
  r.join (g411_424_49_52 r d) (g424_435_48_50 r d) 145968 150678 (by decide +kernel)
theorem j11913 (r : Rules) (d : Data r) : r.good 145968 149396 2621 3042 2565 :=
  r.join (j11911 r d) (j11912 r d) 145968 149396 (by decide +kernel)
theorem j11914 (r : Rules) (d : Data r) : r.good 144945 149400 3049 3344 1583 :=
  r.join (g435_455_45_48 r d) (g455_470_43_46 r d) 144945 149400 (by decide +kernel)
theorem j11915 (r : Rules) (d : Data r) : r.good 144607 150614 3347 3674 1836 :=
  r.join (g470_491_41_44 r d) (g491_512_39_42 r d) 144607 150614 (by decide +kernel)
theorem j11916 (r : Rules) (d : Data r) : r.good 144945 149400 3049 3674 3419 :=
  r.join (j11914 r d) (j11915 r d) 144945 149400 (by decide +kernel)
theorem j11917 (r : Rules) (d : Data r) : r.good 145968 149396 2621 3674 5984 :=
  r.join (j11913 r d) (j11916 r d) 145968 149396 (by decide +kernel)
theorem j11918 (r : Rules) (d : Data r) : r.good 146552 148654 2287 3674 7783 :=
  r.join (j11910 r d) (j11917 r d) 146552 148654 (by decide +kernel)
theorem j11919 (r : Rules) (d : Data r) : r.good 145565 149377 3677 4160 2864 :=
  r.join (g512_544_37_40 r d) (g544_572_35_37 r d) 145565 149377 (by decide +kernel)
theorem j11920 (r : Rules) (d : Data r) : r.good 144903 149497 4177 4760 3297 :=
  r.join (g572_597_33_35 r d) (g597_640_30_33 r d) 144903 149497 (by decide +kernel)
theorem j11921 (r : Rules) (d : Data r) : r.good 145565 149377 3677 4760 6161 :=
  r.join (j11919 r d) (j11920 r d) 145565 149377 (by decide +kernel)
theorem j11922 (r : Rules) (d : Data r) : r.good 146275 150689 5023 5852 4666 :=
  r.join (g672_720_26_29 r d) (g720_768_25_27 r d) 146275 150689 (by decide +kernel)
theorem j11923 (r : Rules) (d : Data r) : r.good 146275 150689 4783 5852 6186 :=
  r.join (g640_672_29_31 r d) (j11922 r d) 146275 150689 (by decide +kernel)
theorem j11924 (r : Rules) (d : Data r) : r.good 146275 149377 3677 5852 12347 :=
  r.join (j11921 r d) (j11923 r d) 146275 149377 (by decide +kernel)
theorem j11925 (r : Rules) (d : Data r) : r.good 145660 153236 6397 8168 9799 :=
  r.join (g832_928_20_23 r d) (g928_1024_17_20 r d) 145660 153236 (by decide +kernel)
theorem j11926 (r : Rules) (d : Data r) : r.good 145660 152281 5857 8168 12970 :=
  r.join (g768_832_22_25 r d) (j11925 r d) 145660 152281 (by decide +kernel)
theorem j11927 (r : Rules) (d : Data r) : r.good 146275 149377 3677 8168 25317 :=
  r.join (j11924 r d) (j11926 r d) 146275 149377 (by decide +kernel)
theorem j11928 (r : Rules) (d : Data r) : r.good 146552 148654 2287 8168 33100 :=
  r.join (j11918 r d) (j11927 r d) 146552 148654 (by decide +kernel)
theorem j11929 (r : Rules) (d : Data r) : r.good 146482 149167 8171 10464 13497 :=
  r.join (g1024_1152_15_18 r d) (g1152_1280_14_15 r d) 146482 149167 (by decide +kernel)
theorem j11930 (r : Rules) (d : Data r) : r.good 146482 149167 8171 12912 27334 :=
  r.join (j11929 r d) (g1280_1536_11_14 r d) 146482 149167 (by decide +kernel)
theorem j11931 (r : Rules) (d : Data r) : r.good 146482 149167 8171 17882 55803 :=
  r.join (j11930 r d) (j11891 r d) 146482 149167 (by decide +kernel)
theorem j11932 (r : Rules) (d : Data r) : r.good 146552 148654 2287 17882 88903 :=
  r.join (j11928 r d) (j11931 r d) 146552 148654 (by decide +kernel)
theorem j11933 (r : Rules) (d : Data r) : r.good 146552 148654 2287 38892 209741 :=
  r.join (j11932 r d) (j11896 r d) 146552 148654 (by decide +kernel)
theorem j11934 (r : Rules) (d : Data r) : r.good 144938 200426 66809 72470 32946 :=
  r.join (g6656_6912_2_2 r d) (g6912_7168_2_2 r d) 144938 200426 (by decide +kernel)
theorem j11935 (r : Rules) (d : Data r) : r.good 144938 183002 61001 72470 65638 :=
  r.join (j11716 r d) (j11934 r d) 144938 183002 (by decide +kernel)
theorem j11936 (r : Rules) (d : Data r) : r.good 144938 150733 61001 84048 132214 :=
  r.join (j11935 r d) (j11899 r d) 144938 150733 (by decide +kernel)
theorem j11937 (r : Rules) (d : Data r) : r.good 144938 149630 38903 84048 259960 :=
  r.join (j11864 r d) (j11936 r d) 144938 149630 (by decide +kernel)
theorem j11938 (r : Rules) (d : Data r) : r.good 146552 148654 2287 84048 469701 :=
  r.join (j11933 r d) (j11937 r d) 146552 148654 (by decide +kernel)
theorem j11939 (r : Rules) (d : Data r) : r.good 146701 263121 131561 146702 87335 :=
  r.join (j11904 r d) (g13312_13566_1_1 r d) 146701 263121 (by decide +kernel)
theorem j11940 (r : Rules) (d : Data r) : r.good 146701 168105 84053 146702 361006 :=
  r.join (j11687 r d) (j11939 r d) 146701 168105 (by decide +kernel)
theorem j11941 (r : Rules) (d : Data r) : r.good 146701 148654 2287 146702 830707 :=
  r.join (j11938 r d) (j11940 r d) 146701 148654 (by decide +kernel)
theorem block311 (r : Rules) (d : Data r) : r.cover 146705 148654 :=
  r.finish (j11941 r d) 146705 148654 56 (by decide +kernel)
theorem j11942 (r : Rules) (d : Data r) : r.good 148306 150758 2393 2558 856 :=
  r.join (g354_364_60_62 r d) (g364_374_58_60 r d) 148306 150758 (by decide +kernel)
theorem j11943 (r : Rules) (d : Data r) : r.good 148306 150758 2333 2558 1304 :=
  r.join (g343_354_62_64 r d) (j11942 r d) 148306 150758 (by decide +kernel)
theorem j11944 (r : Rules) (d : Data r) : r.good 148453 151591 2579 2802 1458 :=
  r.join (g374_392_55_58 r d) (g392_407_53_55 r d) 148453 151591 (by decide +kernel)
theorem j11945 (r : Rules) (d : Data r) : r.good 148127 151361 2803 3024 1196 :=
  r.join (g407_421_50_53 r d) (g421_433_49_51 r d) 148127 151361 (by decide +kernel)
theorem j11946 (r : Rules) (d : Data r) : r.good 148453 151361 2579 3024 2654 :=
  r.join (j11944 r d) (j11945 r d) 148453 151361 (by decide +kernel)
theorem j11947 (r : Rules) (d : Data r) : r.good 147614 151198 3037 3330 1582 :=
  r.join (g433_453_46_49 r d) (g453_468_44_46 r d) 147614 151198 (by decide +kernel)
theorem j11948 (r : Rules) (d : Data r) : r.good 147714 151660 3331 3674 1930 :=
  r.join (g468_490_42_45 r d) (g490_512_40_42 r d) 147714 151660 (by decide +kernel)
theorem j11949 (r : Rules) (d : Data r) : r.good 147714 151198 3037 3674 3512 :=
  r.join (j11947 r d) (j11948 r d) 147714 151198 (by decide +kernel)
theorem j11950 (r : Rules) (d : Data r) : r.good 148453 151198 2579 3674 6166 :=
  r.join (j11946 r d) (j11949 r d) 148453 151198 (by decide +kernel)
theorem j11951 (r : Rules) (d : Data r) : r.good 148453 150758 2333 3674 7470 :=
  r.join (j11943 r d) (j11950 r d) 148453 150758 (by decide +kernel)
theorem j11952 (r : Rules) (d : Data r) : r.good 145565 150756 3677 4160 2864 :=
  r.join (g512_544_37_40 r d) (g544_572_35_38 r d) 145565 150756 (by decide +kernel)
theorem j11953 (r : Rules) (d : Data r) : r.good 147529 153894 4177 4760 3297 :=
  r.join (g572_597_33_36 r d) (g597_640_31_34 r d) 147529 153894 (by decide +kernel)
theorem j11954 (r : Rules) (d : Data r) : r.good 147529 150756 3677 4760 6161 :=
  r.join (j11952 r d) (j11953 r d) 147529 150756 (by decide +kernel)
theorem j11955 (r : Rules) (d : Data r) : r.good 147123 150689 5023 5852 4666 :=
  r.join (g672_720_27_29 r d) (g720_768_25_27 r d) 147123 150689 (by decide +kernel)
theorem j11956 (r : Rules) (d : Data r) : r.good 147123 150689 4783 5852 6186 :=
  r.join (g640_672_29_31 r d) (j11955 r d) 147123 150689 (by decide +kernel)
theorem j11957 (r : Rules) (d : Data r) : r.good 147529 150689 3677 5852 12347 :=
  r.join (j11954 r d) (j11956 r d) 147529 150689 (by decide +kernel)
theorem j11958 (r : Rules) (d : Data r) : r.good 147006 153236 6397 8168 9799 :=
  r.join (g832_928_20_23 r d) (g928_1024_18_20 r d) 147006 153236 (by decide +kernel)
theorem j11959 (r : Rules) (d : Data r) : r.good 147006 152281 5857 8168 12970 :=
  r.join (g768_832_23_25 r d) (j11958 r d) 147006 152281 (by decide +kernel)
theorem j11960 (r : Rules) (d : Data r) : r.good 147529 150689 3677 8168 25317 :=
  r.join (j11957 r d) (j11959 r d) 147529 150689 (by decide +kernel)
theorem j11961 (r : Rules) (d : Data r) : r.good 148453 150689 2333 8168 32787 :=
  r.join (j11951 r d) (j11960 r d) 148453 150689 (by decide +kernel)
theorem j11962 (r : Rules) (d : Data r) : r.good 146482 155248 8171 10464 13497 :=
  r.join (g1024_1152_15_18 r d) (g1152_1280_14_16 r d) 146482 155248 (by decide +kernel)
theorem j11963 (r : Rules) (d : Data r) : r.good 146482 155248 8171 12912 27334 :=
  r.join (j11962 r d) (g1280_1536_11_14 r d) 146482 155248 (by decide +kernel)
theorem j11964 (r : Rules) (d : Data r) : r.good 146482 153589 8171 17882 55803 :=
  r.join (j11963 r d) (j11891 r d) 146482 153589 (by decide +kernel)
theorem j11965 (r : Rules) (d : Data r) : r.good 148453 150689 2333 17882 88590 :=
  r.join (j11961 r d) (j11964 r d) 148453 150689 (by decide +kernel)
theorem j11966 (r : Rules) (d : Data r) : r.good 148453 150689 2333 38892 209428 :=
  r.join (j11965 r d) (j11896 r d) 148453 150689 (by decide +kernel)
theorem j11967 (r : Rules) (d : Data r) : r.good 111002 158072 49877 55502 32120 :=
  r.join (g5120_5376_2_3 r d) (g5376_5632_2_2 r d) 111002 158072 (by decide +kernel)
theorem j11968 (r : Rules) (d : Data r) : r.good 121922 158072 49877 60962 64535 :=
  r.join (j11967 r d) (j11484 r d) 121922 158072 (by decide +kernel)
theorem j11969 (r : Rules) (d : Data r) : r.good 141441 155611 38903 60962 127746 :=
  r.join (j11863 r d) (j11968 r d) 141441 155611 (by decide +kernel)
theorem j11970 (r : Rules) (d : Data r) : r.good 144938 150733 38903 84048 259960 :=
  r.join (j11969 r d) (j11936 r d) 144938 150733 (by decide +kernel)
theorem j11971 (r : Rules) (d : Data r) : r.good 148453 150689 2333 84048 469388 :=
  r.join (j11966 r d) (j11970 r d) 148453 150689 (by decide +kernel)
theorem j11972 (r : Rules) (d : Data r) : r.good 148639 287257 143629 148640 28274 :=
  r.join (g13312_13568_1_1 r d) (g13568_13724_1_1 r d) 148639 287257 (by decide +kernel)
theorem j11973 (r : Rules) (d : Data r) : r.good 148639 263121 131561 148640 98188 :=
  r.join (j11904 r d) (j11972 r d) 148639 263121 (by decide +kernel)
theorem j11974 (r : Rules) (d : Data r) : r.good 148639 168105 84053 148640 371859 :=
  r.join (j11687 r d) (j11973 r d) 148639 168105 (by decide +kernel)
theorem j11975 (r : Rules) (d : Data r) : r.good 148639 150689 2333 148640 841247 :=
  r.join (j11971 r d) (j11974 r d) 148639 150689 (by decide +kernel)
theorem block312 (r : Rules) (d : Data r) : r.cover 148655 150604 :=
  r.finish (j11975 r d) 148655 150604 56 (by decide +kernel)
theorem j11976 (r : Rules) (d : Data r) : r.good 150278 155185 2447 2592 587 :=
  r.join (g361_366_60_63 r d) (g366_376_58_61 r d) 150278 155185 (by decide +kernel)
theorem j11977 (r : Rules) (d : Data r) : r.good 150278 154504 2377 2592 1036 :=
  r.join (g350_361_61_64 r d) (j11976 r d) 150278 154504 (by decide +kernel)
theorem j11978 (r : Rules) (d : Data r) : r.good 149128 154917 2593 2754 1092 :=
  r.join (g376_385_56_59 r d) (g385_401_54_57 r d) 149128 154917 (by decide +kernel)
theorem j11979 (r : Rules) (d : Data r) : r.good 148550 155465 2879 3080 1106 :=
  r.join (g415_428_50_53 r d) (g428_439_48_51 r d) 148550 155465 (by decide +kernel)
theorem j11980 (r : Rules) (d : Data r) : r.good 148772 154951 2767 3080 1747 :=
  r.join (g401_415_52_55 r d) (j11979 r d) 148772 154951 (by decide +kernel)
theorem j11981 (r : Rules) (d : Data r) : r.good 149128 154917 2593 3080 2839 :=
  r.join (j11978 r d) (j11980 r d) 149128 154917 (by decide +kernel)
theorem j11982 (r : Rules) (d : Data r) : r.good 149507 156162 3083 3314 1164 :=
  r.join (g439_449_47_50 r d) (g449_465_45_48 r d) 149507 156162 (by decide +kernel)
theorem j11983 (r : Rules) (d : Data r) : r.good 150593 156067 3407 3674 1556 :=
  r.join (g477_495_42_45 r d) (g495_512_41_43 r d) 150593 156067 (by decide +kernel)
theorem j11984 (r : Rules) (d : Data r) : r.good 150593 155992 3319 3674 2118 :=
  r.join (g465_477_44_46 r d) (j11983 r d) 150593 155992 (by decide +kernel)
theorem j11985 (r : Rules) (d : Data r) : r.good 150593 155992 3083 3674 3282 :=
  r.join (j11982 r d) (j11984 r d) 150593 155992 (by decide +kernel)
theorem j11986 (r : Rules) (d : Data r) : r.good 150593 154917 2593 3674 6121 :=
  r.join (j11981 r d) (j11985 r d) 150593 154917 (by decide +kernel)
theorem j11987 (r : Rules) (d : Data r) : r.good 150593 154504 2377 3674 7157 :=
  r.join (j11977 r d) (j11986 r d) 150593 154504 (by decide +kernel)
theorem j11988 (r : Rules) (d : Data r) : r.good 149887 156660 3677 4052 2191 :=
  r.join (g512_528_39_42 r d) (g528_558_37_40 r d) 149887 156660 (by decide +kernel)
theorem j11989 (r : Rules) (d : Data r) : r.good 149485 158100 4057 4484 2411 :=
  r.join (g558_585_35_38 r d) (g585_608_33_36 r d) 149485 158100 (by decide +kernel)
theorem j11990 (r : Rules) (d : Data r) : r.good 149887 156660 3677 4484 4602 :=
  r.join (j11988 r d) (j11989 r d) 149887 156660 (by decide +kernel)
theorem j11991 (r : Rules) (d : Data r) : r.good 149327 154591 4493 5082 3373 :=
  r.join (g608_648_31_34 r d) (g648_678_29_31 r d) 149327 154591 (by decide +kernel)
theorem j11992 (r : Rules) (d : Data r) : r.good 147933 157696 5087 5852 4370 :=
  r.join (g678_723_27_30 r d) (g723_768_25_28 r d) 147933 157696 (by decide +kernel)
theorem j11993 (r : Rules) (d : Data r) : r.good 149327 154591 4493 5852 7743 :=
  r.join (j11991 r d) (j11992 r d) 149327 154591 (by decide +kernel)
theorem j11994 (r : Rules) (d : Data r) : r.good 149887 154591 3677 5852 12345 :=
  r.join (j11990 r d) (j11993 r d) 149887 154591 (by decide +kernel)
theorem j11995 (r : Rules) (d : Data r) : r.good 150502 158138 5857 6842 5608 :=
  r.join (g768_832_23_26 r d) (g832_880_22_24 r d) 150502 158138 (by decide +kernel)
theorem j11996 (r : Rules) (d : Data r) : r.good 150460 157710 6857 8168 7361 :=
  r.join (g880_952_20_22 r d) (g952_1024_18_20 r d) 150460 157710 (by decide +kernel)
theorem j11997 (r : Rules) (d : Data r) : r.good 150502 157710 5857 8168 12969 :=
  r.join (j11995 r d) (j11996 r d) 150502 157710 (by decide +kernel)
theorem j11998 (r : Rules) (d : Data r) : r.good 150502 154591 3677 8168 25314 :=
  r.join (j11994 r d) (j11997 r d) 150502 154591 (by decide +kernel)
theorem j11999 (r : Rules) (d : Data r) : r.good 150593 154504 2377 8168 32471 :=
  r.join (j11987 r d) (j11998 r d) 150593 154504 (by decide +kernel)
theorem j12000 (r : Rules) (d : Data r) : r.good 149104 155248 8171 10464 13497 :=
  r.join (g1024_1152_16_18 r d) (g1152_1280_14_16 r d) 149104 155248 (by decide +kernel)
theorem j12001 (r : Rules) (d : Data r) : r.good 149104 155248 8171 12912 27334 :=
  r.join (j12000 r d) (g1280_1536_11_14 r d) 149104 155248 (by decide +kernel)
theorem j12002 (r : Rules) (d : Data r) : r.good 143048 155003 12917 17882 28469 :=
  r.join (g1536_1792_9_11 r d) (g1792_2048_8_10 r d) 143048 155003 (by decide +kernel)
theorem j12003 (r : Rules) (d : Data r) : r.good 149104 155003 8171 17882 55803 :=
  r.join (j12001 r d) (j12002 r d) 149104 155003 (by decide +kernel)
theorem j12004 (r : Rules) (d : Data r) : r.good 150593 154504 2377 17882 88274 :=
  r.join (j11999 r d) (j12003 r d) 150593 154504 (by decide +kernel)
theorem j12005 (r : Rules) (d : Data r) : r.good 140915 160740 22963 28184 29979 :=
  r.join (g2560_2816_5_6 r d) (g2816_3072_5_6 r d) 140915 160740 (by decide +kernel)
theorem j12006 (r : Rules) (d : Data r) : r.good 142793 160740 17891 28184 59293 :=
  r.join (j11857 r d) (j12005 r d) 142793 160740 (by decide +kernel)
theorem j12007 (r : Rules) (d : Data r) : r.good 133948 169205 28201 33488 30538 :=
  r.join (g3072_3328_4_5 r d) (g3328_3584_4_5 r d) 133948 169205 (by decide +kernel)
theorem j12008 (r : Rules) (d : Data r) : r.good 144748 167464 28201 38892 61545 :=
  r.join (j12007 r d) (j11894 r d) 144748 167464 (by decide +kernel)
theorem j12009 (r : Rules) (d : Data r) : r.good 144748 160740 17891 38892 120838 :=
  r.join (j12006 r d) (j12008 r d) 144748 160740 (by decide +kernel)
theorem j12010 (r : Rules) (d : Data r) : r.good 150593 154504 2377 38892 209112 :=
  r.join (j12004 r d) (j12009 r d) 150593 154504 (by decide +kernel)
theorem j12011 (r : Rules) (d : Data r) : r.good 149613 177115 44279 49872 31790 :=
  r.join (g4608_4864_3_3 r d) (g4864_5120_3_3 r d) 149613 177115 (by decide +kernel)
theorem j12012 (r : Rules) (d : Data r) : r.good 149613 155611 38903 49872 63211 :=
  r.join (j11676 r d) (j12011 r d) 149613 155611 (by decide +kernel)
theorem j12013 (r : Rules) (d : Data r) : r.good 149613 155611 38903 60962 127746 :=
  r.join (j12012 r d) (j11968 r d) 149613 155611 (by decide +kernel)
theorem j12014 (r : Rules) (d : Data r) : r.good 78203 217442 72481 78204 33179 :=
  r.join (g7168_7424_1_2 r d) (g7424_7680_1_2 r d) 78203 217442 (by decide +kernel)
theorem j12015 (r : Rules) (d : Data r) : r.good 84047 156457 72481 84048 66576 :=
  r.join (j12014 r d) (j10736 r d) 84047 156457 (by decide +kernel)
theorem j12016 (r : Rules) (d : Data r) : r.good 144938 156457 61001 84048 132214 :=
  r.join (j11935 r d) (j12015 r d) 144938 156457 (by decide +kernel)
theorem j12017 (r : Rules) (d : Data r) : r.good 149613 155611 38903 84048 259960 :=
  r.join (j12013 r d) (j12016 r d) 149613 155611 (by decide +kernel)
theorem j12018 (r : Rules) (d : Data r) : r.good 150593 154504 2377 84048 469072 :=
  r.join (j12010 r d) (j12017 r d) 150593 154504 (by decide +kernel)
theorem j12019 (r : Rules) (d : Data r) : r.good 149729 287257 143629 149730 35149 :=
  r.join (g13312_13568_1_1 r d) (g13568_13824_1_1 r d) 149729 287257 (by decide +kernel)
theorem j12020 (r : Rules) (d : Data r) : r.good 150589 287257 143629 150590 40376 :=
  r.join (j12019 r d) (g13824_13900_1_1 r d) 150589 287257 (by decide +kernel)
theorem j12021 (r : Rules) (d : Data r) : r.good 150589 263121 131561 150590 110290 :=
  r.join (j11904 r d) (j12020 r d) 150589 263121 (by decide +kernel)
theorem j12022 (r : Rules) (d : Data r) : r.good 150589 168105 84053 150590 383961 :=
  r.join (j11687 r d) (j12021 r d) 150589 168105 (by decide +kernel)
theorem j12023 (r : Rules) (d : Data r) : r.good 150593 154504 2377 150590 853033 :=
  r.join (j12018 r d) (j12022 r d) 150593 154504 (by decide +kernel)
theorem block313 (r : Rules) (d : Data r) : r.cover 150605 154504 :=
  r.finish (j12023 r d) 150605 154504 56 (by decide +kernel)
theorem j12024 (r : Rules) (d : Data r) : r.good 154391 158404 2437 2610 812 :=
  r.join (g359_369_61_64 r d) (g369_378_59_62 r d) 154391 158404 (by decide +kernel)
theorem j12025 (r : Rules) (d : Data r) : r.good 152589 159636 2617 2714 682 :=
  r.join (g378_387_57_60 r d) (g387_395_56_59 r d) 152589 159636 (by decide +kernel)
theorem j12026 (r : Rules) (d : Data r) : r.good 153011 158972 2789 3000 1195 :=
  r.join (g403_417_53_56 r d) (g417_429_51_54 r d) 153011 158972 (by decide +kernel)
theorem j12027 (r : Rules) (d : Data r) : r.good 153011 158972 2719 3000 1560 :=
  r.join (g395_403_55_58 r d) (j12026 r d) 153011 158972 (by decide +kernel)
theorem j12028 (r : Rules) (d : Data r) : r.good 153011 158972 2617 3000 2242 :=
  r.join (j12025 r d) (j12027 r d) 153011 158972 (by decide +kernel)
theorem j12029 (r : Rules) (d : Data r) : r.good 152688 159349 3089 3314 1164 :=
  r.join (g440_449_48_51 r d) (g449_465_46_49 r d) 152688 159349 (by decide +kernel)
theorem j12030 (r : Rules) (d : Data r) : r.good 154484 159311 3319 3674 2165 :=
  r.join (g465_489_44_47 r d) (g489_512_42_45 r d) 154484 159311 (by decide +kernel)
theorem j12031 (r : Rules) (d : Data r) : r.good 154484 159311 3089 3674 3329 :=
  r.join (j12029 r d) (j12030 r d) 154484 159311 (by decide +kernel)
theorem j12032 (r : Rules) (d : Data r) : r.good 154484 159052 3001 3674 3838 :=
  r.join (g429_440_50_52 r d) (j12031 r d) 154484 159052 (by decide +kernel)
theorem j12033 (r : Rules) (d : Data r) : r.good 154484 158972 2617 3674 6080 :=
  r.join (j12028 r d) (j12032 r d) 154484 158972 (by decide +kernel)
theorem j12034 (r : Rules) (d : Data r) : r.good 154484 158404 2437 3674 6892 :=
  r.join (j12024 r d) (j12033 r d) 154484 158404 (by decide +kernel)
theorem j12035 (r : Rules) (d : Data r) : r.good 153938 160481 3677 4052 2144 :=
  r.join (g512_528_40_43 r d) (g528_558_38_41 r d) 153938 160481 (by decide +kernel)
theorem j12036 (r : Rules) (d : Data r) : r.good 153756 162279 4057 4484 2411 :=
  r.join (g558_585_36_39 r d) (g585_608_34_37 r d) 153756 162279 (by decide +kernel)
theorem j12037 (r : Rules) (d : Data r) : r.good 153938 160481 3677 4484 4555 :=
  r.join (j12035 r d) (j12036 r d) 153938 160481 (by decide +kernel)
theorem j12038 (r : Rules) (d : Data r) : r.good 154144 159422 4493 5082 3422 :=
  r.join (g608_648_32_35 r d) (g648_678_30_32 r d) 154144 159422 (by decide +kernel)
theorem j12039 (r : Rules) (d : Data r) : r.good 153412 159006 5087 5852 4370 :=
  r.join (g678_723_28_31 r d) (g723_768_26_28 r d) 153412 159006 (by decide +kernel)
theorem j12040 (r : Rules) (d : Data r) : r.good 154144 159006 4493 5852 7792 :=
  r.join (j12038 r d) (j12039 r d) 154144 159006 (by decide +kernel)
theorem j12041 (r : Rules) (d : Data r) : r.good 154144 159006 3677 5852 12347 :=
  r.join (j12037 r d) (j12040 r d) 154144 159006 (by decide +kernel)
theorem j12042 (r : Rules) (d : Data r) : r.good 152943 159924 6397 8168 9799 :=
  r.join (g832_928_21_24 r d) (g928_1024_18_21 r d) 152943 159924 (by decide +kernel)
theorem j12043 (r : Rules) (d : Data r) : r.good 153336 159924 5857 8168 13020 :=
  r.join (g768_832_24_27 r d) (j12042 r d) 153336 159924 (by decide +kernel)
theorem j12044 (r : Rules) (d : Data r) : r.good 154144 159006 3677 8168 25367 :=
  r.join (j12041 r d) (j12043 r d) 154144 159006 (by decide +kernel)
theorem j12045 (r : Rules) (d : Data r) : r.good 154484 158404 2437 8168 32259 :=
  r.join (j12034 r d) (j12044 r d) 154484 158404 (by decide +kernel)
theorem j12046 (r : Rules) (d : Data r) : r.good 149104 158490 8171 10464 13497 :=
  r.join (g1024_1152_16_19 r d) (g1152_1280_14_16 r d) 149104 158490 (by decide +kernel)
theorem j12047 (r : Rules) (d : Data r) : r.good 152659 164877 10477 12912 13783 :=
  r.join (g1280_1408_13_15 r d) (g1408_1536_11_13 r d) 152659 164877 (by decide +kernel)
theorem j12048 (r : Rules) (d : Data r) : r.good 152659 158490 8171 12912 27280 :=
  r.join (j12046 r d) (j12047 r d) 152659 158490 (by decide +kernel)
theorem j12049 (r : Rules) (d : Data r) : r.good 153490 167920 12917 17882 28469 :=
  r.join (g1536_1792_10_12 r d) (g1792_2048_8_10 r d) 153490 167920 (by decide +kernel)
theorem j12050 (r : Rules) (d : Data r) : r.good 153490 158490 8171 17882 55749 :=
  r.join (j12048 r d) (j12049 r d) 153490 158490 (by decide +kernel)
theorem j12051 (r : Rules) (d : Data r) : r.good 154484 158404 2437 17882 88008 :=
  r.join (j12045 r d) (j12050 r d) 154484 158404 (by decide +kernel)
theorem j12052 (r : Rules) (d : Data r) : r.good 153498 160740 22963 28184 29979 :=
  r.join (g2560_2816_6_6 r d) (g2816_3072_5_6 r d) 153498 160740 (by decide +kernel)
theorem j12053 (r : Rules) (d : Data r) : r.good 153498 160740 17891 28184 59293 :=
  r.join (j11857 r d) (j12052 r d) 153498 160740 (by decide +kernel)
theorem j12054 (r : Rules) (d : Data r) : r.good 154345 169205 28201 33488 30538 :=
  r.join (g3072_3328_5_5 r d) (g3328_3584_4_5 r d) 154345 169205 (by decide +kernel)
theorem j12055 (r : Rules) (d : Data r) : r.good 154345 167464 28201 38892 61545 :=
  r.join (j12054 r d) (j11894 r d) 154345 167464 (by decide +kernel)
theorem j12056 (r : Rules) (d : Data r) : r.good 154345 160740 17891 38892 120838 :=
  r.join (j12053 r d) (j12055 r d) 154345 160740 (by decide +kernel)
theorem j12057 (r : Rules) (d : Data r) : r.good 154484 158404 2437 38892 208846 :=
  r.join (j12051 r d) (j12056 r d) 154484 158404 (by decide +kernel)
theorem j12058 (r : Rules) (d : Data r) : r.good 132819 166483 38903 44274 31421 :=
  r.join (g4096_4352_3_4 r d) (g4352_4608_3_3 r d) 132819 166483 (by decide +kernel)
theorem j12059 (r : Rules) (d : Data r) : r.good 149613 166483 38903 49872 63211 :=
  r.join (j12058 r d) (j12011 r d) 149613 166483 (by decide +kernel)
theorem j12060 (r : Rules) (d : Data r) : r.good 111002 199507 49877 55502 32120 :=
  r.join (g5120_5376_2_3 r d) (g5376_5632_2_3 r d) 111002 199507 (by decide +kernel)
theorem j12061 (r : Rules) (d : Data r) : r.good 121922 166532 49877 60962 64535 :=
  r.join (j12060 r d) (j11484 r d) 121922 166532 (by decide +kernel)
theorem j12062 (r : Rules) (d : Data r) : r.good 149613 166483 38903 60962 127746 :=
  r.join (j12059 r d) (j12061 r d) 149613 166483 (by decide +kernel)
theorem j12063 (r : Rules) (d : Data r) : r.good 150706 217442 72481 78204 33179 :=
  r.join (g7168_7424_2_2 r d) (g7424_7680_1_2 r d) 150706 217442 (by decide +kernel)
theorem j12064 (r : Rules) (d : Data r) : r.good 84047 162165 78229 84048 33397 :=
  r.join (g7680_7936_1_2 r d) (g7936_8192_1_1 r d) 84047 162165 (by decide +kernel)
theorem j12065 (r : Rules) (d : Data r) : r.good 150706 162165 72481 84048 66576 :=
  r.join (j12063 r d) (j12064 r d) 150706 162165 (by decide +kernel)
theorem j12066 (r : Rules) (d : Data r) : r.good 150706 162165 61001 84048 132214 :=
  r.join (j11935 r d) (j12065 r d) 150706 162165 (by decide +kernel)
theorem j12067 (r : Rules) (d : Data r) : r.good 150706 162165 38903 84048 259960 :=
  r.join (j12062 r d) (j12066 r d) 150706 162165 (by decide +kernel)
theorem j12068 (r : Rules) (d : Data r) : r.good 154484 158404 2437 84048 468806 :=
  r.join (j12057 r d) (j12067 r d) 154484 158404 (by decide +kernel)
theorem j12069 (r : Rules) (d : Data r) : r.good 154501 299461 149731 154502 28025 :=
  r.join (g13824_14080_1_1 r d) (g14080_14231_1_1 r d) 154501 299461 (by decide +kernel)
theorem j12070 (r : Rules) (d : Data r) : r.good 154501 287257 143629 154502 63174 :=
  r.join (j12019 r d) (j12069 r d) 154501 287257 (by decide +kernel)
theorem j12071 (r : Rules) (d : Data r) : r.good 154501 263121 131561 154502 133088 :=
  r.join (j11904 r d) (j12070 r d) 154501 263121 (by decide +kernel)
theorem j12072 (r : Rules) (d : Data r) : r.good 154501 168105 84053 154502 406759 :=
  r.join (j11687 r d) (j12071 r d) 154501 168105 (by decide +kernel)
theorem j12073 (r : Rules) (d : Data r) : r.good 154501 158404 2437 154502 875565 :=
  r.join (j12068 r d) (j12072 r d) 154501 158404 (by decide +kernel)
theorem block314 (r : Rules) (d : Data r) : r.cover 154505 158404 :=
  r.finish (j12073 r d) 154505 158404 56 (by decide +kernel)
theorem j12074 (r : Rules) (d : Data r) : r.good 157117 162930 2593 2754 1001 :=
  r.join (g376_385_59_62 r d) (g385_401_57_60 r d) 157117 162930 (by decide +kernel)
theorem j12075 (r : Rules) (d : Data r) : r.good 157463 163252 2767 2972 1239 :=
  r.join (g401_415_55_58 r d) (g415_428_53_56 r d) 157463 163252 (by decide +kernel)
theorem j12076 (r : Rules) (d : Data r) : r.good 157463 162930 2593 2972 2240 :=
  r.join (j12074 r d) (j12075 r d) 157463 162930 (by decide +kernel)
theorem j12077 (r : Rules) (d : Data r) : r.good 155869 162536 3083 3314 1210 :=
  r.join (g439_449_49_52 r d) (g449_465_47_50 r d) 155869 162536 (by decide +kernel)
theorem j12078 (r : Rules) (d : Data r) : r.good 157995 162630 3319 3674 2165 :=
  r.join (g465_489_45_48 r d) (g489_512_43_46 r d) 157995 162630 (by decide +kernel)
theorem j12079 (r : Rules) (d : Data r) : r.good 157995 162536 3083 3674 3375 :=
  r.join (j12077 r d) (j12078 r d) 157995 162536 (by decide +kernel)
theorem j12080 (r : Rules) (d : Data r) : r.good 157995 162536 2999 3674 3883 :=
  r.join (g428_439_51_54 r d) (j12079 r d) 157995 162536 (by decide +kernel)
theorem j12081 (r : Rules) (d : Data r) : r.good 157995 162536 2593 3674 6123 :=
  r.join (j12076 r d) (j12080 r d) 157995 162536 (by decide +kernel)
theorem j12082 (r : Rules) (d : Data r) : r.good 158051 162536 2503 3674 6530 :=
  r.join (g366_376_61_64 r d) (j12081 r d) 158051 162536 (by decide +kernel)
theorem j12083 (r : Rules) (d : Data r) : r.good 157989 164302 3677 4052 2144 :=
  r.join (g512_528_41_44 r d) (g528_558_39_42 r d) 157989 164302 (by decide +kernel)
theorem j12084 (r : Rules) (d : Data r) : r.good 158134 162373 4273 4652 2085 :=
  r.join (g585_608_35_37 r d) (g608_628_34_36 r d) 158134 162373 (by decide +kernel)
theorem j12085 (r : Rules) (d : Data r) : r.good 158134 162373 4057 4652 3383 :=
  r.join (g558_585_37_40 r d) (j12084 r d) 158134 162373 (by decide +kernel)
theorem j12086 (r : Rules) (d : Data r) : r.good 158134 162373 3677 4652 5527 :=
  r.join (j12083 r d) (j12085 r d) 158134 162373 (by decide +kernel)
theorem j12087 (r : Rules) (d : Data r) : r.good 157977 163109 4969 5852 5108 :=
  r.join (g663_716_29_32 r d) (g716_768_27_29 r d) 157977 163109 (by decide +kernel)
theorem j12088 (r : Rules) (d : Data r) : r.good 157977 162994 4657 5852 6771 :=
  r.join (g628_663_31_34 r d) (j12087 r d) 157977 162994 (by decide +kernel)
theorem j12089 (r : Rules) (d : Data r) : r.good 158134 162373 3677 5852 12298 :=
  r.join (j12086 r d) (j12088 r d) 158134 162373 (by decide +kernel)
theorem j12090 (r : Rules) (d : Data r) : r.good 157343 163995 5857 6842 5658 :=
  r.join (g768_832_24_27 r d) (g832_880_23_25 r d) 157343 163995 (by decide +kernel)
theorem j12091 (r : Rules) (d : Data r) : r.good 157983 164567 6857 8168 7412 :=
  r.join (g880_952_21_23 r d) (g952_1024_19_21 r d) 157983 164567 (by decide +kernel)
theorem j12092 (r : Rules) (d : Data r) : r.good 157983 163995 5857 8168 13070 :=
  r.join (j12090 r d) (j12091 r d) 157983 163995 (by decide +kernel)
theorem j12093 (r : Rules) (d : Data r) : r.good 158134 162373 3677 8168 25368 :=
  r.join (j12089 r d) (j12092 r d) 158134 162373 (by decide +kernel)
theorem j12094 (r : Rules) (d : Data r) : r.good 158134 162373 2503 8168 31898 :=
  r.join (j12082 r d) (j12093 r d) 158134 162373 (by decide +kernel)
theorem j12095 (r : Rules) (d : Data r) : r.good 156945 163419 8171 10464 13497 :=
  r.join (g1024_1152_16_19 r d) (g1152_1280_15_17 r d) 156945 163419 (by decide +kernel)
theorem j12096 (r : Rules) (d : Data r) : r.good 156945 163419 8171 12912 27280 :=
  r.join (j12095 r d) (g1280_1536_12_15 r d) 156945 163419 (by decide +kernel)
theorem j12097 (r : Rules) (d : Data r) : r.good 156945 163419 8171 17882 55749 :=
  r.join (j12096 r d) (j12049 r d) 156945 163419 (by decide +kernel)
theorem j12098 (r : Rules) (d : Data r) : r.good 158134 162373 2503 17882 87647 :=
  r.join (j12094 r d) (j12097 r d) 158134 162373 (by decide +kernel)
theorem j12099 (r : Rules) (d : Data r) : r.good 142793 163255 17891 22962 29314 :=
  r.join (g2048_2304_7_9 r d) (g2304_2560_6_7 r d) 142793 163255 (by decide +kernel)
theorem j12100 (r : Rules) (d : Data r) : r.good 153498 179122 22963 28184 29979 :=
  r.join (g2560_2816_6_7 r d) (g2816_3072_5_6 r d) 153498 179122 (by decide +kernel)
theorem j12101 (r : Rules) (d : Data r) : r.good 153498 163255 17891 28184 59293 :=
  r.join (j12099 r d) (j12100 r d) 153498 163255 (by decide +kernel)
theorem j12102 (r : Rules) (d : Data r) : r.good 155564 167464 33493 38892 31007 :=
  r.join (g3584_3840_4_4 r d) (g3840_4096_4_4 r d) 155564 167464 (by decide +kernel)
theorem j12103 (r : Rules) (d : Data r) : r.good 155564 167464 28201 38892 61545 :=
  r.join (j12054 r d) (j12102 r d) 155564 167464 (by decide +kernel)
theorem j12104 (r : Rules) (d : Data r) : r.good 155564 163255 17891 38892 120838 :=
  r.join (j12101 r d) (j12103 r d) 155564 163255 (by decide +kernel)
theorem j12105 (r : Rules) (d : Data r) : r.good 158134 162373 2503 38892 208485 :=
  r.join (j12098 r d) (j12104 r d) 158134 162373 (by decide +kernel)
theorem j12106 (r : Rules) (d : Data r) : r.good 158019 199507 49877 55502 32120 :=
  r.join (g5120_5376_3_3 r d) (g5376_5632_2_3 r d) 158019 199507 (by decide +kernel)
theorem j12107 (r : Rules) (d : Data r) : r.good 158019 166532 49877 60962 64535 :=
  r.join (j12106 r d) (j11484 r d) 158019 166532 (by decide +kernel)
theorem j12108 (r : Rules) (d : Data r) : r.good 158019 166483 38903 60962 127746 :=
  r.join (j12059 r d) (j12107 r d) 158019 166483 (by decide +kernel)
theorem j12109 (r : Rules) (d : Data r) : r.good 156406 217442 72481 78204 33179 :=
  r.join (g7168_7424_2_2 r d) (g7424_7680_2_2 r d) 156406 217442 (by decide +kernel)
theorem j12110 (r : Rules) (d : Data r) : r.good 84047 234686 78229 84048 33397 :=
  r.join (g7680_7936_1_2 r d) (g7936_8192_1_2 r d) 84047 234686 (by decide +kernel)
theorem j12111 (r : Rules) (d : Data r) : r.good 156406 217442 72481 84048 66576 :=
  r.join (j12109 r d) (j12110 r d) 156406 217442 (by decide +kernel)
theorem j12112 (r : Rules) (d : Data r) : r.good 156406 183002 61001 84048 132214 :=
  r.join (j11935 r d) (j12111 r d) 156406 183002 (by decide +kernel)
theorem j12113 (r : Rules) (d : Data r) : r.good 158019 166483 38903 84048 259960 :=
  r.join (j12108 r d) (j12112 r d) 158019 166483 (by decide +kernel)
theorem j12114 (r : Rules) (d : Data r) : r.good 158134 162373 2503 84048 468445 :=
  r.join (j12105 r d) (j12113 r d) 158134 162373 (by decide +kernel)
theorem j12115 (r : Rules) (d : Data r) : r.good 155719 299461 149731 155720 35267 :=
  r.join (g13824_14080_1_1 r d) (g14080_14336_1_1 r d) 155719 299461 (by decide +kernel)
theorem j12116 (r : Rules) (d : Data r) : r.good 155719 287257 143629 155720 70416 :=
  r.join (j12019 r d) (j12115 r d) 155719 287257 (by decide +kernel)
theorem j12117 (r : Rules) (d : Data r) : r.good 155719 263121 131561 155720 140330 :=
  r.join (j11904 r d) (j12116 r d) 155719 263121 (by decide +kernel)
theorem j12118 (r : Rules) (d : Data r) : r.good 158393 263121 131561 158394 155174 :=
  r.join (j12117 r d) (g14336_14551_1_1 r d) 158393 263121 (by decide +kernel)
theorem j12119 (r : Rules) (d : Data r) : r.good 158393 168105 84053 158394 428845 :=
  r.join (j11687 r d) (j12118 r d) 158393 168105 (by decide +kernel)
theorem j12120 (r : Rules) (d : Data r) : r.good 158393 162373 2503 158394 897290 :=
  r.join (j12114 r d) (j12119 r d) 158393 162373 (by decide +kernel)
theorem block315 (r : Rules) (d : Data r) : r.cover 158405 162304 :=
  r.finish (j12120 r d) 158405 162304 56 (by decide +kernel)
theorem j12121 (r : Rules) (d : Data r) : r.good 162191 167516 2659 2802 1003 :=
  r.join (g383_400_59_62 r d) (g400_407_57_60 r d) 162191 167516 (by decide +kernel)
theorem j12122 (r : Rules) (d : Data r) : r.good 160435 166838 2861 3024 828 :=
  r.join (g414_421_55_58 r d) (g421_433_53_56 r d) 160435 166838 (by decide +kernel)
theorem j12123 (r : Rules) (d : Data r) : r.good 160435 166838 2803 3024 1149 :=
  r.join (g407_414_56_59 r d) (j12122 r d) 160435 166838 (by decide +kernel)
theorem j12124 (r : Rules) (d : Data r) : r.good 162191 166838 2659 3024 2152 :=
  r.join (j12121 r d) (j12123 r d) 162191 166838 (by decide +kernel)
theorem j12125 (r : Rules) (d : Data r) : r.good 160150 166867 3121 3324 1072 :=
  r.join (g443_452_50_53 r d) (g452_467_48_51 r d) 160150 166867 (by decide +kernel)
theorem j12126 (r : Rules) (d : Data r) : r.good 161782 166449 3329 3674 2118 :=
  r.join (g467_490_46_49 r d) (g490_512_44_47 r d) 161782 166449 (by decide +kernel)
theorem j12127 (r : Rules) (d : Data r) : r.good 161782 166449 3121 3674 3190 :=
  r.join (j12125 r d) (j12126 r d) 161782 166449 (by decide +kernel)
theorem j12128 (r : Rules) (d : Data r) : r.good 162188 166449 3037 3674 3653 :=
  r.join (g433_443_52_54 r d) (j12127 r d) 162188 166449 (by decide +kernel)
theorem j12129 (r : Rules) (d : Data r) : r.good 162191 166449 2659 3674 5805 :=
  r.join (j12124 r d) (j12128 r d) 162191 166449 (by decide +kernel)
theorem j12130 (r : Rules) (d : Data r) : r.good 162191 166449 2579 3674 6213 :=
  r.join (g374_383_61_64 r d) (j12129 r d) 162191 166449 (by decide +kernel)
theorem j12131 (r : Rules) (d : Data r) : r.good 162040 168123 3677 4052 2097 :=
  r.join (g512_528_42_45 r d) (g528_558_40_43 r d) 162040 168123 (by decide +kernel)
theorem j12132 (r : Rules) (d : Data r) : r.good 162298 166336 4057 4484 2411 :=
  r.join (g558_585_38_40 r d) (g585_608_36_38 r d) 162298 166336 (by decide +kernel)
theorem j12133 (r : Rules) (d : Data r) : r.good 162298 166336 3677 4484 4508 :=
  r.join (j12131 r d) (j12132 r d) 162298 166336 (by decide +kernel)
theorem j12134 (r : Rules) (d : Data r) : r.good 158961 166240 4493 5082 3373 :=
  r.join (g608_648_33_36 r d) (g648_678_31_34 r d) 158961 166240 (by decide +kernel)
theorem j12135 (r : Rules) (d : Data r) : r.good 158891 167870 5087 5852 4370 :=
  r.join (g678_723_29_32 r d) (g723_768_27_30 r d) 158891 167870 (by decide +kernel)
theorem j12136 (r : Rules) (d : Data r) : r.good 158961 166240 4493 5852 7743 :=
  r.join (j12134 r d) (j12135 r d) 158961 166240 (by decide +kernel)
theorem j12137 (r : Rules) (d : Data r) : r.good 162298 166240 3677 5852 12251 :=
  r.join (j12133 r d) (j12136 r d) 162298 166240 (by decide +kernel)
theorem j12138 (r : Rules) (d : Data r) : r.good 160226 166321 6397 8168 9799 :=
  r.join (g832_928_22_25 r d) (g928_1024_19_22 r d) 160226 166321 (by decide +kernel)
theorem j12139 (r : Rules) (d : Data r) : r.good 160226 166321 5857 8168 12969 :=
  r.join (g768_832_25_28 r d) (j12138 r d) 160226 166321 (by decide +kernel)
theorem j12140 (r : Rules) (d : Data r) : r.good 162298 166240 3677 8168 25220 :=
  r.join (j12137 r d) (j12139 r d) 162298 166240 (by decide +kernel)
theorem j12141 (r : Rules) (d : Data r) : r.good 162298 166240 2579 8168 31433 :=
  r.join (j12130 r d) (j12140 r d) 162298 166240 (by decide +kernel)
theorem j12142 (r : Rules) (d : Data r) : r.good 158423 167813 8171 10464 13497 :=
  r.join (g1024_1152_17_20 r d) (g1152_1280_15_17 r d) 158423 167813 (by decide +kernel)
theorem j12143 (r : Rules) (d : Data r) : r.good 158423 167631 8171 12912 27280 :=
  r.join (j12142 r d) (g1280_1536_12_15 r d) 158423 167631 (by decide +kernel)
theorem j12144 (r : Rules) (d : Data r) : r.good 160929 167920 12917 17882 28469 :=
  r.join (g1536_1792_10_12 r d) (g1792_2048_9_10 r d) 160929 167920 (by decide +kernel)
theorem j12145 (r : Rules) (d : Data r) : r.good 160929 167631 8171 17882 55749 :=
  r.join (j12143 r d) (j12144 r d) 160929 167631 (by decide +kernel)
theorem j12146 (r : Rules) (d : Data r) : r.good 162298 166240 2579 17882 87182 :=
  r.join (j12141 r d) (j12145 r d) 162298 166240 (by decide +kernel)
theorem j12147 (r : Rules) (d : Data r) : r.good 160727 178909 17891 22962 29314 :=
  r.join (g2048_2304_7_9 r d) (g2304_2560_7_8 r d) 160727 178909 (by decide +kernel)
theorem j12148 (r : Rules) (d : Data r) : r.good 160727 178909 17891 28184 59293 :=
  r.join (j12147 r d) (j12100 r d) 160727 178909 (by decide +kernel)
theorem j12149 (r : Rules) (d : Data r) : r.good 160727 167464 17891 38892 120838 :=
  r.join (j12148 r d) (j12103 r d) 160727 167464 (by decide +kernel)
theorem j12150 (r : Rules) (d : Data r) : r.good 162298 166240 2579 38892 208020 :=
  r.join (j12146 r d) (j12149 r d) 162298 166240 (by decide +kernel)
theorem j12151 (r : Rules) (d : Data r) : r.good 162154 234686 78229 84048 33397 :=
  r.join (g7680_7936_2_2 r d) (g7936_8192_1_2 r d) 162154 234686 (by decide +kernel)
theorem j12152 (r : Rules) (d : Data r) : r.good 162154 217442 72481 84048 66576 :=
  r.join (j12109 r d) (j12151 r d) 162154 217442 (by decide +kernel)
theorem j12153 (r : Rules) (d : Data r) : r.good 162154 183002 61001 84048 132214 :=
  r.join (j11935 r d) (j12152 r d) 162154 183002 (by decide +kernel)
theorem j12154 (r : Rules) (d : Data r) : r.good 162154 166483 38903 84048 259960 :=
  r.join (j12108 r d) (j12153 r d) 162154 166483 (by decide +kernel)
theorem j12155 (r : Rules) (d : Data r) : r.good 162298 166240 2579 84048 467980 :=
  r.join (j12150 r d) (j12154 r d) 162298 166240 (by decide +kernel)
theorem j12156 (r : Rules) (d : Data r) : r.good 161971 311445 155723 161972 35383 :=
  r.join (g14336_14592_1_1 r d) (g14592_14848_1_1 r d) 161971 311445 (by decide +kernel)
theorem j12157 (r : Rules) (d : Data r) : r.good 162293 311445 155723 162294 37044 :=
  r.join (j12156 r d) (g14848_14872_1_1 r d) 162293 311445 (by decide +kernel)
theorem j12158 (r : Rules) (d : Data r) : r.good 162293 263121 131561 162294 177374 :=
  r.join (j12117 r d) (j12157 r d) 162293 263121 (by decide +kernel)
theorem j12159 (r : Rules) (d : Data r) : r.good 162293 168105 84053 162294 451045 :=
  r.join (j11687 r d) (j12158 r d) 162293 168105 (by decide +kernel)
theorem j12160 (r : Rules) (d : Data r) : r.good 162298 166240 2579 162294 919025 :=
  r.join (j12155 r d) (j12159 r d) 162298 166240 (by decide +kernel)
theorem block316 (r : Rules) (d : Data r) : r.cover 162305 166205 :=
  r.finish (j12160 r d) 162305 166205 57 (by decide +kernel)
theorem j12161 (r : Rules) (d : Data r) : r.good 165859 170364 2621 2790 1048 :=
  r.join (g379_396_61_64 r d) (g396_404_59_62 r d) 165859 170364 (by decide +kernel)
theorem j12162 (r : Rules) (d : Data r) : r.good 165129 170250 2791 3002 1195 :=
  r.join (g404_418_57_60 r d) (g418_430_55_58 r d) 165129 170250 (by decide +kernel)
theorem j12163 (r : Rules) (d : Data r) : r.good 165859 170250 2621 3002 2243 :=
  r.join (j12161 r d) (j12162 r d) 165859 170250 (by decide +kernel)
theorem j12164 (r : Rules) (d : Data r) : r.good 166107 170994 3109 3362 1399 :=
  r.join (g441_459_51_54 r d) (g459_473_49_52 r d) 166107 170994 (by decide +kernel)
theorem j12165 (r : Rules) (d : Data r) : r.good 166051 171920 3371 3674 1837 :=
  r.join (g473_493_47_50 r d) (g493_512_45_48 r d) 166051 171920 (by decide +kernel)
theorem j12166 (r : Rules) (d : Data r) : r.good 166107 170994 3109 3674 3236 :=
  r.join (j12164 r d) (j12165 r d) 166107 170994 (by decide +kernel)
theorem j12167 (r : Rules) (d : Data r) : r.good 166107 170994 3011 3674 3699 :=
  r.join (g430_441_53_56 r d) (j12166 r d) 166107 170994 (by decide +kernel)
theorem j12168 (r : Rules) (d : Data r) : r.good 166107 170250 2621 3674 5942 :=
  r.join (j12163 r d) (j12167 r d) 166107 170250 (by decide +kernel)
theorem j12169 (r : Rules) (d : Data r) : r.good 166091 171944 3677 4052 2097 :=
  r.join (g512_528_43_46 r d) (g528_558_41_44 r d) 166091 171944 (by decide +kernel)
theorem j12170 (r : Rules) (d : Data r) : r.good 165871 170393 4057 4484 2363 :=
  r.join (g558_585_38_41 r d) (g585_608_37_39 r d) 165871 170393 (by decide +kernel)
theorem j12171 (r : Rules) (d : Data r) : r.good 166091 170393 3677 4484 4460 :=
  r.join (j12169 r d) (j12170 r d) 166091 170393 (by decide +kernel)
theorem j12172 (r : Rules) (d : Data r) : r.good 163778 170733 4493 5082 3373 :=
  r.join (g608_648_34_37 r d) (g648_678_32_35 r d) 163778 170733 (by decide +kernel)
theorem j12173 (r : Rules) (d : Data r) : r.good 164370 172957 5087 5852 4470 :=
  r.join (g678_723_30_33 r d) (g723_768_28_31 r d) 164370 172957 (by decide +kernel)
theorem j12174 (r : Rules) (d : Data r) : r.good 164370 170733 4493 5852 7843 :=
  r.join (j12172 r d) (j12173 r d) 164370 170733 (by decide +kernel)
theorem j12175 (r : Rules) (d : Data r) : r.good 166091 170393 3677 5852 12303 :=
  r.join (j12171 r d) (j12174 r d) 166091 170393 (by decide +kernel)
theorem j12176 (r : Rules) (d : Data r) : r.good 166114 172718 5857 6842 5607 :=
  r.join (g768_832_26_29 r d) (g832_880_24_26 r d) 166114 172718 (by decide +kernel)
theorem j12177 (r : Rules) (d : Data r) : r.good 165506 171424 6857 8168 7412 :=
  r.join (g880_952_22_24 r d) (g952_1024_20_22 r d) 165506 171424 (by decide +kernel)
theorem j12178 (r : Rules) (d : Data r) : r.good 166114 171424 5857 8168 13019 :=
  r.join (j12176 r d) (j12177 r d) 166114 171424 (by decide +kernel)
theorem j12179 (r : Rules) (d : Data r) : r.good 166114 170393 3677 8168 25322 :=
  r.join (j12175 r d) (j12178 r d) 166114 170393 (by decide +kernel)
theorem j12180 (r : Rules) (d : Data r) : r.good 166114 170250 2621 8168 31264 :=
  r.join (j12168 r d) (j12179 r d) 166114 170250 (by decide +kernel)
theorem j12181 (r : Rules) (d : Data r) : r.good 158423 171590 8171 10464 13497 :=
  r.join (g1024_1152_17_20 r d) (g1152_1280_15_18 r d) 158423 171590 (by decide +kernel)
theorem j12182 (r : Rules) (d : Data r) : r.good 164402 176654 10477 12912 13783 :=
  r.join (g1280_1408_14_16 r d) (g1408_1536_12_14 r d) 164402 176654 (by decide +kernel)
theorem j12183 (r : Rules) (d : Data r) : r.good 164402 171590 8171 12912 27280 :=
  r.join (j12181 r d) (j12182 r d) 164402 171590 (by decide +kernel)
theorem j12184 (r : Rules) (d : Data r) : r.good 160929 180837 12917 17882 28469 :=
  r.join (g1536_1792_10_13 r d) (g1792_2048_9_11 r d) 160929 180837 (by decide +kernel)
theorem j12185 (r : Rules) (d : Data r) : r.good 164402 171590 8171 17882 55749 :=
  r.join (j12183 r d) (j12184 r d) 164402 171590 (by decide +kernel)
theorem j12186 (r : Rules) (d : Data r) : r.good 166114 170250 2621 17882 87013 :=
  r.join (j12180 r d) (j12185 r d) 166114 170250 (by decide +kernel)
theorem j12187 (r : Rules) (d : Data r) : r.good 163192 178909 17891 22962 29314 :=
  r.join (g2048_2304_8_9 r d) (g2304_2560_7_8 r d) 163192 178909 (by decide +kernel)
theorem j12188 (r : Rules) (d : Data r) : r.good 163192 178909 17891 28184 59293 :=
  r.join (j12187 r d) (j12100 r d) 163192 178909 (by decide +kernel)
theorem j12189 (r : Rules) (d : Data r) : r.good 154345 185225 28201 33488 30538 :=
  r.join (g3072_3328_5_6 r d) (g3328_3584_4_5 r d) 154345 185225 (by decide +kernel)
theorem j12190 (r : Rules) (d : Data r) : r.good 155564 180954 33493 38892 31007 :=
  r.join (g3584_3840_4_5 r d) (g3840_4096_4_4 r d) 155564 180954 (by decide +kernel)
theorem j12191 (r : Rules) (d : Data r) : r.good 155564 180954 28201 38892 61545 :=
  r.join (j12189 r d) (j12190 r d) 155564 180954 (by decide +kernel)
theorem j12192 (r : Rules) (d : Data r) : r.good 163192 178909 17891 38892 120838 :=
  r.join (j12188 r d) (j12191 r d) 163192 178909 (by decide +kernel)
theorem j12193 (r : Rules) (d : Data r) : r.good 166114 170250 2621 38892 207851 :=
  r.join (j12186 r d) (j12192 r d) 166114 170250 (by decide +kernel)
theorem j12194 (r : Rules) (d : Data r) : r.good 132819 194514 38903 44274 31421 :=
  r.join (g4096_4352_3_4 r d) (g4352_4608_3_4 r d) 132819 194514 (by decide +kernel)
theorem j12195 (r : Rules) (d : Data r) : r.good 149613 177115 38903 49872 63211 :=
  r.join (j12194 r d) (j12011 r d) 149613 177115 (by decide +kernel)
theorem j12196 (r : Rules) (d : Data r) : r.good 121922 174506 55511 60962 32415 :=
  r.join (g5632_5888_2_3 r d) (g5888_6144_2_2 r d) 121922 174506 (by decide +kernel)
theorem j12197 (r : Rules) (d : Data r) : r.good 158019 174506 49877 60962 64535 :=
  r.join (j12106 r d) (j12196 r d) 158019 174506 (by decide +kernel)
theorem j12198 (r : Rules) (d : Data r) : r.good 158019 174506 38903 60962 127746 :=
  r.join (j12195 r d) (j12197 r d) 158019 174506 (by decide +kernel)
theorem j12199 (r : Rules) (d : Data r) : r.good 162154 174506 38903 84048 259960 :=
  r.join (j12198 r d) (j12153 r d) 162154 174506 (by decide +kernel)
theorem j12200 (r : Rules) (d : Data r) : r.good 166114 170250 2621 84048 467811 :=
  r.join (j12193 r d) (j12199 r d) 166114 170250 (by decide +kernel)
theorem j12201 (r : Rules) (d : Data r) : r.good 89909 173985 84053 89910 33603 :=
  r.join (g8192_8448_1_2 r d) (g8448_8704_1_1 r d) 89909 173985 (by decide +kernel)
theorem j12202 (r : Rules) (d : Data r) : r.good 95617 173985 84053 95618 67397 :=
  r.join (j12201 r d) (j10959 r d) 95617 173985 (by decide +kernel)
theorem j12203 (r : Rules) (d : Data r) : r.good 107609 173985 84053 107610 135519 :=
  r.join (j12202 r d) (j11186 r d) 107609 173985 (by decide +kernel)
theorem j12204 (r : Rules) (d : Data r) : r.good 131543 173985 84053 131544 273671 :=
  r.join (j12203 r d) (j11686 r d) 131543 173985 (by decide +kernel)
theorem j12205 (r : Rules) (d : Data r) : r.good 166189 323953 161977 166190 23421 :=
  r.join (g14848_15104_1_1 r d) (g15104_15186_1_1 r d) 166189 323953 (by decide +kernel)
theorem j12206 (r : Rules) (d : Data r) : r.good 166189 311445 155723 166190 58804 :=
  r.join (j12156 r d) (j12205 r d) 166189 311445 (by decide +kernel)
theorem j12207 (r : Rules) (d : Data r) : r.good 166189 263121 131561 166190 199134 :=
  r.join (j12117 r d) (j12206 r d) 166189 263121 (by decide +kernel)
theorem j12208 (r : Rules) (d : Data r) : r.good 166189 173985 84053 166190 472805 :=
  r.join (j12204 r d) (j12207 r d) 166189 173985 (by decide +kernel)
theorem j12209 (r : Rules) (d : Data r) : r.good 166189 170250 2621 166190 940616 :=
  r.join (j12200 r d) (j12208 r d) 166189 170250 (by decide +kernel)
theorem block317 (r : Rules) (d : Data r) : r.cover 166206 170105 :=
  r.finish (j12209 r d) 166206 170105 57 (by decide +kernel)
theorem j12210 (r : Rules) (d : Data r) : r.good 169980 174394 2683 2834 1050 :=
  r.join (g387_403_61_64 r d) (g403_410_60_62 r d) 169980 174394 (by decide +kernel)
theorem j12211 (r : Rules) (d : Data r) : r.good 167523 175893 2837 2940 597 :=
  r.join (g410_417_58_61 r d) (g417_423_57_60 r d) 167523 175893 (by decide +kernel)
theorem j12212 (r : Rules) (d : Data r) : r.good 169398 174226 2953 3138 971 :=
  r.join (g423_435_55_58 r d) (g435_445_54_57 r d) 169398 174226 (by decide +kernel)
theorem j12213 (r : Rules) (d : Data r) : r.good 169398 174226 2837 3138 1568 :=
  r.join (j12211 r d) (j12212 r d) 169398 174226 (by decide +kernel)
theorem j12214 (r : Rules) (d : Data r) : r.good 169980 174226 2683 3138 2618 :=
  r.join (j12210 r d) (j12213 r d) 169980 174226 (by decide +kernel)
theorem j12215 (r : Rules) (d : Data r) : r.good 169881 177127 3163 3332 1072 :=
  r.join (g445_454_52_55 r d) (g454_469_51_54 r d) 169881 177127 (by decide +kernel)
theorem j12216 (r : Rules) (d : Data r) : r.good 168958 174292 3449 3674 1509 :=
  r.join (g480_496_47_50 r d) (g496_512_46_48 r d) 168958 174292 (by decide +kernel)
theorem j12217 (r : Rules) (d : Data r) : r.good 168958 174292 3343 3674 2024 :=
  r.join (g469_480_49_52 r d) (j12216 r d) 168958 174292 (by decide +kernel)
theorem j12218 (r : Rules) (d : Data r) : r.good 169881 174292 3163 3674 3096 :=
  r.join (j12215 r d) (j12217 r d) 169881 174292 (by decide +kernel)
theorem j12219 (r : Rules) (d : Data r) : r.good 169980 174226 2683 3674 5714 :=
  r.join (j12214 r d) (j12218 r d) 169980 174226 (by decide +kernel)
theorem j12220 (r : Rules) (d : Data r) : r.good 168689 175765 3677 3924 1331 :=
  r.join (g512_528_44_47 r d) (g528_543_43_45 r d) 168689 175765 (by decide +kernel)
theorem j12221 (r : Rules) (d : Data r) : r.good 168689 175765 3677 4052 2048 :=
  r.join (j12220 r d) (g543_558_41_44 r d) 168689 175765 (by decide +kernel)
theorem j12222 (r : Rules) (d : Data r) : r.good 166569 174450 4057 4484 2363 :=
  r.join (g558_585_39_42 r d) (g585_608_37_40 r d) 166569 174450 (by decide +kernel)
theorem j12223 (r : Rules) (d : Data r) : r.good 168689 174450 3677 4484 4411 :=
  r.join (j12221 r d) (j12222 r d) 168689 174450 (by decide +kernel)
theorem j12224 (r : Rules) (d : Data r) : r.good 168595 175226 4493 5082 3373 :=
  r.join (g608_648_35_38 r d) (g648_678_33_36 r d) 168595 175226 (by decide +kernel)
theorem j12225 (r : Rules) (d : Data r) : r.good 169849 175455 5087 5852 4470 :=
  r.join (g678_723_31_34 r d) (g723_768_29_31 r d) 169849 175455 (by decide +kernel)
theorem j12226 (r : Rules) (d : Data r) : r.good 169849 175226 4493 5852 7843 :=
  r.join (j12224 r d) (j12225 r d) 169849 175226 (by decide +kernel)
theorem j12227 (r : Rules) (d : Data r) : r.good 169849 174450 3677 5852 12254 :=
  r.join (j12223 r d) (j12226 r d) 169849 174450 (by decide +kernel)
theorem j12228 (r : Rules) (d : Data r) : r.good 166114 175709 5857 6842 5607 :=
  r.join (g768_832_26_29 r d) (g832_880_24_27 r d) 166114 175709 (by decide +kernel)
theorem j12229 (r : Rules) (d : Data r) : r.good 165506 178281 6857 8168 7412 :=
  r.join (g880_952_22_25 r d) (g952_1024_20_23 r d) 165506 178281 (by decide +kernel)
theorem j12230 (r : Rules) (d : Data r) : r.good 166114 175709 5857 8168 13019 :=
  r.join (j12228 r d) (j12229 r d) 166114 175709 (by decide +kernel)
theorem j12231 (r : Rules) (d : Data r) : r.good 169849 174450 3677 8168 25273 :=
  r.join (j12227 r d) (j12230 r d) 169849 174450 (by decide +kernel)
theorem j12232 (r : Rules) (d : Data r) : r.good 169980 174226 2683 8168 30987 :=
  r.join (j12219 r d) (j12231 r d) 169980 174226 (by decide +kernel)
theorem j12233 (r : Rules) (d : Data r) : r.good 167742 177136 8171 10464 13497 :=
  r.join (g1024_1152_18_21 r d) (g1152_1280_16_18 r d) 167742 177136 (by decide +kernel)
theorem j12234 (r : Rules) (d : Data r) : r.good 167843 177136 8171 12912 27280 :=
  r.join (j12233 r d) (g1280_1536_13_16 r d) 167843 177136 (by decide +kernel)
theorem j12235 (r : Rules) (d : Data r) : r.good 168839 180837 12917 17882 28469 :=
  r.join (g1536_1792_11_13 r d) (g1792_2048_9_11 r d) 168839 180837 (by decide +kernel)
theorem j12236 (r : Rules) (d : Data r) : r.good 168839 177136 8171 17882 55749 :=
  r.join (j12234 r d) (j12235 r d) 168839 177136 (by decide +kernel)
theorem j12237 (r : Rules) (d : Data r) : r.good 169980 174226 2683 17882 86736 :=
  r.join (j12232 r d) (j12236 r d) 169980 174226 (by decide +kernel)
theorem j12238 (r : Rules) (d : Data r) : r.good 169098 179122 22963 28184 29979 :=
  r.join (g2560_2816_6_7 r d) (g2816_3072_6_6 r d) 169098 179122 (by decide +kernel)
theorem j12239 (r : Rules) (d : Data r) : r.good 169098 178909 17891 28184 59293 :=
  r.join (j12187 r d) (j12238 r d) 169098 178909 (by decide +kernel)
theorem j12240 (r : Rules) (d : Data r) : r.good 167435 185225 28201 33488 30538 :=
  r.join (g3072_3328_5_6 r d) (g3328_3584_5_5 r d) 167435 185225 (by decide +kernel)
theorem j12241 (r : Rules) (d : Data r) : r.good 167435 180954 28201 38892 61545 :=
  r.join (j12240 r d) (j12190 r d) 167435 180954 (by decide +kernel)
theorem j12242 (r : Rules) (d : Data r) : r.good 169098 178909 17891 38892 120838 :=
  r.join (j12239 r d) (j12241 r d) 169098 178909 (by decide +kernel)
theorem j12243 (r : Rules) (d : Data r) : r.good 169980 174226 2683 38892 207574 :=
  r.join (j12237 r d) (j12242 r d) 169980 174226 (by decide +kernel)
theorem j12244 (r : Rules) (d : Data r) : r.good 166468 194514 38903 44274 31421 :=
  r.join (g4096_4352_4_4 r d) (g4352_4608_3_4 r d) 166468 194514 (by decide +kernel)
theorem j12245 (r : Rules) (d : Data r) : r.good 166468 177115 38903 49872 63211 :=
  r.join (j12244 r d) (j12011 r d) 166468 177115 (by decide +kernel)
theorem j12246 (r : Rules) (d : Data r) : r.good 166503 199507 49877 55502 32120 :=
  r.join (g5120_5376_3_3 r d) (g5376_5632_3_3 r d) 166503 199507 (by decide +kernel)
theorem j12247 (r : Rules) (d : Data r) : r.good 166503 174506 49877 60962 64535 :=
  r.join (j12246 r d) (j12196 r d) 166503 174506 (by decide +kernel)
theorem j12248 (r : Rules) (d : Data r) : r.good 166503 174506 38903 60962 127746 :=
  r.join (j12245 r d) (j12247 r d) 166503 174506 (by decide +kernel)
theorem j12249 (r : Rules) (d : Data r) : r.good 168094 234686 78229 84048 33397 :=
  r.join (g7680_7936_2_2 r d) (g7936_8192_2_2 r d) 168094 234686 (by decide +kernel)
theorem j12250 (r : Rules) (d : Data r) : r.good 168094 217442 72481 84048 66576 :=
  r.join (j12109 r d) (j12249 r d) 168094 217442 (by decide +kernel)
theorem j12251 (r : Rules) (d : Data r) : r.good 168094 183002 61001 84048 132214 :=
  r.join (j11935 r d) (j12250 r d) 168094 183002 (by decide +kernel)
theorem j12252 (r : Rules) (d : Data r) : r.good 168094 174506 38903 84048 259960 :=
  r.join (j12248 r d) (j12251 r d) 168094 174506 (by decide +kernel)
theorem j12253 (r : Rules) (d : Data r) : r.good 169980 174226 2683 84048 467534 :=
  r.join (j12243 r d) (j12252 r d) 169980 174226 (by decide +kernel)
theorem j12254 (r : Rules) (d : Data r) : r.good 89909 252158 84053 89910 33603 :=
  r.join (g8192_8448_1_2 r d) (g8448_8704_1_2 r d) 89909 252158 (by decide +kernel)
theorem j12255 (r : Rules) (d : Data r) : r.good 95617 179833 84053 95618 67397 :=
  r.join (j12254 r d) (j10959 r d) 95617 179833 (by decide +kernel)
theorem j12256 (r : Rules) (d : Data r) : r.good 107609 179833 84053 107610 135519 :=
  r.join (j12255 r d) (j11186 r d) 107609 179833 (by decide +kernel)
theorem j12257 (r : Rules) (d : Data r) : r.good 131543 179833 84053 131544 273671 :=
  r.join (j12256 r d) (j11686 r d) 131543 179833 (by decide +kernel)
theorem j12258 (r : Rules) (d : Data r) : r.good 168293 323953 161977 168294 35498 :=
  r.join (g14848_15104_1_1 r d) (g15104_15360_1_1 r d) 168293 323953 (by decide +kernel)
theorem j12259 (r : Rules) (d : Data r) : r.good 168293 311445 155723 168294 70881 :=
  r.join (j12156 r d) (j12258 r d) 168293 311445 (by decide +kernel)
theorem j12260 (r : Rules) (d : Data r) : r.good 170101 311445 155723 170102 80954 :=
  r.join (j12259 r d) (g15360_15505_1_1 r d) 170101 311445 (by decide +kernel)
theorem j12261 (r : Rules) (d : Data r) : r.good 170101 263121 131561 170102 221284 :=
  r.join (j12117 r d) (j12260 r d) 170101 263121 (by decide +kernel)
theorem j12262 (r : Rules) (d : Data r) : r.good 170101 179833 84053 170102 494955 :=
  r.join (j12257 r d) (j12261 r d) 170101 179833 (by decide +kernel)
theorem j12263 (r : Rules) (d : Data r) : r.good 170101 174226 2683 170102 962489 :=
  r.join (j12253 r d) (j12262 r d) 170101 174226 (by decide +kernel)
theorem block318 (r : Rules) (d : Data r) : r.cover 170106 174005 :=
  r.finish (j12263 r d) 170106 174005 57 (by decide +kernel)
theorem j12264 (r : Rules) (d : Data r) : r.good 172083 177936 2917 3110 1016 :=
  r.join (g420_432_57_60 r d) (g432_442_55_58 r d) 172083 177936 (by decide +kernel)
theorem j12265 (r : Rules) (d : Data r) : r.good 172083 177936 2857 3110 1337 :=
  r.join (g413_420_59_62 r d) (j12264 r d) 172083 177936 (by decide +kernel)
theorem j12266 (r : Rules) (d : Data r) : r.good 173911 177936 2741 3110 2023 :=
  r.join (g398_413_61_64 r d) (j12265 r d) 173911 177936 (by decide +kernel)
theorem j12267 (r : Rules) (d : Data r) : r.good 172796 179367 3119 3324 1071 :=
  r.join (g442_451_54_57 r d) (g451_467_52_55 r d) 172796 179367 (by decide +kernel)
theorem j12268 (r : Rules) (d : Data r) : r.good 173803 178515 3433 3674 1556 :=
  r.join (g479_496_49_51 r d) (g496_512_47_50 r d) 173803 178515 (by decide +kernel)
theorem j12269 (r : Rules) (d : Data r) : r.good 173803 178515 3329 3674 2118 :=
  r.join (g467_479_50_53 r d) (j12268 r d) 173803 178515 (by decide +kernel)
theorem j12270 (r : Rules) (d : Data r) : r.good 173803 178515 3119 3674 3189 :=
  r.join (j12267 r d) (j12269 r d) 173803 178515 (by decide +kernel)
theorem j12271 (r : Rules) (d : Data r) : r.good 173911 177936 2741 3674 5212 :=
  r.join (j12266 r d) (j12270 r d) 173911 177936 (by decide +kernel)
theorem j12272 (r : Rules) (d : Data r) : r.good 172612 179586 3677 3924 1331 :=
  r.join (g512_528_45_48 r d) (g528_543_44_46 r d) 172612 179586 (by decide +kernel)
theorem j12273 (r : Rules) (d : Data r) : r.good 172612 179586 3677 4052 2000 :=
  r.join (j12272 r d) (g543_558_42_45 r d) 172612 179586 (by decide +kernel)
theorem j12274 (r : Rules) (d : Data r) : r.good 170840 178507 4057 4484 2314 :=
  r.join (g558_585_40_43 r d) (g585_608_38_41 r d) 170840 178507 (by decide +kernel)
theorem j12275 (r : Rules) (d : Data r) : r.good 172612 178507 3677 4484 4314 :=
  r.join (j12273 r d) (j12274 r d) 172612 178507 (by decide +kernel)
theorem j12276 (r : Rules) (d : Data r) : r.good 173412 178746 4493 5082 3324 :=
  r.join (g608_648_36_39 r d) (g648_678_34_36 r d) 173412 178746 (by decide +kernel)
theorem j12277 (r : Rules) (d : Data r) : r.good 169849 178044 5087 5852 4420 :=
  r.join (g678_723_31_34 r d) (g723_768_29_32 r d) 169849 178044 (by decide +kernel)
theorem j12278 (r : Rules) (d : Data r) : r.good 173412 178044 4493 5852 7744 :=
  r.join (j12276 r d) (j12277 r d) 173412 178044 (by decide +kernel)
theorem j12279 (r : Rules) (d : Data r) : r.good 173412 178044 3677 5852 12058 :=
  r.join (j12275 r d) (j12278 r d) 173412 178044 (by decide +kernel)
theorem j12280 (r : Rules) (d : Data r) : r.good 172503 179115 5857 6842 5607 :=
  r.join (g768_832_27_30 r d) (g832_880_25_27 r d) 172503 179115 (by decide +kernel)
theorem j12281 (r : Rules) (d : Data r) : r.good 173029 178281 6857 8168 7412 :=
  r.join (g880_952_23_25 r d) (g952_1024_21_23 r d) 173029 178281 (by decide +kernel)
end PiIntegral.Bulk

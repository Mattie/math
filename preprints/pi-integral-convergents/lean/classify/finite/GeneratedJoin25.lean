module

public import classify.finite.GeneratedJoin24

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j14615 (r : Rules) (d : Data r) : r.good 560113 568164 8741 560114 3163370 :=
  r.join (j14608 r d) (j14614 r d) 560113 568164 (by decide +kernel)
theorem block386 (r : Rules) (d : Data r) : r.cover 560115 567914 :=
  r.finish (j14615 r d) 560115 567914 62 (by decide +kernel)
theorem j14616 (r : Rules) (d : Data r) : r.good 12911 575964 8861 12912 21124 :=
  r.join (g1102_1280_1_64 r d) (g1280_1536_1_64 r d) 12911 575964 (by decide +kernel)
theorem j14617 (r : Rules) (d : Data r) : r.good 17881 575964 8861 17882 47592 :=
  r.join (j14616 r d) (j13420 r d) 17881 575964 (by decide +kernel)
theorem j14618 (r : Rules) (d : Data r) : r.good 38891 575964 8861 38892 163912 :=
  r.join (j14617 r d) (j13429 r d) 38891 575964 (by decide +kernel)
theorem j14619 (r : Rules) (d : Data r) : r.good 84047 575964 8861 84048 420145 :=
  r.join (j14618 r d) (j13445 r d) 84047 575964 (by decide +kernel)
theorem j14620 (r : Rules) (d : Data r) : r.good 180511 575964 8861 180512 974942 :=
  r.join (j14619 r d) (j13477 r d) 180511 575964 (by decide +kernel)
theorem j14621 (r : Rules) (d : Data r) : r.good 386117 575964 8861 386118 2159309 :=
  r.join (j14620 r d) (j14370 r d) 386117 575964 (by decide +kernel)
theorem j14622 (r : Rules) (d : Data r) : r.good 566971 4480855 560107 566972 39125 :=
  r.join (g46080_46336_1_7 r d) (g46336_46592_1_7 r d) 566971 4480855 (by decide +kernel)
theorem j14623 (r : Rules) (d : Data r) : r.good 567899 4480855 560107 567900 44247 :=
  r.join (j14622 r d) (g46592_46659_1_7 r d) 567899 4480855 (by decide +kernel)
theorem j14624 (r : Rules) (d : Data r) : r.good 567899 4372183 546523 567900 122387 :=
  r.join (j14611 r d) (j14623 r d) 567899 4372183 (by decide +kernel)
theorem j14625 (r : Rules) (d : Data r) : r.good 567899 4020727 492629 567900 433442 :=
  r.join (j14598 r d) (j14624 r d) 567899 4020727 (by decide +kernel)
theorem j14626 (r : Rules) (d : Data r) : r.good 567899 4009166 386119 567900 1047527 :=
  r.join (j14515 r d) (j14625 r d) 567899 4009166 (by decide +kernel)
theorem j14627 (r : Rules) (d : Data r) : r.good 567899 575964 8861 567900 3206836 :=
  r.join (j14621 r d) (j14626 r d) 567899 575964 (by decide +kernel)
theorem block387 (r : Rules) (d : Data r) : r.cover 567915 575715 :=
  r.finish (j14627 r d) 567915 575715 62 (by decide +kernel)
theorem j14628 (r : Rules) (d : Data r) : r.good 12911 584934 8999 12912 20495 :=
  r.join (g1115_1280_1_64 r d) (g1280_1536_1_64 r d) 12911 584934 (by decide +kernel)
theorem j14629 (r : Rules) (d : Data r) : r.good 17881 584934 8999 17882 46963 :=
  r.join (j14628 r d) (j13420 r d) 17881 584934 (by decide +kernel)
theorem j14630 (r : Rules) (d : Data r) : r.good 38891 584934 8999 38892 163283 :=
  r.join (j14629 r d) (j13429 r d) 38891 584934 (by decide +kernel)
theorem j14631 (r : Rules) (d : Data r) : r.good 84047 584934 8999 84048 419516 :=
  r.join (j14630 r d) (j13445 r d) 84047 584934 (by decide +kernel)
theorem j14632 (r : Rules) (d : Data r) : r.good 180511 584934 8999 180512 974313 :=
  r.join (j14631 r d) (j13477 r d) 180511 584934 (by decide +kernel)
theorem j14633 (r : Rules) (d : Data r) : r.good 386117 584934 8999 386118 2158680 :=
  r.join (j14632 r d) (j14370 r d) 386117 584934 (by decide +kernel)
theorem j14634 (r : Rules) (d : Data r) : r.good 573647 4535815 566977 573648 39160 :=
  r.join (g46592_46848_1_7 r d) (g46848_47104_1_7 r d) 573647 4535815 (by decide +kernel)
theorem j14635 (r : Rules) (d : Data r) : r.good 573647 4480855 560107 573648 78285 :=
  r.join (j14622 r d) (j14634 r d) 573647 4480855 (by decide +kernel)
theorem j14636 (r : Rules) (d : Data r) : r.good 573647 4372183 546523 573648 156425 :=
  r.join (j14611 r d) (j14635 r d) 573647 4372183 (by decide +kernel)
theorem j14637 (r : Rules) (d : Data r) : r.good 575711 4015710 546523 575712 168210 :=
  r.join (j14636 r d) (g47104_47258_1_6 r d) 575711 4015710 (by decide +kernel)
theorem j14638 (r : Rules) (d : Data r) : r.good 575711 4015710 492629 575712 479265 :=
  r.join (j14598 r d) (j14637 r d) 575711 4015710 (by decide +kernel)
theorem j14639 (r : Rules) (d : Data r) : r.good 575711 4009166 386119 575712 1093350 :=
  r.join (j14515 r d) (j14638 r d) 575711 4009166 (by decide +kernel)
theorem j14640 (r : Rules) (d : Data r) : r.good 575711 584934 8999 575712 3252030 :=
  r.join (j14633 r d) (j14639 r d) 575711 584934 (by decide +kernel)
theorem block388 (r : Rules) (d : Data r) : r.cover 575716 583515 :=
  r.finish (j14640 r d) 575716 583515 62 (by decide +kernel)
theorem j14641 (r : Rules) (d : Data r) : r.good 579317 599192 9221 9750 3170 :=
  r.join (g1141_1176_61_64 r d) (g1176_1202_59_62 r d) 579317 599192 (by decide +kernel)
theorem j14642 (r : Rules) (d : Data r) : r.good 581001 602448 9929 10464 2982 :=
  r.join (g1222_1251_57_60 r d) (g1251_1280_55_58 r d) 581001 602448 (by decide +kernel)
theorem j14643 (r : Rules) (d : Data r) : r.good 581001 602448 9767 10464 4043 :=
  r.join (g1202_1222_58_61 r d) (j14642 r d) 581001 602448 (by decide +kernel)
theorem j14644 (r : Rules) (d : Data r) : r.good 581001 599192 9221 10464 7213 :=
  r.join (j14641 r d) (j14643 r d) 581001 599192 (by decide +kernel)
theorem j14645 (r : Rules) (d : Data r) : r.good 582174 604183 10477 11070 3160 :=
  r.join (g1280_1312_54_57 r d) (g1312_1340_52_55 r d) 582174 604183 (by decide +kernel)
theorem j14646 (r : Rules) (d : Data r) : r.good 576249 599482 11071 11744 3664 :=
  r.join (g1340_1365_51_54 r d) (g1365_1408_49_52 r d) 576249 599482 (by decide +kernel)
theorem j14647 (r : Rules) (d : Data r) : r.good 582174 599482 10477 11744 6824 :=
  r.join (j14645 r d) (j14646 r d) 582174 599482 (by decide +kernel)
theorem j14648 (r : Rules) (d : Data r) : r.good 580995 600626 11777 12912 6848 :=
  r.join (g1408_1472_47_50 r d) (g1472_1536_45_48 r d) 580995 600626 (by decide +kernel)
theorem j14649 (r : Rules) (d : Data r) : r.good 582174 599482 10477 12912 13672 :=
  r.join (j14647 r d) (j14648 r d) 582174 599482 (by decide +kernel)
theorem j14650 (r : Rules) (d : Data r) : r.good 582174 599192 9221 12912 20885 :=
  r.join (j14644 r d) (j14649 r d) 582174 599192 (by decide +kernel)
theorem j14651 (r : Rules) (d : Data r) : r.good 581059 607098 12917 13964 6143 :=
  r.join (g1536_1600_43_46 r d) (g1600_1648_41_44 r d) 581059 607098 (by decide +kernel)
theorem j14652 (r : Rules) (d : Data r) : r.good 583262 600580 13967 15350 7917 :=
  r.join (g1648_1720_39_42 r d) (g1720_1792_38_40 r d) 583262 600580 (by decide +kernel)
theorem j14653 (r : Rules) (d : Data r) : r.good 583262 600580 12917 15350 14060 :=
  r.join (j14651 r d) (j14652 r d) 583262 600580 (by decide +kernel)
theorem j14654 (r : Rules) (d : Data r) : r.good 575654 605605 15937 17882 10617 :=
  r.join (g1856_1952_34_37 r d) (g1952_2048_32_35 r d) 575654 605605 (by decide +kernel)
theorem j14655 (r : Rules) (d : Data r) : r.good 575654 605605 15359 17882 14183 :=
  r.join (g1792_1856_36_39 r d) (j14654 r d) 575654 605605 (by decide +kernel)
theorem j14656 (r : Rules) (d : Data r) : r.good 583262 600580 12917 17882 28243 :=
  r.join (j14653 r d) (j14655 r d) 583262 600580 (by decide +kernel)
theorem j14657 (r : Rules) (d : Data r) : r.good 583262 599192 9221 17882 49128 :=
  r.join (j14650 r d) (j14656 r d) 583262 599192 (by decide +kernel)
theorem j14658 (r : Rules) (d : Data r) : r.good 576210 608293 17891 20400 14507 :=
  r.join (g2048_2176_30_33 r d) (g2176_2304_28_31 r d) 576210 608293 (by decide +kernel)
theorem j14659 (r : Rules) (d : Data r) : r.good 574025 607123 20407 22962 14748 :=
  r.join (g2304_2432_26_29 r d) (g2432_2560_25_27 r d) 574025 607123 (by decide +kernel)
theorem j14660 (r : Rules) (d : Data r) : r.good 576210 607123 17891 22962 29255 :=
  r.join (j14658 r d) (j14659 r d) 576210 607123 (by decide +kernel)
theorem j14661 (r : Rules) (d : Data r) : r.good 579624 604224 22963 25584 14912 :=
  r.join (g2560_2688_24_26 r d) (g2688_2816_22_24 r d) 579624 604224 (by decide +kernel)
theorem j14662 (r : Rules) (d : Data r) : r.good 579624 604224 22963 28184 29978 :=
  r.join (j14661 r d) (g2816_3072_20_23 r d) 579624 604224 (by decide +kernel)
theorem j14663 (r : Rules) (d : Data r) : r.good 579624 604224 17891 28184 59233 :=
  r.join (j14660 r d) (j14662 r d) 579624 604224 (by decide +kernel)
theorem j14664 (r : Rules) (d : Data r) : r.good 569279 617419 28201 33488 30538 :=
  r.join (g3072_3328_18_21 r d) (g3328_3584_17_19 r d) 569279 617419 (by decide +kernel)
theorem j14665 (r : Rules) (d : Data r) : r.good 583365 602873 33493 38892 31007 :=
  r.join (g3584_3840_16_17 r d) (g3840_4096_15_16 r d) 583365 602873 (by decide +kernel)
theorem j14666 (r : Rules) (d : Data r) : r.good 583365 602873 28201 38892 61545 :=
  r.join (j14664 r d) (j14665 r d) 583365 602873 (by decide +kernel)
theorem j14667 (r : Rules) (d : Data r) : r.good 583365 602873 17891 38892 120778 :=
  r.join (j14663 r d) (j14666 r d) 583365 602873 (by decide +kernel)
theorem j14668 (r : Rules) (d : Data r) : r.good 583365 599192 9221 38892 169906 :=
  r.join (j14657 r d) (j14667 r d) 583365 599192 (by decide +kernel)
theorem j14669 (r : Rules) (d : Data r) : r.good 582638 622447 38903 44274 31421 :=
  r.join (g4096_4352_14_15 r d) (g4352_4608_13_14 r d) 582638 622447 (by decide +kernel)
theorem j14670 (r : Rules) (d : Data r) : r.good 565764 612936 44279 49872 31790 :=
  r.join (g4608_4864_12_13 r d) (g4864_5120_11_12 r d) 565764 612936 (by decide +kernel)
theorem j14671 (r : Rules) (d : Data r) : r.good 582638 612936 38903 49872 63211 :=
  r.join (j14669 r d) (j14670 r d) 582638 612936 (by decide +kernel)
theorem j14672 (r : Rules) (d : Data r) : r.good 579403 632291 49877 55502 32120 :=
  r.join (g5120_5376_11_12 r d) (g5376_5632_10_11 r d) 579403 632291 (by decide +kernel)
theorem j14673 (r : Rules) (d : Data r) : r.good 581530 610620 55511 60962 32415 :=
  r.join (g5632_5888_10_10 r d) (g5888_6144_9_10 r d) 581530 610620 (by decide +kernel)
theorem j14674 (r : Rules) (d : Data r) : r.good 581530 610620 49877 60962 64535 :=
  r.join (j14672 r d) (j14673 r d) 581530 610620 (by decide +kernel)
theorem j14675 (r : Rules) (d : Data r) : r.good 582638 610620 38903 60962 127746 :=
  r.join (j14671 r d) (j14674 r d) 582638 610620 (by decide +kernel)
theorem j14676 (r : Rules) (d : Data r) : r.good 574407 610009 61001 66798 32692 :=
  r.join (g6144_6400_9_9 r d) (g6400_6656_8_9 r d) 574407 610009 (by decide +kernel)
theorem j14677 (r : Rules) (d : Data r) : r.good 579752 601280 66809 72470 32946 :=
  r.join (g6656_6912_8_8 r d) (g6912_7168_8_8 r d) 579752 601280 (by decide +kernel)
theorem j14678 (r : Rules) (d : Data r) : r.good 579752 601280 61001 72470 65638 :=
  r.join (j14676 r d) (j14677 r d) 579752 601280 (by decide +kernel)
theorem j14679 (r : Rules) (d : Data r) : r.good 547421 602935 72481 78204 33179 :=
  r.join (g7168_7424_7_8 r d) (g7424_7680_7_7 r d) 547421 602935 (by decide +kernel)
theorem j14680 (r : Rules) (d : Data r) : r.good 567539 625831 78229 84048 33397 :=
  r.join (g7680_7936_7_7 r d) (g7936_8192_6_7 r d) 567539 625831 (by decide +kernel)
theorem j14681 (r : Rules) (d : Data r) : r.good 567539 602935 72481 84048 66576 :=
  r.join (j14679 r d) (j14680 r d) 567539 602935 (by decide +kernel)
theorem j14682 (r : Rules) (d : Data r) : r.good 579752 601280 61001 84048 132214 :=
  r.join (j14678 r d) (j14681 r d) 579752 601280 (by decide +kernel)
theorem j14683 (r : Rules) (d : Data r) : r.good 582638 601280 38903 84048 259960 :=
  r.join (j14675 r d) (j14682 r d) 582638 601280 (by decide +kernel)
theorem j14684 (r : Rules) (d : Data r) : r.good 583365 599192 9221 84048 429866 :=
  r.join (j14668 r d) (j14683 r d) 583365 599192 (by decide +kernel)
theorem j14685 (r : Rules) (d : Data r) : r.good 539454 608950 84053 89910 33603 :=
  r.join (g8192_8448_6_7 r d) (g8448_8704_6_6 r d) 539454 608950 (by decide +kernel)
theorem j14686 (r : Rules) (d : Data r) : r.good 573702 629418 89917 95618 33794 :=
  r.join (g8704_8960_6_6 r d) (g8960_9216_6_6 r d) 573702 629418 (by decide +kernel)
theorem j14687 (r : Rules) (d : Data r) : r.good 573702 608950 84053 95618 67397 :=
  r.join (j14685 r d) (j14686 r d) 573702 608950 (by decide +kernel)
theorem j14688 (r : Rules) (d : Data r) : r.good 507905 669346 95621 101582 33975 :=
  r.join (g9216_9472_5_6 r d) (g9472_9728_5_6 r d) 507905 669346 (by decide +kernel)
theorem j14689 (r : Rules) (d : Data r) : r.good 538045 609593 101599 107610 34147 :=
  r.join (g9728_9984_5_5 r d) (g9984_10240_5_5 r d) 538045 609593 (by decide +kernel)
theorem j14690 (r : Rules) (d : Data r) : r.good 538045 609593 95621 107610 68122 :=
  r.join (j14688 r d) (j14689 r d) 538045 609593 (by decide +kernel)
theorem j14691 (r : Rules) (d : Data r) : r.good 573702 608950 84053 107610 135519 :=
  r.join (j14687 r d) (j14690 r d) 573702 608950 (by decide +kernel)
theorem j14692 (r : Rules) (d : Data r) : r.good 567685 645725 107621 113538 34312 :=
  r.join (g10240_10496_5_5 r d) (g10496_10752_5_5 r d) 567685 645725 (by decide +kernel)
theorem j14693 (r : Rules) (d : Data r) : r.good 582695 681233 113539 119634 34468 :=
  r.join (g10752_11008_5_5 r d) (g11008_11264_4_5 r d) 582695 681233 (by decide +kernel)
theorem j14694 (r : Rules) (d : Data r) : r.good 582695 645725 107621 119634 68780 :=
  r.join (j14692 r d) (j14693 r d) 582695 645725 (by decide +kernel)
theorem j14695 (r : Rules) (d : Data r) : r.good 502028 612484 119653 125508 34616 :=
  r.join (g11264_11520_4_5 r d) (g11520_11776_4_4 r d) 502028 612484 (by decide +kernel)
theorem j14696 (r : Rules) (d : Data r) : r.good 526172 627544 125509 131544 34756 :=
  r.join (g11776_12032_4_4 r d) (g12032_12288_4_4 r d) 526172 627544 (by decide +kernel)
theorem j14697 (r : Rules) (d : Data r) : r.good 526172 612484 119653 131544 69372 :=
  r.join (j14695 r d) (j14696 r d) 526172 612484 (by decide +kernel)
theorem j14698 (r : Rules) (d : Data r) : r.good 582695 612484 107621 131544 138152 :=
  r.join (j14694 r d) (j14697 r d) 582695 612484 (by decide +kernel)
theorem j14699 (r : Rules) (d : Data r) : r.good 582695 608950 84053 131544 273671 :=
  r.join (j14691 r d) (j14698 r d) 582695 608950 (by decide +kernel)
theorem j14700 (r : Rules) (d : Data r) : r.good 549932 657804 131561 137484 34893 :=
  r.join (g12288_12544_4_4 r d) (g12544_12800_4_4 r d) 549932 657804 (by decide +kernel)
theorem j14701 (r : Rules) (d : Data r) : r.good 574468 687454 137491 143618 35021 :=
  r.join (g12800_13056_4_4 r d) (g13056_13312_4_4 r d) 574468 687454 (by decide +kernel)
theorem j14702 (r : Rules) (d : Data r) : r.good 574468 657804 131561 143618 69914 :=
  r.join (j14700 r d) (j14701 r d) 574468 657804 (by decide +kernel)
theorem j14703 (r : Rules) (d : Data r) : r.good 449187 718144 143629 149730 35149 :=
  r.join (g13312_13568_3_4 r d) (g13568_13824_3_4 r d) 449187 718144 (by decide +kernel)
theorem j14704 (r : Rules) (d : Data r) : r.good 467157 610723 149731 155720 35267 :=
  r.join (g13824_14080_3_4 r d) (g14080_14336_3_3 r d) 467157 610723 (by decide +kernel)
theorem j14705 (r : Rules) (d : Data r) : r.good 467157 610723 143629 155720 70416 :=
  r.join (j14703 r d) (j14704 r d) 467157 610723 (by decide +kernel)
theorem j14706 (r : Rules) (d : Data r) : r.good 574468 610723 131561 155720 140330 :=
  r.join (j14702 r d) (j14705 r d) 574468 610723 (by decide +kernel)
theorem j14707 (r : Rules) (d : Data r) : r.good 485913 622891 155723 161972 35383 :=
  r.join (g14336_14592_3_3 r d) (g14592_14848_3_3 r d) 485913 622891 (by decide +kernel)
theorem j14708 (r : Rules) (d : Data r) : r.good 504879 647907 161977 168294 35498 :=
  r.join (g14848_15104_3_3 r d) (g15104_15360_3_3 r d) 504879 647907 (by decide +kernel)
theorem j14709 (r : Rules) (d : Data r) : r.good 504879 622891 155723 168294 70881 :=
  r.join (j14707 r d) (j14708 r d) 504879 622891 (by decide +kernel)
theorem j14710 (r : Rules) (d : Data r) : r.good 523401 673291 168323 174468 35608 :=
  r.join (g15360_15616_3_3 r d) (g15616_15872_3_3 r d) 523401 673291 (by decide +kernel)
theorem j14711 (r : Rules) (d : Data r) : r.good 541533 697875 174469 180512 35712 :=
  r.join (g15872_16128_3_3 r d) (g16128_16384_3_3 r d) 541533 697875 (by decide +kernel)
theorem j14712 (r : Rules) (d : Data r) : r.good 541533 673291 168323 180512 71320 :=
  r.join (j14710 r d) (j14711 r d) 541533 673291 (by decide +kernel)
theorem j14713 (r : Rules) (d : Data r) : r.good 541533 622891 155723 180512 142201 :=
  r.join (j14709 r d) (j14712 r d) 541533 622891 (by decide +kernel)
theorem j14714 (r : Rules) (d : Data r) : r.good 574468 610723 131561 180512 282531 :=
  r.join (j14706 r d) (j14713 r d) 574468 610723 (by decide +kernel)
theorem j14715 (r : Rules) (d : Data r) : r.good 582695 608950 84053 180512 556202 :=
  r.join (j14699 r d) (j14714 r d) 582695 608950 (by decide +kernel)
theorem j14716 (r : Rules) (d : Data r) : r.good 583365 599192 9221 180512 986068 :=
  r.join (j14684 r d) (j14715 r d) 583365 599192 (by decide +kernel)
theorem j14717 (r : Rules) (d : Data r) : r.good 560181 722131 180533 186728 35813 :=
  r.join (g16384_16640_3_3 r d) (g16640_16896_3_3 r d) 560181 722131 (by decide +kernel)
theorem j14718 (r : Rules) (d : Data r) : r.good 578793 746931 186733 192932 35910 :=
  r.join (g16896_17152_3_3 r d) (g17152_17408_3_3 r d) 578793 746931 (by decide +kernel)
theorem j14719 (r : Rules) (d : Data r) : r.good 578793 722131 180533 192932 71723 :=
  r.join (j14717 r d) (j14718 r d) 578793 722131 (by decide +kernel)
theorem j14720 (r : Rules) (d : Data r) : r.good 398422 771795 192949 199212 36005 :=
  r.join (g17408_17664_2_3 r d) (g17664_17920_2_3 r d) 398422 771795 (by decide +kernel)
theorem j14721 (r : Rules) (d : Data r) : r.good 411118 607160 199247 205560 36099 :=
  r.join (g17920_18176_2_3 r d) (g18176_18432_2_2 r d) 411118 607160 (by decide +kernel)
theorem j14722 (r : Rules) (d : Data r) : r.good 411118 607160 192949 205560 72104 :=
  r.join (j14720 r d) (j14721 r d) 411118 607160 (by decide +kernel)
theorem j14723 (r : Rules) (d : Data r) : r.good 578793 607160 180533 205560 143827 :=
  r.join (j14719 r d) (j14722 r d) 578793 607160 (by decide +kernel)
theorem j14724 (r : Rules) (d : Data r) : r.good 423286 616766 205589 211644 36189 :=
  r.join (g18432_18688_2_2 r d) (g18688_18944_2_2 r d) 423286 616766 (by decide +kernel)
theorem j14725 (r : Rules) (d : Data r) : r.good 436286 634970 211657 218144 36276 :=
  r.join (g18944_19200_2_2 r d) (g19200_19456_2_2 r d) 436286 634970 (by decide +kernel)
theorem j14726 (r : Rules) (d : Data r) : r.good 436286 616766 205589 218144 72465 :=
  r.join (j14724 r d) (j14725 r d) 436286 616766 (by decide +kernel)
theorem j14727 (r : Rules) (d : Data r) : r.good 448702 654446 218149 224352 36361 :=
  r.join (g19456_19712_2_2 r d) (g19712_19968_2_2 r d) 448702 654446 (by decide +kernel)
theorem j14728 (r : Rules) (d : Data r) : r.good 460942 673076 224359 230472 36444 :=
  r.join (g19968_20224_2_2 r d) (g20224_20480_2_2 r d) 460942 673076 (by decide +kernel)
theorem j14729 (r : Rules) (d : Data r) : r.good 460942 654446 218149 230472 72805 :=
  r.join (j14727 r d) (j14728 r d) 460942 654446 (by decide +kernel)
theorem j14730 (r : Rules) (d : Data r) : r.good 460942 616766 205589 230472 145270 :=
  r.join (j14726 r d) (j14729 r d) 460942 616766 (by decide +kernel)
theorem j14731 (r : Rules) (d : Data r) : r.good 578793 607160 180533 230472 289097 :=
  r.join (j14723 r d) (j14730 r d) 578793 607160 (by decide +kernel)
theorem j14732 (r : Rules) (d : Data r) : r.good 474286 691436 230479 237144 36525 :=
  r.join (g20480_20736_2_2 r d) (g20736_20992_2_2 r d) 474286 691436 (by decide +kernel)
theorem j14733 (r : Rules) (d : Data r) : r.good 486958 711452 237151 243480 36606 :=
  r.join (g20992_21248_2_2 r d) (g21248_21504_2_2 r d) 486958 711452 (by decide +kernel)
theorem j14734 (r : Rules) (d : Data r) : r.good 486958 691436 230479 243480 73131 :=
  r.join (j14732 r d) (j14733 r d) 486958 691436 (by decide +kernel)
theorem j14735 (r : Rules) (d : Data r) : r.good 499318 730460 243487 249660 36682 :=
  r.join (g21504_21760_2_2 r d) (g21760_22016_2_2 r d) 499318 730460 (by decide +kernel)
theorem j14736 (r : Rules) (d : Data r) : r.good 512066 749012 249671 256034 36757 :=
  r.join (g22016_22272_2_2 r d) (g22272_22528_2_2 r d) 512066 749012 (by decide +kernel)
theorem j14737 (r : Rules) (d : Data r) : r.good 512066 730460 243487 256034 73439 :=
  r.join (j14735 r d) (j14736 r d) 512066 730460 (by decide +kernel)
theorem j14738 (r : Rules) (d : Data r) : r.good 512066 691436 230479 256034 146570 :=
  r.join (j14734 r d) (j14737 r d) 512066 691436 (by decide +kernel)
theorem j14739 (r : Rules) (d : Data r) : r.good 525298 768146 256049 262650 36831 :=
  r.join (g22528_22784_2_2 r d) (g22784_23040_2_2 r d) 525298 768146 (by decide +kernel)
theorem j14740 (r : Rules) (d : Data r) : r.good 537794 787952 262651 268898 36904 :=
  r.join (g23040_23296_2_2 r d) (g23296_23552_2_2 r d) 537794 787952 (by decide +kernel)
theorem j14741 (r : Rules) (d : Data r) : r.good 537794 768146 256049 268898 73735 :=
  r.join (j14739 r d) (j14740 r d) 537794 768146 (by decide +kernel)
theorem j14742 (r : Rules) (d : Data r) : r.good 550678 806726 268909 275340 36973 :=
  r.join (g23552_23808_2_2 r d) (g23808_24064_2_2 r d) 550678 806726 (by decide +kernel)
theorem j14743 (r : Rules) (d : Data r) : r.good 563438 826070 275357 281720 37042 :=
  r.join (g24064_24320_2_2 r d) (g24320_24576_2_2 r d) 563438 826070 (by decide +kernel)
theorem j14744 (r : Rules) (d : Data r) : r.good 563438 806726 268909 281720 74015 :=
  r.join (j14742 r d) (j14743 r d) 563438 806726 (by decide +kernel)
theorem j14745 (r : Rules) (d : Data r) : r.good 563438 768146 256049 281720 147750 :=
  r.join (j14741 r d) (j14744 r d) 563438 768146 (by decide +kernel)
theorem j14746 (r : Rules) (d : Data r) : r.good 563438 691436 230479 281720 294320 :=
  r.join (j14738 r d) (j14745 r d) 563438 691436 (by decide +kernel)
theorem j14747 (r : Rules) (d : Data r) : r.good 578793 607160 180533 281720 583417 :=
  r.join (j14731 r d) (j14746 r d) 578793 607160 (by decide +kernel)
theorem j14748 (r : Rules) (d : Data r) : r.good 576722 845210 281737 288362 37109 :=
  r.join (g24576_24832_2_2 r d) (g24832_25088_2_2 r d) 576722 845210 (by decide +kernel)
theorem j14749 (r : Rules) (d : Data r) : r.good 582886 865148 288383 294822 37177 :=
  r.join (g25088_25344_2_2 r d) (g25344_25600_1_2 r d) 582886 865148 (by decide +kernel)
theorem j14750 (r : Rules) (d : Data r) : r.good 582886 845210 281737 294822 74286 :=
  r.join (j14748 r d) (j14749 r d) 582886 845210 (by decide +kernel)
theorem j14751 (r : Rules) (d : Data r) : r.good 301403 884486 294829 301404 37243 :=
  r.join (g25600_25856_1_2 r d) (g25856_26112_1_2 r d) 301403 884486 (by decide +kernel)
theorem j14752 (r : Rules) (d : Data r) : r.good 307651 602817 294829 307652 74549 :=
  r.join (j14751 r d) (j13688 r d) 307651 602817 (by decide +kernel)
theorem j14753 (r : Rules) (d : Data r) : r.good 582886 602817 281737 307652 148835 :=
  r.join (j14750 r d) (j14752 r d) 582886 602817 (by decide +kernel)
theorem j14754 (r : Rules) (d : Data r) : r.good 582886 602817 281737 333428 298662 :=
  r.join (j14753 r d) (j13885 r d) 582886 602817 (by decide +kernel)
theorem j14755 (r : Rules) (d : Data r) : r.good 582886 602817 281737 386118 601021 :=
  r.join (j14754 r d) (j14334 r d) 582886 602817 (by decide +kernel)
theorem j14756 (r : Rules) (d : Data r) : r.good 582886 602817 180533 386118 1184438 :=
  r.join (j14747 r d) (j14755 r d) 582886 602817 (by decide +kernel)
theorem j14757 (r : Rules) (d : Data r) : r.good 583365 599192 9221 386118 2170506 :=
  r.join (j14716 r d) (j14756 r d) 583365 599192 (by decide +kernel)
theorem j14758 (r : Rules) (d : Data r) : r.good 392599 772237 386119 392600 38032 :=
  r.join (g32768_33024_1_1 r d) (g33024_33280_1_1 r d) 392599 772237 (by decide +kernel)
theorem j14759 (r : Rules) (d : Data r) : r.good 399151 785221 392611 399152 38081 :=
  r.join (g33280_33536_1_1 r d) (g33536_33792_1_1 r d) 399151 785221 (by decide +kernel)
theorem j14760 (r : Rules) (d : Data r) : r.good 399151 772237 386119 399152 76113 :=
  r.join (j14758 r d) (j14759 r d) 399151 772237 (by decide +kernel)
theorem j14761 (r : Rules) (d : Data r) : r.good 405997 798325 399163 405998 38131 :=
  r.join (g33792_34048_1_1 r d) (g34048_34304_1_1 r d) 405997 798325 (by decide +kernel)
theorem j14762 (r : Rules) (d : Data r) : r.good 412591 812025 406013 412592 38180 :=
  r.join (g34304_34560_1_1 r d) (g34560_34816_1_1 r d) 412591 812025 (by decide +kernel)
theorem j14763 (r : Rules) (d : Data r) : r.good 412591 798325 399163 412592 76311 :=
  r.join (j14761 r d) (j14762 r d) 412591 798325 (by decide +kernel)
theorem j14764 (r : Rules) (d : Data r) : r.good 412591 772237 386119 412592 152424 :=
  r.join (j14760 r d) (j14763 r d) 412591 772237 (by decide +kernel)
theorem j14765 (r : Rules) (d : Data r) : r.good 419201 825205 412603 419202 38227 :=
  r.join (g34816_35072_1_1 r d) (g35072_35328_1_1 r d) 419201 825205 (by decide +kernel)
theorem j14766 (r : Rules) (d : Data r) : r.good 425851 838461 419231 425852 38273 :=
  r.join (g35328_35584_1_1 r d) (g35584_35840_1_1 r d) 425851 838461 (by decide +kernel)
theorem j14767 (r : Rules) (d : Data r) : r.good 425851 825205 412603 425852 76500 :=
  r.join (j14765 r d) (j14766 r d) 425851 825205 (by decide +kernel)
theorem j14768 (r : Rules) (d : Data r) : r.good 432389 851713 425857 432390 38320 :=
  r.join (g35840_36096_1_1 r d) (g36096_36352_1_1 r d) 432389 851713 (by decide +kernel)
theorem j14769 (r : Rules) (d : Data r) : r.good 438983 864781 432391 438984 38363 :=
  r.join (g36352_36608_1_1 r d) (g36608_36864_1_1 r d) 438983 864781 (by decide +kernel)
theorem j14770 (r : Rules) (d : Data r) : r.good 438983 851713 425857 438984 76683 :=
  r.join (j14768 r d) (j14769 r d) 438983 851713 (by decide +kernel)
theorem j14771 (r : Rules) (d : Data r) : r.good 438983 825205 412603 438984 153183 :=
  r.join (j14767 r d) (j14770 r d) 438983 825205 (by decide +kernel)
theorem j14772 (r : Rules) (d : Data r) : r.good 438983 772237 386119 438984 305607 :=
  r.join (j14764 r d) (j14771 r d) 438983 772237 (by decide +kernel)
theorem j14773 (r : Rules) (d : Data r) : r.good 445453 877977 438989 445454 38408 :=
  r.join (g36864_37120_1_1 r d) (g37120_37376_1_1 r d) 445453 877977 (by decide +kernel)
theorem j14774 (r : Rules) (d : Data r) : r.good 452213 890925 445463 452214 38453 :=
  r.join (g37376_37632_1_1 r d) (g37632_37888_1_1 r d) 452213 890925 (by decide +kernel)
theorem j14775 (r : Rules) (d : Data r) : r.good 452213 877977 438989 452214 76861 :=
  r.join (j14773 r d) (j14774 r d) 452213 877977 (by decide +kernel)
theorem j14776 (r : Rules) (d : Data r) : r.good 459127 904453 452227 459128 38497 :=
  r.join (g37888_38144_1_1 r d) (g38144_38400_1_1 r d) 459127 904453 (by decide +kernel)
theorem j14777 (r : Rules) (d : Data r) : r.good 465977 918333 459167 465978 38541 :=
  r.join (g38400_38656_1_1 r d) (g38656_38912_1_1 r d) 465977 918333 (by decide +kernel)
theorem j14778 (r : Rules) (d : Data r) : r.good 465977 904453 452227 465978 77038 :=
  r.join (j14776 r d) (j14777 r d) 465977 904453 (by decide +kernel)
theorem j14779 (r : Rules) (d : Data r) : r.good 465977 877977 438989 465978 153899 :=
  r.join (j14775 r d) (j14778 r d) 465977 877977 (by decide +kernel)
theorem j14780 (r : Rules) (d : Data r) : r.good 472469 931977 465989 472470 38584 :=
  r.join (g38912_39168_1_1 r d) (g39168_39424_1_1 r d) 472469 931977 (by decide +kernel)
theorem j14781 (r : Rules) (d : Data r) : r.good 479029 944953 472477 479030 38624 :=
  r.join (g39424_39680_1_1 r d) (g39680_39936_1_1 r d) 479029 944953 (by decide +kernel)
theorem j14782 (r : Rules) (d : Data r) : r.good 479029 931977 465989 479030 77208 :=
  r.join (j14780 r d) (j14781 r d) 479029 931977 (by decide +kernel)
theorem j14783 (r : Rules) (d : Data r) : r.good 486043 958081 479041 486044 38665 :=
  r.join (g39936_40192_1_1 r d) (g40192_40448_1_1 r d) 486043 958081 (by decide +kernel)
theorem j14784 (r : Rules) (d : Data r) : r.good 492619 972105 486053 492620 38706 :=
  r.join (g40448_40704_1_1 r d) (g40704_40960_1_1 r d) 492619 972105 (by decide +kernel)
theorem j14785 (r : Rules) (d : Data r) : r.good 492619 958081 479041 492620 77371 :=
  r.join (j14783 r d) (j14784 r d) 492619 958081 (by decide +kernel)
theorem j14786 (r : Rules) (d : Data r) : r.good 492619 931977 465989 492620 154579 :=
  r.join (j14782 r d) (j14785 r d) 492619 931977 (by decide +kernel)
theorem j14787 (r : Rules) (d : Data r) : r.good 492619 877977 438989 492620 308478 :=
  r.join (j14779 r d) (j14786 r d) 492619 877977 (by decide +kernel)
theorem j14788 (r : Rules) (d : Data r) : r.good 492619 772237 386119 492620 614085 :=
  r.join (j14772 r d) (j14787 r d) 492619 772237 (by decide +kernel)
theorem j14789 (r : Rules) (d : Data r) : r.good 499159 985257 492629 499160 38746 :=
  r.join (g40960_41216_1_1 r d) (g41216_41472_1_1 r d) 499159 985257 (by decide +kernel)
theorem j14790 (r : Rules) (d : Data r) : r.good 505871 998361 499181 505872 38786 :=
  r.join (g41472_41728_1_1 r d) (g41728_41984_1_1 r d) 505871 998361 (by decide +kernel)
theorem j14791 (r : Rules) (d : Data r) : r.good 505871 985257 492629 505872 77532 :=
  r.join (j14789 r d) (j14790 r d) 505871 985257 (by decide +kernel)
theorem j14792 (r : Rules) (d : Data r) : r.good 512767 1011753 505877 512768 38826 :=
  r.join (g41984_42240_1_1 r d) (g42240_42496_1_1 r d) 512767 1011753 (by decide +kernel)
theorem j14793 (r : Rules) (d : Data r) : r.good 519349 1025557 512779 519350 38864 :=
  r.join (g42496_42752_1_1 r d) (g42752_43008_1_1 r d) 519349 1025557 (by decide +kernel)
theorem j14794 (r : Rules) (d : Data r) : r.good 519349 1011753 505877 519350 77690 :=
  r.join (j14792 r d) (j14793 r d) 519349 1011753 (by decide +kernel)
theorem j14795 (r : Rules) (d : Data r) : r.good 519349 985257 492629 519350 155222 :=
  r.join (j14791 r d) (j14794 r d) 519349 985257 (by decide +kernel)
theorem j14796 (r : Rules) (d : Data r) : r.good 525983 1038705 519353 525984 38902 :=
  r.join (g43008_43264_1_1 r d) (g43264_43520_1_1 r d) 525983 1038705 (by decide +kernel)
theorem j14797 (r : Rules) (d : Data r) : r.good 532739 1052053 526027 532740 38939 :=
  r.join (g43520_43776_1_1 r d) (g43776_44032_1_1 r d) 532739 1052053 (by decide +kernel)
theorem j14798 (r : Rules) (d : Data r) : r.good 532739 1038705 519353 532740 77841 :=
  r.join (j14796 r d) (j14797 r d) 532739 1038705 (by decide +kernel)
theorem j14799 (r : Rules) (d : Data r) : r.good 539621 1065501 532751 539622 38977 :=
  r.join (g44032_44288_1_1 r d) (g44288_44544_1_1 r d) 539621 1065501 (by decide +kernel)
theorem j14800 (r : Rules) (d : Data r) : r.good 546509 1079257 539629 546510 39015 :=
  r.join (g44544_44800_1_1 r d) (g44800_45056_1_1 r d) 546509 1079257 (by decide +kernel)
theorem j14801 (r : Rules) (d : Data r) : r.good 546509 1065501 532751 546510 77992 :=
  r.join (j14799 r d) (j14800 r d) 546509 1065501 (by decide +kernel)
theorem j14802 (r : Rules) (d : Data r) : r.good 546509 1038705 519353 546510 155833 :=
  r.join (j14798 r d) (j14801 r d) 546509 1038705 (by decide +kernel)
theorem j14803 (r : Rules) (d : Data r) : r.good 546509 985257 492629 546510 311055 :=
  r.join (j14795 r d) (j14802 r d) 546509 985257 (by decide +kernel)
theorem j14804 (r : Rules) (d : Data r) : r.good 553249 1093045 546523 553250 39051 :=
  r.join (g45056_45312_1_1 r d) (g45312_45568_1_1 r d) 553249 1093045 (by decide +kernel)
theorem j14805 (r : Rules) (d : Data r) : r.good 560093 1106505 553253 560094 39089 :=
  r.join (g45568_45824_1_1 r d) (g45824_46080_1_1 r d) 560093 1106505 (by decide +kernel)
theorem j14806 (r : Rules) (d : Data r) : r.good 560093 1093045 546523 560094 78140 :=
  r.join (j14804 r d) (j14805 r d) 560093 1093045 (by decide +kernel)
theorem j14807 (r : Rules) (d : Data r) : r.good 566971 1120213 560107 566972 39125 :=
  r.join (g46080_46336_1_1 r d) (g46336_46592_1_1 r d) 566971 1120213 (by decide +kernel)
theorem j14808 (r : Rules) (d : Data r) : r.good 573647 1133953 566977 573648 39160 :=
  r.join (g46592_46848_1_1 r d) (g46848_47104_1_1 r d) 573647 1133953 (by decide +kernel)
theorem j14809 (r : Rules) (d : Data r) : r.good 573647 1120213 560107 573648 78285 :=
  r.join (j14807 r d) (j14808 r d) 573647 1120213 (by decide +kernel)
theorem j14810 (r : Rules) (d : Data r) : r.good 573647 1093045 546523 573648 156425 :=
  r.join (j14806 r d) (j14809 r d) 573647 1093045 (by decide +kernel)
theorem j14811 (r : Rules) (d : Data r) : r.good 580417 1147345 573673 580418 39194 :=
  r.join (g47104_47360_1_1 r d) (g47360_47616_1_1 r d) 580417 1147345 (by decide +kernel)
theorem j14812 (r : Rules) (d : Data r) : r.good 583511 1147345 573673 583512 57425 :=
  r.join (j14811 r d) (g47616_47854_1_1 r d) 583511 1147345 (by decide +kernel)
theorem j14813 (r : Rules) (d : Data r) : r.good 583511 1093045 546523 583512 213850 :=
  r.join (j14810 r d) (j14812 r d) 583511 1093045 (by decide +kernel)
theorem j14814 (r : Rules) (d : Data r) : r.good 583511 985257 492629 583512 524905 :=
  r.join (j14803 r d) (j14813 r d) 583511 985257 (by decide +kernel)
theorem j14815 (r : Rules) (d : Data r) : r.good 583511 772237 386119 583512 1138990 :=
  r.join (j14788 r d) (j14814 r d) 583511 772237 (by decide +kernel)
theorem j14816 (r : Rules) (d : Data r) : r.good 583511 599192 9221 583512 3309496 :=
  r.join (j14757 r d) (j14815 r d) 583511 599192 (by decide +kernel)
theorem block389 (r : Rules) (d : Data r) : r.cover 583516 599115 :=
  r.finish (j14816 r d) 583516 599115 62 (by decide +kernel)
theorem j14817 (r : Rules) (d : Data r) : r.good 593953 622143 9721 10068 1910 :=
  r.join (g1197_1218_60_63 r d) (g1218_1234_59_62 r d) 593953 622143 (by decide +kernel)
theorem j14818 (r : Rules) (d : Data r) : r.good 596391 616019 10069 10464 2451 :=
  r.join (g1234_1257_58_61 r d) (g1257_1280_57_59 r d) 596391 616019 (by decide +kernel)
theorem j14819 (r : Rules) (d : Data r) : r.good 596391 616019 9721 10464 4361 :=
  r.join (j14817 r d) (j14818 r d) 596391 616019 (by decide +kernel)
theorem j14820 (r : Rules) (d : Data r) : r.good 596391 614964 9461 10464 5842 :=
  r.join (g1169_1197_61_64 r d) (j14819 r d) 596391 614964 (by decide +kernel)
theorem j14821 (r : Rules) (d : Data r) : r.good 597726 614972 10477 11070 3160 :=
  r.join (g1280_1312_55_58 r d) (g1312_1340_54_56 r d) 597726 614972 (by decide +kernel)
theorem j14822 (r : Rules) (d : Data r) : r.good 598893 619975 11071 11744 3610 :=
  r.join (g1340_1365_53_55 r d) (g1365_1408_51_54 r d) 598893 619975 (by decide +kernel)
theorem j14823 (r : Rules) (d : Data r) : r.good 598893 614972 10477 11744 6770 :=
  r.join (j14821 r d) (j14822 r d) 598893 614972 (by decide +kernel)
theorem j14824 (r : Rules) (d : Data r) : r.good 598992 624349 12041 12912 5170 :=
  r.join (g1440_1488_48_51 r d) (g1488_1536_46_49 r d) 598992 624349 (by decide +kernel)
theorem j14825 (r : Rules) (d : Data r) : r.good 598992 624180 11777 12912 6902 :=
  r.join (g1408_1440_49_52 r d) (j14824 r d) 598992 624180 (by decide +kernel)
theorem j14826 (r : Rules) (d : Data r) : r.good 598992 614972 10477 12912 13672 :=
  r.join (j14823 r d) (j14825 r d) 598992 614972 (by decide +kernel)
theorem j14827 (r : Rules) (d : Data r) : r.good 598992 614964 9461 12912 19514 :=
  r.join (j14820 r d) (j14826 r d) 598992 614964 (by decide +kernel)
theorem j14828 (r : Rules) (d : Data r) : r.good 594572 620015 12917 13964 6088 :=
  r.join (g1536_1600_44_47 r d) (g1600_1648_42_45 r d) 594572 620015 (by decide +kernel)
theorem j14829 (r : Rules) (d : Data r) : r.good 598611 618726 13967 15350 7861 :=
  r.join (g1648_1684_41_44 r d) (g1684_1792_39_42 r d) 598611 618726 (by decide +kernel)
theorem j14830 (r : Rules) (d : Data r) : r.good 598611 618726 12917 15350 13949 :=
  r.join (j14828 r d) (j14829 r d) 598611 618726 (by decide +kernel)
theorem j14831 (r : Rules) (d : Data r) : r.good 592585 621542 15937 17882 10617 :=
  r.join (g1856_1952_35_38 r d) (g1952_2048_33_36 r d) 592585 621542 (by decide +kernel)
theorem j14832 (r : Rules) (d : Data r) : r.good 592585 621542 15359 17882 14183 :=
  r.join (g1792_1856_37_40 r d) (j14831 r d) 592585 621542 (by decide +kernel)
theorem j14833 (r : Rules) (d : Data r) : r.good 598611 618726 12917 17882 28132 :=
  r.join (j14830 r d) (j14832 r d) 598611 618726 (by decide +kernel)
theorem j14834 (r : Rules) (d : Data r) : r.good 598992 614964 9461 17882 47646 :=
  r.join (j14827 r d) (j14833 r d) 598992 614964 (by decide +kernel)
theorem j14835 (r : Rules) (d : Data r) : r.good 595417 614751 17891 20400 14507 :=
  r.join (g2048_2176_31_34 r d) (g2176_2304_29_31 r d) 595417 614751 (by decide +kernel)
theorem j14836 (r : Rules) (d : Data r) : r.good 596986 628806 20407 22962 14691 :=
  r.join (g2304_2432_27_30 r d) (g2432_2560_26_28 r d) 596986 628806 (by decide +kernel)
theorem j14837 (r : Rules) (d : Data r) : r.good 596986 614751 17891 22962 29198 :=
  r.join (j14835 r d) (j14836 r d) 596986 614751 (by decide +kernel)
theorem j14838 (r : Rules) (d : Data r) : r.good 591843 620000 22963 28184 29979 :=
  r.join (g2560_2816_23_26 r d) (g2816_3072_21_24 r d) 591843 620000 (by decide +kernel)
theorem j14839 (r : Rules) (d : Data r) : r.good 596986 614751 17891 28184 59177 :=
  r.join (j14837 r d) (j14838 r d) 596986 614751 (by decide +kernel)
theorem j14840 (r : Rules) (d : Data r) : r.good 586511 617419 28201 33488 30538 :=
  r.join (g3072_3328_19_21 r d) (g3328_3584_17_19 r d) 586511 617419 (by decide +kernel)
theorem j14841 (r : Rules) (d : Data r) : r.good 583365 615246 33493 38892 30947 :=
  r.join (g3584_3840_16_18 r d) (g3840_4096_15_16 r d) 583365 615246 (by decide +kernel)
theorem j14842 (r : Rules) (d : Data r) : r.good 586511 615246 28201 38892 61485 :=
  r.join (j14840 r d) (j14841 r d) 586511 615246 (by decide +kernel)
theorem j14843 (r : Rules) (d : Data r) : r.good 596986 614751 17891 38892 120662 :=
  r.join (j14839 r d) (j14842 r d) 596986 614751 (by decide +kernel)
theorem j14844 (r : Rules) (d : Data r) : r.good 598992 614751 9461 38892 168308 :=
  r.join (j14834 r d) (j14843 r d) 598992 614751 (by decide +kernel)
theorem j14845 (r : Rules) (d : Data r) : r.good 598452 619905 44279 49872 31790 :=
  r.join (g4608_4864_12_13 r d) (g4864_5120_12_13 r d) 598452 619905 (by decide +kernel)
theorem j14846 (r : Rules) (d : Data r) : r.good 598452 619905 38903 49872 63211 :=
  r.join (j14669 r d) (j14845 r d) 598452 619905 (by decide +kernel)
theorem j14847 (r : Rules) (d : Data r) : r.good 581530 639858 55511 60962 32415 :=
  r.join (g5632_5888_10_11 r d) (g5888_6144_9_10 r d) 581530 639858 (by decide +kernel)
theorem j14848 (r : Rules) (d : Data r) : r.good 581530 632291 49877 60962 64535 :=
  r.join (j14672 r d) (j14847 r d) 581530 632291 (by decide +kernel)
theorem j14849 (r : Rules) (d : Data r) : r.good 598452 619905 38903 60962 127746 :=
  r.join (j14846 r d) (j14848 r d) 598452 619905 (by decide +kernel)
theorem j14850 (r : Rules) (d : Data r) : r.good 574407 638389 61001 66798 32692 :=
  r.join (g6144_6400_9_10 r d) (g6400_6656_8_9 r d) 574407 638389 (by decide +kernel)
theorem j14851 (r : Rules) (d : Data r) : r.good 579752 627650 66809 72470 32946 :=
  r.join (g6656_6912_8_9 r d) (g6912_7168_8_8 r d) 579752 627650 (by decide +kernel)
theorem j14852 (r : Rules) (d : Data r) : r.good 579752 627650 61001 72470 65638 :=
  r.join (j14850 r d) (j14851 r d) 579752 627650 (by decide +kernel)
theorem j14853 (r : Rules) (d : Data r) : r.good 547421 652328 72481 78204 33179 :=
  r.join (g7168_7424_7_8 r d) (g7424_7680_7_8 r d) 547421 652328 (by decide +kernel)
theorem j14854 (r : Rules) (d : Data r) : r.good 588329 625831 78229 84048 33397 :=
  r.join (g7680_7936_7_7 r d) (g7936_8192_7_7 r d) 588329 625831 (by decide +kernel)
theorem j14855 (r : Rules) (d : Data r) : r.good 588329 625831 72481 84048 66576 :=
  r.join (j14853 r d) (j14854 r d) 588329 625831 (by decide +kernel)
theorem j14856 (r : Rules) (d : Data r) : r.good 588329 625831 61001 84048 132214 :=
  r.join (j14852 r d) (j14855 r d) 588329 625831 (by decide +kernel)
theorem j14857 (r : Rules) (d : Data r) : r.good 598452 619905 38903 84048 259960 :=
  r.join (j14849 r d) (j14856 r d) 598452 619905 (by decide +kernel)
theorem j14858 (r : Rules) (d : Data r) : r.good 598992 614751 9461 84048 428268 :=
  r.join (j14844 r d) (j14857 r d) 598992 614751 (by decide +kernel)
theorem j14859 (r : Rules) (d : Data r) : r.good 539454 672423 84053 89910 33603 :=
  r.join (g8192_8448_6_7 r d) (g8448_8704_6_7 r d) 539454 672423 (by decide +kernel)
theorem j14860 (r : Rules) (d : Data r) : r.good 573702 629418 84053 95618 67397 :=
  r.join (j14859 r d) (j14686 r d) 573702 629418 (by decide +kernel)
theorem j14861 (r : Rules) (d : Data r) : r.good 592014 669346 95621 101582 33975 :=
  r.join (g9216_9472_6_6 r d) (g9472_9728_5_6 r d) 592014 669346 (by decide +kernel)
theorem j14862 (r : Rules) (d : Data r) : r.good 538045 627581 101599 107610 34147 :=
  r.join (g9728_9984_5_6 r d) (g9984_10240_5_5 r d) 538045 627581 (by decide +kernel)
theorem j14863 (r : Rules) (d : Data r) : r.good 592014 627581 95621 107610 68122 :=
  r.join (j14861 r d) (j14862 r d) 592014 627581 (by decide +kernel)
theorem j14864 (r : Rules) (d : Data r) : r.good 592014 627581 84053 107610 135519 :=
  r.join (j14860 r d) (j14863 r d) 592014 627581 (by decide +kernel)
theorem j14865 (r : Rules) (d : Data r) : r.good 598165 681233 113539 119634 34468 :=
  r.join (g10752_11008_5_5 r d) (g11008_11264_5_5 r d) 598165 681233 (by decide +kernel)
theorem j14866 (r : Rules) (d : Data r) : r.good 598165 645725 107621 119634 68780 :=
  r.join (j14692 r d) (j14865 r d) 598165 645725 (by decide +kernel)
theorem j14867 (r : Rules) (d : Data r) : r.good 502028 717917 119653 125508 34616 :=
  r.join (g11264_11520_4_5 r d) (g11520_11776_4_5 r d) 502028 717917 (by decide +kernel)
theorem j14868 (r : Rules) (d : Data r) : r.good 526172 627544 119653 131544 69372 :=
  r.join (j14867 r d) (j14696 r d) 526172 627544 (by decide +kernel)
theorem j14869 (r : Rules) (d : Data r) : r.good 598165 627544 107621 131544 138152 :=
  r.join (j14866 r d) (j14868 r d) 598165 627544 (by decide +kernel)
theorem j14870 (r : Rules) (d : Data r) : r.good 598165 627544 84053 131544 273671 :=
  r.join (j14864 r d) (j14869 r d) 598165 627544 (by decide +kernel)
theorem j14871 (r : Rules) (d : Data r) : r.good 598916 718144 143629 149730 35149 :=
  r.join (g13312_13568_4_4 r d) (g13568_13824_4_4 r d) 598916 718144 (by decide +kernel)
theorem j14872 (r : Rules) (d : Data r) : r.good 467157 748654 149731 155720 35267 :=
  r.join (g13824_14080_3_4 r d) (g14080_14336_3_4 r d) 467157 748654 (by decide +kernel)
theorem j14873 (r : Rules) (d : Data r) : r.good 598916 718144 143629 155720 70416 :=
  r.join (j14871 r d) (j14872 r d) 598916 718144 (by decide +kernel)
theorem j14874 (r : Rules) (d : Data r) : r.good 598916 657804 131561 155720 140330 :=
  r.join (j14702 r d) (j14873 r d) 598916 657804 (by decide +kernel)
theorem j14875 (r : Rules) (d : Data r) : r.good 598916 622891 131561 180512 282531 :=
  r.join (j14874 r d) (j14713 r d) 598916 622891 (by decide +kernel)
theorem j14876 (r : Rules) (d : Data r) : r.good 598916 622891 84053 180512 556202 :=
  r.join (j14870 r d) (j14875 r d) 598916 622891 (by decide +kernel)
theorem j14877 (r : Rules) (d : Data r) : r.good 598992 614751 9461 180512 984470 :=
  r.join (j14858 r d) (j14876 r d) 598992 614751 (by decide +kernel)
theorem j14878 (r : Rules) (d : Data r) : r.good 597633 771795 192949 199212 36005 :=
  r.join (g17408_17664_3_3 r d) (g17664_17920_3_3 r d) 597633 771795 (by decide +kernel)
theorem j14879 (r : Rules) (d : Data r) : r.good 411118 796987 199247 205560 36099 :=
  r.join (g17920_18176_2_3 r d) (g18176_18432_2_3 r d) 411118 796987 (by decide +kernel)
theorem j14880 (r : Rules) (d : Data r) : r.good 597633 771795 192949 205560 72104 :=
  r.join (j14878 r d) (j14879 r d) 597633 771795 (by decide +kernel)
theorem j14881 (r : Rules) (d : Data r) : r.good 597633 722131 180533 205560 143827 :=
  r.join (j14719 r d) (j14880 r d) 597633 722131 (by decide +kernel)
theorem j14882 (r : Rules) (d : Data r) : r.good 597633 616766 180533 230472 289097 :=
  r.join (j14881 r d) (j14730 r d) 597633 616766 (by decide +kernel)
theorem j14883 (r : Rules) (d : Data r) : r.good 597633 616766 180533 281720 583417 :=
  r.join (j14882 r d) (j14746 r d) 597633 616766 (by decide +kernel)
theorem j14884 (r : Rules) (d : Data r) : r.good 589642 865148 288383 294822 37177 :=
  r.join (g25088_25344_2_2 r d) (g25344_25600_2_2 r d) 589642 865148 (by decide +kernel)
theorem j14885 (r : Rules) (d : Data r) : r.good 589642 845210 281737 294822 74286 :=
  r.join (j14748 r d) (j14884 r d) 589642 845210 (by decide +kernel)
theorem j14886 (r : Rules) (d : Data r) : r.good 596314 884486 294829 301404 37243 :=
  r.join (g25600_25856_2_2 r d) (g25856_26112_1_2 r d) 596314 884486 (by decide +kernel)
theorem j14887 (r : Rules) (d : Data r) : r.good 307651 904226 301409 307652 37306 :=
  r.join (g26112_26368_1_2 r d) (g26368_26624_1_2 r d) 307651 904226 (by decide +kernel)
theorem j14888 (r : Rules) (d : Data r) : r.good 596314 884486 294829 307652 74549 :=
  r.join (j14886 r d) (j14887 r d) 596314 884486 (by decide +kernel)
theorem j14889 (r : Rules) (d : Data r) : r.good 596314 845210 281737 307652 148835 :=
  r.join (j14885 r d) (j14888 r d) 596314 845210 (by decide +kernel)
theorem j14890 (r : Rules) (d : Data r) : r.good 596314 615337 281737 333428 298662 :=
  r.join (j14889 r d) (j13885 r d) 596314 615337 (by decide +kernel)
theorem j14891 (r : Rules) (d : Data r) : r.good 596314 615337 281737 386118 601021 :=
  r.join (j14890 r d) (j14334 r d) 596314 615337 (by decide +kernel)
theorem j14892 (r : Rules) (d : Data r) : r.good 597633 615337 180533 386118 1184438 :=
  r.join (j14883 r d) (j14891 r d) 597633 615337 (by decide +kernel)
theorem j14893 (r : Rules) (d : Data r) : r.good 598992 614751 9461 386118 2168908 :=
  r.join (j14877 r d) (j14892 r d) 598992 614751 (by decide +kernel)
theorem j14894 (r : Rules) (d : Data r) : r.good 587057 1160941 580471 587058 39229 :=
  r.join (g47616_47872_1_1 r d) (g47872_48128_1_1 r d) 587057 1160941 (by decide +kernel)
theorem j14895 (r : Rules) (d : Data r) : r.good 587057 1147345 573673 587058 78423 :=
  r.join (j14811 r d) (j14894 r d) 587057 1147345 (by decide +kernel)
theorem j14896 (r : Rules) (d : Data r) : r.good 593933 1174125 587063 593934 39263 :=
  r.join (g48128_48384_1_1 r d) (g48384_48640_1_1 r d) 593933 1174125 (by decide +kernel)
theorem j14897 (r : Rules) (d : Data r) : r.good 599087 1187901 593951 599088 29929 :=
  r.join (g48640_48896_1_1 r d) (g48896_49030_1_1 r d) 599087 1187901 (by decide +kernel)
theorem j14898 (r : Rules) (d : Data r) : r.good 599087 1174125 587063 599088 69192 :=
  r.join (j14896 r d) (j14897 r d) 599087 1174125 (by decide +kernel)
theorem j14899 (r : Rules) (d : Data r) : r.good 599087 1147345 573673 599088 147615 :=
  r.join (j14895 r d) (j14898 r d) 599087 1147345 (by decide +kernel)
theorem j14900 (r : Rules) (d : Data r) : r.good 599087 1093045 546523 599088 304040 :=
  r.join (j14810 r d) (j14899 r d) 599087 1093045 (by decide +kernel)
theorem j14901 (r : Rules) (d : Data r) : r.good 599087 985257 492629 599088 615095 :=
  r.join (j14803 r d) (j14900 r d) 599087 985257 (by decide +kernel)
theorem j14902 (r : Rules) (d : Data r) : r.good 599087 772237 386119 599088 1229180 :=
  r.join (j14788 r d) (j14901 r d) 599087 772237 (by decide +kernel)
theorem j14903 (r : Rules) (d : Data r) : r.good 599087 614751 9461 599088 3398088 :=
  r.join (j14893 r d) (j14902 r d) 599087 614751 (by decide +kernel)
theorem block390 (r : Rules) (d : Data r) : r.cover 599116 614715 :=
  r.finish (j14903 r d) 599116 614715 62 (by decide +kernel)
theorem j14904 (r : Rules) (d : Data r) : r.good 610620 631221 9883 10464 3301 :=
  r.join (g1217_1249_60_63 r d) (g1249_1280_58_61 r d) 610620 631221 (by decide +kernel)
theorem j14905 (r : Rules) (d : Data r) : r.good 612002 631221 9719 10464 4414 :=
  r.join (g1196_1217_62_64 r d) (j14904 r d) 612002 631221 (by decide +kernel)
theorem j14906 (r : Rules) (d : Data r) : r.good 614517 636550 10477 11070 3160 :=
  r.join (g1280_1312_57_60 r d) (g1312_1340_55_58 r d) 614517 636550 (by decide +kernel)
theorem j14907 (r : Rules) (d : Data r) : r.good 614517 631046 10477 11528 5745 :=
  r.join (j14906 r d) (g1340_1389_53_56 r d) 614517 631046 (by decide +kernel)
theorem j14908 (r : Rules) (d : Data r) : r.good 608237 631918 11923 12912 5928 :=
  r.join (g1426_1481_49_52 r d) (g1481_1536_47_50 r d) 608237 631918 (by decide +kernel)
theorem j14909 (r : Rules) (d : Data r) : r.good 608237 631918 11549 12912 7928 :=
  r.join (g1389_1426_51_54 r d) (j14908 r d) 608237 631918 (by decide +kernel)
theorem j14910 (r : Rules) (d : Data r) : r.good 614517 631046 10477 12912 13673 :=
  r.join (j14907 r d) (j14909 r d) 614517 631046 (by decide +kernel)
theorem j14911 (r : Rules) (d : Data r) : r.good 614517 631046 9719 12912 18087 :=
  r.join (j14905 r d) (j14910 r d) 614517 631046 (by decide +kernel)
theorem j14912 (r : Rules) (d : Data r) : r.good 614372 632932 12917 13964 6088 :=
  r.join (g1536_1600_45_48 r d) (g1600_1648_44_46 r d) 614372 632932 (by decide +kernel)
theorem j14913 (r : Rules) (d : Data r) : r.good 613960 633115 13967 15350 7916 :=
  r.join (g1648_1684_42_45 r d) (g1684_1792_40_43 r d) 613960 633115 (by decide +kernel)
theorem j14914 (r : Rules) (d : Data r) : r.good 614372 632932 12917 15350 14004 :=
  r.join (j14912 r d) (j14913 r d) 614372 632932 (by decide +kernel)
theorem j14915 (r : Rules) (d : Data r) : r.good 609516 637479 15937 17882 10617 :=
  r.join (g1856_1952_36_39 r d) (g1952_2048_34_37 r d) 609516 637479 (by decide +kernel)
theorem j14916 (r : Rules) (d : Data r) : r.good 609516 637479 15359 17882 14183 :=
  r.join (g1792_1856_38_41 r d) (j14915 r d) 609516 637479 (by decide +kernel)
theorem j14917 (r : Rules) (d : Data r) : r.good 614372 632932 12917 17882 28187 :=
  r.join (j14914 r d) (j14916 r d) 614372 632932 (by decide +kernel)
theorem j14918 (r : Rules) (d : Data r) : r.good 614517 631046 9719 17882 46274 :=
  r.join (j14911 r d) (j14917 r d) 614517 631046 (by decide +kernel)
theorem j14919 (r : Rules) (d : Data r) : r.good 614624 633962 17891 20400 14394 :=
  r.join (g2048_2176_32_35 r d) (g2176_2304_30_32 r d) 614624 633962 (by decide +kernel)
theorem j14920 (r : Rules) (d : Data r) : r.good 606844 632616 20407 22962 14691 :=
  r.join (g2304_2432_28_30 r d) (g2432_2560_26_29 r d) 606844 632616 (by decide +kernel)
theorem j14921 (r : Rules) (d : Data r) : r.good 614624 632616 17891 22962 29085 :=
  r.join (j14919 r d) (j14920 r d) 614624 632616 (by decide +kernel)
theorem j14922 (r : Rules) (d : Data r) : r.good 613992 639724 22963 28184 29979 :=
  r.join (g2560_2816_24_27 r d) (g2816_3072_21_24 r d) 613992 639724 (by decide +kernel)
theorem j14923 (r : Rules) (d : Data r) : r.good 614624 632616 17891 28184 59064 :=
  r.join (j14921 r d) (j14922 r d) 614624 632616 (by decide +kernel)
theorem j14924 (r : Rules) (d : Data r) : r.good 602766 648290 28201 33488 30538 :=
  r.join (g3072_3328_19_22 r d) (g3328_3584_18_20 r d) 602766 648290 (by decide +kernel)
theorem j14925 (r : Rules) (d : Data r) : r.good 583365 636366 33493 38892 30947 :=
  r.join (g3584_3840_16_18 r d) (g3840_4096_15_17 r d) 583365 636366 (by decide +kernel)
theorem j14926 (r : Rules) (d : Data r) : r.good 602766 636366 28201 38892 61485 :=
  r.join (j14924 r d) (j14925 r d) 602766 636366 (by decide +kernel)
theorem j14927 (r : Rules) (d : Data r) : r.good 614624 632616 17891 38892 120549 :=
  r.join (j14923 r d) (j14926 r d) 614624 632616 (by decide +kernel)
theorem j14928 (r : Rules) (d : Data r) : r.good 614624 631046 9719 38892 166823 :=
  r.join (j14918 r d) (j14927 r d) 614624 631046 (by decide +kernel)
theorem j14929 (r : Rules) (d : Data r) : r.good 582638 661350 38903 44274 31421 :=
  r.join (g4096_4352_14_16 r d) (g4352_4608_13_15 r d) 582638 661350 (by decide +kernel)
theorem j14930 (r : Rules) (d : Data r) : r.good 612911 660085 44279 49872 31790 :=
  r.join (g4608_4864_13_14 r d) (g4864_5120_12_13 r d) 612911 660085 (by decide +kernel)
theorem j14931 (r : Rules) (d : Data r) : r.good 612911 660085 38903 49872 63211 :=
  r.join (j14929 r d) (j14930 r d) 612911 660085 (by decide +kernel)
theorem j14932 (r : Rules) (d : Data r) : r.good 610511 632291 49877 55502 32120 :=
  r.join (g5120_5376_11_12 r d) (g5376_5632_11_11 r d) 610511 632291 (by decide +kernel)
theorem j14933 (r : Rules) (d : Data r) : r.good 609610 639858 55511 60962 32415 :=
  r.join (g5632_5888_10_11 r d) (g5888_6144_10_10 r d) 609610 639858 (by decide +kernel)
theorem j14934 (r : Rules) (d : Data r) : r.good 610511 632291 49877 60962 64535 :=
  r.join (j14932 r d) (j14933 r d) 610511 632291 (by decide +kernel)
theorem j14935 (r : Rules) (d : Data r) : r.good 612911 632291 38903 60962 127746 :=
  r.join (j14931 r d) (j14934 r d) 612911 632291 (by decide +kernel)
theorem j14936 (r : Rules) (d : Data r) : r.good 601173 638389 61001 66798 32692 :=
  r.join (g6144_6400_9_10 r d) (g6400_6656_9_9 r d) 601173 638389 (by decide +kernel)
theorem j14937 (r : Rules) (d : Data r) : r.good 579752 668089 66809 72470 32946 :=
  r.join (g6656_6912_8_9 r d) (g6912_7168_8_9 r d) 579752 668089 (by decide +kernel)
theorem j14938 (r : Rules) (d : Data r) : r.good 601173 638389 61001 72470 65638 :=
  r.join (j14936 r d) (j14937 r d) 601173 638389 (by decide +kernel)
theorem j14939 (r : Rules) (d : Data r) : r.good 602824 652328 72481 78204 33179 :=
  r.join (g7168_7424_8_8 r d) (g7424_7680_7_8 r d) 602824 652328 (by decide +kernel)
theorem j14940 (r : Rules) (d : Data r) : r.good 588329 648663 78229 84048 33397 :=
  r.join (g7680_7936_7_8 r d) (g7936_8192_7_7 r d) 588329 648663 (by decide +kernel)
theorem j14941 (r : Rules) (d : Data r) : r.good 602824 648663 72481 84048 66576 :=
  r.join (j14939 r d) (j14940 r d) 602824 648663 (by decide +kernel)
theorem j14942 (r : Rules) (d : Data r) : r.good 602824 638389 61001 84048 132214 :=
  r.join (j14938 r d) (j14941 r d) 602824 638389 (by decide +kernel)
theorem j14943 (r : Rules) (d : Data r) : r.good 612911 632291 38903 84048 259960 :=
  r.join (j14935 r d) (j14942 r d) 612911 632291 (by decide +kernel)
theorem j14944 (r : Rules) (d : Data r) : r.good 614624 631046 9719 84048 426783 :=
  r.join (j14928 r d) (j14943 r d) 614624 631046 (by decide +kernel)
theorem j14945 (r : Rules) (d : Data r) : r.good 608867 672423 84053 89910 33603 :=
  r.join (g8192_8448_7_7 r d) (g8448_8704_6_7 r d) 608867 672423 (by decide +kernel)
theorem j14946 (r : Rules) (d : Data r) : r.good 573702 649368 89917 95618 33794 :=
  r.join (g8704_8960_6_7 r d) (g8960_9216_6_6 r d) 573702 649368 (by decide +kernel)
theorem j14947 (r : Rules) (d : Data r) : r.good 608867 649368 84053 95618 67397 :=
  r.join (j14945 r d) (j14946 r d) 608867 649368 (by decide +kernel)
theorem j14948 (r : Rules) (d : Data r) : r.good 609486 669346 95621 101582 33975 :=
  r.join (g9216_9472_6_6 r d) (g9472_9728_6_6 r d) 609486 669346 (by decide +kernel)
theorem j14949 (r : Rules) (d : Data r) : r.good 538045 711192 101599 107610 34147 :=
  r.join (g9728_9984_5_6 r d) (g9984_10240_5_6 r d) 538045 711192 (by decide +kernel)
theorem j14950 (r : Rules) (d : Data r) : r.good 609486 669346 95621 107610 68122 :=
  r.join (j14948 r d) (j14949 r d) 609486 669346 (by decide +kernel)
theorem j14951 (r : Rules) (d : Data r) : r.good 609486 649368 84053 107610 135519 :=
  r.join (j14947 r d) (j14950 r d) 609486 649368 (by decide +kernel)
theorem j14952 (r : Rules) (d : Data r) : r.good 612445 717917 119653 125508 34616 :=
  r.join (g11264_11520_5_5 r d) (g11520_11776_4_5 r d) 612445 717917 (by decide +kernel)
theorem j14953 (r : Rules) (d : Data r) : r.good 526172 642594 125509 131544 34756 :=
  r.join (g11776_12032_4_5 r d) (g12032_12288_4_4 r d) 526172 642594 (by decide +kernel)
theorem j14954 (r : Rules) (d : Data r) : r.good 612445 642594 119653 131544 69372 :=
  r.join (j14952 r d) (j14953 r d) 612445 642594 (by decide +kernel)
theorem j14955 (r : Rules) (d : Data r) : r.good 612445 642594 107621 131544 138152 :=
  r.join (j14866 r d) (j14954 r d) 612445 642594 (by decide +kernel)
theorem j14956 (r : Rules) (d : Data r) : r.good 612445 642594 84053 131544 273671 :=
  r.join (j14951 r d) (j14955 r d) 612445 642594 (by decide +kernel)
theorem j14957 (r : Rules) (d : Data r) : r.good 610684 748654 149731 155720 35267 :=
  r.join (g13824_14080_4_4 r d) (g14080_14336_3_4 r d) 610684 748654 (by decide +kernel)
theorem j14958 (r : Rules) (d : Data r) : r.good 610684 718144 143629 155720 70416 :=
  r.join (j14871 r d) (j14957 r d) 610684 718144 (by decide +kernel)
theorem j14959 (r : Rules) (d : Data r) : r.good 610684 657804 131561 155720 140330 :=
  r.join (j14702 r d) (j14958 r d) 610684 657804 (by decide +kernel)
theorem j14960 (r : Rules) (d : Data r) : r.good 485913 635707 155723 161972 35383 :=
  r.join (g14336_14592_3_4 r d) (g14592_14848_3_3 r d) 485913 635707 (by decide +kernel)
theorem j14961 (r : Rules) (d : Data r) : r.good 504879 635707 155723 168294 70881 :=
  r.join (j14960 r d) (j14708 r d) 504879 635707 (by decide +kernel)
theorem j14962 (r : Rules) (d : Data r) : r.good 541533 635707 155723 180512 142201 :=
  r.join (j14961 r d) (j14712 r d) 541533 635707 (by decide +kernel)
theorem j14963 (r : Rules) (d : Data r) : r.good 610684 635707 131561 180512 282531 :=
  r.join (j14959 r d) (j14962 r d) 610684 635707 (by decide +kernel)
theorem j14964 (r : Rules) (d : Data r) : r.good 612445 635707 84053 180512 556202 :=
  r.join (j14956 r d) (j14963 r d) 612445 635707 (by decide +kernel)
theorem j14965 (r : Rules) (d : Data r) : r.good 614624 631046 9719 180512 982985 :=
  r.join (j14944 r d) (j14964 r d) 614624 631046 (by decide +kernel)
theorem j14966 (r : Rules) (d : Data r) : r.good 607143 796987 199247 205560 36099 :=
  r.join (g17920_18176_3_3 r d) (g18176_18432_2_3 r d) 607143 796987 (by decide +kernel)
theorem j14967 (r : Rules) (d : Data r) : r.good 607143 771795 192949 205560 72104 :=
  r.join (j14878 r d) (j14966 r d) 607143 771795 (by decide +kernel)
theorem j14968 (r : Rules) (d : Data r) : r.good 607143 722131 180533 205560 143827 :=
  r.join (j14719 r d) (j14967 r d) 607143 722131 (by decide +kernel)
theorem j14969 (r : Rules) (d : Data r) : r.good 423286 822355 205589 211644 36189 :=
  r.join (g18432_18688_2_3 r d) (g18688_18944_2_3 r d) 423286 822355 (by decide +kernel)
theorem j14970 (r : Rules) (d : Data r) : r.good 436286 634970 205589 218144 72465 :=
  r.join (j14969 r d) (j14725 r d) 436286 634970 (by decide +kernel)
theorem j14971 (r : Rules) (d : Data r) : r.good 460942 634970 205589 230472 145270 :=
  r.join (j14970 r d) (j14729 r d) 460942 634970 (by decide +kernel)
theorem j14972 (r : Rules) (d : Data r) : r.good 607143 634970 180533 230472 289097 :=
  r.join (j14968 r d) (j14971 r d) 607143 634970 (by decide +kernel)
theorem j14973 (r : Rules) (d : Data r) : r.good 607143 634970 180533 281720 583417 :=
  r.join (j14972 r d) (j14746 r d) 607143 634970 (by decide +kernel)
theorem j14974 (r : Rules) (d : Data r) : r.good 602806 884486 294829 301404 37243 :=
  r.join (g25600_25856_2_2 r d) (g25856_26112_2_2 r d) 602806 884486 (by decide +kernel)
theorem j14975 (r : Rules) (d : Data r) : r.good 609074 904226 301409 307652 37306 :=
  r.join (g26112_26368_2_2 r d) (g26368_26624_1_2 r d) 609074 904226 (by decide +kernel)
theorem j14976 (r : Rules) (d : Data r) : r.good 609074 884486 294829 307652 74549 :=
  r.join (j14974 r d) (j14975 r d) 609074 884486 (by decide +kernel)
theorem j14977 (r : Rules) (d : Data r) : r.good 609074 845210 281737 307652 148835 :=
  r.join (j14885 r d) (j14976 r d) 609074 845210 (by decide +kernel)
theorem j14978 (r : Rules) (d : Data r) : r.good 314227 923006 307669 314228 37368 :=
  r.join (g26624_26880_1_2 r d) (g26880_27136_1_2 r d) 314227 923006 (by decide +kernel)
theorem j14979 (r : Rules) (d : Data r) : r.good 320471 634905 314233 320472 37428 :=
  r.join (g27136_27392_1_2 r d) (g27392_27648_1_1 r d) 320471 634905 (by decide +kernel)
theorem j14980 (r : Rules) (d : Data r) : r.good 320471 634905 307669 320472 74796 :=
  r.join (j14978 r d) (j14979 r d) 320471 634905 (by decide +kernel)
theorem j14981 (r : Rules) (d : Data r) : r.good 333427 634905 307669 333428 149827 :=
  r.join (j14980 r d) (j13884 r d) 333427 634905 (by decide +kernel)
theorem j14982 (r : Rules) (d : Data r) : r.good 609074 634905 281737 333428 298662 :=
  r.join (j14977 r d) (j14981 r d) 609074 634905 (by decide +kernel)
theorem j14983 (r : Rules) (d : Data r) : r.good 609074 634905 281737 386118 601021 :=
  r.join (j14982 r d) (j14334 r d) 609074 634905 (by decide +kernel)
theorem j14984 (r : Rules) (d : Data r) : r.good 609074 634905 180533 386118 1184438 :=
  r.join (j14973 r d) (j14983 r d) 609074 634905 (by decide +kernel)
theorem j14985 (r : Rules) (d : Data r) : r.good 614624 631046 9719 386118 2167423 :=
  r.join (j14965 r d) (j14984 r d) 614624 631046 (by decide +kernel)
theorem j14986 (r : Rules) (d : Data r) : r.good 600703 1187901 593951 600704 39296 :=
  r.join (g48640_48896_1_1 r d) (g48896_49152_1_1 r d) 600703 1187901 (by decide +kernel)
theorem j14987 (r : Rules) (d : Data r) : r.good 600703 1174125 587063 600704 78559 :=
  r.join (j14896 r d) (j14986 r d) 600703 1174125 (by decide +kernel)
theorem j14988 (r : Rules) (d : Data r) : r.good 600703 1147345 573673 600704 156982 :=
  r.join (j14895 r d) (j14987 r d) 600703 1147345 (by decide +kernel)
theorem j14989 (r : Rules) (d : Data r) : r.good 600703 1093045 546523 600704 313407 :=
  r.join (j14810 r d) (j14988 r d) 600703 1093045 (by decide +kernel)
theorem j14990 (r : Rules) (d : Data r) : r.good 600703 985257 492629 600704 624462 :=
  r.join (j14803 r d) (j14989 r d) 600703 985257 (by decide +kernel)
theorem j14991 (r : Rules) (d : Data r) : r.good 600703 772237 386119 600704 1238547 :=
  r.join (j14788 r d) (j14990 r d) 600703 772237 (by decide +kernel)
theorem j14992 (r : Rules) (d : Data r) : r.good 607421 1201453 600727 607422 39330 :=
  r.join (g49152_49408_1_1 r d) (g49408_49664_1_1 r d) 607421 1201453 (by decide +kernel)
theorem j14993 (r : Rules) (d : Data r) : r.good 614267 1214845 607423 614268 39362 :=
  r.join (g49664_49920_1_1 r d) (g49920_50176_1_1 r d) 614267 1214845 (by decide +kernel)
theorem j14994 (r : Rules) (d : Data r) : r.good 614267 1201453 600727 614268 78692 :=
  r.join (j14992 r d) (j14993 r d) 614267 1201453 (by decide +kernel)
theorem j14995 (r : Rules) (d : Data r) : r.good 614701 1201453 600727 614702 81230 :=
  r.join (j14994 r d) (g50176_50209_1_1 r d) 614701 1201453 (by decide +kernel)
theorem j14996 (r : Rules) (d : Data r) : r.good 614701 772237 386119 614702 1319777 :=
  r.join (j14991 r d) (j14995 r d) 614701 772237 (by decide +kernel)
theorem j14997 (r : Rules) (d : Data r) : r.good 614701 631046 9719 614702 3487200 :=
  r.join (j14985 r d) (j14996 r d) 614701 631046 (by decide +kernel)
theorem block391 (r : Rules) (d : Data r) : r.cover 614716 630315 :=
  r.finish (j14997 r d) 614716 630315 62 (by decide +kernel)
theorem j14998 (r : Rules) (d : Data r) : r.good 627780 646164 9941 10464 2982 :=
  r.join (g1224_1252_61_64 r d) (g1252_1280_60_63 r d) 627780 646164 (by decide +kernel)
theorem j14999 (r : Rules) (d : Data r) : r.good 625298 647339 10477 11070 3214 :=
  r.join (g1280_1312_58_61 r d) (g1312_1340_56_59 r d) 625298 647339 (by decide +kernel)
theorem j15000 (r : Rules) (d : Data r) : r.good 621162 656037 11311 11720 2158 :=
  r.join (g1365_1387_54_57 r d) (g1387_1406_53_56 r d) 621162 656037 (by decide +kernel)
theorem j15001 (r : Rules) (d : Data r) : r.good 621445 653188 11071 11720 3502 :=
  r.join (g1340_1365_55_58 r d) (j15000 r d) 621445 653188 (by decide +kernel)
theorem j15002 (r : Rules) (d : Data r) : r.good 625298 647339 10477 11720 6716 :=
  r.join (j14999 r d) (j15001 r d) 625298 647339 (by decide +kernel)
theorem j15003 (r : Rules) (d : Data r) : r.good 623950 649323 12037 12912 5278 :=
  r.join (g1439_1488_50_53 r d) (g1488_1536_48_51 r d) 623950 649323 (by decide +kernel)
theorem j15004 (r : Rules) (d : Data r) : r.good 624572 649323 11731 12912 7064 :=
  r.join (g1406_1439_52_55 r d) (j15003 r d) 624572 649323 (by decide +kernel)
theorem j15005 (r : Rules) (d : Data r) : r.good 625298 647339 10477 12912 13780 :=
  r.join (j15002 r d) (j15004 r d) 625298 647339 (by decide +kernel)
theorem j15006 (r : Rules) (d : Data r) : r.good 627780 646164 9941 12912 16762 :=
  r.join (j14998 r d) (j15005 r d) 627780 646164 (by decide +kernel)
theorem j15007 (r : Rules) (d : Data r) : r.good 619601 646162 12917 13730 4767 :=
  r.join (g1536_1568_47_50 r d) (g1568_1624_45_48 r d) 619601 646162 (by decide +kernel)
theorem j15008 (r : Rules) (d : Data r) : r.good 629309 646296 13751 15350 9237 :=
  r.join (g1624_1708_43_46 r d) (g1708_1792_41_44 r d) 629309 646296 (by decide +kernel)
theorem j15009 (r : Rules) (d : Data r) : r.good 629309 646162 12917 15350 14004 :=
  r.join (j15007 r d) (j15008 r d) 629309 646162 (by decide +kernel)
theorem j15010 (r : Rules) (d : Data r) : r.good 626447 653416 15937 17882 10673 :=
  r.join (g1856_1952_37_40 r d) (g1952_2048_35_38 r d) 626447 653416 (by decide +kernel)
theorem j15011 (r : Rules) (d : Data r) : r.good 626447 653416 15359 17882 14239 :=
  r.join (g1792_1856_39_42 r d) (j15010 r d) 626447 653416 (by decide +kernel)
theorem j15012 (r : Rules) (d : Data r) : r.good 629309 646162 12917 17882 28243 :=
  r.join (j15009 r d) (j15011 r d) 629309 646162 (by decide +kernel)
theorem j15013 (r : Rules) (d : Data r) : r.good 629309 646162 9941 17882 45005 :=
  r.join (j15006 r d) (j15012 r d) 629309 646162 (by decide +kernel)
theorem j15014 (r : Rules) (d : Data r) : r.good 623072 662217 18451 20400 10829 :=
  r.join (g2112_2208_32_35 r d) (g2208_2304_30_33 r d) 623072 662217 (by decide +kernel)
theorem j15015 (r : Rules) (d : Data r) : r.good 627062 661966 17891 20400 14451 :=
  r.join (g2048_2112_34_36 r d) (j15014 r d) 627062 661966 (by decide +kernel)
theorem j15016 (r : Rules) (d : Data r) : r.good 628517 650489 20407 22962 14691 :=
  r.join (g2304_2432_29_31 r d) (g2432_2560_27_29 r d) 628517 650489 (by decide +kernel)
theorem j15017 (r : Rules) (d : Data r) : r.good 628517 650489 17891 22962 29142 :=
  r.join (j15015 r d) (j15016 r d) 628517 650489 (by decide +kernel)
theorem j15018 (r : Rules) (d : Data r) : r.good 627926 652562 22963 25584 14912 :=
  r.join (g2560_2688_26_28 r d) (g2688_2816_24_26 r d) 627926 652562 (by decide +kernel)
theorem j15019 (r : Rules) (d : Data r) : r.good 627926 652562 22963 28184 29978 :=
  r.join (j15018 r d) (g2816_3072_22_25 r d) 627926 652562 (by decide +kernel)
theorem j15020 (r : Rules) (d : Data r) : r.good 628517 650489 17891 28184 59120 :=
  r.join (j15017 r d) (j15019 r d) 628517 650489 (by decide +kernel)
theorem j15021 (r : Rules) (d : Data r) : r.good 617380 648290 28201 33488 30538 :=
  r.join (g3072_3328_20_22 r d) (g3328_3584_18_20 r d) 617380 648290 (by decide +kernel)
theorem j15022 (r : Rules) (d : Data r) : r.good 622256 651437 33493 38892 30947 :=
  r.join (g3584_3840_17_19 r d) (g3840_4096_16_17 r d) 622256 651437 (by decide +kernel)
theorem j15023 (r : Rules) (d : Data r) : r.good 622256 648290 28201 38892 61485 :=
  r.join (j15021 r d) (j15022 r d) 622256 648290 (by decide +kernel)
theorem j15024 (r : Rules) (d : Data r) : r.good 628517 648290 17891 38892 120605 :=
  r.join (j15020 r d) (j15023 r d) 628517 648290 (by decide +kernel)
theorem j15025 (r : Rules) (d : Data r) : r.good 629309 646162 9941 38892 165610 :=
  r.join (j15013 r d) (j15024 r d) 629309 646162 (by decide +kernel)
theorem j15026 (r : Rules) (d : Data r) : r.good 624255 661350 38903 44274 31421 :=
  r.join (g4096_4352_15_16 r d) (g4352_4608_14_15 r d) 624255 661350 (by decide +kernel)
theorem j15027 (r : Rules) (d : Data r) : r.good 624255 660085 38903 49872 63211 :=
  r.join (j15026 r d) (j14930 r d) 624255 660085 (by decide +kernel)
theorem j15028 (r : Rules) (d : Data r) : r.good 610511 648400 49877 55502 32120 :=
  r.join (g5120_5376_11_12 r d) (g5376_5632_11_12 r d) 610511 648400 (by decide +kernel)
theorem j15029 (r : Rules) (d : Data r) : r.good 609610 666131 55511 60962 32415 :=
  r.join (g5632_5888_10_11 r d) (g5888_6144_10_11 r d) 609610 666131 (by decide +kernel)
theorem j15030 (r : Rules) (d : Data r) : r.good 610511 648400 49877 60962 64535 :=
  r.join (j15028 r d) (j15029 r d) 610511 648400 (by decide +kernel)
theorem j15031 (r : Rules) (d : Data r) : r.good 624255 648400 38903 60962 127746 :=
  r.join (j15027 r d) (j15030 r d) 624255 648400 (by decide +kernel)
theorem j15032 (r : Rules) (d : Data r) : r.good 601173 671010 61001 66798 32692 :=
  r.join (g6144_6400_9_10 r d) (g6400_6656_9_10 r d) 601173 671010 (by decide +kernel)
theorem j15033 (r : Rules) (d : Data r) : r.good 627633 668089 66809 72470 32946 :=
  r.join (g6656_6912_9_9 r d) (g6912_7168_8_9 r d) 627633 668089 (by decide +kernel)
theorem j15034 (r : Rules) (d : Data r) : r.good 627633 668089 61001 72470 65638 :=
  r.join (j15032 r d) (j15033 r d) 627633 668089 (by decide +kernel)
theorem j15035 (r : Rules) (d : Data r) : r.good 625624 652328 72481 78204 33179 :=
  r.join (g7168_7424_8_8 r d) (g7424_7680_8_8 r d) 625624 652328 (by decide +kernel)
theorem j15036 (r : Rules) (d : Data r) : r.good 625624 648663 72481 84048 66576 :=
  r.join (j15035 r d) (j14940 r d) 625624 648663 (by decide +kernel)
theorem j15037 (r : Rules) (d : Data r) : r.good 627633 648663 61001 84048 132214 :=
  r.join (j15034 r d) (j15036 r d) 627633 648663 (by decide +kernel)
theorem j15038 (r : Rules) (d : Data r) : r.good 627633 648400 38903 84048 259960 :=
  r.join (j15031 r d) (j15037 r d) 627633 648400 (by decide +kernel)
theorem j15039 (r : Rules) (d : Data r) : r.good 629309 646162 9941 84048 425570 :=
  r.join (j15025 r d) (j15038 r d) 629309 646162 (by decide +kernel)
theorem j15040 (r : Rules) (d : Data r) : r.good 629363 672423 84053 89910 33603 :=
  r.join (g8192_8448_7_7 r d) (g8448_8704_7_7 r d) 629363 672423 (by decide +kernel)
theorem j15041 (r : Rules) (d : Data r) : r.good 629363 649368 84053 95618 67397 :=
  r.join (j15040 r d) (j14946 r d) 629363 649368 (by decide +kernel)
theorem j15042 (r : Rules) (d : Data r) : r.good 627558 711192 101599 107610 34147 :=
  r.join (g9728_9984_6_6 r d) (g9984_10240_5_6 r d) 627558 711192 (by decide +kernel)
theorem j15043 (r : Rules) (d : Data r) : r.good 627558 669346 95621 107610 68122 :=
  r.join (j14948 r d) (j15042 r d) 627558 669346 (by decide +kernel)
theorem j15044 (r : Rules) (d : Data r) : r.good 629363 649368 84053 107610 135519 :=
  r.join (j15041 r d) (j15043 r d) 629363 649368 (by decide +kernel)
theorem j15045 (r : Rules) (d : Data r) : r.good 567685 663485 107621 113538 34312 :=
  r.join (g10240_10496_5_6 r d) (g10496_10752_5_5 r d) 567685 663485 (by decide +kernel)
theorem j15046 (r : Rules) (d : Data r) : r.good 598165 663485 107621 119634 68780 :=
  r.join (j15045 r d) (j14865 r d) 598165 663485 (by decide +kernel)
theorem j15047 (r : Rules) (d : Data r) : r.good 627535 717917 119653 125508 34616 :=
  r.join (g11264_11520_5_5 r d) (g11520_11776_5_5 r d) 627535 717917 (by decide +kernel)
theorem j15048 (r : Rules) (d : Data r) : r.good 526172 753053 125509 131544 34756 :=
  r.join (g11776_12032_4_5 r d) (g12032_12288_4_5 r d) 526172 753053 (by decide +kernel)
theorem j15049 (r : Rules) (d : Data r) : r.good 627535 717917 119653 131544 69372 :=
  r.join (j15047 r d) (j15048 r d) 627535 717917 (by decide +kernel)
theorem j15050 (r : Rules) (d : Data r) : r.good 627535 663485 107621 131544 138152 :=
  r.join (j15046 r d) (j15049 r d) 627535 663485 (by decide +kernel)
theorem j15051 (r : Rules) (d : Data r) : r.good 629363 649368 84053 131544 273671 :=
  r.join (j15044 r d) (j15050 r d) 629363 649368 (by decide +kernel)
theorem j15052 (r : Rules) (d : Data r) : r.good 622876 748654 149731 155720 35267 :=
  r.join (g13824_14080_4_4 r d) (g14080_14336_4_4 r d) 622876 748654 (by decide +kernel)
theorem j15053 (r : Rules) (d : Data r) : r.good 622876 718144 143629 155720 70416 :=
  r.join (j14871 r d) (j15052 r d) 622876 718144 (by decide +kernel)
theorem j15054 (r : Rules) (d : Data r) : r.good 622876 657804 131561 155720 140330 :=
  r.join (j14702 r d) (j15053 r d) 622876 657804 (by decide +kernel)
theorem j15055 (r : Rules) (d : Data r) : r.good 485913 778614 155723 161972 35383 :=
  r.join (g14336_14592_3_4 r d) (g14592_14848_3_4 r d) 485913 778614 (by decide +kernel)
theorem j15056 (r : Rules) (d : Data r) : r.good 504879 647907 155723 168294 70881 :=
  r.join (j15055 r d) (j14708 r d) 504879 647907 (by decide +kernel)
theorem j15057 (r : Rules) (d : Data r) : r.good 541533 647907 155723 180512 142201 :=
  r.join (j15056 r d) (j14712 r d) 541533 647907 (by decide +kernel)
theorem j15058 (r : Rules) (d : Data r) : r.good 622876 647907 131561 180512 282531 :=
  r.join (j15054 r d) (j15057 r d) 622876 647907 (by decide +kernel)
theorem j15059 (r : Rules) (d : Data r) : r.good 629363 647907 84053 180512 556202 :=
  r.join (j15051 r d) (j15058 r d) 629363 647907 (by decide +kernel)
theorem j15060 (r : Rules) (d : Data r) : r.good 629363 646162 9941 180512 981772 :=
  r.join (j15039 r d) (j15059 r d) 629363 646162 (by decide +kernel)
theorem j15061 (r : Rules) (d : Data r) : r.good 616677 796987 199247 205560 36099 :=
  r.join (g17920_18176_3_3 r d) (g18176_18432_3_3 r d) 616677 796987 (by decide +kernel)
theorem j15062 (r : Rules) (d : Data r) : r.good 616677 771795 192949 205560 72104 :=
  r.join (j14878 r d) (j15061 r d) 616677 771795 (by decide +kernel)
theorem j15063 (r : Rules) (d : Data r) : r.good 616677 722131 180533 205560 143827 :=
  r.join (j14719 r d) (j15062 r d) 616677 722131 (by decide +kernel)
theorem j15064 (r : Rules) (d : Data r) : r.good 625773 822355 205589 211644 36189 :=
  r.join (g18432_18688_3_3 r d) (g18688_18944_2_3 r d) 625773 822355 (by decide +kernel)
theorem j15065 (r : Rules) (d : Data r) : r.good 436286 846627 211657 218144 36276 :=
  r.join (g18944_19200_2_3 r d) (g19200_19456_2_3 r d) 436286 846627 (by decide +kernel)
theorem j15066 (r : Rules) (d : Data r) : r.good 625773 822355 205589 218144 72465 :=
  r.join (j15064 r d) (j15065 r d) 625773 822355 (by decide +kernel)
theorem j15067 (r : Rules) (d : Data r) : r.good 625773 654446 205589 230472 145270 :=
  r.join (j15066 r d) (j14729 r d) 625773 654446 (by decide +kernel)
theorem j15068 (r : Rules) (d : Data r) : r.good 625773 654446 180533 230472 289097 :=
  r.join (j15063 r d) (j15067 r d) 625773 654446 (by decide +kernel)
theorem j15069 (r : Rules) (d : Data r) : r.good 625773 654446 180533 281720 583417 :=
  r.join (j15068 r d) (j14746 r d) 625773 654446 (by decide +kernel)
theorem j15070 (r : Rules) (d : Data r) : r.good 615302 904226 301409 307652 37306 :=
  r.join (g26112_26368_2_2 r d) (g26368_26624_2_2 r d) 615302 904226 (by decide +kernel)
theorem j15071 (r : Rules) (d : Data r) : r.good 615302 884486 294829 307652 74549 :=
  r.join (j14974 r d) (j15070 r d) 615302 884486 (by decide +kernel)
theorem j15072 (r : Rules) (d : Data r) : r.good 615302 845210 281737 307652 148835 :=
  r.join (j14885 r d) (j15071 r d) 615302 845210 (by decide +kernel)
theorem j15073 (r : Rules) (d : Data r) : r.good 628454 923006 307669 314228 37368 :=
  r.join (g26624_26880_2_2 r d) (g26880_27136_2_2 r d) 628454 923006 (by decide +kernel)
theorem j15074 (r : Rules) (d : Data r) : r.good 320471 942698 314233 320472 37428 :=
  r.join (g27136_27392_1_2 r d) (g27392_27648_1_2 r d) 320471 942698 (by decide +kernel)
theorem j15075 (r : Rules) (d : Data r) : r.good 628454 923006 307669 320472 74796 :=
  r.join (j15073 r d) (j15074 r d) 628454 923006 (by decide +kernel)
theorem j15076 (r : Rules) (d : Data r) : r.good 326951 647593 320477 326952 37487 :=
  r.join (g27648_27904_1_2 r d) (g27904_28160_1_1 r d) 326951 647593 (by decide +kernel)
theorem j15077 (r : Rules) (d : Data r) : r.good 333427 647593 320477 333428 75031 :=
  r.join (j15076 r d) (j13883 r d) 333427 647593 (by decide +kernel)
theorem j15078 (r : Rules) (d : Data r) : r.good 628454 647593 307669 333428 149827 :=
  r.join (j15075 r d) (j15077 r d) 628454 647593 (by decide +kernel)
theorem j15079 (r : Rules) (d : Data r) : r.good 628454 647593 281737 333428 298662 :=
  r.join (j15072 r d) (j15078 r d) 628454 647593 (by decide +kernel)
theorem j15080 (r : Rules) (d : Data r) : r.good 628454 647593 281737 386118 601021 :=
  r.join (j15079 r d) (j14334 r d) 628454 647593 (by decide +kernel)
theorem j15081 (r : Rules) (d : Data r) : r.good 628454 647593 180533 386118 1184438 :=
  r.join (j15069 r d) (j15080 r d) 628454 647593 (by decide +kernel)
theorem j15082 (r : Rules) (d : Data r) : r.good 629363 646162 9941 386118 2166210 :=
  r.join (j15060 r d) (j15081 r d) 629363 646162 (by decide +kernel)
theorem j15083 (r : Rules) (d : Data r) : r.good 620999 1228557 614279 621000 39395 :=
  r.join (g50176_50432_1_1 r d) (g50432_50688_1_1 r d) 620999 1228557 (by decide +kernel)
theorem j15084 (r : Rules) (d : Data r) : r.good 628057 1242013 621007 628058 39428 :=
  r.join (g50688_50944_1_1 r d) (g50944_51200_1_1 r d) 628057 1242013 (by decide +kernel)
theorem j15085 (r : Rules) (d : Data r) : r.good 628057 1228557 614279 628058 78823 :=
  r.join (j15083 r d) (j15084 r d) 628057 1228557 (by decide +kernel)
theorem j15086 (r : Rules) (d : Data r) : r.good 628057 1201453 600727 628058 157515 :=
  r.join (j14994 r d) (j15085 r d) 628057 1201453 (by decide +kernel)
theorem j15087 (r : Rules) (d : Data r) : r.good 630307 1201453 600727 630308 169920 :=
  r.join (j15086 r d) (g51200_51361_1_1 r d) 630307 1201453 (by decide +kernel)
theorem j15088 (r : Rules) (d : Data r) : r.good 630307 772237 386119 630308 1408467 :=
  r.join (j14991 r d) (j15087 r d) 630307 772237 (by decide +kernel)
theorem j15089 (r : Rules) (d : Data r) : r.good 630307 646162 9941 630308 3574677 :=
  r.join (j15082 r d) (j15088 r d) 630307 646162 (by decide +kernel)
theorem block392 (r : Rules) (d : Data r) : r.cover 630316 645916 :=
  r.finish (j15089 r d) 630316 645916 62 (by decide +kernel)
theorem j15090 (r : Rules) (d : Data r) : r.good 643631 670256 10477 10910 2409 :=
  r.join (g1280_1296_60_63 r d) (g1296_1326_59_62 r d) 643631 670256 (by decide +kernel)
theorem j15091 (r : Rules) (d : Data r) : r.good 639016 667156 10937 11412 2688 :=
  r.join (g1326_1353_57_60 r d) (g1353_1376_56_59 r d) 639016 667156 (by decide +kernel)
theorem j15092 (r : Rules) (d : Data r) : r.good 643631 667156 10477 11412 5097 :=
  r.join (j15090 r d) (j15091 r d) 643631 667156 (by decide +kernel)
theorem j15093 (r : Rules) (d : Data r) : r.good 645550 662311 11827 12912 6523 :=
  r.join (g1416_1476_52_55 r d) (g1476_1536_50_53 r d) 645550 662311 (by decide +kernel)
theorem j15094 (r : Rules) (d : Data r) : r.good 645550 662311 11423 12912 8629 :=
  r.join (g1376_1416_54_57 r d) (j15093 r d) 645550 662311 (by decide +kernel)
theorem j15095 (r : Rules) (d : Data r) : r.good 645550 662311 10477 12912 13726 :=
  r.join (j15092 r d) (j15094 r d) 645550 662311 (by decide +kernel)
theorem j15096 (r : Rules) (d : Data r) : r.good 645550 661764 10181 12912 15379 :=
  r.join (g1249_1280_61_64 r d) (j15095 r d) 645550 661764 (by decide +kernel)
theorem j15097 (r : Rules) (d : Data r) : r.good 645263 671683 12917 13730 4821 :=
  r.join (g1536_1568_48_51 r d) (g1568_1624_47_50 r d) 645263 671683 (by decide +kernel)
theorem j15098 (r : Rules) (d : Data r) : r.good 644658 664694 14173 15350 6925 :=
  r.join (g1666_1729_43_46 r d) (g1729_1792_42_44 r d) 644658 664694 (by decide +kernel)
theorem j15099 (r : Rules) (d : Data r) : r.good 644658 664694 13751 15350 9237 :=
  r.join (g1624_1666_45_48 r d) (j15098 r d) 644658 664694 (by decide +kernel)
theorem j15100 (r : Rules) (d : Data r) : r.good 645263 664694 12917 15350 14058 :=
  r.join (j15097 r d) (j15099 r d) 645263 664694 (by decide +kernel)
theorem j15101 (r : Rules) (d : Data r) : r.good 643716 669353 15937 17882 10673 :=
  r.join (g1856_1952_38_41 r d) (g1952_2048_36_39 r d) 643716 669353 (by decide +kernel)
theorem j15102 (r : Rules) (d : Data r) : r.good 643716 669353 15359 17882 14184 :=
  r.join (g1792_1856_40_43 r d) (j15101 r d) 643716 669353 (by decide +kernel)
theorem j15103 (r : Rules) (d : Data r) : r.good 645263 664694 12917 17882 28242 :=
  r.join (j15100 r d) (j15102 r d) 645263 664694 (by decide +kernel)
theorem j15104 (r : Rules) (d : Data r) : r.good 645550 661764 10181 17882 43621 :=
  r.join (j15096 r d) (j15103 r d) 645550 661764 (by decide +kernel)
theorem j15105 (r : Rules) (d : Data r) : r.good 633831 661966 17891 20400 14394 :=
  r.join (g2048_2176_33_36 r d) (g2176_2304_31_34 r d) 633831 661966 (by decide +kernel)
theorem j15106 (r : Rules) (d : Data r) : r.good 642908 672172 20407 22962 14691 :=
  r.join (g2304_2432_29_32 r d) (g2432_2560_28_30 r d) 642908 672172 (by decide +kernel)
theorem j15107 (r : Rules) (d : Data r) : r.good 642908 661966 17891 22962 29085 :=
  r.join (j15105 r d) (j15106 r d) 642908 661966 (by decide +kernel)
theorem j15108 (r : Rules) (d : Data r) : r.good 639575 665313 22963 28184 29979 :=
  r.join (g2560_2816_25_28 r d) (g2816_3072_22_25 r d) 639575 665313 (by decide +kernel)
theorem j15109 (r : Rules) (d : Data r) : r.good 642908 661966 17891 28184 59064 :=
  r.join (j15107 r d) (j15108 r d) 642908 661966 (by decide +kernel)
theorem j15110 (r : Rules) (d : Data r) : r.good 636253 676823 28201 33488 30538 :=
  r.join (g3072_3328_20_23 r d) (g3328_3584_19_21 r d) 636253 676823 (by decide +kernel)
theorem j15111 (r : Rules) (d : Data r) : r.good 622256 669859 33493 38892 30947 :=
  r.join (g3584_3840_17_19 r d) (g3840_4096_16_18 r d) 622256 669859 (by decide +kernel)
theorem j15112 (r : Rules) (d : Data r) : r.good 636253 669859 28201 38892 61485 :=
  r.join (j15110 r d) (j15111 r d) 636253 669859 (by decide +kernel)
theorem j15113 (r : Rules) (d : Data r) : r.good 642908 661966 17891 38892 120549 :=
  r.join (j15109 r d) (j15112 r d) 642908 661966 (by decide +kernel)
theorem j15114 (r : Rules) (d : Data r) : r.good 645550 661764 10181 38892 164170 :=
  r.join (j15104 r d) (j15113 r d) 645550 661764 (by decide +kernel)
theorem j15115 (r : Rules) (d : Data r) : r.good 624255 665935 38903 44274 31421 :=
  r.join (g4096_4352_15_17 r d) (g4352_4608_14_15 r d) 624255 665935 (by decide +kernel)
theorem j15116 (r : Rules) (d : Data r) : r.good 612911 664184 44279 49872 31790 :=
  r.join (g4608_4864_13_14 r d) (g4864_5120_12_14 r d) 612911 664184 (by decide +kernel)
theorem j15117 (r : Rules) (d : Data r) : r.good 624255 664184 38903 49872 63211 :=
  r.join (j15115 r d) (j15116 r d) 624255 664184 (by decide +kernel)
theorem j15118 (r : Rules) (d : Data r) : r.good 632076 684982 49877 55502 32120 :=
  r.join (g5120_5376_12_13 r d) (g5376_5632_11_12 r d) 632076 684982 (by decide +kernel)
theorem j15119 (r : Rules) (d : Data r) : r.good 639683 666131 55511 60962 32415 :=
  r.join (g5632_5888_11_11 r d) (g5888_6144_10_11 r d) 639683 666131 (by decide +kernel)
theorem j15120 (r : Rules) (d : Data r) : r.good 639683 666131 49877 60962 64535 :=
  r.join (j15118 r d) (j15119 r d) 639683 666131 (by decide +kernel)
theorem j15121 (r : Rules) (d : Data r) : r.good 639683 664184 38903 60962 127746 :=
  r.join (j15117 r d) (j15120 r d) 639683 664184 (by decide +kernel)
theorem j15122 (r : Rules) (d : Data r) : r.good 638230 671010 61001 66798 32692 :=
  r.join (g6144_6400_10_10 r d) (g6400_6656_9_10 r d) 638230 671010 (by decide +kernel)
theorem j15123 (r : Rules) (d : Data r) : r.good 638230 668089 61001 72470 65638 :=
  r.join (j15122 r d) (j15033 r d) 638230 668089 (by decide +kernel)
theorem j15124 (r : Rules) (d : Data r) : r.good 625624 678302 72481 78204 33179 :=
  r.join (g7168_7424_8_9 r d) (g7424_7680_8_8 r d) 625624 678302 (by decide +kernel)
theorem j15125 (r : Rules) (d : Data r) : r.good 588329 704060 78229 84048 33397 :=
  r.join (g7680_7936_7_8 r d) (g7936_8192_7_8 r d) 588329 704060 (by decide +kernel)
theorem j15126 (r : Rules) (d : Data r) : r.good 625624 678302 72481 84048 66576 :=
  r.join (j15124 r d) (j15125 r d) 625624 678302 (by decide +kernel)
theorem j15127 (r : Rules) (d : Data r) : r.good 638230 668089 61001 84048 132214 :=
  r.join (j15123 r d) (j15126 r d) 638230 668089 (by decide +kernel)
theorem j15128 (r : Rules) (d : Data r) : r.good 639683 664184 38903 84048 259960 :=
  r.join (j15121 r d) (j15127 r d) 639683 664184 (by decide +kernel)
theorem j15129 (r : Rules) (d : Data r) : r.good 645550 661764 10181 84048 424130 :=
  r.join (j15114 r d) (j15128 r d) 645550 661764 (by decide +kernel)
theorem j15130 (r : Rules) (d : Data r) : r.good 573702 719335 89917 95618 33794 :=
  r.join (g8704_8960_6_7 r d) (g8960_9216_6_7 r d) 573702 719335 (by decide +kernel)
theorem j15131 (r : Rules) (d : Data r) : r.good 629363 672423 84053 95618 67397 :=
  r.join (j15040 r d) (j15130 r d) 629363 672423 (by decide +kernel)
theorem j15132 (r : Rules) (d : Data r) : r.good 645654 711192 101599 107610 34147 :=
  r.join (g9728_9984_6_6 r d) (g9984_10240_6_6 r d) 645654 711192 (by decide +kernel)
theorem j15133 (r : Rules) (d : Data r) : r.good 645654 669346 95621 107610 68122 :=
  r.join (j14948 r d) (j15132 r d) 645654 669346 (by decide +kernel)
theorem j15134 (r : Rules) (d : Data r) : r.good 645654 669346 84053 107610 135519 :=
  r.join (j15131 r d) (j15133 r d) 645654 669346 (by decide +kernel)
theorem j15135 (r : Rules) (d : Data r) : r.good 642545 753053 125509 131544 34756 :=
  r.join (g11776_12032_5_5 r d) (g12032_12288_4_5 r d) 642545 753053 (by decide +kernel)
theorem j15136 (r : Rules) (d : Data r) : r.good 642545 717917 119653 131544 69372 :=
  r.join (j15047 r d) (j15135 r d) 642545 717917 (by decide +kernel)
theorem j15137 (r : Rules) (d : Data r) : r.good 642545 663485 107621 131544 138152 :=
  r.join (j15046 r d) (j15136 r d) 642545 663485 (by decide +kernel)
theorem j15138 (r : Rules) (d : Data r) : r.good 645654 663485 84053 131544 273671 :=
  r.join (j15134 r d) (j15137 r d) 645654 663485 (by decide +kernel)
theorem j15139 (r : Rules) (d : Data r) : r.good 549932 672964 131561 137484 34893 :=
  r.join (g12288_12544_4_5 r d) (g12544_12800_4_4 r d) 549932 672964 (by decide +kernel)
theorem j15140 (r : Rules) (d : Data r) : r.good 574468 672964 131561 143618 69914 :=
  r.join (j15139 r d) (j14701 r d) 574468 672964 (by decide +kernel)
theorem j15141 (r : Rules) (d : Data r) : r.good 622876 672964 131561 155720 140330 :=
  r.join (j15140 r d) (j15053 r d) 622876 672964 (by decide +kernel)
theorem j15142 (r : Rules) (d : Data r) : r.good 635692 778614 155723 161972 35383 :=
  r.join (g14336_14592_4_4 r d) (g14592_14848_3_4 r d) 635692 778614 (by decide +kernel)
theorem j15143 (r : Rules) (d : Data r) : r.good 504879 809884 161977 168294 35498 :=
  r.join (g14848_15104_3_4 r d) (g15104_15360_3_4 r d) 504879 809884 (by decide +kernel)
theorem j15144 (r : Rules) (d : Data r) : r.good 635692 778614 155723 168294 70881 :=
  r.join (j15142 r d) (j15143 r d) 635692 778614 (by decide +kernel)
theorem j15145 (r : Rules) (d : Data r) : r.good 635692 673291 155723 180512 142201 :=
  r.join (j15144 r d) (j14712 r d) 635692 673291 (by decide +kernel)
theorem j15146 (r : Rules) (d : Data r) : r.good 635692 672964 131561 180512 282531 :=
  r.join (j15141 r d) (j15145 r d) 635692 672964 (by decide +kernel)
theorem j15147 (r : Rules) (d : Data r) : r.good 645654 663485 84053 180512 556202 :=
  r.join (j15138 r d) (j15146 r d) 645654 663485 (by decide +kernel)
theorem j15148 (r : Rules) (d : Data r) : r.good 645654 661764 10181 180512 980332 :=
  r.join (j15129 r d) (j15147 r d) 645654 661764 (by decide +kernel)
theorem j15149 (r : Rules) (d : Data r) : r.good 634929 822355 205589 211644 36189 :=
  r.join (g18432_18688_3_3 r d) (g18688_18944_3_3 r d) 634929 822355 (by decide +kernel)
theorem j15150 (r : Rules) (d : Data r) : r.good 644451 846627 211657 218144 36276 :=
  r.join (g18944_19200_3_3 r d) (g19200_19456_2_3 r d) 644451 846627 (by decide +kernel)
theorem j15151 (r : Rules) (d : Data r) : r.good 644451 822355 205589 218144 72465 :=
  r.join (j15149 r d) (j15150 r d) 644451 822355 (by decide +kernel)
theorem j15152 (r : Rules) (d : Data r) : r.good 448702 663656 218149 224352 36361 :=
  r.join (g19456_19712_2_3 r d) (g19712_19968_2_2 r d) 448702 663656 (by decide +kernel)
theorem j15153 (r : Rules) (d : Data r) : r.good 460942 663656 218149 230472 72805 :=
  r.join (j15152 r d) (j14728 r d) 460942 663656 (by decide +kernel)
theorem j15154 (r : Rules) (d : Data r) : r.good 644451 663656 205589 230472 145270 :=
  r.join (j15151 r d) (j15153 r d) 644451 663656 (by decide +kernel)
theorem j15155 (r : Rules) (d : Data r) : r.good 644451 663656 180533 230472 289097 :=
  r.join (j15063 r d) (j15154 r d) 644451 663656 (by decide +kernel)
theorem j15156 (r : Rules) (d : Data r) : r.good 644451 663656 180533 281720 583417 :=
  r.join (j15155 r d) (j14746 r d) 644451 663656 (by decide +kernel)
theorem j15157 (r : Rules) (d : Data r) : r.good 640942 942698 314233 320472 37428 :=
  r.join (g27136_27392_2_2 r d) (g27392_27648_2_2 r d) 640942 942698 (by decide +kernel)
theorem j15158 (r : Rules) (d : Data r) : r.good 640942 923006 307669 320472 74796 :=
  r.join (j15073 r d) (j15157 r d) 640942 923006 (by decide +kernel)
theorem j15159 (r : Rules) (d : Data r) : r.good 326951 961430 320477 326952 37487 :=
  r.join (g27648_27904_1_2 r d) (g27904_28160_1_2 r d) 326951 961430 (by decide +kernel)
theorem j15160 (r : Rules) (d : Data r) : r.good 333427 980948 326983 333428 37544 :=
  r.join (g28160_28416_1_2 r d) (g28416_28672_1_2 r d) 333427 980948 (by decide +kernel)
theorem j15161 (r : Rules) (d : Data r) : r.good 333427 961430 320477 333428 75031 :=
  r.join (j15159 r d) (j15160 r d) 333427 961430 (by decide +kernel)
theorem j15162 (r : Rules) (d : Data r) : r.good 640942 923006 307669 333428 149827 :=
  r.join (j15158 r d) (j15161 r d) 640942 923006 (by decide +kernel)
theorem j15163 (r : Rules) (d : Data r) : r.good 640942 845210 281737 333428 298662 :=
  r.join (j15072 r d) (j15162 r d) 640942 845210 (by decide +kernel)
theorem j15164 (r : Rules) (d : Data r) : r.good 640942 666865 281737 386118 601021 :=
  r.join (j15163 r d) (j14334 r d) 640942 666865 (by decide +kernel)
theorem j15165 (r : Rules) (d : Data r) : r.good 644451 663656 180533 386118 1184438 :=
  r.join (j15156 r d) (j15164 r d) 644451 663656 (by decide +kernel)
theorem j15166 (r : Rules) (d : Data r) : r.good 645654 661764 10181 386118 2164770 :=
  r.join (j15148 r d) (j15165 r d) 645654 661764 (by decide +kernel)
theorem j15167 (r : Rules) (d : Data r) : r.good 634927 1256125 628063 634928 39462 :=
  r.join (g51200_51456_1_1 r d) (g51456_51712_1_1 r d) 634927 1256125 (by decide +kernel)
theorem j15168 (r : Rules) (d : Data r) : r.good 642049 1269873 634937 642050 39493 :=
  r.join (g51712_51968_1_1 r d) (g51968_52224_1_1 r d) 642049 1269873 (by decide +kernel)
theorem j15169 (r : Rules) (d : Data r) : r.good 642049 1256125 628063 642050 78955 :=
  r.join (j15167 r d) (j15168 r d) 642049 1256125 (by decide +kernel)
theorem j15170 (r : Rules) (d : Data r) : r.good 645907 1284141 642071 645908 22538 :=
  r.join (g52224_52480_1_1 r d) (g52480_52516_1_1 r d) 645907 1284141 (by decide +kernel)
theorem j15171 (r : Rules) (d : Data r) : r.good 645907 1256125 628063 645908 101493 :=
  r.join (j15169 r d) (j15170 r d) 645907 1256125 (by decide +kernel)
theorem j15172 (r : Rules) (d : Data r) : r.good 645907 1201453 600727 645908 259008 :=
  r.join (j15086 r d) (j15171 r d) 645907 1201453 (by decide +kernel)
theorem j15173 (r : Rules) (d : Data r) : r.good 645907 772237 386119 645908 1497555 :=
  r.join (j14991 r d) (j15172 r d) 645907 772237 (by decide +kernel)
theorem j15174 (r : Rules) (d : Data r) : r.good 645907 661764 10181 645908 3662325 :=
  r.join (j15166 r d) (j15173 r d) 645907 661764 (by decide +kernel)
theorem block393 (r : Rules) (d : Data r) : r.cover 645917 661516 :=
  r.finish (j15174 r d) 645917 661516 63 (by decide +kernel)
theorem j15175 (r : Rules) (d : Data r) : r.good 12911 677754 10427 12912 13186 :=
  r.join (g1273_1280_1_64 r d) (g1280_1536_1_64 r d) 12911 677754 (by decide +kernel)
theorem j15176 (r : Rules) (d : Data r) : r.good 17881 677754 10427 17882 39654 :=
  r.join (j15175 r d) (j13420 r d) 17881 677754 (by decide +kernel)
theorem j15177 (r : Rules) (d : Data r) : r.good 38891 677754 10427 38892 155974 :=
  r.join (j15176 r d) (j13429 r d) 38891 677754 (by decide +kernel)
theorem j15178 (r : Rules) (d : Data r) : r.good 84047 677754 10427 84048 412207 :=
  r.join (j15177 r d) (j13445 r d) 84047 677754 (by decide +kernel)
theorem j15179 (r : Rules) (d : Data r) : r.good 180511 677754 10427 180512 967004 :=
  r.join (j15178 r d) (j13477 r d) 180511 677754 (by decide +kernel)
theorem j15180 (r : Rules) (d : Data r) : r.good 386117 677754 10427 386118 2151371 :=
  r.join (j15179 r d) (j14370 r d) 386117 677754 (by decide +kernel)
theorem j15181 (r : Rules) (d : Data r) : r.good 580417 4015710 573673 580418 39194 :=
  r.join (g47104_47360_1_6 r d) (g47360_47616_1_6 r d) 580417 4015710 (by decide +kernel)
theorem j15182 (r : Rules) (d : Data r) : r.good 587057 4063296 580471 587058 39229 :=
  r.join (g47616_47872_1_6 r d) (g47872_48128_1_6 r d) 587057 4063296 (by decide +kernel)
theorem j15183 (r : Rules) (d : Data r) : r.good 587057 4015710 573673 587058 78423 :=
  r.join (j15181 r d) (j15182 r d) 587057 4015710 (by decide +kernel)
theorem j15184 (r : Rules) (d : Data r) : r.good 593933 4109440 587063 593934 39263 :=
  r.join (g48128_48384_1_6 r d) (g48384_48640_1_6 r d) 593933 4109440 (by decide +kernel)
theorem j15185 (r : Rules) (d : Data r) : r.good 600703 4157656 593951 600704 39296 :=
  r.join (g48640_48896_1_6 r d) (g48896_49152_1_6 r d) 600703 4157656 (by decide +kernel)
theorem j15186 (r : Rules) (d : Data r) : r.good 600703 4109440 587063 600704 78559 :=
  r.join (j15184 r d) (j15185 r d) 600703 4109440 (by decide +kernel)
theorem j15187 (r : Rules) (d : Data r) : r.good 600703 4015710 573673 600704 156982 :=
  r.join (j15183 r d) (j15186 r d) 600703 4015710 (by decide +kernel)
theorem j15188 (r : Rules) (d : Data r) : r.good 600703 4015710 546523 600704 313407 :=
  r.join (j14636 r d) (j15187 r d) 600703 4015710 (by decide +kernel)
theorem j15189 (r : Rules) (d : Data r) : r.good 600703 4015710 492629 600704 624462 :=
  r.join (j14598 r d) (j15188 r d) 600703 4015710 (by decide +kernel)
theorem j15190 (r : Rules) (d : Data r) : r.good 600703 4009166 386119 600704 1238547 :=
  r.join (j14515 r d) (j15189 r d) 600703 4009166 (by decide +kernel)
theorem j15191 (r : Rules) (d : Data r) : r.good 607421 4205088 600727 607422 39330 :=
  r.join (g49152_49408_1_6 r d) (g49408_49664_1_6 r d) 607421 4205088 (by decide +kernel)
theorem j15192 (r : Rules) (d : Data r) : r.good 614267 4251960 607423 614268 39362 :=
  r.join (g49664_49920_1_6 r d) (g49920_50176_1_6 r d) 614267 4251960 (by decide +kernel)
theorem j15193 (r : Rules) (d : Data r) : r.good 614267 4205088 600727 614268 78692 :=
  r.join (j15191 r d) (j15192 r d) 614267 4205088 (by decide +kernel)
theorem j15194 (r : Rules) (d : Data r) : r.good 620999 4299952 614279 621000 39395 :=
  r.join (g50176_50432_1_6 r d) (g50432_50688_1_6 r d) 620999 4299952 (by decide +kernel)
theorem j15195 (r : Rules) (d : Data r) : r.good 628057 4347048 621007 628058 39428 :=
  r.join (g50688_50944_1_6 r d) (g50944_51200_1_6 r d) 628057 4347048 (by decide +kernel)
theorem j15196 (r : Rules) (d : Data r) : r.good 628057 4299952 614279 628058 78823 :=
  r.join (j15194 r d) (j15195 r d) 628057 4299952 (by decide +kernel)
theorem j15197 (r : Rules) (d : Data r) : r.good 628057 4205088 600727 628058 157515 :=
  r.join (j15193 r d) (j15196 r d) 628057 4205088 (by decide +kernel)
theorem j15198 (r : Rules) (d : Data r) : r.good 634927 4396440 628063 634928 39462 :=
  r.join (g51200_51456_1_6 r d) (g51456_51712_1_6 r d) 634927 4396440 (by decide +kernel)
theorem j15199 (r : Rules) (d : Data r) : r.good 642049 4444558 634937 642050 39493 :=
  r.join (g51712_51968_1_6 r d) (g51968_52224_1_6 r d) 642049 4444558 (by decide +kernel)
theorem j15200 (r : Rules) (d : Data r) : r.good 642049 4396440 628063 642050 78955 :=
  r.join (j15198 r d) (j15199 r d) 642049 4396440 (by decide +kernel)
theorem j15201 (r : Rules) (d : Data r) : r.good 648871 4494496 642071 648872 39526 :=
  r.join (g52224_52480_1_6 r d) (g52480_52736_1_6 r d) 648871 4494496 (by decide +kernel)
theorem j15202 (r : Rules) (d : Data r) : r.good 655637 4542208 648887 655638 39556 :=
  r.join (g52736_52992_1_6 r d) (g52992_53248_1_6 r d) 655637 4542208 (by decide +kernel)
theorem j15203 (r : Rules) (d : Data r) : r.good 655637 4494496 642071 655638 79082 :=
  r.join (j15201 r d) (j15202 r d) 655637 4494496 (by decide +kernel)
theorem j15204 (r : Rules) (d : Data r) : r.good 655637 4396440 628063 655638 158037 :=
  r.join (j15200 r d) (j15203 r d) 655637 4396440 (by decide +kernel)
theorem j15205 (r : Rules) (d : Data r) : r.good 655637 4205088 600727 655638 315552 :=
  r.join (j15197 r d) (j15204 r d) 655637 4205088 (by decide +kernel)
theorem j15206 (r : Rules) (d : Data r) : r.good 661517 4589500 655643 661518 33787 :=
  r.join (g53248_53504_1_6 r d) (g53504_53685_1_6 r d) 661517 4589500 (by decide +kernel)
end PiIntegral.Bulk

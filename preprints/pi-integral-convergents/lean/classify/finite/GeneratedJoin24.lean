module

public import classify.finite.GeneratedJoin23

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j14041 (r : Rules) (d : Data r) : r.good 336188 376834 72481 84048 66576 :=
  r.join (j14040 r d) (j13926 r d) 336188 376834 (by decide +kernel)
theorem j14042 (r : Rules) (d : Data r) : r.good 348685 366005 61001 84048 132214 :=
  r.join (j13985 r d) (j14041 r d) 348685 366005 (by decide +kernel)
theorem j14043 (r : Rules) (d : Data r) : r.good 354184 366005 38903 84048 259960 :=
  r.join (j14039 r d) (j14042 r d) 354184 366005 (by decide +kernel)
theorem j14044 (r : Rules) (d : Data r) : r.good 356987 365494 5623 84048 450675 :=
  r.join (j14036 r d) (j14043 r d) 356987 365494 (by decide +kernel)
theorem j14045 (r : Rules) (d : Data r) : r.good 286851 371067 89917 95618 33794 :=
  r.join (g8704_8960_3_4 r d) (g8960_9216_3_3 r d) 286851 371067 (by decide +kernel)
theorem j14046 (r : Rules) (d : Data r) : r.good 347924 371067 84053 95618 67397 :=
  r.join (j13989 r d) (j14045 r d) 347924 371067 (by decide +kernel)
theorem j14047 (r : Rules) (d : Data r) : r.good 347924 371067 84053 107610 135519 :=
  r.join (j14046 r d) (j13804 r d) 347924 371067 (by decide +kernel)
theorem j14048 (r : Rules) (d : Data r) : r.good 349617 454155 113539 119634 34468 :=
  r.join (g10752_11008_3_3 r d) (g11008_11264_2_3 r d) 349617 454155 (by decide +kernel)
theorem j14049 (r : Rules) (d : Data r) : r.good 349617 430483 107621 119634 68780 :=
  r.join (j13934 r d) (j14048 r d) 349617 430483 (by decide +kernel)
theorem j14050 (r : Rules) (d : Data r) : r.good 251014 367490 119653 125508 34616 :=
  r.join (g11264_11520_2_3 r d) (g11520_11776_2_2 r d) 251014 367490 (by decide +kernel)
theorem j14051 (r : Rules) (d : Data r) : r.good 263086 367490 119653 131544 69372 :=
  r.join (j14050 r d) (j13407 r d) 263086 367490 (by decide +kernel)
theorem j14052 (r : Rules) (d : Data r) : r.good 349617 367490 107621 131544 138152 :=
  r.join (j14049 r d) (j14051 r d) 349617 367490 (by decide +kernel)
theorem j14053 (r : Rules) (d : Data r) : r.good 349617 367490 84053 131544 273671 :=
  r.join (j14047 r d) (j14052 r d) 349617 367490 (by decide +kernel)
theorem j14054 (r : Rules) (d : Data r) : r.good 355178 523406 174469 180512 35712 :=
  r.join (g15872_16128_2_2 r d) (g16128_16384_1_2 r d) 355178 523406 (by decide +kernel)
theorem j14055 (r : Rules) (d : Data r) : r.good 355178 504968 168323 180512 71320 :=
  r.join (j13996 r d) (j14054 r d) 355178 504968 (by decide +kernel)
theorem j14056 (r : Rules) (d : Data r) : r.good 355178 467168 155723 180512 142201 :=
  r.join (j13939 r d) (j14055 r d) 355178 467168 (by decide +kernel)
theorem j14057 (r : Rules) (d : Data r) : r.good 355178 394682 131561 180512 282531 :=
  r.join (j13747 r d) (j14056 r d) 355178 394682 (by decide +kernel)
theorem j14058 (r : Rules) (d : Data r) : r.good 355178 367490 84053 180512 556202 :=
  r.join (j14053 r d) (j14057 r d) 355178 367490 (by decide +kernel)
theorem j14059 (r : Rules) (d : Data r) : r.good 356987 365494 5623 180512 1006877 :=
  r.join (j14044 r d) (j14058 r d) 356987 365494 (by decide +kernel)
theorem j14060 (r : Rules) (d : Data r) : r.good 186727 367413 180533 186728 35813 :=
  r.join (g16384_16640_1_2 r d) (g16640_16896_1_1 r d) 186727 367413 (by decide +kernel)
theorem j14061 (r : Rules) (d : Data r) : r.good 192931 367413 180533 192932 71723 :=
  r.join (j14060 r d) (j12546 r d) 192931 367413 (by decide +kernel)
theorem j14062 (r : Rules) (d : Data r) : r.good 205559 367413 180533 205560 143827 :=
  r.join (j14061 r d) (j12738 r d) 205559 367413 (by decide +kernel)
theorem j14063 (r : Rules) (d : Data r) : r.good 230471 367413 180533 230472 289097 :=
  r.join (j14062 r d) (j13035 r d) 230471 367413 (by decide +kernel)
theorem j14064 (r : Rules) (d : Data r) : r.good 281719 367413 180533 281720 583417 :=
  r.join (j14063 r d) (j13682 r d) 281719 367413 (by decide +kernel)
theorem j14065 (r : Rules) (d : Data r) : r.good 352931 692893 346447 352932 37714 :=
  r.join (g29696_29952_1_1 r d) (g29952_30208_1_1 r d) 352931 692893 (by decide +kernel)
theorem j14066 (r : Rules) (d : Data r) : r.good 357293 705877 352939 357294 24853 :=
  r.join (g30208_30464_1_1 r d) (g30464_30545_1_1 r d) 357293 705877 (by decide +kernel)
theorem j14067 (r : Rules) (d : Data r) : r.good 357293 692893 346447 357294 62567 :=
  r.join (j14065 r d) (j14066 r d) 357293 692893 (by decide +kernel)
theorem j14068 (r : Rules) (d : Data r) : r.good 357293 666865 333433 357294 137829 :=
  r.join (j14004 r d) (j14067 r d) 357293 666865 (by decide +kernel)
theorem j14069 (r : Rules) (d : Data r) : r.good 357293 563473 281737 357294 436491 :=
  r.join (j13886 r d) (j14068 r d) 357293 563473 (by decide +kernel)
theorem j14070 (r : Rules) (d : Data r) : r.good 357293 367413 180533 357294 1019908 :=
  r.join (j14064 r d) (j14069 r d) 357293 367413 (by decide +kernel)
theorem j14071 (r : Rules) (d : Data r) : r.good 357293 365494 5623 357294 2026785 :=
  r.join (j14059 r d) (j14070 r d) 357293 365494 (by decide +kernel)
theorem block360 (r : Rules) (d : Data r) : r.cover 357310 365109 :=
  r.finish (j14071 r d) 357310 365109 60 (by decide +kernel)
theorem j14072 (r : Rules) (d : Data r) : r.good 363602 373797 5857 6270 2160 :=
  r.join (g768_784_60_63 r d) (g784_814_58_61 r d) 363602 373797 (by decide +kernel)
theorem j14073 (r : Rules) (d : Data r) : r.good 364163 375703 6521 6872 2185 :=
  r.join (g841_864_54_57 r d) (g864_884_53_55 r d) 364163 375703 (by decide +kernel)
theorem j14074 (r : Rules) (d : Data r) : r.good 364163 375703 6271 6872 3549 :=
  r.join (g814_841_56_59 r d) (j14073 r d) 364163 375703 (by decide +kernel)
theorem j14075 (r : Rules) (d : Data r) : r.good 364163 373797 5857 6872 5709 :=
  r.join (j14072 r d) (j14074 r d) 364163 373797 (by decide +kernel)
theorem j14076 (r : Rules) (d : Data r) : r.good 364988 378564 6883 7194 1737 :=
  r.join (g884_902_52_54 r d) (g902_918_50_53 r d) 364988 378564 (by decide +kernel)
theorem j14077 (r : Rules) (d : Data r) : r.good 359348 374049 7481 8168 4085 :=
  r.join (g945_985_46_49 r d) (g985_1024_44_47 r d) 359348 374049 (by decide +kernel)
theorem j14078 (r : Rules) (d : Data r) : r.good 359348 374049 7207 8168 5471 :=
  r.join (g918_945_48_51 r d) (j14077 r d) 359348 374049 (by decide +kernel)
theorem j14079 (r : Rules) (d : Data r) : r.good 364988 374049 6883 8168 7208 :=
  r.join (j14076 r d) (j14078 r d) 364988 374049 (by decide +kernel)
theorem j14080 (r : Rules) (d : Data r) : r.good 364988 373797 5857 8168 12917 :=
  r.join (j14075 r d) (j14079 r d) 364988 373797 (by decide +kernel)
theorem j14081 (r : Rules) (d : Data r) : r.good 364988 373164 5741 8168 13667 :=
  r.join (g753_768_62_64 r d) (j14080 r d) 364988 373164 (by decide +kernel)
theorem j14082 (r : Rules) (d : Data r) : r.good 363221 375865 8171 8708 3077 :=
  r.join (g1024_1056_43_45 r d) (g1056_1084_41_44 r d) 363221 375865 (by decide +kernel)
theorem j14083 (r : Rules) (d : Data r) : r.good 363221 374658 8171 9152 5649 :=
  r.join (j14082 r d) (g1084_1133_39_42 r d) 363221 374658 (by decide +kernel)
theorem j14084 (r : Rules) (d : Data r) : r.good 365076 375586 9803 10464 3884 :=
  r.join (g1207_1244_36_38 r d) (g1244_1280_34_36 r d) 365076 375586 (by decide +kernel)
theorem j14085 (r : Rules) (d : Data r) : r.good 365076 375436 9157 10464 7740 :=
  r.join (g1133_1207_37_40 r d) (j14084 r d) 365076 375436 (by decide +kernel)
theorem j14086 (r : Rules) (d : Data r) : r.good 365076 374658 8171 10464 13389 :=
  r.join (j14083 r d) (j14085 r d) 365076 374658 (by decide +kernel)
theorem j14087 (r : Rules) (d : Data r) : r.good 361508 373270 11113 12912 10407 :=
  r.join (g1344_1440_30_33 r d) (g1440_1536_28_30 r d) 361508 373270 (by decide +kernel)
theorem j14088 (r : Rules) (d : Data r) : r.good 361508 373270 10477 12912 13783 :=
  r.join (g1280_1344_32_35 r d) (j14087 r d) 361508 373270 (by decide +kernel)
theorem j14089 (r : Rules) (d : Data r) : r.good 365076 373270 8171 12912 27172 :=
  r.join (j14086 r d) (j14088 r d) 365076 373270 (by decide +kernel)
theorem j14090 (r : Rules) (d : Data r) : r.good 353725 374592 12917 15350 14006 :=
  r.join (g1536_1664_25_28 r d) (g1664_1792_23_26 r d) 353725 374592 (by decide +kernel)
theorem j14091 (r : Rules) (d : Data r) : r.good 357620 382236 15359 17882 14241 :=
  r.join (g1792_1920_21_24 r d) (g1920_2048_20_22 r d) 357620 382236 (by decide +kernel)
theorem j14092 (r : Rules) (d : Data r) : r.good 357620 374592 12917 17882 28247 :=
  r.join (j14090 r d) (j14091 r d) 357620 374592 (by decide +kernel)
theorem j14093 (r : Rules) (d : Data r) : r.good 365076 373270 8171 17882 55419 :=
  r.join (j14089 r d) (j14092 r d) 365076 373270 (by decide +kernel)
theorem j14094 (r : Rules) (d : Data r) : r.good 365076 373164 5741 17882 69086 :=
  r.join (j14081 r d) (j14093 r d) 365076 373164 (by decide +kernel)
theorem j14095 (r : Rules) (d : Data r) : r.good 346783 375710 17891 22962 29257 :=
  r.join (g2048_2304_17_20 r d) (g2304_2560_15_18 r d) 346783 375710 (by decide +kernel)
theorem j14096 (r : Rules) (d : Data r) : r.good 358162 383834 22963 28184 29863 :=
  r.join (g2560_2816_14_16 r d) (g2816_3072_12_14 r d) 358162 383834 (by decide +kernel)
theorem j14097 (r : Rules) (d : Data r) : r.good 358162 375710 17891 28184 59120 :=
  r.join (j14095 r d) (j14096 r d) 358162 375710 (by decide +kernel)
theorem j14098 (r : Rules) (d : Data r) : r.good 339559 394813 28201 33488 30538 :=
  r.join (g3072_3328_11_13 r d) (g3328_3584_10_12 r d) 339559 394813 (by decide +kernel)
theorem j14099 (r : Rules) (d : Data r) : r.good 361870 398100 33493 38892 31007 :=
  r.join (g3584_3840_10_11 r d) (g3840_4096_9_10 r d) 361870 398100 (by decide +kernel)
theorem j14100 (r : Rules) (d : Data r) : r.good 361870 394813 28201 38892 61545 :=
  r.join (j14098 r d) (j14099 r d) 361870 394813 (by decide +kernel)
theorem j14101 (r : Rules) (d : Data r) : r.good 361870 375710 17891 38892 120665 :=
  r.join (j14097 r d) (j14100 r d) 361870 375710 (by decide +kernel)
theorem j14102 (r : Rules) (d : Data r) : r.good 365076 373164 5741 38892 189751 :=
  r.join (j14094 r d) (j14101 r d) 365076 373164 (by decide +kernel)
theorem j14103 (r : Rules) (d : Data r) : r.good 333006 399015 49877 55502 32120 :=
  r.join (g5120_5376_6_7 r d) (g5376_5632_6_7 r d) 333006 399015 (by decide +kernel)
theorem j14104 (r : Rules) (d : Data r) : r.good 348918 388576 49877 60962 64535 :=
  r.join (j14103 r d) (j13981 r d) 348918 388576 (by decide +kernel)
theorem j14105 (r : Rules) (d : Data r) : r.good 354184 374588 38903 60962 127746 :=
  r.join (j14038 r d) (j14104 r d) 354184 374588 (by decide +kernel)
theorem j14106 (r : Rules) (d : Data r) : r.good 333985 383033 61001 66798 32692 :=
  r.join (g6144_6400_5_6 r d) (g6400_6656_5_5 r d) 333985 383033 (by decide +kernel)
theorem j14107 (r : Rules) (d : Data r) : r.good 362345 400853 66809 72470 32946 :=
  r.join (g6656_6912_5_5 r d) (g6912_7168_5_5 r d) 362345 400853 (by decide +kernel)
theorem j14108 (r : Rules) (d : Data r) : r.good 362345 383033 61001 72470 65638 :=
  r.join (j14106 r d) (j14107 r d) 362345 383033 (by decide +kernel)
theorem j14109 (r : Rules) (d : Data r) : r.good 362345 376834 61001 84048 132214 :=
  r.join (j14108 r d) (j14041 r d) 362345 376834 (by decide +kernel)
theorem j14110 (r : Rules) (d : Data r) : r.good 362345 374588 38903 84048 259960 :=
  r.join (j14105 r d) (j14109 r d) 362345 374588 (by decide +kernel)
theorem j14111 (r : Rules) (d : Data r) : r.good 365076 373164 5741 84048 449711 :=
  r.join (j14102 r d) (j14110 r d) 365076 373164 (by decide +kernel)
theorem j14112 (r : Rules) (d : Data r) : r.good 359636 420264 84053 89910 33603 :=
  r.join (g8192_8448_4_4 r d) (g8448_8704_4_4 r d) 359636 420264 (by decide +kernel)
theorem j14113 (r : Rules) (d : Data r) : r.good 286851 449584 89917 95618 33794 :=
  r.join (g8704_8960_3_4 r d) (g8960_9216_3_4 r d) 286851 449584 (by decide +kernel)
theorem j14114 (r : Rules) (d : Data r) : r.good 359636 420264 84053 95618 67397 :=
  r.join (j14112 r d) (j14113 r d) 359636 420264 (by decide +kernel)
theorem j14115 (r : Rules) (d : Data r) : r.good 359636 382483 84053 107610 135519 :=
  r.join (j14114 r d) (j13804 r d) 359636 382483 (by decide +kernel)
theorem j14116 (r : Rules) (d : Data r) : r.good 358899 454155 113539 119634 34468 :=
  r.join (g10752_11008_3_3 r d) (g11008_11264_3_3 r d) 358899 454155 (by decide +kernel)
theorem j14117 (r : Rules) (d : Data r) : r.good 358899 430483 107621 119634 68780 :=
  r.join (j13934 r d) (j14116 r d) 358899 430483 (by decide +kernel)
theorem j14118 (r : Rules) (d : Data r) : r.good 251014 478611 119653 125508 34616 :=
  r.join (g11264_11520_2_3 r d) (g11520_11776_2_3 r d) 251014 478611 (by decide +kernel)
theorem j14119 (r : Rules) (d : Data r) : r.good 263086 376526 119653 131544 69372 :=
  r.join (j14118 r d) (j13407 r d) 263086 376526 (by decide +kernel)
theorem j14120 (r : Rules) (d : Data r) : r.good 358899 376526 107621 131544 138152 :=
  r.join (j14117 r d) (j14119 r d) 358899 376526 (by decide +kernel)
theorem j14121 (r : Rules) (d : Data r) : r.good 359636 376526 84053 131544 273671 :=
  r.join (j14115 r d) (j14120 r d) 359636 376526 (by decide +kernel)
theorem j14122 (r : Rules) (d : Data r) : r.good 361022 523406 174469 180512 35712 :=
  r.join (g15872_16128_2_2 r d) (g16128_16384_2_2 r d) 361022 523406 (by decide +kernel)
theorem j14123 (r : Rules) (d : Data r) : r.good 361022 504968 168323 180512 71320 :=
  r.join (j13996 r d) (j14122 r d) 361022 504968 (by decide +kernel)
theorem j14124 (r : Rules) (d : Data r) : r.good 361022 467168 155723 180512 142201 :=
  r.join (j13939 r d) (j14123 r d) 361022 467168 (by decide +kernel)
theorem j14125 (r : Rules) (d : Data r) : r.good 361022 394682 131561 180512 282531 :=
  r.join (j13747 r d) (j14124 r d) 361022 394682 (by decide +kernel)
theorem j14126 (r : Rules) (d : Data r) : r.good 361022 376526 84053 180512 556202 :=
  r.join (j14121 r d) (j14125 r d) 361022 376526 (by decide +kernel)
theorem j14127 (r : Rules) (d : Data r) : r.good 365076 373164 5741 180512 1005913 :=
  r.join (j14111 r d) (j14126 r d) 365076 373164 (by decide +kernel)
theorem j14128 (r : Rules) (d : Data r) : r.good 186727 541598 180533 186728 35813 :=
  r.join (g16384_16640_1_2 r d) (g16640_16896_1_2 r d) 186727 541598 (by decide +kernel)
theorem j14129 (r : Rules) (d : Data r) : r.good 192931 373465 180533 192932 71723 :=
  r.join (j14128 r d) (j12546 r d) 192931 373465 (by decide +kernel)
theorem j14130 (r : Rules) (d : Data r) : r.good 205559 373465 180533 205560 143827 :=
  r.join (j14129 r d) (j12738 r d) 205559 373465 (by decide +kernel)
theorem j14131 (r : Rules) (d : Data r) : r.good 230471 373465 180533 230472 289097 :=
  r.join (j14130 r d) (j13035 r d) 230471 373465 (by decide +kernel)
theorem j14132 (r : Rules) (d : Data r) : r.good 281719 373465 180533 281720 583417 :=
  r.join (j14131 r d) (j13682 r d) 281719 373465 (by decide +kernel)
theorem j14133 (r : Rules) (d : Data r) : r.good 359419 705877 352939 359420 37768 :=
  r.join (g30208_30464_1_1 r d) (g30464_30720_1_1 r d) 359419 705877 (by decide +kernel)
theorem j14134 (r : Rules) (d : Data r) : r.good 359419 692893 346447 359420 75482 :=
  r.join (j14065 r d) (j14133 r d) 359419 692893 (by decide +kernel)
theorem j14135 (r : Rules) (d : Data r) : r.good 359419 666865 333433 359420 150744 :=
  r.join (j14004 r d) (j14134 r d) 359419 666865 (by decide +kernel)
theorem j14136 (r : Rules) (d : Data r) : r.good 365107 718881 359441 365108 31614 :=
  r.join (g30720_30976_1_1 r d) (g30976_31148_1_1 r d) 365107 718881 (by decide +kernel)
theorem j14137 (r : Rules) (d : Data r) : r.good 365107 666865 333433 365108 182358 :=
  r.join (j14135 r d) (j14136 r d) 365107 666865 (by decide +kernel)
theorem j14138 (r : Rules) (d : Data r) : r.good 365107 563473 281737 365108 481020 :=
  r.join (j13886 r d) (j14137 r d) 365107 563473 (by decide +kernel)
theorem j14139 (r : Rules) (d : Data r) : r.good 365107 373465 180533 365108 1064437 :=
  r.join (j14132 r d) (j14138 r d) 365107 373465 (by decide +kernel)
theorem j14140 (r : Rules) (d : Data r) : r.good 365107 373164 5741 365108 2070350 :=
  r.join (j14127 r d) (j14139 r d) 365107 373164 (by decide +kernel)
theorem block361 (r : Rules) (d : Data r) : r.cover 365110 372909 :=
  r.finish (j14140 r d) 365110 372909 60 (by decide +kernel)
theorem j14141 (r : Rules) (d : Data r) : r.good 368580 380964 5861 6144 1456 :=
  r.join (g769_785_61_64 r d) (g785_800_60_63 r d) 368580 380964 (by decide +kernel)
theorem j14142 (r : Rules) (d : Data r) : r.good 368938 380964 5861 6362 2767 :=
  r.join (j14141 r d) (g800_828_58_61 r d) 368938 380964 (by decide +kernel)
theorem j14143 (r : Rules) (d : Data r) : r.good 369992 382019 6367 6804 2384 :=
  r.join (g828_853_56_59 r d) (g853_875_54_57 r d) 369992 382019 (by decide +kernel)
theorem j14144 (r : Rules) (d : Data r) : r.good 369992 380964 5861 6804 5151 :=
  r.join (j14142 r d) (j14143 r d) 369992 380964 (by decide +kernel)
theorem j14145 (r : Rules) (d : Data r) : r.good 371650 382087 6823 7434 3376 :=
  r.join (g875_913_52_55 r d) (g913_941_50_53 r d) 371650 382087 (by decide +kernel)
theorem j14146 (r : Rules) (d : Data r) : r.good 367515 382223 7759 8168 2125 :=
  r.join (g983_1004_46_49 r d) (g1004_1024_45_47 r d) 367515 382223 (by decide +kernel)
theorem j14147 (r : Rules) (d : Data r) : r.good 372336 382223 7451 8168 4290 :=
  r.join (g941_983_48_51 r d) (j14146 r d) 372336 382223 (by decide +kernel)
theorem j14148 (r : Rules) (d : Data r) : r.good 372336 382087 6823 8168 7666 :=
  r.join (j14145 r d) (j14147 r d) 372336 382087 (by decide +kernel)
theorem j14149 (r : Rules) (d : Data r) : r.good 372336 380964 5861 8168 12817 :=
  r.join (j14144 r d) (j14148 r d) 372336 380964 (by decide +kernel)
theorem j14150 (r : Rules) (d : Data r) : r.good 371668 380744 8171 8952 4545 :=
  r.join (g1024_1056_44_46 r d) (g1056_1112_41_44 r d) 371668 380744 (by decide +kernel)
theorem j14151 (r : Rules) (d : Data r) : r.good 366205 382980 9341 10464 6634 :=
  r.join (g1154_1217_37_40 r d) (g1217_1280_35_38 r d) 366205 382980 (by decide +kernel)
theorem j14152 (r : Rules) (d : Data r) : r.good 366205 382980 8963 10464 8844 :=
  r.join (g1112_1154_39_42 r d) (j14151 r d) 366205 382980 (by decide +kernel)
theorem j14153 (r : Rules) (d : Data r) : r.good 371668 380744 8171 10464 13389 :=
  r.join (j14150 r d) (j14152 r d) 371668 380744 (by decide +kernel)
theorem j14154 (r : Rules) (d : Data r) : r.good 370528 387648 10477 11580 5961 :=
  r.join (g1280_1344_33_36 r d) (g1344_1392_32_34 r d) 370528 387648 (by decide +kernel)
theorem j14155 (r : Rules) (d : Data r) : r.good 367590 382370 11587 12912 7822 :=
  r.join (g1392_1464_30_32 r d) (g1464_1536_28_31 r d) 367590 382370 (by decide +kernel)
theorem j14156 (r : Rules) (d : Data r) : r.good 370528 382370 10477 12912 13783 :=
  r.join (j14154 r d) (j14155 r d) 370528 382370 (by decide +kernel)
theorem j14157 (r : Rules) (d : Data r) : r.good 371668 380744 8171 12912 27172 :=
  r.join (j14153 r d) (j14156 r d) 371668 380744 (by decide +kernel)
theorem j14158 (r : Rules) (d : Data r) : r.good 368376 382130 12917 15350 14061 :=
  r.join (g1536_1664_26_29 r d) (g1664_1792_24_26 r d) 368376 382130 (by decide +kernel)
theorem j14159 (r : Rules) (d : Data r) : r.good 365354 382236 15359 17882 14241 :=
  r.join (g1792_1920_22_24 r d) (g1920_2048_20_22 r d) 365354 382236 (by decide +kernel)
theorem j14160 (r : Rules) (d : Data r) : r.good 368376 382130 12917 17882 28302 :=
  r.join (j14158 r d) (j14159 r d) 368376 382130 (by decide +kernel)
theorem j14161 (r : Rules) (d : Data r) : r.good 371668 380744 8171 17882 55474 :=
  r.join (j14157 r d) (j14160 r d) 371668 380744 (by decide +kernel)
theorem j14162 (r : Rules) (d : Data r) : r.good 372336 380744 5861 17882 68291 :=
  r.join (j14149 r d) (j14161 r d) 372336 380744 (by decide +kernel)
theorem j14163 (r : Rules) (d : Data r) : r.good 367376 387732 17891 22962 29257 :=
  r.join (g2048_2304_18_21 r d) (g2304_2560_16_18 r d) 367376 387732 (by decide +kernel)
theorem j14164 (r : Rules) (d : Data r) : r.good 366379 383834 22963 28184 29863 :=
  r.join (g2560_2816_14_16 r d) (g2816_3072_13_14 r d) 366379 383834 (by decide +kernel)
theorem j14165 (r : Rules) (d : Data r) : r.good 367376 383834 17891 28184 59120 :=
  r.join (j14163 r d) (j14164 r d) 367376 383834 (by decide +kernel)
theorem j14166 (r : Rules) (d : Data r) : r.good 370428 394813 28201 33488 30538 :=
  r.join (g3072_3328_12_13 r d) (g3328_3584_11_12 r d) 370428 394813 (by decide +kernel)
theorem j14167 (r : Rules) (d : Data r) : r.good 370428 394813 28201 38892 61545 :=
  r.join (j14166 r d) (j14099 r d) 370428 394813 (by decide +kernel)
theorem j14168 (r : Rules) (d : Data r) : r.good 370428 383834 17891 38892 120665 :=
  r.join (j14165 r d) (j14167 r d) 370428 383834 (by decide +kernel)
theorem j14169 (r : Rules) (d : Data r) : r.good 372336 380744 5861 38892 188956 :=
  r.join (j14162 r d) (j14168 r d) 372336 380744 (by decide +kernel)
theorem j14170 (r : Rules) (d : Data r) : r.good 354184 389029 38903 44274 31421 :=
  r.join (g4096_4352_8_9 r d) (g4352_4608_8_9 r d) 354184 389029 (by decide +kernel)
theorem j14171 (r : Rules) (d : Data r) : r.good 349097 398510 44279 49872 31790 :=
  r.join (g4608_4864_7_8 r d) (g4864_5120_7_8 r d) 349097 398510 (by decide +kernel)
theorem j14172 (r : Rules) (d : Data r) : r.good 354184 389029 38903 49872 63211 :=
  r.join (j14170 r d) (j14171 r d) 354184 389029 (by decide +kernel)
theorem j14173 (r : Rules) (d : Data r) : r.good 368711 399015 49877 55502 32120 :=
  r.join (g5120_5376_7_7 r d) (g5376_5632_6_7 r d) 368711 399015 (by decide +kernel)
theorem j14174 (r : Rules) (d : Data r) : r.good 365766 388576 55511 60962 32415 :=
  r.join (g5632_5888_6_6 r d) (g5888_6144_6_6 r d) 365766 388576 (by decide +kernel)
theorem j14175 (r : Rules) (d : Data r) : r.good 368711 388576 49877 60962 64535 :=
  r.join (j14173 r d) (j14174 r d) 368711 388576 (by decide +kernel)
theorem j14176 (r : Rules) (d : Data r) : r.good 368711 388576 38903 60962 127746 :=
  r.join (j14172 r d) (j14175 r d) 368711 388576 (by decide +kernel)
theorem j14177 (r : Rules) (d : Data r) : r.good 312812 434885 72481 78204 33179 :=
  r.join (g7168_7424_4_5 r d) (g7424_7680_4_5 r d) 312812 434885 (by decide +kernel)
theorem j14178 (r : Rules) (d : Data r) : r.good 336188 391144 72481 84048 66576 :=
  r.join (j14177 r d) (j13926 r d) 336188 391144 (by decide +kernel)
theorem j14179 (r : Rules) (d : Data r) : r.good 362345 383033 61001 84048 132214 :=
  r.join (j14108 r d) (j14178 r d) 362345 383033 (by decide +kernel)
theorem j14180 (r : Rules) (d : Data r) : r.good 368711 383033 38903 84048 259960 :=
  r.join (j14176 r d) (j14179 r d) 368711 383033 (by decide +kernel)
theorem j14181 (r : Rules) (d : Data r) : r.good 372336 380744 5861 84048 448916 :=
  r.join (j14169 r d) (j14180 r d) 372336 380744 (by decide +kernel)
theorem j14182 (r : Rules) (d : Data r) : r.good 371044 449584 89917 95618 33794 :=
  r.join (g8704_8960_4_4 r d) (g8960_9216_3_4 r d) 371044 449584 (by decide +kernel)
theorem j14183 (r : Rules) (d : Data r) : r.good 371044 420264 84053 95618 67397 :=
  r.join (j14112 r d) (j14182 r d) 371044 420264 (by decide +kernel)
theorem j14184 (r : Rules) (d : Data r) : r.good 371044 382483 84053 107610 135519 :=
  r.join (j14183 r d) (j13804 r d) 371044 382483 (by decide +kernel)
theorem j14185 (r : Rules) (d : Data r) : r.good 367467 478611 119653 125508 34616 :=
  r.join (g11264_11520_3_3 r d) (g11520_11776_2_3 r d) 367467 478611 (by decide +kernel)
theorem j14186 (r : Rules) (d : Data r) : r.good 263086 385556 125509 131544 34756 :=
  r.join (g11776_12032_2_3 r d) (g12032_12288_2_2 r d) 263086 385556 (by decide +kernel)
theorem j14187 (r : Rules) (d : Data r) : r.good 367467 385556 119653 131544 69372 :=
  r.join (j14185 r d) (j14186 r d) 367467 385556 (by decide +kernel)
theorem j14188 (r : Rules) (d : Data r) : r.good 367467 385556 107621 131544 138152 :=
  r.join (j14117 r d) (j14187 r d) 367467 385556 (by decide +kernel)
theorem j14189 (r : Rules) (d : Data r) : r.good 371044 382483 84053 131544 273671 :=
  r.join (j14184 r d) (j14188 r d) 371044 382483 (by decide +kernel)
theorem j14190 (r : Rules) (d : Data r) : r.good 371044 382483 84053 180512 556202 :=
  r.join (j14189 r d) (j14125 r d) 371044 382483 (by decide +kernel)
theorem j14191 (r : Rules) (d : Data r) : r.good 372336 380744 5861 180512 1005118 :=
  r.join (j14181 r d) (j14190 r d) 372336 380744 (by decide +kernel)
theorem j14192 (r : Rules) (d : Data r) : r.good 367394 541598 180533 186728 35813 :=
  r.join (g16384_16640_2_2 r d) (g16640_16896_1_2 r d) 367394 541598 (by decide +kernel)
theorem j14193 (r : Rules) (d : Data r) : r.good 192931 560198 186733 192932 35910 :=
  r.join (g16896_17152_1_2 r d) (g17152_17408_1_2 r d) 192931 560198 (by decide +kernel)
theorem j14194 (r : Rules) (d : Data r) : r.good 367394 541598 180533 192932 71723 :=
  r.join (j14192 r d) (j14193 r d) 367394 541598 (by decide +kernel)
theorem j14195 (r : Rules) (d : Data r) : r.good 367394 385897 180533 205560 143827 :=
  r.join (j14194 r d) (j12738 r d) 367394 385897 (by decide +kernel)
theorem j14196 (r : Rules) (d : Data r) : r.good 367394 385897 180533 230472 289097 :=
  r.join (j14195 r d) (j13035 r d) 367394 385897 (by decide +kernel)
theorem j14197 (r : Rules) (d : Data r) : r.good 367394 385897 180533 281720 583417 :=
  r.join (j14196 r d) (j13682 r d) 367394 385897 (by decide +kernel)
theorem j14198 (r : Rules) (d : Data r) : r.good 366169 718881 359441 366170 37824 :=
  r.join (g30720_30976_1_1 r d) (g30976_31232_1_1 r d) 366169 718881 (by decide +kernel)
theorem j14199 (r : Rules) (d : Data r) : r.good 372901 732345 366173 372902 37730 :=
  r.join (g31232_31488_1_1 r d) (g31488_31742_1_1 r d) 372901 732345 (by decide +kernel)
theorem j14200 (r : Rules) (d : Data r) : r.good 372901 718881 359441 372902 75554 :=
  r.join (j14198 r d) (j14199 r d) 372901 718881 (by decide +kernel)
theorem j14201 (r : Rules) (d : Data r) : r.good 372901 666865 333433 372902 226298 :=
  r.join (j14135 r d) (j14200 r d) 372901 666865 (by decide +kernel)
theorem j14202 (r : Rules) (d : Data r) : r.good 372901 563473 281737 372902 524960 :=
  r.join (j13886 r d) (j14201 r d) 372901 563473 (by decide +kernel)
theorem j14203 (r : Rules) (d : Data r) : r.good 372901 385897 180533 372902 1108377 :=
  r.join (j14197 r d) (j14202 r d) 372901 385897 (by decide +kernel)
theorem j14204 (r : Rules) (d : Data r) : r.good 372901 380744 5861 372902 2113495 :=
  r.join (j14191 r d) (j14203 r d) 372901 380744 (by decide +kernel)
theorem block362 (r : Rules) (d : Data r) : r.cover 372910 380709 :=
  r.finish (j14204 r d) 372910 380709 60 (by decide +kernel)
theorem j14205 (r : Rules) (d : Data r) : r.good 380580 388764 5981 6344 2064 :=
  r.join (g780_796_62_64 r d) (g796_825_60_63 r d) 380580 388764 (by decide +kernel)
theorem j14206 (r : Rules) (d : Data r) : r.good 375202 393885 6353 6578 1265 :=
  r.join (g825_838_58_61 r d) (g838_850_57_60 r d) 375202 393885 (by decide +kernel)
theorem j14207 (r : Rules) (d : Data r) : r.good 379736 393877 6581 6950 2035 :=
  r.join (g850_872_56_59 r d) (g872_891_54_57 r d) 379736 393877 (by decide +kernel)
theorem j14208 (r : Rules) (d : Data r) : r.good 379736 393877 6353 6950 3300 :=
  r.join (j14206 r d) (j14207 r d) 379736 393877 (by decide +kernel)
theorem j14209 (r : Rules) (d : Data r) : r.good 380580 388764 5981 6950 5364 :=
  r.join (j14205 r d) (j14208 r d) 380580 388764 (by decide +kernel)
theorem j14210 (r : Rules) (d : Data r) : r.good 376636 389703 6959 7508 3024 :=
  r.join (g891_925_52_55 r d) (g925_950_50_53 r d) 376636 389703 (by decide +kernel)
theorem j14211 (r : Rules) (d : Data r) : r.good 375682 390883 7517 8168 3827 :=
  r.join (g950_987_48_51 r d) (g987_1024_46_49 r d) 375682 390883 (by decide +kernel)
theorem j14212 (r : Rules) (d : Data r) : r.good 376636 389703 6959 8168 6851 :=
  r.join (j14210 r d) (j14211 r d) 376636 389703 (by decide +kernel)
theorem j14213 (r : Rules) (d : Data r) : r.good 380580 388764 5981 8168 12215 :=
  r.join (j14209 r d) (j14212 r d) 380580 388764 (by decide +kernel)
theorem j14214 (r : Rules) (d : Data r) : r.good 380115 389205 8171 8952 4545 :=
  r.join (g1024_1056_45_47 r d) (g1056_1112_42_45 r d) 380115 389205 (by decide +kernel)
theorem j14215 (r : Rules) (d : Data r) : r.good 376668 392321 9341 10464 6634 :=
  r.join (g1154_1217_38_41 r d) (g1217_1280_36_39 r d) 376668 392321 (by decide +kernel)
theorem j14216 (r : Rules) (d : Data r) : r.good 376668 392321 8963 10464 8844 :=
  r.join (g1112_1154_40_43 r d) (j14215 r d) 376668 392321 (by decide +kernel)
theorem j14217 (r : Rules) (d : Data r) : r.good 380115 389205 8171 10464 13389 :=
  r.join (j14214 r d) (j14216 r d) 380115 389205 (by decide +kernel)
theorem j14218 (r : Rules) (d : Data r) : r.good 374419 388954 11113 12912 10407 :=
  r.join (g1344_1440_31_34 r d) (g1440_1536_29_32 r d) 374419 388954 (by decide +kernel)
theorem j14219 (r : Rules) (d : Data r) : r.good 377162 388954 10477 12912 13783 :=
  r.join (g1280_1344_34_37 r d) (j14218 r d) 377162 388954 (by decide +kernel)
theorem j14220 (r : Rules) (d : Data r) : r.good 380115 388954 8171 12912 27172 :=
  r.join (j14217 r d) (j14219 r d) 380115 388954 (by decide +kernel)
theorem j14221 (r : Rules) (d : Data r) : r.good 376454 391202 13523 15350 10612 :=
  r.join (g1600_1696_26_28 r d) (g1696_1792_24_26 r d) 376454 391202 (by decide +kernel)
theorem j14222 (r : Rules) (d : Data r) : r.good 378364 391202 12917 15350 14061 :=
  r.join (g1536_1600_28_30 r d) (j14221 r d) 378364 391202 (by decide +kernel)
theorem j14223 (r : Rules) (d : Data r) : r.good 375501 398855 15359 17882 14241 :=
  r.join (g1792_1920_22_25 r d) (g1920_2048_21_23 r d) 375501 398855 (by decide +kernel)
theorem j14224 (r : Rules) (d : Data r) : r.good 378364 391202 12917 17882 28302 :=
  r.join (j14222 r d) (j14223 r d) 378364 391202 (by decide +kernel)
theorem j14225 (r : Rules) (d : Data r) : r.good 380115 388954 8171 17882 55474 :=
  r.join (j14220 r d) (j14224 r d) 380115 388954 (by decide +kernel)
theorem j14226 (r : Rules) (d : Data r) : r.good 380580 388764 5981 17882 67689 :=
  r.join (j14213 r d) (j14225 r d) 380580 388764 (by decide +kernel)
theorem j14227 (r : Rules) (d : Data r) : r.good 367376 393601 17891 22962 29257 :=
  r.join (g2048_2304_18_21 r d) (g2304_2560_16_19 r d) 367376 393601 (by decide +kernel)
theorem j14228 (r : Rules) (d : Data r) : r.good 366379 390370 22963 28184 29863 :=
  r.join (g2560_2816_14_16 r d) (g2816_3072_13_15 r d) 366379 390370 (by decide +kernel)
theorem j14229 (r : Rules) (d : Data r) : r.good 367376 390370 17891 28184 59120 :=
  r.join (j14227 r d) (j14228 r d) 367376 390370 (by decide +kernel)
theorem j14230 (r : Rules) (d : Data r) : r.good 370428 390370 17891 38892 120665 :=
  r.join (j14229 r d) (j14167 r d) 370428 390370 (by decide +kernel)
theorem j14231 (r : Rules) (d : Data r) : r.good 380580 388764 5981 38892 188354 :=
  r.join (j14226 r d) (j14230 r d) 380580 388764 (by decide +kernel)
theorem j14232 (r : Rules) (d : Data r) : r.good 374553 389029 38903 44274 31421 :=
  r.join (g4096_4352_9_9 r d) (g4352_4608_8_9 r d) 374553 389029 (by decide +kernel)
theorem j14233 (r : Rules) (d : Data r) : r.good 377176 398510 44279 49872 31790 :=
  r.join (g4608_4864_8_8 r d) (g4864_5120_7_8 r d) 377176 398510 (by decide +kernel)
theorem j14234 (r : Rules) (d : Data r) : r.good 377176 389029 38903 49872 63211 :=
  r.join (j14232 r d) (j14233 r d) 377176 389029 (by decide +kernel)
theorem j14235 (r : Rules) (d : Data r) : r.good 377176 388576 38903 60962 127746 :=
  r.join (j14234 r d) (j14175 r d) 377176 388576 (by decide +kernel)
theorem j14236 (r : Rules) (d : Data r) : r.good 333985 427006 61001 66798 32692 :=
  r.join (g6144_6400_5_6 r d) (g6400_6656_5_6 r d) 333985 427006 (by decide +kernel)
theorem j14237 (r : Rules) (d : Data r) : r.good 362345 400853 61001 72470 65638 :=
  r.join (j14236 r d) (j14107 r d) 362345 400853 (by decide +kernel)
theorem j14238 (r : Rules) (d : Data r) : r.good 376765 434885 72481 78204 33179 :=
  r.join (g7168_7424_5_5 r d) (g7424_7680_4_5 r d) 376765 434885 (by decide +kernel)
theorem j14239 (r : Rules) (d : Data r) : r.good 376765 391144 72481 84048 66576 :=
  r.join (j14238 r d) (j13926 r d) 376765 391144 (by decide +kernel)
theorem j14240 (r : Rules) (d : Data r) : r.good 376765 391144 61001 84048 132214 :=
  r.join (j14237 r d) (j14239 r d) 376765 391144 (by decide +kernel)
theorem j14241 (r : Rules) (d : Data r) : r.good 377176 388576 38903 84048 259960 :=
  r.join (j14235 r d) (j14240 r d) 377176 388576 (by decide +kernel)
theorem j14242 (r : Rules) (d : Data r) : r.good 380580 388576 5981 84048 448314 :=
  r.join (j14231 r d) (j14241 r d) 380580 388576 (by decide +kernel)
theorem j14243 (r : Rules) (d : Data r) : r.good 304743 394755 95621 101582 33975 :=
  r.join (g9216_9472_3_4 r d) (g9472_9728_3_3 r d) 304743 394755 (by decide +kernel)
theorem j14244 (r : Rules) (d : Data r) : r.good 322827 394755 95621 107610 68122 :=
  r.join (j14243 r d) (j13803 r d) 322827 394755 (by decide +kernel)
theorem j14245 (r : Rules) (d : Data r) : r.good 371044 394755 84053 107610 135519 :=
  r.join (j14183 r d) (j14244 r d) 371044 394755 (by decide +kernel)
theorem j14246 (r : Rules) (d : Data r) : r.good 376521 478611 119653 125508 34616 :=
  r.join (g11264_11520_3_3 r d) (g11520_11776_3_3 r d) 376521 478611 (by decide +kernel)
theorem j14247 (r : Rules) (d : Data r) : r.good 263086 502035 125509 131544 34756 :=
  r.join (g11776_12032_2_3 r d) (g12032_12288_2_3 r d) 263086 502035 (by decide +kernel)
theorem j14248 (r : Rules) (d : Data r) : r.good 376521 478611 119653 131544 69372 :=
  r.join (j14246 r d) (j14247 r d) 376521 478611 (by decide +kernel)
theorem j14249 (r : Rules) (d : Data r) : r.good 376521 430483 107621 131544 138152 :=
  r.join (j14117 r d) (j14248 r d) 376521 430483 (by decide +kernel)
theorem j14250 (r : Rules) (d : Data r) : r.good 376521 394755 84053 131544 273671 :=
  r.join (j14245 r d) (j14249 r d) 376521 394755 (by decide +kernel)
theorem j14251 (r : Rules) (d : Data r) : r.good 376521 394682 84053 180512 556202 :=
  r.join (j14250 r d) (j14125 r d) 376521 394682 (by decide +kernel)
theorem j14252 (r : Rules) (d : Data r) : r.good 380580 388576 5981 180512 1004516 :=
  r.join (j14242 r d) (j14251 r d) 380580 388576 (by decide +kernel)
theorem j14253 (r : Rules) (d : Data r) : r.good 373454 541598 180533 186728 35813 :=
  r.join (g16384_16640_2_2 r d) (g16640_16896_2_2 r d) 373454 541598 (by decide +kernel)
theorem j14254 (r : Rules) (d : Data r) : r.good 379646 560198 186733 192932 35910 :=
  r.join (g16896_17152_2_2 r d) (g17152_17408_1_2 r d) 379646 560198 (by decide +kernel)
theorem j14255 (r : Rules) (d : Data r) : r.good 379646 541598 180533 192932 71723 :=
  r.join (j14253 r d) (j14254 r d) 379646 541598 (by decide +kernel)
theorem j14256 (r : Rules) (d : Data r) : r.good 199211 392173 192949 199212 36005 :=
  r.join (g17408_17664_1_2 r d) (g17664_17920_1_1 r d) 199211 392173 (by decide +kernel)
theorem j14257 (r : Rules) (d : Data r) : r.good 205559 392173 192949 205560 72104 :=
  r.join (j14256 r d) (j12737 r d) 205559 392173 (by decide +kernel)
theorem j14258 (r : Rules) (d : Data r) : r.good 379646 392173 180533 205560 143827 :=
  r.join (j14255 r d) (j14257 r d) 379646 392173 (by decide +kernel)
theorem j14259 (r : Rules) (d : Data r) : r.good 379646 392173 180533 230472 289097 :=
  r.join (j14258 r d) (j13035 r d) 379646 392173 (by decide +kernel)
theorem j14260 (r : Rules) (d : Data r) : r.good 379646 392173 180533 281720 583417 :=
  r.join (j14259 r d) (j13682 r d) 379646 392173 (by decide +kernel)
theorem j14261 (r : Rules) (d : Data r) : r.good 372941 732345 366173 372942 37878 :=
  r.join (g31232_31488_1_1 r d) (g31488_31744_1_1 r d) 372941 732345 (by decide +kernel)
theorem j14262 (r : Rules) (d : Data r) : r.good 372941 718881 359441 372942 75702 :=
  r.join (j14198 r d) (j14261 r d) 372941 718881 (by decide +kernel)
theorem j14263 (r : Rules) (d : Data r) : r.good 379499 745885 372943 379500 37931 :=
  r.join (g31744_32000_1_1 r d) (g32000_32256_1_1 r d) 379499 745885 (by decide +kernel)
theorem j14264 (r : Rules) (d : Data r) : r.good 380707 745885 372943 380708 44826 :=
  r.join (j14263 r d) (g32256_32349_1_1 r d) 380707 745885 (by decide +kernel)
theorem j14265 (r : Rules) (d : Data r) : r.good 380707 718881 359441 380708 120528 :=
  r.join (j14262 r d) (j14264 r d) 380707 718881 (by decide +kernel)
theorem j14266 (r : Rules) (d : Data r) : r.good 380707 666865 333433 380708 271272 :=
  r.join (j14135 r d) (j14265 r d) 380707 666865 (by decide +kernel)
theorem j14267 (r : Rules) (d : Data r) : r.good 380707 563473 281737 380708 569934 :=
  r.join (j13886 r d) (j14266 r d) 380707 563473 (by decide +kernel)
theorem j14268 (r : Rules) (d : Data r) : r.good 380707 392173 180533 380708 1153351 :=
  r.join (j14260 r d) (j14267 r d) 380707 392173 (by decide +kernel)
theorem j14269 (r : Rules) (d : Data r) : r.good 380707 388576 5981 380708 2157867 :=
  r.join (j14252 r d) (j14268 r d) 380707 388576 (by decide +kernel)
theorem block363 (r : Rules) (d : Data r) : r.cover 380710 388510 :=
  r.finish (j14269 r d) 380710 388510 60 (by decide +kernel)
theorem j14270 (r : Rules) (d : Data r) : r.good 386403 400078 6577 6950 2086 :=
  r.join (g849_871_57_60 r d) (g871_891_55_58 r d) 386403 400078 (by decide +kernel)
theorem j14271 (r : Rules) (d : Data r) : r.good 387689 399230 6337 6950 3301 :=
  r.join (g823_849_59_62 r d) (j14270 r d) 387689 399230 (by decide +kernel)
theorem j14272 (r : Rules) (d : Data r) : r.good 387689 396564 6101 6950 4662 :=
  r.join (g794_823_61_64 r d) (j14271 r d) 387689 396564 (by decide +kernel)
theorem j14273 (r : Rules) (d : Data r) : r.good 383879 396662 6959 7508 3024 :=
  r.join (g891_925_53_56 r d) (g925_950_51_54 r d) 383879 396662 (by decide +kernel)
theorem j14274 (r : Rules) (d : Data r) : r.good 383849 398400 7517 8168 3775 :=
  r.join (g950_987_49_52 r d) (g987_1024_47_50 r d) 383849 398400 (by decide +kernel)
theorem j14275 (r : Rules) (d : Data r) : r.good 383879 396662 6959 8168 6799 :=
  r.join (j14273 r d) (j14274 r d) 383879 396662 (by decide +kernel)
theorem j14276 (r : Rules) (d : Data r) : r.good 387689 396564 6101 8168 11461 :=
  r.join (j14272 r d) (j14275 r d) 387689 396564 (by decide +kernel)
theorem j14277 (r : Rules) (d : Data r) : r.good 384893 397666 8171 8952 4493 :=
  r.join (g1024_1056_45_48 r d) (g1056_1112_43_46 r d) 384893 397666 (by decide +kernel)
theorem j14278 (r : Rules) (d : Data r) : r.good 387131 401662 9341 10464 6634 :=
  r.join (g1154_1217_39_42 r d) (g1217_1280_37_40 r d) 387131 401662 (by decide +kernel)
theorem j14279 (r : Rules) (d : Data r) : r.good 387131 401662 8963 10464 8844 :=
  r.join (g1112_1154_41_44 r d) (j14278 r d) 387131 401662 (by decide +kernel)
theorem j14280 (r : Rules) (d : Data r) : r.good 387131 397666 8171 10464 13337 :=
  r.join (j14277 r d) (j14279 r d) 387131 397666 (by decide +kernel)
theorem j14281 (r : Rules) (d : Data r) : r.good 387330 397352 11113 12912 10407 :=
  r.join (g1344_1440_32_35 r d) (g1440_1536_30_32 r d) 387330 397352 (by decide +kernel)
theorem j14282 (r : Rules) (d : Data r) : r.good 388255 397352 10477 12912 13836 :=
  r.join (g1280_1344_35_37 r d) (j14281 r d) 388255 397352 (by decide +kernel)
theorem j14283 (r : Rules) (d : Data r) : r.good 388255 397352 8171 12912 27173 :=
  r.join (j14280 r d) (j14282 r d) 388255 397352 (by decide +kernel)
theorem j14284 (r : Rules) (d : Data r) : r.good 383725 400426 12917 15350 14061 :=
  r.join (g1536_1664_27_30 r d) (g1664_1792_25_28 r d) 383725 400426 (by decide +kernel)
theorem j14285 (r : Rules) (d : Data r) : r.good 381961 398855 15359 17882 14241 :=
  r.join (g1792_1920_23_25 r d) (g1920_2048_21_23 r d) 381961 398855 (by decide +kernel)
theorem j14286 (r : Rules) (d : Data r) : r.good 383725 398855 12917 17882 28302 :=
  r.join (j14284 r d) (j14285 r d) 383725 398855 (by decide +kernel)
theorem j14287 (r : Rules) (d : Data r) : r.good 388255 397352 8171 17882 55475 :=
  r.join (j14283 r d) (j14286 r d) 388255 397352 (by decide +kernel)
theorem j14288 (r : Rules) (d : Data r) : r.good 388255 396564 6101 17882 66936 :=
  r.join (j14276 r d) (j14287 r d) 388255 396564 (by decide +kernel)
theorem j14289 (r : Rules) (d : Data r) : r.good 387581 408139 17891 22962 29257 :=
  r.join (g2048_2304_19_22 r d) (g2304_2560_16_19 r d) 387581 408139 (by decide +kernel)
theorem j14290 (r : Rules) (d : Data r) : r.good 383745 409423 22963 28184 29863 :=
  r.join (g2560_2816_15_17 r d) (g2816_3072_13_15 r d) 383745 409423 (by decide +kernel)
theorem j14291 (r : Rules) (d : Data r) : r.good 387581 408139 17891 28184 59120 :=
  r.join (j14289 r d) (j14290 r d) 387581 408139 (by decide +kernel)
theorem j14292 (r : Rules) (d : Data r) : r.good 370428 401322 28201 33488 30538 :=
  r.join (g3072_3328_12_14 r d) (g3328_3584_11_12 r d) 370428 401322 (by decide +kernel)
theorem j14293 (r : Rules) (d : Data r) : r.good 370428 398100 28201 38892 61545 :=
  r.join (j14292 r d) (j14099 r d) 370428 398100 (by decide +kernel)
theorem j14294 (r : Rules) (d : Data r) : r.good 387581 398100 17891 38892 120665 :=
  r.join (j14291 r d) (j14293 r d) 387581 398100 (by decide +kernel)
theorem j14295 (r : Rules) (d : Data r) : r.good 388255 396564 6101 38892 187601 :=
  r.join (j14288 r d) (j14294 r d) 388255 396564 (by decide +kernel)
theorem j14296 (r : Rules) (d : Data r) : r.good 374553 416209 38903 44274 31421 :=
  r.join (g4096_4352_9_10 r d) (g4352_4608_8_9 r d) 374553 416209 (by decide +kernel)
theorem j14297 (r : Rules) (d : Data r) : r.good 377176 398510 38903 49872 63211 :=
  r.join (j14296 r d) (j14233 r d) 377176 398510 (by decide +kernel)
theorem j14298 (r : Rules) (d : Data r) : r.good 388507 399015 49877 55502 32120 :=
  r.join (g5120_5376_7_7 r d) (g5376_5632_7_7 r d) 388507 399015 (by decide +kernel)
theorem j14299 (r : Rules) (d : Data r) : r.good 365766 407182 55511 60962 32415 :=
  r.join (g5632_5888_6_7 r d) (g5888_6144_6_6 r d) 365766 407182 (by decide +kernel)
theorem j14300 (r : Rules) (d : Data r) : r.good 388507 399015 49877 60962 64535 :=
  r.join (j14298 r d) (j14299 r d) 388507 399015 (by decide +kernel)
theorem j14301 (r : Rules) (d : Data r) : r.good 388507 398510 38903 60962 127746 :=
  r.join (j14297 r d) (j14300 r d) 388507 398510 (by decide +kernel)
theorem j14302 (r : Rules) (d : Data r) : r.good 382938 427006 61001 66798 32692 :=
  r.join (g6144_6400_6_6 r d) (g6400_6656_5_6 r d) 382938 427006 (by decide +kernel)
theorem j14303 (r : Rules) (d : Data r) : r.good 382938 400853 61001 72470 65638 :=
  r.join (j14302 r d) (j14107 r d) 382938 400853 (by decide +kernel)
theorem j14304 (r : Rules) (d : Data r) : r.good 336188 405414 78229 84048 33397 :=
  r.join (g7680_7936_4_5 r d) (g7936_8192_4_4 r d) 336188 405414 (by decide +kernel)
theorem j14305 (r : Rules) (d : Data r) : r.good 376765 405414 72481 84048 66576 :=
  r.join (j14238 r d) (j14304 r d) 376765 405414 (by decide +kernel)
theorem j14306 (r : Rules) (d : Data r) : r.good 382938 400853 61001 84048 132214 :=
  r.join (j14303 r d) (j14305 r d) 382938 400853 (by decide +kernel)
theorem j14307 (r : Rules) (d : Data r) : r.good 388507 398510 38903 84048 259960 :=
  r.join (j14301 r d) (j14306 r d) 388507 398510 (by decide +kernel)
theorem j14308 (r : Rules) (d : Data r) : r.good 388507 396564 6101 84048 447561 :=
  r.join (j14295 r d) (j14307 r d) 388507 396564 (by decide +kernel)
theorem j14309 (r : Rules) (d : Data r) : r.good 382468 449584 89917 95618 33794 :=
  r.join (g8704_8960_4_4 r d) (g8960_9216_4_4 r d) 382468 449584 (by decide +kernel)
theorem j14310 (r : Rules) (d : Data r) : r.good 382468 420264 84053 95618 67397 :=
  r.join (j14112 r d) (j14309 r d) 382468 420264 (by decide +kernel)
theorem j14311 (r : Rules) (d : Data r) : r.good 304743 478104 95621 101582 33975 :=
  r.join (g9216_9472_3_4 r d) (g9472_9728_3_4 r d) 304743 478104 (by decide +kernel)
theorem j14312 (r : Rules) (d : Data r) : r.good 322827 406395 95621 107610 68122 :=
  r.join (j14311 r d) (j13803 r d) 322827 406395 (by decide +kernel)
theorem j14313 (r : Rules) (d : Data r) : r.good 382468 406395 84053 107610 135519 :=
  r.join (j14310 r d) (j14312 r d) 382468 406395 (by decide +kernel)
theorem j14314 (r : Rules) (d : Data r) : r.good 385527 502035 125509 131544 34756 :=
  r.join (g11776_12032_3_3 r d) (g12032_12288_2_3 r d) 385527 502035 (by decide +kernel)
theorem j14315 (r : Rules) (d : Data r) : r.good 385527 478611 119653 131544 69372 :=
  r.join (j14246 r d) (j14314 r d) 385527 478611 (by decide +kernel)
theorem j14316 (r : Rules) (d : Data r) : r.good 385527 430483 107621 131544 138152 :=
  r.join (j14117 r d) (j14315 r d) 385527 430483 (by decide +kernel)
theorem j14317 (r : Rules) (d : Data r) : r.good 385527 406395 84053 131544 273671 :=
  r.join (j14313 r d) (j14316 r d) 385527 406395 (by decide +kernel)
theorem j14318 (r : Rules) (d : Data r) : r.good 274966 403778 131561 137484 34893 :=
  r.join (g12288_12544_2_3 r d) (g12544_12800_2_2 r d) 274966 403778 (by decide +kernel)
theorem j14319 (r : Rules) (d : Data r) : r.good 287234 403778 131561 143618 69914 :=
  r.join (j14318 r d) (j13664 r d) 287234 403778 (by decide +kernel)
theorem j14320 (r : Rules) (d : Data r) : r.good 311438 403778 131561 155720 140330 :=
  r.join (j14319 r d) (j13746 r d) 311438 403778 (by decide +kernel)
theorem j14321 (r : Rules) (d : Data r) : r.good 361022 403778 131561 180512 282531 :=
  r.join (j14320 r d) (j14124 r d) 361022 403778 (by decide +kernel)
theorem j14322 (r : Rules) (d : Data r) : r.good 385527 403778 84053 180512 556202 :=
  r.join (j14317 r d) (j14321 r d) 385527 403778 (by decide +kernel)
theorem j14323 (r : Rules) (d : Data r) : r.good 388507 396564 6101 180512 1003763 :=
  r.join (j14308 r d) (j14322 r d) 388507 396564 (by decide +kernel)
theorem j14324 (r : Rules) (d : Data r) : r.good 385862 560198 186733 192932 35910 :=
  r.join (g16896_17152_2_2 r d) (g17152_17408_2_2 r d) 385862 560198 (by decide +kernel)
theorem j14325 (r : Rules) (d : Data r) : r.good 385862 541598 180533 192932 71723 :=
  r.join (j14253 r d) (j14324 r d) 385862 541598 (by decide +kernel)
theorem j14326 (r : Rules) (d : Data r) : r.good 199211 578846 192949 199212 36005 :=
  r.join (g17408_17664_1_2 r d) (g17664_17920_1_2 r d) 199211 578846 (by decide +kernel)
theorem j14327 (r : Rules) (d : Data r) : r.good 205559 398493 192949 205560 72104 :=
  r.join (j14326 r d) (j12737 r d) 205559 398493 (by decide +kernel)
theorem j14328 (r : Rules) (d : Data r) : r.good 385862 398493 180533 205560 143827 :=
  r.join (j14325 r d) (j14327 r d) 385862 398493 (by decide +kernel)
theorem j14329 (r : Rules) (d : Data r) : r.good 385862 398493 180533 230472 289097 :=
  r.join (j14328 r d) (j13035 r d) 385862 398493 (by decide +kernel)
theorem j14330 (r : Rules) (d : Data r) : r.good 385862 398493 180533 281720 583417 :=
  r.join (j14329 r d) (j13682 r d) 385862 398493 (by decide +kernel)
theorem j14331 (r : Rules) (d : Data r) : r.good 386117 759001 379501 386118 37982 :=
  r.join (g32256_32512_1_1 r d) (g32512_32768_1_1 r d) 386117 759001 (by decide +kernel)
theorem j14332 (r : Rules) (d : Data r) : r.good 386117 745885 372943 386118 75913 :=
  r.join (j14263 r d) (j14331 r d) 386117 745885 (by decide +kernel)
theorem j14333 (r : Rules) (d : Data r) : r.good 386117 718881 359441 386118 151615 :=
  r.join (j14262 r d) (j14332 r d) 386117 718881 (by decide +kernel)
theorem j14334 (r : Rules) (d : Data r) : r.good 386117 666865 333433 386118 302359 :=
  r.join (j14135 r d) (j14333 r d) 386117 666865 (by decide +kernel)
theorem j14335 (r : Rules) (d : Data r) : r.good 386117 563473 281737 386118 601021 :=
  r.join (j13886 r d) (j14334 r d) 386117 563473 (by decide +kernel)
theorem j14336 (r : Rules) (d : Data r) : r.good 386117 398493 180533 386118 1184438 :=
  r.join (j14330 r d) (j14335 r d) 386117 398493 (by decide +kernel)
theorem j14337 (r : Rules) (d : Data r) : r.good 388507 396564 6101 386118 2188201 :=
  r.join (j14323 r d) (j14336 r d) 388507 396564 (by decide +kernel)
theorem j14338 (r : Rules) (d : Data r) : r.good 388507 396564 6101 388500 2201492 :=
  r.join (j14337 r d) (g32768_32947_1_1 r d) 388507 396564 (by decide +kernel)
theorem block364 (r : Rules) (d : Data r) : r.cover 388511 396310 :=
  r.finish (j14338 r d) 388511 396310 60 (by decide +kernel)
theorem j14339 (r : Rules) (d : Data r) : r.good 17881 404364 6221 17882 60721 :=
  r.join (g808_1024_1_64 r d) (j13421 r d) 17881 404364 (by decide +kernel)
theorem j14340 (r : Rules) (d : Data r) : r.good 38891 404364 6221 38892 177041 :=
  r.join (j14339 r d) (j13429 r d) 38891 404364 (by decide +kernel)
theorem j14341 (r : Rules) (d : Data r) : r.good 84047 404364 6221 84048 433274 :=
  r.join (j14340 r d) (j13445 r d) 84047 404364 (by decide +kernel)
theorem j14342 (r : Rules) (d : Data r) : r.good 180511 404364 6221 180512 988071 :=
  r.join (j14341 r d) (j13477 r d) 180511 404364 (by decide +kernel)
theorem j14343 (r : Rules) (d : Data r) : r.good 307651 4219725 301409 307652 37306 :=
  r.join (g26112_26368_1_13 r d) (g26368_26624_1_13 r d) 307651 4219725 (by decide +kernel)
theorem j14344 (r : Rules) (d : Data r) : r.good 307651 4127605 294829 307652 74549 :=
  r.join (j13593 r d) (j14343 r d) 307651 4127605 (by decide +kernel)
theorem j14345 (r : Rules) (d : Data r) : r.good 307651 4037361 281737 307652 148835 :=
  r.join (j13575 r d) (j14344 r d) 307651 4037361 (by decide +kernel)
theorem j14346 (r : Rules) (d : Data r) : r.good 314227 4043350 307669 314228 37368 :=
  r.join (g26624_26880_1_13 r d) (g26880_27136_1_12 r d) 314227 4043350 (by decide +kernel)
theorem j14347 (r : Rules) (d : Data r) : r.good 320471 4085028 314233 320472 37428 :=
  r.join (g27136_27392_1_12 r d) (g27392_27648_1_12 r d) 320471 4085028 (by decide +kernel)
theorem j14348 (r : Rules) (d : Data r) : r.good 320471 4043350 307669 320472 74796 :=
  r.join (j14346 r d) (j14347 r d) 320471 4043350 (by decide +kernel)
theorem j14349 (r : Rules) (d : Data r) : r.good 326951 4166200 320477 326952 37487 :=
  r.join (g27648_27904_1_12 r d) (g27904_28160_1_12 r d) 326951 4166200 (by decide +kernel)
theorem j14350 (r : Rules) (d : Data r) : r.good 333427 4250778 326983 333428 37544 :=
  r.join (g28160_28416_1_12 r d) (g28416_28672_1_12 r d) 333427 4250778 (by decide +kernel)
theorem j14351 (r : Rules) (d : Data r) : r.good 333427 4166200 320477 333428 75031 :=
  r.join (j14349 r d) (j14350 r d) 333427 4166200 (by decide +kernel)
theorem j14352 (r : Rules) (d : Data r) : r.good 333427 4043350 307669 333428 149827 :=
  r.join (j14348 r d) (j14351 r d) 333427 4043350 (by decide +kernel)
theorem j14353 (r : Rules) (d : Data r) : r.good 333427 4037361 281737 333428 298662 :=
  r.join (j14345 r d) (j14352 r d) 333427 4037361 (by decide +kernel)
theorem j14354 (r : Rules) (d : Data r) : r.good 340031 4001195 333433 340032 37602 :=
  r.join (g28672_28928_1_11 r d) (g28928_29184_1_11 r d) 340031 4001195 (by decide +kernel)
theorem j14355 (r : Rules) (d : Data r) : r.good 346441 4080443 340037 346442 37660 :=
  r.join (g29184_29440_1_11 r d) (g29440_29696_1_11 r d) 346441 4080443 (by decide +kernel)
theorem j14356 (r : Rules) (d : Data r) : r.good 346441 4001195 333433 346442 75262 :=
  r.join (j14354 r d) (j14355 r d) 346441 4001195 (by decide +kernel)
theorem j14357 (r : Rules) (d : Data r) : r.good 352931 4157363 346447 352932 37714 :=
  r.join (g29696_29952_1_11 r d) (g29952_30208_1_11 r d) 352931 4157363 (by decide +kernel)
theorem j14358 (r : Rules) (d : Data r) : r.good 359419 4235267 352939 359420 37768 :=
  r.join (g30208_30464_1_11 r d) (g30464_30720_1_11 r d) 359419 4235267 (by decide +kernel)
theorem j14359 (r : Rules) (d : Data r) : r.good 359419 4157363 346447 359420 75482 :=
  r.join (j14357 r d) (j14358 r d) 359419 4157363 (by decide +kernel)
theorem j14360 (r : Rules) (d : Data r) : r.good 359419 4001195 333433 359420 150744 :=
  r.join (j14356 r d) (j14359 r d) 359419 4001195 (by decide +kernel)
theorem j14361 (r : Rules) (d : Data r) : r.good 366169 4313291 359441 366170 37824 :=
  r.join (g30720_30976_1_11 r d) (g30976_31232_1_11 r d) 366169 4313291 (by decide +kernel)
theorem j14362 (r : Rules) (d : Data r) : r.good 372941 4027902 366173 372942 37878 :=
  r.join (g31232_31488_1_10 r d) (g31488_31744_1_10 r d) 372941 4027902 (by decide +kernel)
theorem j14363 (r : Rules) (d : Data r) : r.good 372941 4027902 359441 372942 75702 :=
  r.join (j14361 r d) (j14362 r d) 372941 4027902 (by decide +kernel)
theorem j14364 (r : Rules) (d : Data r) : r.good 379499 4102372 372943 379500 37931 :=
  r.join (g31744_32000_1_10 r d) (g32000_32256_1_10 r d) 379499 4102372 (by decide +kernel)
theorem j14365 (r : Rules) (d : Data r) : r.good 386117 4174510 379501 386118 37982 :=
  r.join (g32256_32512_1_10 r d) (g32512_32768_1_10 r d) 386117 4174510 (by decide +kernel)
theorem j14366 (r : Rules) (d : Data r) : r.good 386117 4102372 372943 386118 75913 :=
  r.join (j14364 r d) (j14365 r d) 386117 4102372 (by decide +kernel)
theorem j14367 (r : Rules) (d : Data r) : r.good 386117 4027902 359441 386118 151615 :=
  r.join (j14363 r d) (j14366 r d) 386117 4027902 (by decide +kernel)
theorem j14368 (r : Rules) (d : Data r) : r.good 386117 4001195 333433 386118 302359 :=
  r.join (j14360 r d) (j14367 r d) 386117 4001195 (by decide +kernel)
theorem j14369 (r : Rules) (d : Data r) : r.good 386117 4001195 281737 386118 601021 :=
  r.join (j14353 r d) (j14368 r d) 386117 4001195 (by decide +kernel)
theorem j14370 (r : Rules) (d : Data r) : r.good 386117 4001195 180533 386118 1184367 :=
  r.join (j13549 r d) (j14369 r d) 386117 4001195 (by decide +kernel)
theorem j14371 (r : Rules) (d : Data r) : r.good 386117 404364 6221 386118 2172438 :=
  r.join (j14342 r d) (j14370 r d) 386117 404364 (by decide +kernel)
theorem j14372 (r : Rules) (d : Data r) : r.good 392599 4247308 386119 392600 38032 :=
  r.join (g32768_33024_1_10 r d) (g33024_33280_1_10 r d) 392599 4247308 (by decide +kernel)
theorem j14373 (r : Rules) (d : Data r) : r.good 396311 4318720 392611 396312 21711 :=
  r.join (g33280_33536_1_10 r d) (g33536_33572_1_10 r d) 396311 4318720 (by decide +kernel)
theorem j14374 (r : Rules) (d : Data r) : r.good 396311 4247308 386119 396312 59743 :=
  r.join (j14372 r d) (j14373 r d) 396311 4247308 (by decide +kernel)
theorem j14375 (r : Rules) (d : Data r) : r.good 396311 404364 6221 396312 2232181 :=
  r.join (j14371 r d) (j14374 r d) 396311 404364 (by decide +kernel)
theorem block365 (r : Rules) (d : Data r) : r.cover 396311 404110 :=
  r.finish (j14375 r d) 396311 404110 60 (by decide +kernel)
theorem j14376 (r : Rules) (d : Data r) : r.good 17881 412294 6343 17882 59964 :=
  r.join (g824_1024_1_64 r d) (j13421 r d) 17881 412294 (by decide +kernel)
theorem j14377 (r : Rules) (d : Data r) : r.good 38891 412294 6343 38892 176284 :=
  r.join (j14376 r d) (j13429 r d) 38891 412294 (by decide +kernel)
theorem j14378 (r : Rules) (d : Data r) : r.good 84047 412294 6343 84048 432517 :=
  r.join (j14377 r d) (j13445 r d) 84047 412294 (by decide +kernel)
theorem j14379 (r : Rules) (d : Data r) : r.good 180511 412294 6343 180512 987314 :=
  r.join (j14378 r d) (j13477 r d) 180511 412294 (by decide +kernel)
theorem j14380 (r : Rules) (d : Data r) : r.good 386117 412294 6343 386118 2171681 :=
  r.join (j14379 r d) (j14370 r d) 386117 412294 (by decide +kernel)
theorem j14381 (r : Rules) (d : Data r) : r.good 399151 4318720 392611 399152 38081 :=
  r.join (g33280_33536_1_10 r d) (g33536_33792_1_10 r d) 399151 4318720 (by decide +kernel)
theorem j14382 (r : Rules) (d : Data r) : r.good 399151 4247308 386119 399152 76113 :=
  r.join (j14372 r d) (j14381 r d) 399151 4247308 (by decide +kernel)
theorem j14383 (r : Rules) (d : Data r) : r.good 404099 4025929 399163 404100 27327 :=
  r.join (g33792_34048_1_10 r d) (g34048_34159_1_9 r d) 404099 4025929 (by decide +kernel)
theorem j14384 (r : Rules) (d : Data r) : r.good 404099 4025929 386119 404100 103440 :=
  r.join (j14382 r d) (j14383 r d) 404099 4025929 (by decide +kernel)
theorem j14385 (r : Rules) (d : Data r) : r.good 404099 412294 6343 404100 2275121 :=
  r.join (j14380 r d) (j14384 r d) 404099 412294 (by decide +kernel)
theorem block366 (r : Rules) (d : Data r) : r.cover 404111 411910 :=
  r.finish (j14385 r d) 404111 411910 60 (by decide +kernel)
theorem j14386 (r : Rules) (d : Data r) : r.good 17881 420484 6469 17882 59458 :=
  r.join (g837_1024_1_64 r d) (j13421 r d) 17881 420484 (by decide +kernel)
theorem j14387 (r : Rules) (d : Data r) : r.good 38891 420484 6469 38892 175778 :=
  r.join (j14386 r d) (j13429 r d) 38891 420484 (by decide +kernel)
theorem j14388 (r : Rules) (d : Data r) : r.good 84047 420484 6469 84048 432011 :=
  r.join (j14387 r d) (j13445 r d) 84047 420484 (by decide +kernel)
theorem j14389 (r : Rules) (d : Data r) : r.good 180511 420484 6469 180512 986808 :=
  r.join (j14388 r d) (j13477 r d) 180511 420484 (by decide +kernel)
theorem j14390 (r : Rules) (d : Data r) : r.good 386117 420484 6469 386118 2171175 :=
  r.join (j14389 r d) (j14370 r d) 386117 420484 (by decide +kernel)
theorem j14391 (r : Rules) (d : Data r) : r.good 405997 4025929 399163 405998 38131 :=
  r.join (g33792_34048_1_10 r d) (g34048_34304_1_9 r d) 405997 4025929 (by decide +kernel)
theorem j14392 (r : Rules) (d : Data r) : r.good 411883 4060129 406013 411884 34001 :=
  r.join (g34304_34560_1_9 r d) (g34560_34760_1_9 r d) 411883 4060129 (by decide +kernel)
theorem j14393 (r : Rules) (d : Data r) : r.good 411883 4025929 399163 411884 72132 :=
  r.join (j14391 r d) (j14392 r d) 411883 4025929 (by decide +kernel)
theorem j14394 (r : Rules) (d : Data r) : r.good 411883 4025929 386119 411884 148245 :=
  r.join (j14382 r d) (j14393 r d) 411883 4025929 (by decide +kernel)
theorem j14395 (r : Rules) (d : Data r) : r.good 411883 420484 6469 411884 2319420 :=
  r.join (j14390 r d) (j14394 r d) 411883 420484 (by decide +kernel)
theorem block367 (r : Rules) (d : Data r) : r.cover 411911 419711 :=
  r.finish (j14395 r d) 411911 419711 61 (by decide +kernel)
theorem j14396 (r : Rules) (d : Data r) : r.good 17881 427764 6581 17882 58850 :=
  r.join (g850_1024_1_64 r d) (j13421 r d) 17881 427764 (by decide +kernel)
theorem j14397 (r : Rules) (d : Data r) : r.good 38891 427764 6581 38892 175170 :=
  r.join (j14396 r d) (j13429 r d) 38891 427764 (by decide +kernel)
theorem j14398 (r : Rules) (d : Data r) : r.good 84047 427764 6581 84048 431403 :=
  r.join (j14397 r d) (j13445 r d) 84047 427764 (by decide +kernel)
theorem j14399 (r : Rules) (d : Data r) : r.good 180511 427764 6581 180512 986200 :=
  r.join (j14398 r d) (j13477 r d) 180511 427764 (by decide +kernel)
theorem j14400 (r : Rules) (d : Data r) : r.good 386117 427764 6581 386118 2170567 :=
  r.join (j14399 r d) (j14370 r d) 386117 427764 (by decide +kernel)
theorem j14401 (r : Rules) (d : Data r) : r.good 412591 4060129 406013 412592 38180 :=
  r.join (g34304_34560_1_9 r d) (g34560_34816_1_9 r d) 412591 4060129 (by decide +kernel)
theorem j14402 (r : Rules) (d : Data r) : r.good 412591 4025929 399163 412592 76311 :=
  r.join (j14391 r d) (j14401 r d) 412591 4025929 (by decide +kernel)
theorem j14403 (r : Rules) (d : Data r) : r.good 412591 4025929 386119 412592 152424 :=
  r.join (j14382 r d) (j14402 r d) 412591 4025929 (by decide +kernel)
theorem j14404 (r : Rules) (d : Data r) : r.good 419201 4126029 412603 419202 38227 :=
  r.join (g34816_35072_1_9 r d) (g35072_35328_1_9 r d) 419201 4126029 (by decide +kernel)
theorem j14405 (r : Rules) (d : Data r) : r.good 419711 4126029 412603 419712 41364 :=
  r.join (j14404 r d) (g35328_35370_1_9 r d) 419711 4126029 (by decide +kernel)
theorem j14406 (r : Rules) (d : Data r) : r.good 419711 4025929 386119 419712 193788 :=
  r.join (j14403 r d) (j14405 r d) 419711 4025929 (by decide +kernel)
theorem j14407 (r : Rules) (d : Data r) : r.good 419711 427764 6581 419712 2364355 :=
  r.join (j14400 r d) (j14406 r d) 419711 427764 (by decide +kernel)
theorem block368 (r : Rules) (d : Data r) : r.cover 419712 427511 :=
  r.finish (j14407 r d) 419712 427511 61 (by decide +kernel)
theorem j14408 (r : Rules) (d : Data r) : r.good 17881 435564 6701 17882 58291 :=
  r.join (g862_1024_1_64 r d) (j13421 r d) 17881 435564 (by decide +kernel)
theorem j14409 (r : Rules) (d : Data r) : r.good 38891 435564 6701 38892 174611 :=
  r.join (j14408 r d) (j13429 r d) 38891 435564 (by decide +kernel)
theorem j14410 (r : Rules) (d : Data r) : r.good 84047 435564 6701 84048 430844 :=
  r.join (j14409 r d) (j13445 r d) 84047 435564 (by decide +kernel)
theorem j14411 (r : Rules) (d : Data r) : r.good 180511 435564 6701 180512 985641 :=
  r.join (j14410 r d) (j13477 r d) 180511 435564 (by decide +kernel)
theorem j14412 (r : Rules) (d : Data r) : r.good 386117 435564 6701 386118 2170008 :=
  r.join (j14411 r d) (j14370 r d) 386117 435564 (by decide +kernel)
theorem j14413 (r : Rules) (d : Data r) : r.good 425851 4192309 419231 425852 38273 :=
  r.join (g35328_35584_1_9 r d) (g35584_35840_1_9 r d) 425851 4192309 (by decide +kernel)
theorem j14414 (r : Rules) (d : Data r) : r.good 425851 4126029 412603 425852 76500 :=
  r.join (j14404 r d) (j14413 r d) 425851 4126029 (by decide +kernel)
theorem j14415 (r : Rules) (d : Data r) : r.good 427477 4126029 412603 427478 85776 :=
  r.join (j14414 r d) (g35840_35964_1_9 r d) 427477 4126029 (by decide +kernel)
theorem j14416 (r : Rules) (d : Data r) : r.good 427477 4025929 386119 427478 238200 :=
  r.join (j14403 r d) (j14415 r d) 427477 4025929 (by decide +kernel)
theorem j14417 (r : Rules) (d : Data r) : r.good 427477 435564 6701 427478 2408208 :=
  r.join (j14412 r d) (j14416 r d) 427477 435564 (by decide +kernel)
theorem block369 (r : Rules) (d : Data r) : r.cover 427512 435311 :=
  r.finish (j14417 r d) 427512 435311 61 (by decide +kernel)
theorem j14418 (r : Rules) (d : Data r) : r.good 17881 443494 6823 17882 57731 :=
  r.join (g875_1024_1_64 r d) (j13421 r d) 17881 443494 (by decide +kernel)
theorem j14419 (r : Rules) (d : Data r) : r.good 38891 443494 6823 38892 174051 :=
  r.join (j14418 r d) (j13429 r d) 38891 443494 (by decide +kernel)
theorem j14420 (r : Rules) (d : Data r) : r.good 84047 443494 6823 84048 430284 :=
  r.join (j14419 r d) (j13445 r d) 84047 443494 (by decide +kernel)
theorem j14421 (r : Rules) (d : Data r) : r.good 180511 443494 6823 180512 985081 :=
  r.join (j14420 r d) (j13477 r d) 180511 443494 (by decide +kernel)
theorem j14422 (r : Rules) (d : Data r) : r.good 386117 443494 6823 386118 2169448 :=
  r.join (j14421 r d) (j14370 r d) 386117 443494 (by decide +kernel)
theorem j14423 (r : Rules) (d : Data r) : r.good 432389 4258569 425857 432390 38320 :=
  r.join (g35840_36096_1_9 r d) (g36096_36352_1_9 r d) 432389 4258569 (by decide +kernel)
theorem j14424 (r : Rules) (d : Data r) : r.good 435307 4258569 425857 435308 56073 :=
  r.join (j14423 r d) (g36352_36589_1_9 r d) 435307 4258569 (by decide +kernel)
theorem j14425 (r : Rules) (d : Data r) : r.good 435307 4126029 412603 435308 132573 :=
  r.join (j14414 r d) (j14424 r d) 435307 4126029 (by decide +kernel)
theorem j14426 (r : Rules) (d : Data r) : r.good 435307 4025929 386119 435308 284997 :=
  r.join (j14403 r d) (j14425 r d) 435307 4025929 (by decide +kernel)
theorem j14427 (r : Rules) (d : Data r) : r.good 435307 443494 6823 435308 2454445 :=
  r.join (j14422 r d) (j14426 r d) 435307 443494 (by decide +kernel)
theorem block370 (r : Rules) (d : Data r) : r.cover 435312 443111 :=
  r.finish (j14427 r d) 435312 443111 61 (by decide +kernel)
theorem j14428 (r : Rules) (d : Data r) : r.good 17881 451554 6947 17882 57170 :=
  r.join (g889_1024_1_64 r d) (j13421 r d) 17881 451554 (by decide +kernel)
theorem j14429 (r : Rules) (d : Data r) : r.good 38891 451554 6947 38892 173490 :=
  r.join (j14428 r d) (j13429 r d) 38891 451554 (by decide +kernel)
theorem j14430 (r : Rules) (d : Data r) : r.good 84047 451554 6947 84048 429723 :=
  r.join (j14429 r d) (j13445 r d) 84047 451554 (by decide +kernel)
theorem j14431 (r : Rules) (d : Data r) : r.good 180511 451554 6947 180512 984520 :=
  r.join (j14430 r d) (j13477 r d) 180511 451554 (by decide +kernel)
theorem j14432 (r : Rules) (d : Data r) : r.good 386117 451554 6947 386118 2168887 :=
  r.join (j14431 r d) (j14370 r d) 386117 451554 (by decide +kernel)
theorem j14433 (r : Rules) (d : Data r) : r.good 438983 4323909 432391 438984 38363 :=
  r.join (g36352_36608_1_9 r d) (g36608_36864_1_9 r d) 438983 4323909 (by decide +kernel)
theorem j14434 (r : Rules) (d : Data r) : r.good 438983 4258569 425857 438984 76683 :=
  r.join (j14423 r d) (j14433 r d) 438983 4258569 (by decide +kernel)
theorem j14435 (r : Rules) (d : Data r) : r.good 438983 4126029 412603 438984 153183 :=
  r.join (j14414 r d) (j14434 r d) 438983 4126029 (by decide +kernel)
theorem j14436 (r : Rules) (d : Data r) : r.good 438983 4025929 386119 438984 305607 :=
  r.join (j14403 r d) (j14435 r d) 438983 4025929 (by decide +kernel)
theorem j14437 (r : Rules) (d : Data r) : r.good 443089 4389889 438989 443090 24075 :=
  r.join (g36864_37120_1_9 r d) (g37120_37185_1_9 r d) 443089 4389889 (by decide +kernel)
theorem j14438 (r : Rules) (d : Data r) : r.good 443089 4025929 386119 443090 329682 :=
  r.join (j14436 r d) (j14437 r d) 443089 4025929 (by decide +kernel)
theorem j14439 (r : Rules) (d : Data r) : r.good 443089 451554 6947 443090 2498569 :=
  r.join (j14432 r d) (j14438 r d) 443089 451554 (by decide +kernel)
theorem block371 (r : Rules) (d : Data r) : r.cover 443112 450912 :=
  r.finish (j14439 r d) 443112 450912 61 (by decide +kernel)
theorem j14440 (r : Rules) (d : Data r) : r.good 17881 459484 7069 17882 56455 :=
  r.join (g906_1024_1_64 r d) (j13421 r d) 17881 459484 (by decide +kernel)
theorem j14441 (r : Rules) (d : Data r) : r.good 38891 459484 7069 38892 172775 :=
  r.join (j14440 r d) (j13429 r d) 38891 459484 (by decide +kernel)
theorem j14442 (r : Rules) (d : Data r) : r.good 84047 459484 7069 84048 429008 :=
  r.join (j14441 r d) (j13445 r d) 84047 459484 (by decide +kernel)
theorem j14443 (r : Rules) (d : Data r) : r.good 180511 459484 7069 180512 983805 :=
  r.join (j14442 r d) (j13477 r d) 180511 459484 (by decide +kernel)
theorem j14444 (r : Rules) (d : Data r) : r.good 386117 459484 7069 386118 2168172 :=
  r.join (j14443 r d) (j14370 r d) 386117 459484 (by decide +kernel)
theorem j14445 (r : Rules) (d : Data r) : r.good 445453 4389889 438989 445454 38408 :=
  r.join (g36864_37120_1_9 r d) (g37120_37376_1_9 r d) 445453 4389889 (by decide +kernel)
theorem j14446 (r : Rules) (d : Data r) : r.good 450913 4009166 445463 450914 31089 :=
  r.join (g37376_37632_1_8 r d) (g37632_37790_1_8 r d) 450913 4009166 (by decide +kernel)
theorem j14447 (r : Rules) (d : Data r) : r.good 450913 4009166 438989 450914 69497 :=
  r.join (j14445 r d) (j14446 r d) 450913 4009166 (by decide +kernel)
theorem j14448 (r : Rules) (d : Data r) : r.good 450913 4009166 386119 450914 375104 :=
  r.join (j14436 r d) (j14447 r d) 450913 4009166 (by decide +kernel)
theorem j14449 (r : Rules) (d : Data r) : r.good 450913 459484 7069 450914 2543276 :=
  r.join (j14444 r d) (j14448 r d) 450913 459484 (by decide +kernel)
theorem block372 (r : Rules) (d : Data r) : r.cover 450913 458712 :=
  r.finish (j14449 r d) 450913 458712 61 (by decide +kernel)
theorem j14450 (r : Rules) (d : Data r) : r.good 17881 467154 7187 17882 55943 :=
  r.join (g916_1024_1_64 r d) (j13421 r d) 17881 467154 (by decide +kernel)
theorem j14451 (r : Rules) (d : Data r) : r.good 38891 467154 7187 38892 172263 :=
  r.join (j14450 r d) (j13429 r d) 38891 467154 (by decide +kernel)
theorem j14452 (r : Rules) (d : Data r) : r.good 84047 467154 7187 84048 428496 :=
  r.join (j14451 r d) (j13445 r d) 84047 467154 (by decide +kernel)
theorem j14453 (r : Rules) (d : Data r) : r.good 180511 467154 7187 180512 983293 :=
  r.join (j14452 r d) (j13477 r d) 180511 467154 (by decide +kernel)
theorem j14454 (r : Rules) (d : Data r) : r.good 386117 467154 7187 386118 2167660 :=
  r.join (j14453 r d) (j14370 r d) 386117 467154 (by decide +kernel)
theorem j14455 (r : Rules) (d : Data r) : r.good 452213 4009166 445463 452214 38453 :=
  r.join (g37376_37632_1_8 r d) (g37632_37888_1_8 r d) 452213 4009166 (by decide +kernel)
theorem j14456 (r : Rules) (d : Data r) : r.good 452213 4009166 438989 452214 76861 :=
  r.join (j14445 r d) (j14455 r d) 452213 4009166 (by decide +kernel)
theorem j14457 (r : Rules) (d : Data r) : r.good 458701 4070042 452227 458702 35789 :=
  r.join (g37888_38144_1_8 r d) (g38144_38364_1_8 r d) 458701 4070042 (by decide +kernel)
theorem j14458 (r : Rules) (d : Data r) : r.good 458701 4009166 438989 458702 112650 :=
  r.join (j14456 r d) (j14457 r d) 458701 4009166 (by decide +kernel)
theorem j14459 (r : Rules) (d : Data r) : r.good 458701 4009166 386119 458702 418257 :=
  r.join (j14436 r d) (j14458 r d) 458701 4009166 (by decide +kernel)
theorem j14460 (r : Rules) (d : Data r) : r.good 458701 467154 7187 458702 2585917 :=
  r.join (j14454 r d) (j14459 r d) 458701 467154 (by decide +kernel)
theorem block373 (r : Rules) (d : Data r) : r.cover 458713 466512 :=
  r.finish (j14460 r d) 458713 466512 61 (by decide +kernel)
theorem j14461 (r : Rules) (d : Data r) : r.good 17881 474954 7307 17882 55379 :=
  r.join (g929_1024_1_64 r d) (j13421 r d) 17881 474954 (by decide +kernel)
theorem j14462 (r : Rules) (d : Data r) : r.good 38891 474954 7307 38892 171699 :=
  r.join (j14461 r d) (j13429 r d) 38891 474954 (by decide +kernel)
theorem j14463 (r : Rules) (d : Data r) : r.good 84047 474954 7307 84048 427932 :=
  r.join (j14462 r d) (j13445 r d) 84047 474954 (by decide +kernel)
theorem j14464 (r : Rules) (d : Data r) : r.good 180511 474954 7307 180512 982729 :=
  r.join (j14463 r d) (j13477 r d) 180511 474954 (by decide +kernel)
theorem j14465 (r : Rules) (d : Data r) : r.good 386117 474954 7307 386118 2167096 :=
  r.join (j14464 r d) (j14370 r d) 386117 474954 (by decide +kernel)
theorem j14466 (r : Rules) (d : Data r) : r.good 459127 4070042 452227 459128 38497 :=
  r.join (g37888_38144_1_8 r d) (g38144_38400_1_8 r d) 459127 4070042 (by decide +kernel)
theorem j14467 (r : Rules) (d : Data r) : r.good 465977 4132502 459167 465978 38541 :=
  r.join (g38400_38656_1_8 r d) (g38656_38912_1_8 r d) 465977 4132502 (by decide +kernel)
theorem j14468 (r : Rules) (d : Data r) : r.good 465977 4070042 452227 465978 77038 :=
  r.join (j14466 r d) (j14467 r d) 465977 4070042 (by decide +kernel)
theorem j14469 (r : Rules) (d : Data r) : r.good 465977 4009166 438989 465978 153899 :=
  r.join (j14456 r d) (j14468 r d) 465977 4009166 (by decide +kernel)
theorem j14470 (r : Rules) (d : Data r) : r.good 466483 4009166 438989 466484 156685 :=
  r.join (j14469 r d) (g38912_38949_1_8 r d) 466483 4009166 (by decide +kernel)
theorem j14471 (r : Rules) (d : Data r) : r.good 466483 4009166 386119 466484 462292 :=
  r.join (j14436 r d) (j14470 r d) 466483 4009166 (by decide +kernel)
theorem j14472 (r : Rules) (d : Data r) : r.good 466483 474954 7307 466484 2629388 :=
  r.join (j14465 r d) (j14471 r d) 466483 474954 (by decide +kernel)
theorem block374 (r : Rules) (d : Data r) : r.cover 466513 474312 :=
  r.finish (j14472 r d) 466513 474312 61 (by decide +kernel)
theorem j14473 (r : Rules) (d : Data r) : r.good 17881 483144 7433 17882 54865 :=
  r.join (g940_1024_1_64 r d) (j13421 r d) 17881 483144 (by decide +kernel)
theorem j14474 (r : Rules) (d : Data r) : r.good 38891 483144 7433 38892 171185 :=
  r.join (j14473 r d) (j13429 r d) 38891 483144 (by decide +kernel)
theorem j14475 (r : Rules) (d : Data r) : r.good 84047 483144 7433 84048 427418 :=
  r.join (j14474 r d) (j13445 r d) 84047 483144 (by decide +kernel)
theorem j14476 (r : Rules) (d : Data r) : r.good 180511 483144 7433 180512 982215 :=
  r.join (j14475 r d) (j13477 r d) 180511 483144 (by decide +kernel)
theorem j14477 (r : Rules) (d : Data r) : r.good 386117 483144 7433 386118 2166582 :=
  r.join (j14476 r d) (j14370 r d) 386117 483144 (by decide +kernel)
theorem j14478 (r : Rules) (d : Data r) : r.good 472469 4193900 465989 472470 38584 :=
  r.join (g38912_39168_1_8 r d) (g39168_39424_1_8 r d) 472469 4193900 (by decide +kernel)
theorem j14479 (r : Rules) (d : Data r) : r.good 474311 4193900 465989 474312 48990 :=
  r.join (j14478 r d) (g39424_39562_1_8 r d) 474311 4193900 (by decide +kernel)
theorem j14480 (r : Rules) (d : Data r) : r.good 474311 4009166 438989 474312 202889 :=
  r.join (j14469 r d) (j14479 r d) 474311 4009166 (by decide +kernel)
theorem j14481 (r : Rules) (d : Data r) : r.good 474311 4009166 386119 474312 508496 :=
  r.join (j14436 r d) (j14480 r d) 474311 4009166 (by decide +kernel)
theorem j14482 (r : Rules) (d : Data r) : r.good 474311 483144 7433 474312 2675078 :=
  r.join (j14477 r d) (j14481 r d) 474311 483144 (by decide +kernel)
theorem block375 (r : Rules) (d : Data r) : r.cover 474313 482112 :=
  r.finish (j14482 r d) 474313 482112 61 (by decide +kernel)
theorem j14483 (r : Rules) (d : Data r) : r.good 17881 490164 7541 17882 54144 :=
  r.join (g954_1024_1_64 r d) (j13421 r d) 17881 490164 (by decide +kernel)
theorem j14484 (r : Rules) (d : Data r) : r.good 38891 490164 7541 38892 170464 :=
  r.join (j14483 r d) (j13429 r d) 38891 490164 (by decide +kernel)
theorem j14485 (r : Rules) (d : Data r) : r.good 84047 490164 7541 84048 426697 :=
  r.join (j14484 r d) (j13445 r d) 84047 490164 (by decide +kernel)
theorem j14486 (r : Rules) (d : Data r) : r.good 180511 490164 7541 180512 981494 :=
  r.join (j14485 r d) (j13477 r d) 180511 490164 (by decide +kernel)
theorem j14487 (r : Rules) (d : Data r) : r.good 386117 490164 7541 386118 2165861 :=
  r.join (j14486 r d) (j14370 r d) 386117 490164 (by decide +kernel)
theorem j14488 (r : Rules) (d : Data r) : r.good 479029 4252292 472477 479030 38624 :=
  r.join (g39424_39680_1_8 r d) (g39680_39936_1_8 r d) 479029 4252292 (by decide +kernel)
theorem j14489 (r : Rules) (d : Data r) : r.good 479029 4193900 465989 479030 77208 :=
  r.join (j14478 r d) (j14488 r d) 479029 4193900 (by decide +kernel)
theorem j14490 (r : Rules) (d : Data r) : r.good 482101 4193900 465989 482102 94799 :=
  r.join (j14489 r d) (g39936_40169_1_8 r d) 482101 4193900 (by decide +kernel)
theorem j14491 (r : Rules) (d : Data r) : r.good 482101 4009166 438989 482102 248698 :=
  r.join (j14469 r d) (j14490 r d) 482101 4009166 (by decide +kernel)
theorem j14492 (r : Rules) (d : Data r) : r.good 482101 4009166 386119 482102 554305 :=
  r.join (j14436 r d) (j14491 r d) 482101 4009166 (by decide +kernel)
theorem j14493 (r : Rules) (d : Data r) : r.good 482101 490164 7541 482102 2720166 :=
  r.join (j14487 r d) (j14492 r d) 482101 490164 (by decide +kernel)
theorem block376 (r : Rules) (d : Data r) : r.cover 482113 489912 :=
  r.finish (j14493 r d) 482113 489912 61 (by decide +kernel)
theorem j14494 (r : Rules) (d : Data r) : r.good 17881 498484 7669 17882 53423 :=
  r.join (g970_1024_1_64 r d) (j13421 r d) 17881 498484 (by decide +kernel)
theorem j14495 (r : Rules) (d : Data r) : r.good 38891 498484 7669 38892 169743 :=
  r.join (j14494 r d) (j13429 r d) 38891 498484 (by decide +kernel)
theorem j14496 (r : Rules) (d : Data r) : r.good 84047 498484 7669 84048 425976 :=
  r.join (j14495 r d) (j13445 r d) 84047 498484 (by decide +kernel)
theorem j14497 (r : Rules) (d : Data r) : r.good 180511 498484 7669 180512 980773 :=
  r.join (j14496 r d) (j13477 r d) 180511 498484 (by decide +kernel)
theorem j14498 (r : Rules) (d : Data r) : r.good 386117 498484 7669 386118 2165140 :=
  r.join (j14497 r d) (j14370 r d) 386117 498484 (by decide +kernel)
theorem j14499 (r : Rules) (d : Data r) : r.good 486043 4311368 479041 486044 38665 :=
  r.join (g39936_40192_1_8 r d) (g40192_40448_1_8 r d) 486043 4311368 (by decide +kernel)
theorem j14500 (r : Rules) (d : Data r) : r.good 489913 4374476 486053 489914 23506 :=
  r.join (g40448_40704_1_8 r d) (g40704_40759_1_8 r d) 489913 4374476 (by decide +kernel)
theorem j14501 (r : Rules) (d : Data r) : r.good 489913 4311368 479041 489914 62171 :=
  r.join (j14499 r d) (j14500 r d) 489913 4311368 (by decide +kernel)
theorem j14502 (r : Rules) (d : Data r) : r.good 489913 4193900 465989 489914 139379 :=
  r.join (j14489 r d) (j14501 r d) 489913 4193900 (by decide +kernel)
theorem j14503 (r : Rules) (d : Data r) : r.good 489913 4009166 438989 489914 293278 :=
  r.join (j14469 r d) (j14502 r d) 489913 4009166 (by decide +kernel)
theorem j14504 (r : Rules) (d : Data r) : r.good 489913 4009166 386119 489914 598885 :=
  r.join (j14436 r d) (j14503 r d) 489913 4009166 (by decide +kernel)
theorem j14505 (r : Rules) (d : Data r) : r.good 489913 498484 7669 489914 2764025 :=
  r.join (j14498 r d) (j14504 r d) 489913 498484 (by decide +kernel)
theorem block377 (r : Rules) (d : Data r) : r.cover 489913 497712 :=
  r.finish (j14505 r d) 489913 497712 61 (by decide +kernel)
theorem j14506 (r : Rules) (d : Data r) : r.good 17881 506284 7789 17882 52854 :=
  r.join (g984_1024_1_64 r d) (j13421 r d) 17881 506284 (by decide +kernel)
theorem j14507 (r : Rules) (d : Data r) : r.good 38891 506284 7789 38892 169174 :=
  r.join (j14506 r d) (j13429 r d) 38891 506284 (by decide +kernel)
theorem j14508 (r : Rules) (d : Data r) : r.good 84047 506284 7789 84048 425407 :=
  r.join (j14507 r d) (j13445 r d) 84047 506284 (by decide +kernel)
theorem j14509 (r : Rules) (d : Data r) : r.good 180511 506284 7789 180512 980204 :=
  r.join (j14508 r d) (j13477 r d) 180511 506284 (by decide +kernel)
theorem j14510 (r : Rules) (d : Data r) : r.good 386117 506284 7789 386118 2164571 :=
  r.join (j14509 r d) (j14370 r d) 386117 506284 (by decide +kernel)
theorem j14511 (r : Rules) (d : Data r) : r.good 492619 4374476 486053 492620 38706 :=
  r.join (g40448_40704_1_8 r d) (g40704_40960_1_8 r d) 492619 4374476 (by decide +kernel)
theorem j14512 (r : Rules) (d : Data r) : r.good 492619 4311368 479041 492620 77371 :=
  r.join (j14499 r d) (j14511 r d) 492619 4311368 (by decide +kernel)
theorem j14513 (r : Rules) (d : Data r) : r.good 492619 4193900 465989 492620 154579 :=
  r.join (j14489 r d) (j14512 r d) 492619 4193900 (by decide +kernel)
theorem j14514 (r : Rules) (d : Data r) : r.good 492619 4009166 438989 492620 308478 :=
  r.join (j14469 r d) (j14513 r d) 492619 4009166 (by decide +kernel)
theorem j14515 (r : Rules) (d : Data r) : r.good 492619 4009166 386119 492620 614085 :=
  r.join (j14436 r d) (j14514 r d) 492619 4009166 (by decide +kernel)
theorem j14516 (r : Rules) (d : Data r) : r.good 497711 4433660 492629 497712 30342 :=
  r.join (g40960_41216_1_8 r d) (g41216_41361_1_8 r d) 497711 4433660 (by decide +kernel)
theorem j14517 (r : Rules) (d : Data r) : r.good 497711 4009166 386119 497712 644427 :=
  r.join (j14515 r d) (j14516 r d) 497711 4009166 (by decide +kernel)
theorem j14518 (r : Rules) (d : Data r) : r.good 497711 506284 7789 497712 2808998 :=
  r.join (j14510 r d) (j14517 r d) 497711 506284 (by decide +kernel)
theorem block378 (r : Rules) (d : Data r) : r.cover 497713 505512 :=
  r.finish (j14518 r d) 497713 505512 61 (by decide +kernel)
theorem j14519 (r : Rules) (d : Data r) : r.good 17881 513564 7901 17882 52389 :=
  r.join (g996_1024_1_64 r d) (j13421 r d) 17881 513564 (by decide +kernel)
theorem j14520 (r : Rules) (d : Data r) : r.good 38891 513564 7901 38892 168709 :=
  r.join (j14519 r d) (j13429 r d) 38891 513564 (by decide +kernel)
theorem j14521 (r : Rules) (d : Data r) : r.good 84047 513564 7901 84048 424942 :=
  r.join (j14520 r d) (j13445 r d) 84047 513564 (by decide +kernel)
theorem j14522 (r : Rules) (d : Data r) : r.good 180511 513564 7901 180512 979739 :=
  r.join (j14521 r d) (j13477 r d) 180511 513564 (by decide +kernel)
theorem j14523 (r : Rules) (d : Data r) : r.good 386117 513564 7901 386118 2164106 :=
  r.join (j14522 r d) (j14370 r d) 386117 513564 (by decide +kernel)
theorem j14524 (r : Rules) (d : Data r) : r.good 499159 4433660 492629 499160 38746 :=
  r.join (g40960_41216_1_8 r d) (g41216_41472_1_8 r d) 499159 4433660 (by decide +kernel)
theorem j14525 (r : Rules) (d : Data r) : r.good 505513 4020727 499181 505514 36664 :=
  r.join (g41472_41728_1_8 r d) (g41728_41956_1_7 r d) 505513 4020727 (by decide +kernel)
theorem j14526 (r : Rules) (d : Data r) : r.good 505513 4020727 492629 505514 75410 :=
  r.join (j14524 r d) (j14525 r d) 505513 4020727 (by decide +kernel)
theorem j14527 (r : Rules) (d : Data r) : r.good 505513 4009166 386119 505514 689495 :=
  r.join (j14515 r d) (j14526 r d) 505513 4009166 (by decide +kernel)
theorem j14528 (r : Rules) (d : Data r) : r.good 505513 513564 7901 505514 2853601 :=
  r.join (j14523 r d) (j14527 r d) 505513 513564 (by decide +kernel)
theorem block379 (r : Rules) (d : Data r) : r.cover 505513 513313 :=
  r.finish (j14528 r d) 505513 513313 61 (by decide +kernel)
theorem j14529 (r : Rules) (d : Data r) : r.good 17881 522534 8039 17882 51819 :=
  r.join (g1009_1024_1_64 r d) (j13421 r d) 17881 522534 (by decide +kernel)
theorem j14530 (r : Rules) (d : Data r) : r.good 38891 522534 8039 38892 168139 :=
  r.join (j14529 r d) (j13429 r d) 38891 522534 (by decide +kernel)
theorem j14531 (r : Rules) (d : Data r) : r.good 84047 522534 8039 84048 424372 :=
  r.join (j14530 r d) (j13445 r d) 84047 522534 (by decide +kernel)
theorem j14532 (r : Rules) (d : Data r) : r.good 180511 522534 8039 180512 979169 :=
  r.join (j14531 r d) (j13477 r d) 180511 522534 (by decide +kernel)
theorem j14533 (r : Rules) (d : Data r) : r.good 386117 522534 8039 386118 2163536 :=
  r.join (j14532 r d) (j14370 r d) 386117 522534 (by decide +kernel)
theorem j14534 (r : Rules) (d : Data r) : r.good 505871 4020727 499181 505872 38786 :=
  r.join (g41472_41728_1_8 r d) (g41728_41984_1_7 r d) 505871 4020727 (by decide +kernel)
theorem j14535 (r : Rules) (d : Data r) : r.good 505871 4020727 492629 505872 77532 :=
  r.join (j14524 r d) (j14534 r d) 505871 4020727 (by decide +kernel)
theorem j14536 (r : Rules) (d : Data r) : r.good 512767 4047015 505877 512768 38826 :=
  r.join (g41984_42240_1_7 r d) (g42240_42496_1_7 r d) 512767 4047015 (by decide +kernel)
theorem j14537 (r : Rules) (d : Data r) : r.good 513313 4047015 505877 513314 42316 :=
  r.join (j14536 r d) (g42496_42542_1_7 r d) 513313 4047015 (by decide +kernel)
theorem j14538 (r : Rules) (d : Data r) : r.good 513313 4020727 492629 513314 119848 :=
  r.join (j14535 r d) (j14537 r d) 513313 4020727 (by decide +kernel)
theorem j14539 (r : Rules) (d : Data r) : r.good 513313 4009166 386119 513314 733933 :=
  r.join (j14515 r d) (j14538 r d) 513313 4009166 (by decide +kernel)
theorem j14540 (r : Rules) (d : Data r) : r.good 513313 522534 8039 513314 2897469 :=
  r.join (j14533 r d) (j14539 r d) 513313 522534 (by decide +kernel)
theorem block380 (r : Rules) (d : Data r) : r.cover 513314 521113 :=
  r.finish (j14540 r d) 513314 521113 61 (by decide +kernel)
theorem j14541 (r : Rules) (d : Data r) : r.good 17881 529554 8147 17882 51299 :=
  r.join (g1021_1024_1_64 r d) (j13421 r d) 17881 529554 (by decide +kernel)
theorem j14542 (r : Rules) (d : Data r) : r.good 38891 529554 8147 38892 167619 :=
  r.join (j14541 r d) (j13429 r d) 38891 529554 (by decide +kernel)
theorem j14543 (r : Rules) (d : Data r) : r.good 84047 529554 8147 84048 423852 :=
  r.join (j14542 r d) (j13445 r d) 84047 529554 (by decide +kernel)
theorem j14544 (r : Rules) (d : Data r) : r.good 180511 529554 8147 180512 978649 :=
  r.join (j14543 r d) (j13477 r d) 180511 529554 (by decide +kernel)
theorem j14545 (r : Rules) (d : Data r) : r.good 386117 529554 8147 386118 2163016 :=
  r.join (j14544 r d) (j14370 r d) 386117 529554 (by decide +kernel)
theorem j14546 (r : Rules) (d : Data r) : r.good 519349 4102231 512779 519350 38864 :=
  r.join (g42496_42752_1_7 r d) (g42752_43008_1_7 r d) 519349 4102231 (by decide +kernel)
theorem j14547 (r : Rules) (d : Data r) : r.good 519349 4047015 505877 519350 77690 :=
  r.join (j14536 r d) (j14546 r d) 519349 4047015 (by decide +kernel)
theorem j14548 (r : Rules) (d : Data r) : r.good 519349 4020727 492629 519350 155222 :=
  r.join (j14535 r d) (j14547 r d) 519349 4020727 (by decide +kernel)
theorem j14549 (r : Rules) (d : Data r) : r.good 521107 4020727 492629 521108 165399 :=
  r.join (j14548 r d) (g43008_43142_1_7 r d) 521107 4020727 (by decide +kernel)
theorem j14550 (r : Rules) (d : Data r) : r.good 521107 4009166 386119 521108 779484 :=
  r.join (j14515 r d) (j14549 r d) 521107 4009166 (by decide +kernel)
theorem j14551 (r : Rules) (d : Data r) : r.good 521107 529554 8147 521108 2942500 :=
  r.join (j14545 r d) (j14550 r d) 521107 529554 (by decide +kernel)
theorem block381 (r : Rules) (d : Data r) : r.cover 521114 528913 :=
  r.finish (j14551 r d) 521114 528913 62 (by decide +kernel)
theorem j14552 (r : Rules) (d : Data r) : r.good 12911 537094 8263 12912 24416 :=
  r.join (g1034_1280_1_64 r d) (g1280_1536_1_64 r d) 12911 537094 (by decide +kernel)
theorem j14553 (r : Rules) (d : Data r) : r.good 17881 537094 8263 17882 50884 :=
  r.join (j14552 r d) (j13420 r d) 17881 537094 (by decide +kernel)
theorem j14554 (r : Rules) (d : Data r) : r.good 38891 537094 8263 38892 167204 :=
  r.join (j14553 r d) (j13429 r d) 38891 537094 (by decide +kernel)
theorem j14555 (r : Rules) (d : Data r) : r.good 84047 537094 8263 84048 423437 :=
  r.join (j14554 r d) (j13445 r d) 84047 537094 (by decide +kernel)
theorem j14556 (r : Rules) (d : Data r) : r.good 180511 537094 8263 180512 978234 :=
  r.join (j14555 r d) (j13477 r d) 180511 537094 (by decide +kernel)
theorem j14557 (r : Rules) (d : Data r) : r.good 386117 537094 8263 386118 2162601 :=
  r.join (j14556 r d) (j14370 r d) 386117 537094 (by decide +kernel)
theorem j14558 (r : Rules) (d : Data r) : r.good 525983 4154823 519353 525984 38902 :=
  r.join (g43008_43264_1_7 r d) (g43264_43520_1_7 r d) 525983 4154823 (by decide +kernel)
theorem j14559 (r : Rules) (d : Data r) : r.good 528911 4154823 519353 528912 55629 :=
  r.join (j14558 r d) (g43520_43740_1_7 r d) 528911 4154823 (by decide +kernel)
theorem j14560 (r : Rules) (d : Data r) : r.good 528911 4020727 492629 528912 210851 :=
  r.join (j14548 r d) (j14559 r d) 528911 4020727 (by decide +kernel)
theorem j14561 (r : Rules) (d : Data r) : r.good 528911 4009166 386119 528912 824936 :=
  r.join (j14515 r d) (j14560 r d) 528911 4009166 (by decide +kernel)
theorem j14562 (r : Rules) (d : Data r) : r.good 528911 537094 8263 528912 2987537 :=
  r.join (j14557 r d) (j14561 r d) 528911 537094 (by decide +kernel)
theorem block382 (r : Rules) (d : Data r) : r.cover 528914 536713 :=
  r.finish (j14562 r d) 528914 536713 62 (by decide +kernel)
theorem j14563 (r : Rules) (d : Data r) : r.good 12911 545154 8387 12912 23687 :=
  r.join (g1048_1280_1_64 r d) (g1280_1536_1_64 r d) 12911 545154 (by decide +kernel)
theorem j14564 (r : Rules) (d : Data r) : r.good 17881 545154 8387 17882 50155 :=
  r.join (j14563 r d) (j13420 r d) 17881 545154 (by decide +kernel)
theorem j14565 (r : Rules) (d : Data r) : r.good 38891 545154 8387 38892 166475 :=
  r.join (j14564 r d) (j13429 r d) 38891 545154 (by decide +kernel)
theorem j14566 (r : Rules) (d : Data r) : r.good 84047 545154 8387 84048 422708 :=
  r.join (j14565 r d) (j13445 r d) 84047 545154 (by decide +kernel)
theorem j14567 (r : Rules) (d : Data r) : r.good 180511 545154 8387 180512 977505 :=
  r.join (j14566 r d) (j13477 r d) 180511 545154 (by decide +kernel)
theorem j14568 (r : Rules) (d : Data r) : r.good 386117 545154 8387 386118 2161872 :=
  r.join (j14567 r d) (j14370 r d) 386117 545154 (by decide +kernel)
theorem j14569 (r : Rules) (d : Data r) : r.good 532739 4208215 526027 532740 38939 :=
  r.join (g43520_43776_1_7 r d) (g43776_44032_1_7 r d) 532739 4208215 (by decide +kernel)
theorem j14570 (r : Rules) (d : Data r) : r.good 532739 4154823 519353 532740 77841 :=
  r.join (j14558 r d) (j14569 r d) 532739 4154823 (by decide +kernel)
theorem j14571 (r : Rules) (d : Data r) : r.good 536699 4262007 532751 536700 22453 :=
  r.join (g44032_44288_1_7 r d) (g44288_44327_1_7 r d) 536699 4262007 (by decide +kernel)
theorem j14572 (r : Rules) (d : Data r) : r.good 536699 4154823 519353 536700 100294 :=
  r.join (j14570 r d) (j14571 r d) 536699 4154823 (by decide +kernel)
theorem j14573 (r : Rules) (d : Data r) : r.good 536699 4020727 492629 536700 255516 :=
  r.join (j14548 r d) (j14572 r d) 536699 4020727 (by decide +kernel)
theorem j14574 (r : Rules) (d : Data r) : r.good 536699 4009166 386119 536700 869601 :=
  r.join (j14515 r d) (j14573 r d) 536699 4009166 (by decide +kernel)
theorem j14575 (r : Rules) (d : Data r) : r.good 536699 545154 8387 536700 3031473 :=
  r.join (j14568 r d) (j14574 r d) 536699 545154 (by decide +kernel)
theorem block383 (r : Rules) (d : Data r) : r.cover 536714 544514 :=
  r.finish (j14575 r d) 536714 544514 62 (by decide +kernel)
theorem j14576 (r : Rules) (d : Data r) : r.good 12911 552564 8501 12912 23166 :=
  r.join (g1058_1280_1_64 r d) (g1280_1536_1_64 r d) 12911 552564 (by decide +kernel)
theorem j14577 (r : Rules) (d : Data r) : r.good 17881 552564 8501 17882 49634 :=
  r.join (j14576 r d) (j13420 r d) 17881 552564 (by decide +kernel)
theorem j14578 (r : Rules) (d : Data r) : r.good 38891 552564 8501 38892 165954 :=
  r.join (j14577 r d) (j13429 r d) 38891 552564 (by decide +kernel)
theorem j14579 (r : Rules) (d : Data r) : r.good 84047 552564 8501 84048 422187 :=
  r.join (j14578 r d) (j13445 r d) 84047 552564 (by decide +kernel)
theorem j14580 (r : Rules) (d : Data r) : r.good 180511 552564 8501 180512 976984 :=
  r.join (j14579 r d) (j13477 r d) 180511 552564 (by decide +kernel)
theorem j14581 (r : Rules) (d : Data r) : r.good 386117 552564 8501 386118 2161351 :=
  r.join (j14580 r d) (j14370 r d) 386117 552564 (by decide +kernel)
theorem j14582 (r : Rules) (d : Data r) : r.good 539621 4262007 532751 539622 38977 :=
  r.join (g44032_44288_1_7 r d) (g44288_44544_1_7 r d) 539621 4262007 (by decide +kernel)
theorem j14583 (r : Rules) (d : Data r) : r.good 544513 4317031 539629 544514 28114 :=
  r.join (g44544_44800_1_7 r d) (g44800_44913_1_7 r d) 544513 4317031 (by decide +kernel)
theorem j14584 (r : Rules) (d : Data r) : r.good 544513 4262007 532751 544514 67091 :=
  r.join (j14582 r d) (j14583 r d) 544513 4262007 (by decide +kernel)
theorem j14585 (r : Rules) (d : Data r) : r.good 544513 4154823 519353 544514 144932 :=
  r.join (j14570 r d) (j14584 r d) 544513 4154823 (by decide +kernel)
theorem j14586 (r : Rules) (d : Data r) : r.good 544513 4020727 492629 544514 300154 :=
  r.join (j14548 r d) (j14585 r d) 544513 4020727 (by decide +kernel)
theorem j14587 (r : Rules) (d : Data r) : r.good 544513 4009166 386119 544514 914239 :=
  r.join (j14515 r d) (j14586 r d) 544513 4009166 (by decide +kernel)
theorem j14588 (r : Rules) (d : Data r) : r.good 544513 552564 8501 544514 3075590 :=
  r.join (j14581 r d) (j14587 r d) 544513 552564 (by decide +kernel)
theorem block384 (r : Rules) (d : Data r) : r.cover 544515 552314 :=
  r.finish (j14588 r d) 544515 552314 62 (by decide +kernel)
theorem j14589 (r : Rules) (d : Data r) : r.good 12911 560494 8623 12912 22538 :=
  r.join (g1071_1280_1_64 r d) (g1280_1536_1_64 r d) 12911 560494 (by decide +kernel)
theorem j14590 (r : Rules) (d : Data r) : r.good 17881 560494 8623 17882 49006 :=
  r.join (j14589 r d) (j13420 r d) 17881 560494 (by decide +kernel)
theorem j14591 (r : Rules) (d : Data r) : r.good 38891 560494 8623 38892 165326 :=
  r.join (j14590 r d) (j13429 r d) 38891 560494 (by decide +kernel)
theorem j14592 (r : Rules) (d : Data r) : r.good 84047 560494 8623 84048 421559 :=
  r.join (j14591 r d) (j13445 r d) 84047 560494 (by decide +kernel)
theorem j14593 (r : Rules) (d : Data r) : r.good 180511 560494 8623 180512 976356 :=
  r.join (j14592 r d) (j13477 r d) 180511 560494 (by decide +kernel)
theorem j14594 (r : Rules) (d : Data r) : r.good 386117 560494 8623 386118 2160723 :=
  r.join (j14593 r d) (j14370 r d) 386117 560494 (by decide +kernel)
theorem j14595 (r : Rules) (d : Data r) : r.good 546509 4317031 539629 546510 39015 :=
  r.join (g44544_44800_1_7 r d) (g44800_45056_1_7 r d) 546509 4317031 (by decide +kernel)
theorem j14596 (r : Rules) (d : Data r) : r.good 546509 4262007 532751 546510 77992 :=
  r.join (j14582 r d) (j14595 r d) 546509 4262007 (by decide +kernel)
theorem j14597 (r : Rules) (d : Data r) : r.good 546509 4154823 519353 546510 155833 :=
  r.join (j14570 r d) (j14596 r d) 546509 4154823 (by decide +kernel)
theorem j14598 (r : Rules) (d : Data r) : r.good 546509 4020727 492629 546510 311055 :=
  r.join (j14548 r d) (j14597 r d) 546509 4020727 (by decide +kernel)
theorem j14599 (r : Rules) (d : Data r) : r.good 552301 4372183 546523 552302 33786 :=
  r.join (g45056_45312_1_7 r d) (g45312_45499_1_7 r d) 552301 4372183 (by decide +kernel)
theorem j14600 (r : Rules) (d : Data r) : r.good 552301 4020727 492629 552302 344841 :=
  r.join (j14598 r d) (j14599 r d) 552301 4020727 (by decide +kernel)
theorem j14601 (r : Rules) (d : Data r) : r.good 552301 4009166 386119 552302 958926 :=
  r.join (j14515 r d) (j14600 r d) 552301 4009166 (by decide +kernel)
theorem j14602 (r : Rules) (d : Data r) : r.good 552301 560494 8623 552302 3119649 :=
  r.join (j14594 r d) (j14601 r d) 552301 560494 (by decide +kernel)
theorem block385 (r : Rules) (d : Data r) : r.cover 552315 560114 :=
  r.finish (j14602 r d) 552315 560114 62 (by decide +kernel)
theorem j14603 (r : Rules) (d : Data r) : r.good 12911 568164 8741 12912 21753 :=
  r.join (g1088_1280_1_64 r d) (g1280_1536_1_64 r d) 12911 568164 (by decide +kernel)
theorem j14604 (r : Rules) (d : Data r) : r.good 17881 568164 8741 17882 48221 :=
  r.join (j14603 r d) (j13420 r d) 17881 568164 (by decide +kernel)
theorem j14605 (r : Rules) (d : Data r) : r.good 38891 568164 8741 38892 164541 :=
  r.join (j14604 r d) (j13429 r d) 38891 568164 (by decide +kernel)
theorem j14606 (r : Rules) (d : Data r) : r.good 84047 568164 8741 84048 420774 :=
  r.join (j14605 r d) (j13445 r d) 84047 568164 (by decide +kernel)
theorem j14607 (r : Rules) (d : Data r) : r.good 180511 568164 8741 180512 975571 :=
  r.join (j14606 r d) (j13477 r d) 180511 568164 (by decide +kernel)
theorem j14608 (r : Rules) (d : Data r) : r.good 386117 568164 8741 386118 2159938 :=
  r.join (j14607 r d) (j14370 r d) 386117 568164 (by decide +kernel)
theorem j14609 (r : Rules) (d : Data r) : r.good 553249 4372183 546523 553250 39051 :=
  r.join (g45056_45312_1_7 r d) (g45312_45568_1_7 r d) 553249 4372183 (by decide +kernel)
theorem j14610 (r : Rules) (d : Data r) : r.good 560093 4426023 553253 560094 39089 :=
  r.join (g45568_45824_1_7 r d) (g45824_46080_1_7 r d) 560093 4426023 (by decide +kernel)
theorem j14611 (r : Rules) (d : Data r) : r.good 560093 4372183 546523 560094 78140 :=
  r.join (j14609 r d) (j14610 r d) 560093 4372183 (by decide +kernel)
theorem j14612 (r : Rules) (d : Data r) : r.good 560113 4372183 546523 560114 78292 :=
  r.join (j14611 r d) (g46080_46082_1_7 r d) 560113 4372183 (by decide +kernel)
theorem j14613 (r : Rules) (d : Data r) : r.good 560113 4020727 492629 560114 389347 :=
  r.join (j14598 r d) (j14612 r d) 560113 4020727 (by decide +kernel)
theorem j14614 (r : Rules) (d : Data r) : r.good 560113 4009166 386119 560114 1003432 :=
  r.join (j14515 r d) (j14613 r d) 560113 4009166 (by decide +kernel)
end PiIntegral.Bulk

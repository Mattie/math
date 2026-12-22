module

public import classify.finite.GeneratedJoin16

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j9944 (r : Rules) (d : Data r) : r.good 61814 62854 967 1152 1081 :=
  r.join (j9941 r d) (j9943 r d) 61814 62854 (by decide +kernel)
theorem j9945 (r : Rules) (d : Data r) : r.good 61850 63228 1153 1238 409 :=
  r.join (g189_194_52_54 r d) (g194_202_50_52 r d) 61850 63228 (by decide +kernel)
theorem j9946 (r : Rules) (d : Data r) : r.good 60766 63552 1249 1322 454 :=
  r.join (g202_209_47_50 r d) (g209_215_46_48 r d) 60766 63552 (by decide +kernel)
theorem j9947 (r : Rules) (d : Data r) : r.good 61850 63228 1153 1322 863 :=
  r.join (j9945 r d) (j9946 r d) 61850 63228 (by decide +kernel)
theorem j9948 (r : Rules) (d : Data r) : r.good 61598 62957 1459 1622 1016 :=
  r.join (g230_237_41_43 r d) (g237_256_38_41 r d) 61598 62957 (by decide +kernel)
theorem j9949 (r : Rules) (d : Data r) : r.good 61598 62957 1409 1622 1351 :=
  r.join (g221_230_42_44 r d) (j9948 r d) 61598 62957 (by decide +kernel)
theorem j9950 (r : Rules) (d : Data r) : r.good 61598 62957 1327 1622 1601 :=
  r.join (g215_221_44_47 r d) (j9949 r d) 61598 62957 (by decide +kernel)
theorem j9951 (r : Rules) (d : Data r) : r.good 61850 62957 1153 1622 2464 :=
  r.join (j9947 r d) (j9950 r d) 61850 62957 (by decide +kernel)
theorem j9952 (r : Rules) (d : Data r) : r.good 61850 62854 967 1622 3545 :=
  r.join (j9944 r d) (j9951 r d) 61850 62854 (by decide +kernel)
theorem j9953 (r : Rules) (d : Data r) : r.good 61355 63323 1627 1878 1206 :=
  r.join (g256_272_35_38 r d) (g272_287_32_35 r d) 61355 63323 (by decide +kernel)
theorem j9954 (r : Rules) (d : Data r) : r.good 60871 63885 1879 2100 1227 :=
  r.join (g287_302_30_33 r d) (g302_316_29_31 r d) 60871 63885 (by decide +kernel)
theorem j9955 (r : Rules) (d : Data r) : r.good 61355 63323 1627 2100 2433 :=
  r.join (j9953 r d) (j9954 r d) 61355 63323 (by decide +kernel)
theorem j9956 (r : Rules) (d : Data r) : r.good 61475 63329 2111 2460 2097 :=
  r.join (g316_341_26_29 r d) (g341_363_25_27 r d) 61475 63329 (by decide +kernel)
theorem j9957 (r : Rules) (d : Data r) : r.good 61475 63323 1627 2460 4530 :=
  r.join (j9955 r d) (j9956 r d) 61475 63323 (by decide +kernel)
theorem j9958 (r : Rules) (d : Data r) : r.good 61769 63640 2767 3674 5080 :=
  r.join (g401_457_19_22 r d) (g457_512_16_19 r d) 61769 63640 (by decide +kernel)
theorem j9959 (r : Rules) (d : Data r) : r.good 61769 63640 2467 3674 6806 :=
  r.join (g363_401_22_25 r d) (j9958 r d) 61769 63640 (by decide +kernel)
theorem j9960 (r : Rules) (d : Data r) : r.good 61769 63323 1627 3674 11336 :=
  r.join (j9957 r d) (j9959 r d) 61769 63323 (by decide +kernel)
theorem j9961 (r : Rules) (d : Data r) : r.good 61850 62854 967 3674 14881 :=
  r.join (j9952 r d) (j9960 r d) 61850 62854 (by decide +kernel)
theorem j9962 (r : Rules) (d : Data r) : r.good 60252 63284 3677 5852 12398 :=
  r.join (g512_576_14_17 r d) (j9924 r d) 60252 63284 (by decide +kernel)
theorem j9963 (r : Rules) (d : Data r) : r.good 60252 63284 3677 8168 25367 :=
  r.join (j9962 r d) (g768_1024_7_10 r d) 60252 63284 (by decide +kernel)
theorem j9964 (r : Rules) (d : Data r) : r.good 61850 62854 967 8168 40248 :=
  r.join (j9961 r d) (j9963 r d) 61850 62854 (by decide +kernel)
theorem j9965 (r : Rules) (d : Data r) : r.good 61396 64584 12917 17882 28469 :=
  r.join (g1536_1792_4_4 r d) (g1792_2048_3_4 r d) 61396 64584 (by decide +kernel)
theorem j9966 (r : Rules) (d : Data r) : r.good 61396 62861 8171 17882 55803 :=
  r.join (j9803 r d) (j9965 r d) 61396 62861 (by decide +kernel)
theorem j9967 (r : Rules) (d : Data r) : r.good 61850 62854 967 17882 96051 :=
  r.join (j9964 r d) (j9966 r d) 61850 62854 (by decide +kernel)
theorem j9968 (r : Rules) (d : Data r) : r.good 61197 71563 17891 22962 29314 :=
  r.join (g2048_2304_3_3 r d) (g2304_2560_2_3 r d) 61197 71563 (by decide +kernel)
theorem j9969 (r : Rules) (d : Data r) : r.good 61197 68888 17891 28184 59293 :=
  r.join (j9968 r d) (j9806 r d) 61197 68888 (by decide +kernel)
theorem j9970 (r : Rules) (d : Data r) : r.good 61738 84602 28201 33488 30538 :=
  r.join (g3072_3328_2_2 r d) (g3328_3584_1_2 r d) 61738 84602 (by decide +kernel)
theorem j9971 (r : Rules) (d : Data r) : r.good 61738 66985 28201 38892 61545 :=
  r.join (j9970 r d) (j8991 r d) 61738 66985 (by decide +kernel)
theorem j9972 (r : Rules) (d : Data r) : r.good 61738 66985 17891 38892 120838 :=
  r.join (j9969 r d) (j9971 r d) 61738 66985 (by decide +kernel)
theorem j9973 (r : Rules) (d : Data r) : r.good 61850 62854 967 38892 216889 :=
  r.join (j9967 r d) (j9972 r d) 61850 62854 (by decide +kernel)
theorem j9974 (r : Rules) (d : Data r) : r.good 60961 111021 55511 60962 32415 :=
  r.join (g5632_5888_1_1 r d) (g5888_6144_1_1 r d) 60961 111021 (by decide +kernel)
theorem j9975 (r : Rules) (d : Data r) : r.good 60961 99753 49877 60962 64535 :=
  r.join (j9778 r d) (j9974 r d) 60961 99753 (by decide +kernel)
theorem j9976 (r : Rules) (d : Data r) : r.good 60961 77805 38903 60962 127746 :=
  r.join (j9580 r d) (j9975 r d) 60961 77805 (by decide +kernel)
theorem j9977 (r : Rules) (d : Data r) : r.good 61871 77805 38903 61872 132581 :=
  r.join (j9976 r d) (g6144_6220_1_1 r d) 61871 77805 (by decide +kernel)
theorem j9978 (r : Rules) (d : Data r) : r.good 61871 62854 967 61872 349470 :=
  r.join (j9973 r d) (j9977 r d) 61871 62854 (by decide +kernel)
theorem block257 (r : Rules) (d : Data r) : r.cover 61877 62851 :=
  r.finish (j9978 r d) 61877 62851 52 (by decide +kernel)
theorem j9979 (r : Rules) (d : Data r) : r.good 62159 63894 983 1052 439 :=
  r.join (g164_170_61_64 r d) (g170_176_59_62 r d) 62159 63894 (by decide +kernel)
theorem j9980 (r : Rules) (d : Data r) : r.good 62802 64010 1093 1164 405 :=
  r.join (g181_186_56_58 r d) (g186_191_54_56 r d) 62802 64010 (by decide +kernel)
theorem j9981 (r : Rules) (d : Data r) : r.good 62802 64010 1061 1164 606 :=
  r.join (g176_181_57_60 r d) (j9980 r d) 62802 64010 (by decide +kernel)
theorem j9982 (r : Rules) (d : Data r) : r.good 62802 63894 983 1164 1045 :=
  r.join (j9979 r d) (j9981 r d) 62802 63894 (by decide +kernel)
theorem j9983 (r : Rules) (d : Data r) : r.good 61993 64011 1231 1320 495 :=
  r.join (g200_207_48_51 r d) (g207_214_47_49 r d) 61993 64011 (by decide +kernel)
theorem j9984 (r : Rules) (d : Data r) : r.good 62679 64011 1171 1320 740 :=
  r.join (g191_200_51_54 r d) (j9983 r d) 62679 64011 (by decide +kernel)
theorem j9985 (r : Rules) (d : Data r) : r.good 61960 63931 1453 1622 1016 :=
  r.join (g229_243_40_43 r d) (g243_256_38_41 r d) 61960 63931 (by decide +kernel)
theorem j9986 (r : Rules) (d : Data r) : r.good 62393 63931 1399 1622 1393 :=
  r.join (g220_229_43_45 r d) (j9985 r d) 62393 63931 (by decide +kernel)
theorem j9987 (r : Rules) (d : Data r) : r.good 62393 63931 1321 1622 1642 :=
  r.join (g214_220_45_48 r d) (j9986 r d) 62393 63931 (by decide +kernel)
theorem j9988 (r : Rules) (d : Data r) : r.good 62679 63931 1171 1622 2382 :=
  r.join (j9984 r d) (j9987 r d) 62679 63931 (by decide +kernel)
theorem j9989 (r : Rules) (d : Data r) : r.good 62802 63894 983 1622 3427 :=
  r.join (j9982 r d) (j9988 r d) 62802 63894 (by decide +kernel)
theorem j9990 (r : Rules) (d : Data r) : r.good 62789 64561 1627 1824 902 :=
  r.join (g256_264_37_39 r d) (g264_280_34_37 r d) 62789 64561 (by decide +kernel)
theorem j9991 (r : Rules) (d : Data r) : r.good 62789 64084 1627 1950 1554 :=
  r.join (j9990 r d) (g280_295_32_34 r d) 62789 64084 (by decide +kernel)
theorem j9992 (r : Rules) (d : Data r) : r.good 61022 64589 2153 2522 1968 :=
  r.join (g323_347_26_29 r d) (g347_368_24_27 r d) 61022 64589 (by decide +kernel)
theorem j9993 (r : Rules) (d : Data r) : r.good 62147 64382 1951 2522 3200 :=
  r.join (g295_323_29_32 r d) (j9992 r d) 62147 64382 (by decide +kernel)
theorem j9994 (r : Rules) (d : Data r) : r.good 62789 64084 1627 2522 4754 :=
  r.join (j9991 r d) (j9993 r d) 62789 64084 (by decide +kernel)
theorem j9995 (r : Rules) (d : Data r) : r.good 62441 64192 2791 3674 4943 :=
  r.join (g404_458_19_22 r d) (g458_512_17_19 r d) 62441 64192 (by decide +kernel)
theorem j9996 (r : Rules) (d : Data r) : r.good 62441 64192 2531 3674 6581 :=
  r.join (g368_404_22_25 r d) (j9995 r d) 62441 64192 (by decide +kernel)
theorem j9997 (r : Rules) (d : Data r) : r.good 62789 64084 1627 3674 11335 :=
  r.join (j9994 r d) (j9996 r d) 62789 64084 (by decide +kernel)
theorem j9998 (r : Rules) (d : Data r) : r.good 62802 63894 983 3674 14762 :=
  r.join (j9989 r d) (j9997 r d) 62802 63894 (by decide +kernel)
theorem j9999 (r : Rules) (d : Data r) : r.good 60252 65298 4219 5852 9341 :=
  r.join (g576_672_12_15 r d) (g672_768_10_12 r d) 60252 65298 (by decide +kernel)
theorem j10000 (r : Rules) (d : Data r) : r.good 60252 65298 3677 5852 12398 :=
  r.join (g512_576_14_17 r d) (j9999 r d) 60252 65298 (by decide +kernel)
theorem j10001 (r : Rules) (d : Data r) : r.good 60252 64426 3677 8168 25367 :=
  r.join (j10000 r d) (g768_1024_7_10 r d) 60252 64426 (by decide +kernel)
theorem j10002 (r : Rules) (d : Data r) : r.good 62802 63894 983 8168 40129 :=
  r.join (j9998 r d) (j10001 r d) 62802 63894 (by decide +kernel)
theorem j10003 (r : Rules) (d : Data r) : r.good 62778 65367 8171 12912 27334 :=
  r.join (g1024_1280_6_7 r d) (g1280_1536_4_6 r d) 62778 65367 (by decide +kernel)
theorem j10004 (r : Rules) (d : Data r) : r.good 62778 64584 8171 17882 55803 :=
  r.join (j10003 r d) (j9965 r d) 62778 64584 (by decide +kernel)
theorem j10005 (r : Rules) (d : Data r) : r.good 62802 63894 983 17882 95932 :=
  r.join (j10002 r d) (j10004 r d) 62802 63894 (by decide +kernel)
theorem j10006 (r : Rules) (d : Data r) : r.good 62802 63894 983 38892 216770 :=
  r.join (j10005 r d) (j9972 r d) 62802 63894 (by decide +kernel)
theorem j10007 (r : Rules) (d : Data r) : r.good 62851 77805 38903 62852 137933 :=
  r.join (j9976 r d) (g6144_6304_1_1 r d) 62851 77805 (by decide +kernel)
theorem j10008 (r : Rules) (d : Data r) : r.good 62851 63894 983 62852 354703 :=
  r.join (j10006 r d) (j10007 r d) 62851 63894 (by decide +kernel)
theorem block258 (r : Rules) (d : Data r) : r.cover 62852 63826 :=
  r.finish (j10008 r d) 62852 63826 52 (by decide +kernel)
theorem j10009 (r : Rules) (d : Data r) : r.good 63626 65076 1069 1130 363 :=
  r.join (g178_183_58_60 r d) (g183_188_56_58 r d) 63626 65076 (by decide +kernel)
theorem j10010 (r : Rules) (d : Data r) : r.good 63780 65076 1033 1130 603 :=
  r.join (g172_178_60_62 r d) (j10009 r d) 63780 65076 (by decide +kernel)
theorem j10011 (r : Rules) (d : Data r) : r.good 63780 64804 997 1130 842 :=
  r.join (g166_172_61_64 r d) (j10010 r d) 63780 64804 (by decide +kernel)
theorem j10012 (r : Rules) (d : Data r) : r.good 63774 65284 1151 1232 407 :=
  r.join (g188_193_54_56 r d) (g193_201_51_54 r d) 63774 65284 (by decide +kernel)
theorem j10013 (r : Rules) (d : Data r) : r.good 63312 65560 1237 1320 412 :=
  r.join (g201_208_49_52 r d) (g208_214_48_50 r d) 63312 65560 (by decide +kernel)
theorem j10014 (r : Rules) (d : Data r) : r.good 63774 65284 1151 1320 819 :=
  r.join (j10012 r d) (j10013 r d) 63774 65284 (by decide +kernel)
theorem j10015 (r : Rules) (d : Data r) : r.good 63509 65225 1453 1622 1016 :=
  r.join (g229_243_41_44 r d) (g243_256_39_41 r d) 63509 65225 (by decide +kernel)
theorem j10016 (r : Rules) (d : Data r) : r.good 63509 65225 1399 1622 1393 :=
  r.join (g220_229_43_46 r d) (j10015 r d) 63509 65225 (by decide +kernel)
theorem j10017 (r : Rules) (d : Data r) : r.good 63526 65225 1321 1622 1642 :=
  r.join (g214_220_46_49 r d) (j10016 r d) 63526 65225 (by decide +kernel)
theorem j10018 (r : Rules) (d : Data r) : r.good 63774 65225 1151 1622 2461 :=
  r.join (j10014 r d) (j10017 r d) 63774 65225 (by decide +kernel)
theorem j10019 (r : Rules) (d : Data r) : r.good 63780 64804 997 1622 3303 :=
  r.join (j10011 r d) (j10018 r d) 63780 64804 (by decide +kernel)
theorem j10020 (r : Rules) (d : Data r) : r.good 63818 65079 1627 1878 1206 :=
  r.join (g256_272_36_39 r d) (g272_287_34_36 r d) 63818 65079 (by decide +kernel)
theorem j10021 (r : Rules) (d : Data r) : r.good 62970 65764 1879 2100 1227 :=
  r.join (g287_302_31_34 r d) (g302_316_30_32 r d) 62970 65764 (by decide +kernel)
theorem j10022 (r : Rules) (d : Data r) : r.good 63818 65079 1627 2100 2433 :=
  r.join (j10020 r d) (j10021 r d) 63818 65079 (by decide +kernel)
theorem j10023 (r : Rules) (d : Data r) : r.good 62019 65440 2111 2460 2097 :=
  r.join (g316_341_27_30 r d) (g341_363_25_28 r d) 62019 65440 (by decide +kernel)
theorem j10024 (r : Rules) (d : Data r) : r.good 63818 65079 1627 2460 4530 :=
  r.join (j10022 r d) (j10023 r d) 63818 65079 (by decide +kernel)
theorem j10025 (r : Rules) (d : Data r) : r.good 63319 66407 2467 3000 3012 :=
  r.join (g363_401_23_26 r d) (g401_429_21_23 r d) 63319 66407 (by decide +kernel)
theorem j10026 (r : Rules) (d : Data r) : r.good 63593 66021 3001 3674 3886 :=
  r.join (g429_471_19_21 r d) (g471_512_17_19 r d) 63593 66021 (by decide +kernel)
theorem j10027 (r : Rules) (d : Data r) : r.good 63593 66021 2467 3674 6898 :=
  r.join (j10025 r d) (j10026 r d) 63593 66021 (by decide +kernel)
theorem j10028 (r : Rules) (d : Data r) : r.good 63818 65079 1627 3674 11428 :=
  r.join (j10024 r d) (j10027 r d) 63818 65079 (by decide +kernel)
theorem j10029 (r : Rules) (d : Data r) : r.good 63818 64804 997 3674 14731 :=
  r.join (j10019 r d) (j10028 r d) 63818 64804 (by decide +kernel)
theorem j10030 (r : Rules) (d : Data r) : r.good 63255 65298 3677 5852 12398 :=
  r.join (g512_576_15_17 r d) (j9999 r d) 63255 65298 (by decide +kernel)
theorem j10031 (r : Rules) (d : Data r) : r.good 62793 69829 5857 8168 12969 :=
  r.join (g768_896_9_11 r d) (g896_1024_7_9 r d) 62793 69829 (by decide +kernel)
theorem j10032 (r : Rules) (d : Data r) : r.good 63255 65298 3677 8168 25367 :=
  r.join (j10030 r d) (j10031 r d) 63255 65298 (by decide +kernel)
theorem j10033 (r : Rules) (d : Data r) : r.good 63818 64804 997 8168 40098 :=
  r.join (j10029 r d) (j10032 r d) 63818 64804 (by decide +kernel)
theorem j10034 (r : Rules) (d : Data r) : r.good 61396 76794 12917 17882 28469 :=
  r.join (g1536_1792_4_5 r d) (g1792_2048_3_4 r d) 61396 76794 (by decide +kernel)
theorem j10035 (r : Rules) (d : Data r) : r.good 62778 65367 8171 17882 55803 :=
  r.join (j10003 r d) (j10034 r d) 62778 65367 (by decide +kernel)
theorem j10036 (r : Rules) (d : Data r) : r.good 63818 64804 997 17882 95901 :=
  r.join (j10033 r d) (j10035 r d) 63818 64804 (by decide +kernel)
theorem j10037 (r : Rules) (d : Data r) : r.good 63818 64804 997 38892 216739 :=
  r.join (j10036 r d) (j9972 r d) 63818 64804 (by decide +kernel)
theorem j10038 (r : Rules) (d : Data r) : r.good 63823 77805 38903 63824 144059 :=
  r.join (j9976 r d) (g6144_6400_1_1 r d) 63823 77805 (by decide +kernel)
theorem j10039 (r : Rules) (d : Data r) : r.good 63823 64804 997 63824 360798 :=
  r.join (j10037 r d) (j10038 r d) 63823 64804 (by decide +kernel)
theorem block259 (r : Rules) (d : Data r) : r.cover 63827 64801 :=
  r.finish (j10039 r d) 63827 64801 52 (by decide +kernel)
theorem j10040 (r : Rules) (d : Data r) : r.good 64568 65902 1091 1154 323 :=
  r.join (g180_185_58_60 r d) (g185_190_56_58 r d) 64568 65902 (by decide +kernel)
theorem j10041 (r : Rules) (d : Data r) : r.good 64568 65902 1049 1154 564 :=
  r.join (g174_180_59_62 r d) (j10040 r d) 64568 65902 (by decide +kernel)
theorem j10042 (r : Rules) (d : Data r) : r.good 64568 65844 1013 1154 804 :=
  r.join (g168_174_62_64 r d) (j10041 r d) 64568 65844 (by decide +kernel)
theorem j10043 (r : Rules) (d : Data r) : r.good 63699 66054 1201 1298 493 :=
  r.join (g195_203_51_54 r d) (g203_210_49_52 r d) 63699 66054 (by decide +kernel)
theorem j10044 (r : Rules) (d : Data r) : r.good 64422 66054 1163 1298 656 :=
  r.join (g190_195_54_56 r d) (j10043 r d) 64422 66054 (by decide +kernel)
theorem j10045 (r : Rules) (d : Data r) : r.good 64302 66193 1439 1622 1226 :=
  r.join (g226_241_42_45 r d) (g241_256_39_42 r d) 64302 66193 (by decide +kernel)
theorem j10046 (r : Rules) (d : Data r) : r.good 64485 66193 1361 1622 1644 :=
  r.join (g216_226_45_48 r d) (j10045 r d) 64485 66193 (by decide +kernel)
theorem j10047 (r : Rules) (d : Data r) : r.good 64485 66193 1301 1622 1851 :=
  r.join (g210_216_48_50 r d) (j10046 r d) 64485 66193 (by decide +kernel)
theorem j10048 (r : Rules) (d : Data r) : r.good 64485 66054 1163 1622 2507 :=
  r.join (j10044 r d) (j10047 r d) 64485 66054 (by decide +kernel)
theorem j10049 (r : Rules) (d : Data r) : r.good 64568 65844 1013 1622 3311 :=
  r.join (j10042 r d) (j10048 r d) 64568 65844 (by decide +kernel)
theorem j10050 (r : Rules) (d : Data r) : r.good 64486 66260 1627 1824 859 :=
  r.join (g256_264_38_40 r d) (g264_280_35_38 r d) 64486 66260 (by decide +kernel)
theorem j10051 (r : Rules) (d : Data r) : r.good 64486 65915 1627 1950 1511 :=
  r.join (j10050 r d) (g280_295_33_35 r d) 64486 65915 (by decide +kernel)
theorem j10052 (r : Rules) (d : Data r) : r.good 64290 66333 1951 2348 2257 :=
  r.join (g295_323_30_33 r d) (g323_347_27_30 r d) 64290 66333 (by decide +kernel)
theorem j10053 (r : Rules) (d : Data r) : r.good 64486 65915 1627 2348 3768 :=
  r.join (j10051 r d) (j10052 r d) 64486 65915 (by decide +kernel)
theorem j10054 (r : Rules) (d : Data r) : r.good 64488 65827 2351 2910 3271 :=
  r.join (g347_389_24_27 r d) (g389_420_22_24 r d) 64488 65827 (by decide +kernel)
theorem j10055 (r : Rules) (d : Data r) : r.good 63061 66459 2917 3674 4255 :=
  r.join (g420_466_19_22 r d) (g466_512_17_19 r d) 63061 66459 (by decide +kernel)
theorem j10056 (r : Rules) (d : Data r) : r.good 64488 65827 2351 3674 7526 :=
  r.join (j10054 r d) (j10055 r d) 64488 65827 (by decide +kernel)
theorem j10057 (r : Rules) (d : Data r) : r.good 64488 65827 1627 3674 11294 :=
  r.join (j10053 r d) (j10056 r d) 64488 65827 (by decide +kernel)
theorem j10058 (r : Rules) (d : Data r) : r.good 64568 65827 1013 3674 14605 :=
  r.join (j10049 r d) (j10057 r d) 64568 65827 (by decide +kernel)
theorem j10059 (r : Rules) (d : Data r) : r.good 64361 67503 4219 5852 9341 :=
  r.join (g576_672_12_15 r d) (g672_768_11_13 r d) 64361 67503 (by decide +kernel)
theorem j10060 (r : Rules) (d : Data r) : r.good 64361 66185 3677 5852 12398 :=
  r.join (g512_576_15_17 r d) (j10059 r d) 64361 66185 (by decide +kernel)
theorem j10061 (r : Rules) (d : Data r) : r.good 64361 66185 3677 8168 25367 :=
  r.join (j10060 r d) (j10031 r d) 64361 66185 (by decide +kernel)
theorem j10062 (r : Rules) (d : Data r) : r.good 64568 65827 1013 8168 39972 :=
  r.join (j10058 r d) (j10061 r d) 64568 65827 (by decide +kernel)
theorem j10063 (r : Rules) (d : Data r) : r.good 64555 73338 8171 12912 27334 :=
  r.join (g1024_1280_6_8 r d) (g1280_1536_5_6 r d) 64555 73338 (by decide +kernel)
theorem j10064 (r : Rules) (d : Data r) : r.good 64555 73338 8171 17882 55803 :=
  r.join (j10063 r d) (j10034 r d) 64555 73338 (by decide +kernel)
theorem j10065 (r : Rules) (d : Data r) : r.good 64568 65827 1013 17882 95775 :=
  r.join (j10062 r d) (j10064 r d) 64568 65827 (by decide +kernel)
theorem j10066 (r : Rules) (d : Data r) : r.good 64568 65827 1013 38892 216613 :=
  r.join (j10065 r d) (j9972 r d) 64568 65827 (by decide +kernel)
theorem j10067 (r : Rules) (d : Data r) : r.good 64793 122001 61001 64794 21168 :=
  r.join (g6144_6400_1_1 r d) (g6400_6476_1_1 r d) 64793 122001 (by decide +kernel)
theorem j10068 (r : Rules) (d : Data r) : r.good 64793 77805 38903 64794 148914 :=
  r.join (j9976 r d) (j10067 r d) 64793 77805 (by decide +kernel)
theorem j10069 (r : Rules) (d : Data r) : r.good 64793 65827 1013 64794 365527 :=
  r.join (j10066 r d) (j10068 r d) 64793 65827 (by decide +kernel)
theorem block260 (r : Rules) (d : Data r) : r.cover 64802 65776 :=
  r.finish (j10069 r d) 64802 65776 53 (by decide +kernel)
theorem j10070 (r : Rules) (d : Data r) : r.good 65580 66968 1031 1094 441 :=
  r.join (g171_177_61_64 r d) (g177_182_60_62 r d) 65580 66968 (by decide +kernel)
theorem j10071 (r : Rules) (d : Data r) : r.good 65576 66916 1097 1172 282 :=
  r.join (g182_187_58_60 r d) (g187_192_56_59 r d) 65576 66916 (by decide +kernel)
theorem j10072 (r : Rules) (d : Data r) : r.good 65580 66916 1031 1172 723 :=
  r.join (j10070 r d) (j10071 r d) 65580 66916 (by decide +kernel)
theorem j10073 (r : Rules) (d : Data r) : r.good 65433 67316 1181 1284 615 :=
  r.join (g192_200_53_56 r d) (g200_207_51_54 r d) 65433 67316 (by decide +kernel)
theorem j10074 (r : Rules) (d : Data r) : r.good 64907 67027 1289 1382 497 :=
  r.join (g207_214_49_51 r d) (g214_220_47_50 r d) 64907 67027 (by decide +kernel)
theorem j10075 (r : Rules) (d : Data r) : r.good 65433 67027 1181 1382 1112 :=
  r.join (j10073 r d) (j10074 r d) 65433 67027 (by decide +kernel)
theorem j10076 (r : Rules) (d : Data r) : r.good 65058 66778 1453 1622 1100 :=
  r.join (g229_243_42_45 r d) (g243_256_40_42 r d) 65058 66778 (by decide +kernel)
theorem j10077 (r : Rules) (d : Data r) : r.good 65295 66778 1399 1622 1477 :=
  r.join (g220_229_45_47 r d) (j10076 r d) 65295 66778 (by decide +kernel)
theorem j10078 (r : Rules) (d : Data r) : r.good 65433 66778 1181 1622 2589 :=
  r.join (j10075 r d) (j10077 r d) 65433 66778 (by decide +kernel)
theorem j10079 (r : Rules) (d : Data r) : r.good 65580 66778 1031 1622 3312 :=
  r.join (j10072 r d) (j10078 r d) 65580 66778 (by decide +kernel)
theorem j10080 (r : Rules) (d : Data r) : r.good 65628 67959 1627 1824 859 :=
  r.join (g256_264_38_41 r d) (g264_280_36_39 r d) 65628 67959 (by decide +kernel)
theorem j10081 (r : Rules) (d : Data r) : r.good 65696 67746 1831 2054 1222 :=
  r.join (g280_295_33_36 r d) (g295_309_32_34 r d) 65696 67746 (by decide +kernel)
theorem j10082 (r : Rules) (d : Data r) : r.good 65696 67746 1627 2054 2081 :=
  r.join (j10080 r d) (j10081 r d) 65696 67746 (by decide +kernel)
theorem j10083 (r : Rules) (d : Data r) : r.good 65743 68069 2063 2418 2180 :=
  r.join (g309_335_29_32 r d) (g335_358_27_29 r d) 65743 68069 (by decide +kernel)
theorem j10084 (r : Rules) (d : Data r) : r.good 65743 67746 1627 2418 4261 :=
  r.join (j10082 r d) (j10083 r d) 65743 67746 (by decide +kernel)
theorem j10085 (r : Rules) (d : Data r) : r.good 65496 67843 2423 2964 3054 :=
  r.join (g358_397_24_27 r d) (g397_426_22_24 r d) 65496 67843 (by decide +kernel)
theorem j10086 (r : Rules) (d : Data r) : r.good 63289 66859 2969 3674 3978 :=
  r.join (g426_469_19_22 r d) (g469_512_17_19 r d) 63289 66859 (by decide +kernel)
theorem j10087 (r : Rules) (d : Data r) : r.good 65496 66859 2423 3674 7032 :=
  r.join (j10085 r d) (j10086 r d) 65496 66859 (by decide +kernel)
theorem j10088 (r : Rules) (d : Data r) : r.good 65743 66859 1627 3674 11293 :=
  r.join (j10084 r d) (j10087 r d) 65743 66859 (by decide +kernel)
theorem j10089 (r : Rules) (d : Data r) : r.good 65743 66778 1031 3674 14605 :=
  r.join (j10079 r d) (j10088 r d) 65743 66778 (by decide +kernel)
theorem j10090 (r : Rules) (d : Data r) : r.good 65273 67503 4219 5852 9341 :=
  r.join (g576_672_13_15 r d) (g672_768_11_13 r d) 65273 67503 (by decide +kernel)
theorem j10091 (r : Rules) (d : Data r) : r.good 65273 67503 3677 5852 12350 :=
  r.join (g512_576_15_18 r d) (j10090 r d) 65273 67503 (by decide +kernel)
theorem j10092 (r : Rules) (d : Data r) : r.good 65336 67503 3677 8168 25268 :=
  r.join (j10091 r d) (g768_1024_8_11 r d) 65336 67503 (by decide +kernel)
theorem j10093 (r : Rules) (d : Data r) : r.good 65743 66778 1031 8168 39873 :=
  r.join (j10089 r d) (j10092 r d) 65743 66778 (by decide +kernel)
theorem j10094 (r : Rules) (d : Data r) : r.good 65743 66778 1031 17882 95676 :=
  r.join (j10093 r d) (j10064 r d) 65743 66778 (by decide +kernel)
theorem j10095 (r : Rules) (d : Data r) : r.good 65743 66778 1031 38892 216514 :=
  r.join (j10094 r d) (j9972 r d) 65743 66778 (by decide +kernel)
theorem j10096 (r : Rules) (d : Data r) : r.good 65777 122001 61001 65778 27182 :=
  r.join (g6144_6400_1_1 r d) (g6400_6570_1_1 r d) 65777 122001 (by decide +kernel)
theorem j10097 (r : Rules) (d : Data r) : r.good 65777 77805 38903 65778 154928 :=
  r.join (j9976 r d) (j10096 r d) 65777 77805 (by decide +kernel)
theorem j10098 (r : Rules) (d : Data r) : r.good 65777 66778 1031 65778 371442 :=
  r.join (j10095 r d) (j10097 r d) 65777 66778 (by decide +kernel)
theorem block261 (r : Rules) (d : Data r) : r.cover 65777 66751 :=
  r.finish (j10098 r d) 65777 66751 53 (by decide +kernel)
theorem j10099 (r : Rules) (d : Data r) : r.good 66540 68136 1091 1154 323 :=
  r.join (g180_185_60_62 r d) (g185_190_57_60 r d) 66540 68136 (by decide +kernel)
theorem j10100 (r : Rules) (d : Data r) : r.good 66540 68136 1049 1154 523 :=
  r.join (g174_180_61_64 r d) (j10099 r d) 66540 68136 (by decide +kernel)
theorem j10101 (r : Rules) (d : Data r) : r.good 66197 68456 1163 1250 491 :=
  r.join (g190_195_55_58 r d) (g195_203_53_56 r d) 66197 68456 (by decide +kernel)
theorem j10102 (r : Rules) (d : Data r) : r.good 66350 67985 1259 1328 496 :=
  r.join (g203_210_51_53 r d) (g210_216_50_52 r d) 66350 67985 (by decide +kernel)
theorem j10103 (r : Rules) (d : Data r) : r.good 66350 67985 1163 1328 987 :=
  r.join (j10101 r d) (j10102 r d) 66350 67985 (by decide +kernel)
theorem j10104 (r : Rules) (d : Data r) : r.good 66735 68049 1361 1484 754 :=
  r.join (g216_226_46_49 r d) (g226_234_45_47 r d) 66735 68049 (by decide +kernel)
theorem j10105 (r : Rules) (d : Data r) : r.good 66461 68401 1487 1622 890 :=
  r.join (g234_245_42_45 r d) (g245_256_41_43 r d) 66461 68401 (by decide +kernel)
theorem j10106 (r : Rules) (d : Data r) : r.good 66735 68049 1361 1622 1644 :=
  r.join (j10104 r d) (j10105 r d) 66735 68049 (by decide +kernel)
theorem j10107 (r : Rules) (d : Data r) : r.good 66735 67985 1163 1622 2631 :=
  r.join (j10103 r d) (j10106 r d) 66735 67985 (by decide +kernel)
theorem j10108 (r : Rules) (d : Data r) : r.good 66735 67985 1049 1622 3154 :=
  r.join (j10100 r d) (j10107 r d) 66735 67985 (by decide +kernel)
theorem j10109 (r : Rules) (d : Data r) : r.good 66614 68333 1627 1878 1163 :=
  r.join (g256_272_38_41 r d) (g272_287_35_38 r d) 66614 68333 (by decide +kernel)
theorem j10110 (r : Rules) (d : Data r) : r.good 66614 68333 1627 2000 1774 :=
  r.join (j10109 r d) (g287_302_33_36 r d) 66614 68333 (by decide +kernel)
theorem j10111 (r : Rules) (d : Data r) : r.good 66668 68850 2221 2550 1882 :=
  r.join (g329_352_28_30 r d) (g352_372_26_28 r d) 66668 68850 (by decide +kernel)
theorem j10112 (r : Rules) (d : Data r) : r.good 66668 68101 2003 2550 3074 :=
  r.join (g302_329_30_33 r d) (j10111 r d) 66668 68101 (by decide +kernel)
theorem j10113 (r : Rules) (d : Data r) : r.good 66668 68101 1627 2550 4848 :=
  r.join (j10110 r d) (j10112 r d) 66668 68101 (by decide +kernel)
theorem j10114 (r : Rules) (d : Data r) : r.good 64423 68876 2551 3038 2837 :=
  r.join (g372_407_23_26 r d) (g407_434_21_24 r d) 64423 68876 (by decide +kernel)
theorem j10115 (r : Rules) (d : Data r) : r.good 66114 69942 3041 3674 3608 :=
  r.join (g434_473_19_22 r d) (g473_512_18_20 r d) 66114 69942 (by decide +kernel)
theorem j10116 (r : Rules) (d : Data r) : r.good 66114 68876 2551 3674 6445 :=
  r.join (j10114 r d) (j10115 r d) 66114 68876 (by decide +kernel)
theorem j10117 (r : Rules) (d : Data r) : r.good 66668 68101 1627 3674 11293 :=
  r.join (j10113 r d) (j10116 r d) 66668 68101 (by decide +kernel)
theorem j10118 (r : Rules) (d : Data r) : r.good 66735 67985 1049 3674 14447 :=
  r.join (j10108 r d) (j10117 r d) 66735 67985 (by decide +kernel)
theorem j10119 (r : Rules) (d : Data r) : r.good 65273 70321 4219 5852 9341 :=
  r.join (g576_672_13_16 r d) (g672_768_11_13 r d) 65273 70321 (by decide +kernel)
theorem j10120 (r : Rules) (d : Data r) : r.good 65273 69862 3677 5852 12350 :=
  r.join (g512_576_15_18 r d) (j10119 r d) 65273 69862 (by decide +kernel)
theorem j10121 (r : Rules) (d : Data r) : r.good 65336 69862 3677 8168 25268 :=
  r.join (j10120 r d) (g768_1024_8_11 r d) 65336 69862 (by decide +kernel)
theorem j10122 (r : Rules) (d : Data r) : r.good 66735 67985 1049 8168 39715 :=
  r.join (j10118 r d) (j10121 r d) 66735 67985 (by decide +kernel)
theorem j10123 (r : Rules) (d : Data r) : r.good 66735 67985 1049 17882 95518 :=
  r.join (j10122 r d) (j10064 r d) 66735 67985 (by decide +kernel)
theorem j10124 (r : Rules) (d : Data r) : r.good 38891 72381 33493 38892 31007 :=
  r.join (g3584_3840_1_2 r d) (g3840_4096_1_1 r d) 38891 72381 (by decide +kernel)
theorem j10125 (r : Rules) (d : Data r) : r.good 61738 72381 28201 38892 61545 :=
  r.join (j9970 r d) (j10124 r d) 61738 72381 (by decide +kernel)
theorem j10126 (r : Rules) (d : Data r) : r.good 61738 68888 17891 38892 120838 :=
  r.join (j9969 r d) (j10125 r d) 61738 68888 (by decide +kernel)
theorem j10127 (r : Rules) (d : Data r) : r.good 66735 67985 1049 38892 216356 :=
  r.join (j10123 r d) (j10126 r d) 66735 67985 (by decide +kernel)
theorem j10128 (r : Rules) (d : Data r) : r.good 66751 122001 61001 66752 32500 :=
  r.join (g6144_6400_1_1 r d) (g6400_6653_1_1 r d) 66751 122001 (by decide +kernel)
theorem j10129 (r : Rules) (d : Data r) : r.good 66751 77805 38903 66752 160246 :=
  r.join (j9976 r d) (j10128 r d) 66751 77805 (by decide +kernel)
theorem j10130 (r : Rules) (d : Data r) : r.good 66751 67985 1049 66752 376602 :=
  r.join (j10127 r d) (j10129 r d) 66751 67985 (by decide +kernel)
theorem block262 (r : Rules) (d : Data r) : r.cover 66752 67726 :=
  r.finish (j10130 r d) 66752 67726 53 (by decide +kernel)
theorem j10131 (r : Rules) (d : Data r) : r.good 67454 68858 1093 1164 364 :=
  r.join (g181_186_60_62 r d) (g186_191_58_61 r d) 67454 68858 (by decide +kernel)
theorem j10132 (r : Rules) (d : Data r) : r.good 67642 68858 1061 1164 525 :=
  r.join (g176_181_62_64 r d) (j10131 r d) 67642 68858 (by decide +kernel)
theorem j10133 (r : Rules) (d : Data r) : r.good 67595 68935 1171 1284 615 :=
  r.join (g191_200_55_58 r d) (g200_207_52_55 r d) 67595 68935 (by decide +kernel)
theorem j10134 (r : Rules) (d : Data r) : r.good 67669 69605 1289 1382 497 :=
  r.join (g207_214_51_53 r d) (g214_220_49_52 r d) 67669 69605 (by decide +kernel)
theorem j10135 (r : Rules) (d : Data r) : r.good 67669 68935 1171 1382 1112 :=
  r.join (j10133 r d) (j10134 r d) 67669 68935 (by decide +kernel)
theorem j10136 (r : Rules) (d : Data r) : r.good 67005 69743 1399 1490 671 :=
  r.join (g220_229_46_49 r d) (g229_236_45_47 r d) 67005 69743 (by decide +kernel)
theorem j10137 (r : Rules) (d : Data r) : r.good 67381 69123 1493 1622 806 :=
  r.join (g236_246_43_46 r d) (g246_256_41_43 r d) 67381 69123 (by decide +kernel)
theorem j10138 (r : Rules) (d : Data r) : r.good 67381 69123 1399 1622 1477 :=
  r.join (j10136 r d) (j10137 r d) 67381 69123 (by decide +kernel)
theorem j10139 (r : Rules) (d : Data r) : r.good 67669 68935 1171 1622 2589 :=
  r.join (j10135 r d) (j10138 r d) 67669 68935 (by decide +kernel)
theorem j10140 (r : Rules) (d : Data r) : r.good 67669 68858 1061 1622 3114 :=
  r.join (j10132 r d) (j10139 r d) 67669 68858 (by decide +kernel)
theorem j10141 (r : Rules) (d : Data r) : r.good 67451 69658 1627 1824 945 :=
  r.join (g256_264_39_42 r d) (g264_280_37_40 r d) 67451 69658 (by decide +kernel)
theorem j10142 (r : Rules) (d : Data r) : r.good 66266 69577 1831 2054 1178 :=
  r.join (g280_295_34_37 r d) (g295_309_32_35 r d) 66266 69577 (by decide +kernel)
theorem j10143 (r : Rules) (d : Data r) : r.good 67451 69577 1627 2054 2123 :=
  r.join (j10141 r d) (j10142 r d) 67451 69577 (by decide +kernel)
theorem j10144 (r : Rules) (d : Data r) : r.good 67530 70141 2063 2252 1106 :=
  r.join (g309_322_31_33 r d) (g322_334_30_32 r d) 67530 70141 (by decide +kernel)
theorem j10145 (r : Rules) (d : Data r) : r.good 67508 70092 2267 2594 1887 :=
  r.join (g334_357_28_30 r d) (g357_377_26_28 r d) 67508 70092 (by decide +kernel)
theorem j10146 (r : Rules) (d : Data r) : r.good 67530 70092 2063 2594 2993 :=
  r.join (j10144 r d) (j10145 r d) 67530 70092 (by decide +kernel)
theorem j10147 (r : Rules) (d : Data r) : r.good 67530 69577 1627 2594 5116 :=
  r.join (j10143 r d) (j10146 r d) 67530 69577 (by decide +kernel)
theorem j10148 (r : Rules) (d : Data r) : r.good 67342 70442 2609 3062 2749 :=
  r.join (g377_411_23_26 r d) (g411_437_22_24 r d) 67342 70442 (by decide +kernel)
theorem j10149 (r : Rules) (d : Data r) : r.good 67460 70540 3067 3674 3469 :=
  r.join (g437_475_20_22 r d) (g475_512_18_20 r d) 67460 70540 (by decide +kernel)
theorem j10150 (r : Rules) (d : Data r) : r.good 67460 70442 2609 3674 6218 :=
  r.join (j10148 r d) (j10149 r d) 67460 70442 (by decide +kernel)
theorem j10151 (r : Rules) (d : Data r) : r.good 67530 69577 1627 3674 11334 :=
  r.join (j10147 r d) (j10150 r d) 67530 69577 (by decide +kernel)
theorem j10152 (r : Rules) (d : Data r) : r.good 67669 68858 1061 3674 14448 :=
  r.join (j10140 r d) (j10151 r d) 67669 68858 (by decide +kernel)
theorem j10153 (r : Rules) (d : Data r) : r.good 67472 69862 3677 5852 12350 :=
  r.join (g512_576_16_18 r d) (j10119 r d) 67472 69862 (by decide +kernel)
theorem j10154 (r : Rules) (d : Data r) : r.good 67472 69862 3677 8168 25268 :=
  r.join (j10153 r d) (g768_1024_8_11 r d) 67472 69862 (by decide +kernel)
theorem j10155 (r : Rules) (d : Data r) : r.good 67669 68858 1061 8168 39716 :=
  r.join (j10152 r d) (j10154 r d) 67669 68858 (by decide +kernel)
theorem j10156 (r : Rules) (d : Data r) : r.good 67669 68858 1061 17882 95519 :=
  r.join (j10155 r d) (j10064 r d) 67669 68858 (by decide +kernel)
theorem j10157 (r : Rules) (d : Data r) : r.good 66974 84602 28201 33488 30538 :=
  r.join (g3072_3328_2_2 r d) (g3328_3584_2_2 r d) 66974 84602 (by decide +kernel)
theorem j10158 (r : Rules) (d : Data r) : r.good 66974 72381 28201 38892 61545 :=
  r.join (j10157 r d) (j10124 r d) 66974 72381 (by decide +kernel)
theorem j10159 (r : Rules) (d : Data r) : r.good 66974 68888 17891 38892 120838 :=
  r.join (j9969 r d) (j10158 r d) 66974 68888 (by decide +kernel)
theorem j10160 (r : Rules) (d : Data r) : r.good 67669 68858 1061 38892 216357 :=
  r.join (j10156 r d) (j10159 r d) 67669 68858 (by decide +kernel)
theorem j10161 (r : Rules) (d : Data r) : r.good 66797 122001 61001 66798 32692 :=
  r.join (g6144_6400_1_1 r d) (g6400_6656_1_1 r d) 66797 122001 (by decide +kernel)
theorem j10162 (r : Rules) (d : Data r) : r.good 67723 122001 61001 67724 38273 :=
  r.join (j10161 r d) (g6656_6743_1_1 r d) 67723 122001 (by decide +kernel)
theorem j10163 (r : Rules) (d : Data r) : r.good 67723 77805 38903 67724 166019 :=
  r.join (j9976 r d) (j10162 r d) 67723 77805 (by decide +kernel)
theorem j10164 (r : Rules) (d : Data r) : r.good 67723 68858 1061 67724 382376 :=
  r.join (j10160 r d) (j10163 r d) 67723 68858 (by decide +kernel)
theorem block263 (r : Rules) (d : Data r) : r.cover 67727 68701 :=
  r.finish (j10164 r d) 67727 68701 53 (by decide +kernel)
theorem j10165 (r : Rules) (d : Data r) : r.good 68386 69866 1087 1152 323 :=
  r.join (g179_184_62_64 r d) (g184_189_59_62 r d) 68386 69866 (by decide +kernel)
theorem j10166 (r : Rules) (d : Data r) : r.good 68035 70332 1153 1238 450 :=
  r.join (g189_194_57_60 r d) (g194_202_55_58 r d) 68035 70332 (by decide +kernel)
theorem j10167 (r : Rules) (d : Data r) : r.good 68692 69943 1249 1322 536 :=
  r.join (g202_209_53_55 r d) (g209_215_52_53 r d) 68692 69943 (by decide +kernel)
theorem j10168 (r : Rules) (d : Data r) : r.good 68692 69943 1153 1322 986 :=
  r.join (j10166 r d) (j10167 r d) 68692 69943 (by decide +kernel)
theorem j10169 (r : Rules) (d : Data r) : r.good 68156 69884 1459 1622 1058 :=
  r.join (g230_243_44_47 r d) (g243_256_42_44 r d) 68156 69884 (by decide +kernel)
theorem j10170 (r : Rules) (d : Data r) : r.good 68291 69884 1409 1622 1435 :=
  r.join (g221_230_47_49 r d) (j10169 r d) 68291 69884 (by decide +kernel)
theorem j10171 (r : Rules) (d : Data r) : r.good 68551 69884 1327 1622 1685 :=
  r.join (g215_221_49_52 r d) (j10170 r d) 68551 69884 (by decide +kernel)
theorem j10172 (r : Rules) (d : Data r) : r.good 68692 69884 1153 1622 2671 :=
  r.join (j10168 r d) (j10171 r d) 68692 69884 (by decide +kernel)
theorem j10173 (r : Rules) (d : Data r) : r.good 68692 69866 1087 1622 2994 :=
  r.join (j10165 r d) (j10172 r d) 68692 69866 (by decide +kernel)
theorem j10174 (r : Rules) (d : Data r) : r.good 68367 69960 1627 1878 1249 :=
  r.join (g256_272_39_42 r d) (g272_287_36_39 r d) 68367 69960 (by decide +kernel)
theorem j10175 (r : Rules) (d : Data r) : r.good 68367 69960 1627 2000 1904 :=
  r.join (j10174 r d) (g287_302_34_37 r d) 68367 69960 (by decide +kernel)
theorem j10176 (r : Rules) (d : Data r) : r.good 66668 71071 2221 2550 1792 :=
  r.join (g329_352_28_31 r d) (g352_372_26_29 r d) 66668 71071 (by decide +kernel)
theorem j10177 (r : Rules) (d : Data r) : r.good 68603 70104 2003 2550 2939 :=
  r.join (g302_329_31_34 r d) (j10176 r d) 68603 70104 (by decide +kernel)
theorem j10178 (r : Rules) (d : Data r) : r.good 68603 69960 1627 2550 4843 :=
  r.join (j10175 r d) (j10177 r d) 68603 69960 (by decide +kernel)
theorem j10179 (r : Rules) (d : Data r) : r.good 68439 70074 2803 3674 4851 :=
  r.join (g407_460_21_24 r d) (g460_512_18_21 r d) 68439 70074 (by decide +kernel)
theorem j10180 (r : Rules) (d : Data r) : r.good 68439 70074 2551 3674 6445 :=
  r.join (g372_407_24_27 r d) (j10179 r d) 68439 70074 (by decide +kernel)
theorem j10181 (r : Rules) (d : Data r) : r.good 68603 69960 1627 3674 11288 :=
  r.join (j10178 r d) (j10180 r d) 68603 69960 (by decide +kernel)
theorem j10182 (r : Rules) (d : Data r) : r.good 68692 69866 1087 3674 14282 :=
  r.join (j10173 r d) (j10181 r d) 68692 69866 (by decide +kernel)
theorem j10183 (r : Rules) (d : Data r) : r.good 68692 69862 1087 8168 39550 :=
  r.join (j10182 r d) (j10154 r d) 68692 69862 (by decide +kernel)
theorem j10184 (r : Rules) (d : Data r) : r.good 68692 69862 1087 17882 95353 :=
  r.join (j10183 r d) (j10064 r d) 68692 69862 (by decide +kernel)
theorem j10185 (r : Rules) (d : Data r) : r.good 56366 76766 22963 28184 29979 :=
  r.join (g2560_2816_2_3 r d) (g2816_3072_2_2 r d) 56366 76766 (by decide +kernel)
theorem j10186 (r : Rules) (d : Data r) : r.good 61197 71563 17891 28184 59293 :=
  r.join (j9968 r d) (j10185 r d) 61197 71563 (by decide +kernel)
theorem j10187 (r : Rules) (d : Data r) : r.good 66974 71563 17891 38892 120838 :=
  r.join (j10186 r d) (j10158 r d) 66974 71563 (by decide +kernel)
theorem j10188 (r : Rules) (d : Data r) : r.good 68692 69862 1087 38892 216191 :=
  r.join (j10184 r d) (j10187 r d) 68692 69862 (by decide +kernel)
theorem j10189 (r : Rules) (d : Data r) : r.good 68699 122001 61001 68700 43668 :=
  r.join (j10161 r d) (g6656_6827_1_1 r d) 68699 122001 (by decide +kernel)
theorem j10190 (r : Rules) (d : Data r) : r.good 68699 77805 38903 68700 171414 :=
  r.join (j9976 r d) (j10189 r d) 68699 77805 (by decide +kernel)
theorem j10191 (r : Rules) (d : Data r) : r.good 68699 69862 1087 68700 387605 :=
  r.join (j10188 r d) (j10190 r d) 68699 69862 (by decide +kernel)
theorem block264 (r : Rules) (d : Data r) : r.cover 68702 69677 :=
  r.finish (j10191 r d) 68702 69677 53 (by decide +kernel)
theorem j10192 (r : Rules) (d : Data r) : r.good 69489 70654 1087 1152 323 :=
  r.join (g179_184_63_64 r d) (g184_189_60_63 r d) 69489 70654 (by decide +kernel)
theorem j10193 (r : Rules) (d : Data r) : r.good 69272 71485 1153 1238 531 :=
  r.join (g189_194_58_61 r d) (g194_202_56_59 r d) 69272 71485 (by decide +kernel)
theorem j10194 (r : Rules) (d : Data r) : r.good 68692 71192 1249 1322 495 :=
  r.join (g202_209_53_56 r d) (g209_215_52_54 r d) 68692 71192 (by decide +kernel)
theorem j10195 (r : Rules) (d : Data r) : r.good 69272 71192 1153 1322 1026 :=
  r.join (j10193 r d) (j10194 r d) 69272 71192 (by decide +kernel)
theorem j10196 (r : Rules) (d : Data r) : r.good 69435 71098 1451 1622 1142 :=
  r.join (g228_242_45_48 r d) (g242_256_42_45 r d) 69435 71098 (by decide +kernel)
theorem j10197 (r : Rules) (d : Data r) : r.good 69456 71098 1373 1622 1560 :=
  r.join (g218_228_48_51 r d) (j10196 r d) 69456 71098 (by decide +kernel)
theorem j10198 (r : Rules) (d : Data r) : r.good 69456 71098 1327 1622 1684 :=
  r.join (g215_218_50_53 r d) (j10197 r d) 69456 71098 (by decide +kernel)
theorem j10199 (r : Rules) (d : Data r) : r.good 69456 71098 1153 1622 2710 :=
  r.join (j10195 r d) (j10198 r d) 69456 71098 (by decide +kernel)
theorem j10200 (r : Rules) (d : Data r) : r.good 69489 70654 1087 1622 3033 :=
  r.join (j10192 r d) (j10199 r d) 69489 70654 (by decide +kernel)
theorem j10201 (r : Rules) (d : Data r) : r.good 69577 71357 1627 1824 945 :=
  r.join (g256_264_41_43 r d) (g264_280_38_41 r d) 69577 71357 (by decide +kernel)
theorem j10202 (r : Rules) (d : Data r) : r.good 68215 71408 1831 2054 1178 :=
  r.join (g280_295_35_38 r d) (g295_309_33_36 r d) 68215 71408 (by decide +kernel)
theorem j10203 (r : Rules) (d : Data r) : r.good 69577 71357 1627 2054 2123 :=
  r.join (j10201 r d) (j10202 r d) 69577 71357 (by decide +kernel)
theorem j10204 (r : Rules) (d : Data r) : r.good 67889 70718 2143 2504 1967 :=
  r.join (g322_346_29_32 r d) (g346_367_27_30 r d) 67889 70718 (by decide +kernel)
theorem j10205 (r : Rules) (d : Data r) : r.good 68512 70718 2063 2504 2496 :=
  r.join (g309_322_32_34 r d) (j10204 r d) 68512 70718 (by decide +kernel)
theorem j10206 (r : Rules) (d : Data r) : r.good 69577 70718 1627 2504 4619 :=
  r.join (j10203 r d) (j10205 r d) 69577 70718 (by decide +kernel)
theorem j10207 (r : Rules) (d : Data r) : r.good 69528 72278 2521 2898 2234 :=
  r.join (g367_386_26_28 r d) (g386_418_24_26 r d) 69528 72278 (by decide +kernel)
theorem j10208 (r : Rules) (d : Data r) : r.good 69573 72574 2903 3674 4346 :=
  r.join (g418_465_21_24 r d) (g465_512_18_21 r d) 69573 72574 (by decide +kernel)
theorem j10209 (r : Rules) (d : Data r) : r.good 69573 72278 2521 3674 6580 :=
  r.join (j10207 r d) (j10208 r d) 69573 72278 (by decide +kernel)
theorem j10210 (r : Rules) (d : Data r) : r.good 69577 70718 1627 3674 11199 :=
  r.join (j10206 r d) (j10209 r d) 69577 70718 (by decide +kernel)
theorem j10211 (r : Rules) (d : Data r) : r.good 69577 70654 1087 3674 14232 :=
  r.join (j10200 r d) (j10210 r d) 69577 70654 (by decide +kernel)
theorem j10212 (r : Rules) (d : Data r) : r.good 65273 71722 4219 5852 9341 :=
  r.join (g576_672_13_16 r d) (g672_768_11_14 r d) 65273 71722 (by decide +kernel)
theorem j10213 (r : Rules) (d : Data r) : r.good 67472 71722 3677 5852 12350 :=
  r.join (g512_576_16_19 r d) (j10212 r d) 67472 71722 (by decide +kernel)
theorem j10214 (r : Rules) (d : Data r) : r.good 65336 76140 5857 8168 12917 :=
  r.join (g768_896_9_12 r d) (g896_1024_8_10 r d) 65336 76140 (by decide +kernel)
theorem j10215 (r : Rules) (d : Data r) : r.good 67472 71722 3677 8168 25267 :=
  r.join (j10213 r d) (j10214 r d) 67472 71722 (by decide +kernel)
theorem j10216 (r : Rules) (d : Data r) : r.good 69577 70654 1087 8168 39499 :=
  r.join (j10211 r d) (j10215 r d) 69577 70654 (by decide +kernel)
theorem j10217 (r : Rules) (d : Data r) : r.good 69577 70654 1087 17882 95302 :=
  r.join (j10216 r d) (j10064 r d) 69577 70654 (by decide +kernel)
theorem j10218 (r : Rules) (d : Data r) : r.good 68883 71563 17891 22962 29314 :=
  r.join (g2048_2304_3_3 r d) (g2304_2560_3_3 r d) 68883 71563 (by decide +kernel)
theorem j10219 (r : Rules) (d : Data r) : r.good 68883 71563 17891 28184 59293 :=
  r.join (j10218 r d) (j10185 r d) 68883 71563 (by decide +kernel)
theorem j10220 (r : Rules) (d : Data r) : r.good 68883 71563 17891 38892 120838 :=
  r.join (j10219 r d) (j10158 r d) 68883 71563 (by decide +kernel)
theorem j10221 (r : Rules) (d : Data r) : r.good 69577 70654 1087 38892 216140 :=
  r.join (j10217 r d) (j10220 r d) 69577 70654 (by decide +kernel)
theorem j10222 (r : Rules) (d : Data r) : r.good 69677 122001 61001 69678 48877 :=
  r.join (j10161 r d) (g6656_6908_1_1 r d) 69677 122001 (by decide +kernel)
theorem j10223 (r : Rules) (d : Data r) : r.good 69677 77805 38903 69678 176623 :=
  r.join (j9976 r d) (j10222 r d) 69677 77805 (by decide +kernel)
theorem j10224 (r : Rules) (d : Data r) : r.good 69677 70654 1087 69678 392763 :=
  r.join (j10221 r d) (j10223 r d) 69677 70654 (by decide +kernel)
theorem block265 (r : Rules) (d : Data r) : r.cover 69678 70652 :=
  r.finish (j10224 r d) 69678 70652 53 (by decide +kernel)
theorem j10225 (r : Rules) (d : Data r) : r.good 70167 72406 1151 1232 530 :=
  r.join (g188_193_59_62 r d) (g193_201_57_60 r d) 70167 72406 (by decide +kernel)
theorem j10226 (r : Rules) (d : Data r) : r.good 69907 71745 1237 1320 495 :=
  r.join (g201_208_54_57 r d) (g208_214_53_55 r d) 69907 71745 (by decide +kernel)
theorem j10227 (r : Rules) (d : Data r) : r.good 70167 71745 1151 1320 1025 :=
  r.join (j10225 r d) (j10226 r d) 70167 71745 (by decide +kernel)
theorem j10228 (r : Rules) (d : Data r) : r.good 69983 72649 1399 1490 671 :=
  r.join (g220_229_48_51 r d) (g229_236_47_49 r d) 69983 72649 (by decide +kernel)
theorem j10229 (r : Rules) (d : Data r) : r.good 70515 71663 1493 1622 848 :=
  r.join (g236_246_45_47 r d) (g246_256_43_45 r d) 70515 71663 (by decide +kernel)
theorem j10230 (r : Rules) (d : Data r) : r.good 70515 71663 1399 1622 1519 :=
  r.join (j10228 r d) (j10229 r d) 70515 71663 (by decide +kernel)
theorem j10231 (r : Rules) (d : Data r) : r.good 70515 71663 1321 1622 1768 :=
  r.join (g214_220_51_54 r d) (j10230 r d) 70515 71663 (by decide +kernel)
theorem j10232 (r : Rules) (d : Data r) : r.good 70515 71663 1151 1622 2793 :=
  r.join (j10227 r d) (j10231 r d) 70515 71663 (by decide +kernel)
theorem j10233 (r : Rules) (d : Data r) : r.good 70515 71663 1103 1622 2954 :=
  r.join (g183_188_62_64 r d) (j10232 r d) 70515 71663 (by decide +kernel)
theorem j10234 (r : Rules) (d : Data r) : r.good 70120 73056 1627 1754 643 :=
  r.join (g256_264_41_44 r d) (g264_272_40_42 r d) 70120 73056 (by decide +kernel)
theorem j10235 (r : Rules) (d : Data r) : r.good 70120 72118 1627 1878 1249 :=
  r.join (j10234 r d) (g272_287_37_40 r d) 70120 72118 (by decide +kernel)
theorem j10236 (r : Rules) (d : Data r) : r.good 69965 72107 1879 2100 1227 :=
  r.join (g287_302_35_38 r d) (g302_316_33_35 r d) 69965 72107 (by decide +kernel)
theorem j10237 (r : Rules) (d : Data r) : r.good 70120 72107 1627 2100 2476 :=
  r.join (j10235 r d) (j10236 r d) 70120 72107 (by decide +kernel)
theorem j10238 (r : Rules) (d : Data r) : r.good 68852 73887 2309 2648 1712 :=
  r.join (g341_363_28_31 r d) (g363_382_26_29 r d) 68852 73887 (by decide +kernel)
theorem j10239 (r : Rules) (d : Data r) : r.good 68910 71773 2111 2648 2778 :=
  r.join (g316_341_30_33 r d) (j10238 r d) 68910 71773 (by decide +kernel)
theorem j10240 (r : Rules) (d : Data r) : r.good 70120 71773 1627 2648 5254 :=
  r.join (j10237 r d) (j10239 r d) 70120 71773 (by decide +kernel)
theorem j10241 (r : Rules) (d : Data r) : r.good 69787 71974 2879 3674 4484 :=
  r.join (g415_464_21_24 r d) (g464_512_19_21 r d) 69787 71974 (by decide +kernel)
theorem j10242 (r : Rules) (d : Data r) : r.good 69787 71738 2657 3674 5946 :=
  r.join (g382_415_24_26 r d) (j10241 r d) 69787 71738 (by decide +kernel)
theorem j10243 (r : Rules) (d : Data r) : r.good 70120 71738 1627 3674 11200 :=
  r.join (j10240 r d) (j10242 r d) 70120 71738 (by decide +kernel)
theorem j10244 (r : Rules) (d : Data r) : r.good 70515 71663 1103 3674 14154 :=
  r.join (j10233 r d) (j10243 r d) 70515 71663 (by decide +kernel)
theorem j10245 (r : Rules) (d : Data r) : r.good 70294 71722 4219 5852 9390 :=
  r.join (g576_672_14_16 r d) (g672_768_12_14 r d) 70294 71722 (by decide +kernel)
theorem j10246 (r : Rules) (d : Data r) : r.good 70294 71722 3677 5852 12399 :=
  r.join (g512_576_16_19 r d) (j10245 r d) 70294 71722 (by decide +kernel)
theorem j10247 (r : Rules) (d : Data r) : r.good 69770 76140 5857 8168 12917 :=
  r.join (g768_896_10_12 r d) (g896_1024_8_10 r d) 69770 76140 (by decide +kernel)
theorem j10248 (r : Rules) (d : Data r) : r.good 70294 71722 3677 8168 25316 :=
  r.join (j10246 r d) (j10247 r d) 70294 71722 (by decide +kernel)
theorem j10249 (r : Rules) (d : Data r) : r.good 70515 71663 1103 8168 39470 :=
  r.join (j10244 r d) (j10248 r d) 70515 71663 (by decide +kernel)
theorem j10250 (r : Rules) (d : Data r) : r.good 70515 71663 1103 17882 95273 :=
  r.join (j10249 r d) (j10064 r d) 70515 71663 (by decide +kernel)
theorem j10251 (r : Rules) (d : Data r) : r.good 68883 81627 17891 22962 29314 :=
  r.join (g2048_2304_3_4 r d) (g2304_2560_3_3 r d) 68883 81627 (by decide +kernel)
theorem j10252 (r : Rules) (d : Data r) : r.good 68883 76766 17891 28184 59293 :=
  r.join (j10251 r d) (j10185 r d) 68883 76766 (by decide +kernel)
theorem j10253 (r : Rules) (d : Data r) : r.good 68883 72381 17891 38892 120838 :=
  r.join (j10252 r d) (j10158 r d) 68883 72381 (by decide +kernel)
theorem j10254 (r : Rules) (d : Data r) : r.good 70515 71663 1103 38892 216111 :=
  r.join (j10250 r d) (j10253 r d) 70515 71663 (by decide +kernel)
theorem j10255 (r : Rules) (d : Data r) : r.good 70639 133617 66809 70640 21980 :=
  r.join (g6656_6912_1_1 r d) (g6912_6998_1_1 r d) 70639 133617 (by decide +kernel)
theorem j10256 (r : Rules) (d : Data r) : r.good 70639 122001 61001 70640 54672 :=
  r.join (j10161 r d) (j10255 r d) 70639 122001 (by decide +kernel)
theorem j10257 (r : Rules) (d : Data r) : r.good 70639 77805 38903 70640 182418 :=
  r.join (j9976 r d) (j10256 r d) 70639 77805 (by decide +kernel)
theorem j10258 (r : Rules) (d : Data r) : r.good 70639 71663 1103 70640 398529 :=
  r.join (j10254 r d) (j10257 r d) 70639 71663 (by decide +kernel)
theorem block266 (r : Rules) (d : Data r) : r.cover 70653 71627 :=
  r.finish (j10258 r d) 70653 71627 53 (by decide +kernel)
theorem j10259 (r : Rules) (d : Data r) : r.good 71580 73260 1163 1250 532 :=
  r.join (g190_195_60_62 r d) (g195_203_57_60 r d) 71580 73260 (by decide +kernel)
theorem j10260 (r : Rules) (d : Data r) : r.good 71335 72855 1259 1328 495 :=
  r.join (g203_210_55_57 r d) (g210_216_53_55 r d) 71335 72855 (by decide +kernel)
theorem j10261 (r : Rules) (d : Data r) : r.good 71580 72855 1163 1328 1027 :=
  r.join (j10259 r d) (j10260 r d) 71580 72855 (by decide +kernel)
theorem j10262 (r : Rules) (d : Data r) : r.good 71324 72949 1459 1622 1101 :=
  r.join (g230_243_46_49 r d) (g243_256_44_46 r d) 71324 72949 (by decide +kernel)
theorem j10263 (r : Rules) (d : Data r) : r.good 71324 72949 1409 1622 1478 :=
  r.join (g221_230_49_51 r d) (j10262 r d) 71324 72949 (by decide +kernel)
theorem j10264 (r : Rules) (d : Data r) : r.good 71349 72949 1361 1622 1686 :=
  r.join (g216_221_51_53 r d) (j10263 r d) 71349 72949 (by decide +kernel)
theorem j10265 (r : Rules) (d : Data r) : r.good 71580 72855 1163 1622 2713 :=
  r.join (j10261 r d) (j10264 r d) 71580 72855 (by decide +kernel)
theorem j10266 (r : Rules) (d : Data r) : r.good 71580 72604 1117 1622 2875 :=
  r.join (g185_190_62_64 r d) (j10265 r d) 71580 72604 (by decide +kernel)
theorem j10267 (r : Rules) (d : Data r) : r.good 71274 73056 1627 1824 988 :=
  r.join (g256_264_42_44 r d) (g264_280_39_42 r d) 71274 73056 (by decide +kernel)
theorem j10268 (r : Rules) (d : Data r) : r.good 70164 73239 1831 2054 1222 :=
  r.join (g280_295_36_39 r d) (g295_309_34_37 r d) 70164 73239 (by decide +kernel)
theorem j10269 (r : Rules) (d : Data r) : r.good 71274 73056 1627 2054 2210 :=
  r.join (j10267 r d) (j10268 r d) 71274 73056 (by decide +kernel)
theorem j10270 (r : Rules) (d : Data r) : r.good 70230 72756 2143 2504 1922 :=
  r.join (g322_346_30_33 r d) (g346_367_28_30 r d) 70230 72756 (by decide +kernel)
theorem j10271 (r : Rules) (d : Data r) : r.good 70653 72756 2063 2504 2451 :=
  r.join (g309_322_33_35 r d) (j10270 r d) 70653 72756 (by decide +kernel)
theorem j10272 (r : Rules) (d : Data r) : r.good 71274 72756 1627 2504 4661 :=
  r.join (j10269 r d) (j10271 r d) 71274 72756 (by decide +kernel)
theorem j10273 (r : Rules) (d : Data r) : r.good 69725 73108 2521 3012 2833 :=
  r.join (g367_404_25_28 r d) (g404_431_23_26 r d) 69725 73108 (by decide +kernel)
theorem j10274 (r : Rules) (d : Data r) : r.good 70539 73941 3019 3674 3747 :=
  r.join (g431_472_21_24 r d) (g472_512_19_21 r d) 70539 73941 (by decide +kernel)
theorem j10275 (r : Rules) (d : Data r) : r.good 70539 73108 2521 3674 6580 :=
  r.join (j10273 r d) (j10274 r d) 70539 73108 (by decide +kernel)
theorem j10276 (r : Rules) (d : Data r) : r.good 71274 72756 1627 3674 11241 :=
  r.join (j10272 r d) (j10275 r d) 71274 72756 (by decide +kernel)
theorem j10277 (r : Rules) (d : Data r) : r.good 71580 72604 1117 3674 14116 :=
  r.join (j10266 r d) (j10276 r d) 71580 72604 (by decide +kernel)
theorem j10278 (r : Rules) (d : Data r) : r.good 70294 75344 4219 5852 9390 :=
  r.join (g576_672_14_17 r d) (g672_768_12_14 r d) 70294 75344 (by decide +kernel)
theorem j10279 (r : Rules) (d : Data r) : r.good 70294 73539 3677 5852 12399 :=
  r.join (g512_576_16_19 r d) (j10278 r d) 70294 73539 (by decide +kernel)
theorem j10280 (r : Rules) (d : Data r) : r.good 70294 73539 3677 8168 25316 :=
  r.join (j10279 r d) (j10247 r d) 70294 73539 (by decide +kernel)
theorem j10281 (r : Rules) (d : Data r) : r.good 71580 72604 1117 8168 39432 :=
  r.join (j10277 r d) (j10280 r d) 71580 72604 (by decide +kernel)
theorem j10282 (r : Rules) (d : Data r) : r.good 71524 76794 12917 17882 28469 :=
  r.join (g1536_1792_4_5 r d) (g1792_2048_4_4 r d) 71524 76794 (by decide +kernel)
theorem j10283 (r : Rules) (d : Data r) : r.good 71524 73338 8171 17882 55803 :=
  r.join (j10063 r d) (j10282 r d) 71524 73338 (by decide +kernel)
theorem j10284 (r : Rules) (d : Data r) : r.good 71580 72604 1117 17882 95235 :=
  r.join (j10281 r d) (j10283 r d) 71580 72604 (by decide +kernel)
theorem j10285 (r : Rules) (d : Data r) : r.good 38891 100478 33493 38892 31007 :=
  r.join (g3584_3840_1_2 r d) (g3840_4096_1_2 r d) 38891 100478 (by decide +kernel)
theorem j10286 (r : Rules) (d : Data r) : r.good 66974 84602 28201 38892 61545 :=
  r.join (j10157 r d) (j10285 r d) 66974 84602 (by decide +kernel)
theorem j10287 (r : Rules) (d : Data r) : r.good 68883 76766 17891 38892 120838 :=
  r.join (j10252 r d) (j10286 r d) 68883 76766 (by decide +kernel)
theorem j10288 (r : Rules) (d : Data r) : r.good 71580 72604 1117 38892 216073 :=
  r.join (j10284 r d) (j10287 r d) 71580 72604 (by decide +kernel)
theorem j10289 (r : Rules) (d : Data r) : r.good 71597 133617 66809 71598 27911 :=
  r.join (g6656_6912_1_1 r d) (g6912_7090_1_1 r d) 71597 133617 (by decide +kernel)
theorem j10290 (r : Rules) (d : Data r) : r.good 71597 122001 61001 71598 60603 :=
  r.join (j10161 r d) (j10289 r d) 71597 122001 (by decide +kernel)
theorem j10291 (r : Rules) (d : Data r) : r.good 71597 77805 38903 71598 188349 :=
  r.join (j9976 r d) (j10290 r d) 71597 77805 (by decide +kernel)
theorem j10292 (r : Rules) (d : Data r) : r.good 71597 72604 1117 71598 404422 :=
  r.join (j10288 r d) (j10291 r d) 71597 72604 (by decide +kernel)
theorem block267 (r : Rules) (d : Data r) : r.cover 71628 72602 :=
  r.finish (j10292 r d) 71628 72602 53 (by decide +kernel)
theorem j10293 (r : Rules) (d : Data r) : r.good 72041 73593 1151 1232 530 :=
  r.join (g188_193_61_63 r d) (g193_201_58_61 r d) 72041 73593 (by decide +kernel)
theorem j10294 (r : Rules) (d : Data r) : r.good 72545 73586 1237 1320 495 :=
  r.join (g201_208_56_59 r d) (g208_214_55_56 r d) 72545 73586 (by decide +kernel)
theorem j10295 (r : Rules) (d : Data r) : r.good 72545 73586 1151 1320 1025 :=
  r.join (j10293 r d) (j10294 r d) 72545 73586 (by decide +kernel)
theorem j10296 (r : Rules) (d : Data r) : r.good 72550 74102 1399 1490 671 :=
  r.join (g220_229_50_52 r d) (g229_236_48_50 r d) 72550 74102 (by decide +kernel)
theorem j10297 (r : Rules) (d : Data r) : r.good 72082 73836 1493 1622 848 :=
  r.join (g236_246_46_49 r d) (g246_256_44_46 r d) 72082 73836 (by decide +kernel)
theorem j10298 (r : Rules) (d : Data r) : r.good 72550 73836 1399 1622 1519 :=
  r.join (j10296 r d) (j10297 r d) 72550 73836 (by decide +kernel)
theorem j10299 (r : Rules) (d : Data r) : r.good 72550 73836 1321 1622 1768 :=
  r.join (g214_220_52_55 r d) (j10298 r d) 72550 73836 (by decide +kernel)
theorem j10300 (r : Rules) (d : Data r) : r.good 72550 73586 1151 1622 2793 :=
  r.join (j10295 r d) (j10299 r d) 72550 73586 (by decide +kernel)
theorem j10301 (r : Rules) (d : Data r) : r.good 71873 74755 1627 1754 686 :=
  r.join (g256_264_42_45 r d) (g264_272_41_43 r d) 71873 74755 (by decide +kernel)
theorem j10302 (r : Rules) (d : Data r) : r.good 71873 73877 1627 1878 1292 :=
  r.join (j10301 r d) (g272_287_38_41 r d) 71873 73877 (by decide +kernel)
theorem j10303 (r : Rules) (d : Data r) : r.good 71964 74110 1879 2100 1227 :=
  r.join (g287_302_36_39 r d) (g302_316_34_36 r d) 71964 74110 (by decide +kernel)
theorem j10304 (r : Rules) (d : Data r) : r.good 71964 73877 1627 2100 2519 :=
  r.join (j10302 r d) (j10303 r d) 71964 73877 (by decide +kernel)
theorem j10305 (r : Rules) (d : Data r) : r.good 71311 73884 2111 2460 1919 :=
  r.join (g316_341_31_34 r d) (g341_363_29_31 r d) 71311 73884 (by decide +kernel)
theorem j10306 (r : Rules) (d : Data r) : r.good 71964 73877 1627 2460 4438 :=
  r.join (j10304 r d) (j10305 r d) 71964 73877 (by decide +kernel)
theorem j10307 (r : Rules) (d : Data r) : r.good 71976 74009 2467 3000 2921 :=
  r.join (g363_401_26_29 r d) (g401_429_24_26 r d) 71976 74009 (by decide +kernel)
theorem j10308 (r : Rules) (d : Data r) : r.good 70287 73897 3001 3674 3840 :=
  r.join (g429_471_21_24 r d) (g471_512_19_21 r d) 70287 73897 (by decide +kernel)
theorem j10309 (r : Rules) (d : Data r) : r.good 71976 73897 2467 3674 6761 :=
  r.join (j10307 r d) (j10308 r d) 71976 73897 (by decide +kernel)
theorem j10310 (r : Rules) (d : Data r) : r.good 71976 73877 1627 3674 11199 :=
  r.join (j10306 r d) (j10309 r d) 71976 73877 (by decide +kernel)
theorem j10311 (r : Rules) (d : Data r) : r.good 72550 73586 1151 3674 13992 :=
  r.join (j10300 r d) (j10310 r d) 72550 73586 (by decide +kernel)
theorem j10312 (r : Rules) (d : Data r) : r.good 71689 75344 3677 5852 12399 :=
  r.join (g512_576_17_20 r d) (j10278 r d) 71689 75344 (by decide +kernel)
theorem j10313 (r : Rules) (d : Data r) : r.good 71689 75344 3677 8168 25316 :=
  r.join (j10312 r d) (j10247 r d) 71689 75344 (by decide +kernel)
theorem j10314 (r : Rules) (d : Data r) : r.good 72550 73586 1151 8168 39308 :=
  r.join (j10311 r d) (j10313 r d) 72550 73586 (by decide +kernel)
theorem j10315 (r : Rules) (d : Data r) : r.good 64555 81709 8171 12912 27334 :=
  r.join (g1024_1280_6_9 r d) (g1280_1536_5_7 r d) 64555 81709 (by decide +kernel)
theorem j10316 (r : Rules) (d : Data r) : r.good 71524 76794 8171 17882 55803 :=
  r.join (j10315 r d) (j10282 r d) 71524 76794 (by decide +kernel)
theorem j10317 (r : Rules) (d : Data r) : r.good 72550 73586 1151 17882 95111 :=
  r.join (j10314 r d) (j10316 r d) 72550 73586 (by decide +kernel)
theorem j10318 (r : Rules) (d : Data r) : r.good 72374 100478 33493 38892 31007 :=
  r.join (g3584_3840_2_2 r d) (g3840_4096_1_2 r d) 72374 100478 (by decide +kernel)
theorem j10319 (r : Rules) (d : Data r) : r.good 72374 84602 28201 38892 61545 :=
  r.join (j10157 r d) (j10318 r d) 72374 84602 (by decide +kernel)
theorem j10320 (r : Rules) (d : Data r) : r.good 72374 76766 17891 38892 120838 :=
  r.join (j10252 r d) (j10319 r d) 72374 76766 (by decide +kernel)
theorem j10321 (r : Rules) (d : Data r) : r.good 72550 73586 1151 38892 215949 :=
  r.join (j10317 r d) (j10320 r d) 72550 73586 (by decide +kernel)
theorem j10322 (r : Rules) (d : Data r) : r.good 72469 133617 66809 72470 32946 :=
  r.join (g6656_6912_1_1 r d) (g6912_7168_1_1 r d) 72469 133617 (by decide +kernel)
theorem j10323 (r : Rules) (d : Data r) : r.good 72469 122001 61001 72470 65638 :=
  r.join (j10161 r d) (j10322 r d) 72469 122001 (by decide +kernel)
theorem j10324 (r : Rules) (d : Data r) : r.good 72577 122001 61001 72578 66219 :=
  r.join (j10323 r d) (g7168_7177_1_1 r d) 72577 122001 (by decide +kernel)
theorem j10325 (r : Rules) (d : Data r) : r.good 72577 77805 38903 72578 193965 :=
  r.join (j9976 r d) (j10324 r d) 72577 77805 (by decide +kernel)
theorem j10326 (r : Rules) (d : Data r) : r.good 72577 73586 1151 72578 409914 :=
  r.join (j10321 r d) (j10325 r d) 72577 73586 (by decide +kernel)
theorem block268 (r : Rules) (d : Data r) : r.cover 72603 73577 :=
  r.finish (j10326 r d) 72603 73577 53 (by decide +kernel)
theorem j10327 (r : Rules) (d : Data r) : r.good 73222 74780 1151 1232 530 :=
  r.join (g188_193_62_64 r d) (g193_201_59_62 r d) 73222 74780 (by decide +kernel)
theorem j10328 (r : Rules) (d : Data r) : r.good 73473 74877 1237 1320 536 :=
  r.join (g201_208_57_60 r d) (g208_214_55_57 r d) 73473 74877 (by decide +kernel)
theorem j10329 (r : Rules) (d : Data r) : r.good 73473 74780 1151 1320 1066 :=
  r.join (j10327 r d) (j10328 r d) 73473 74780 (by decide +kernel)
theorem j10330 (r : Rules) (d : Data r) : r.good 72961 75545 1399 1490 629 :=
  r.join (g220_229_50_53 r d) (g229_236_49_51 r d) 72961 75545 (by decide +kernel)
theorem j10331 (r : Rules) (d : Data r) : r.good 72945 74649 1493 1622 848 :=
  r.join (g236_246_46_49 r d) (g246_256_45_47 r d) 72945 74649 (by decide +kernel)
theorem j10332 (r : Rules) (d : Data r) : r.good 72961 74649 1399 1622 1477 :=
  r.join (j10330 r d) (j10331 r d) 72961 74649 (by decide +kernel)
theorem j10333 (r : Rules) (d : Data r) : r.good 73193 74649 1321 1622 1726 :=
  r.join (g214_220_53_56 r d) (j10332 r d) 73193 74649 (by decide +kernel)
theorem j10334 (r : Rules) (d : Data r) : r.good 73473 74649 1151 1622 2792 :=
  r.join (j10329 r d) (j10333 r d) 73473 74649 (by decide +kernel)
theorem j10335 (r : Rules) (d : Data r) : r.good 72971 74755 1627 1824 988 :=
  r.join (g256_264_43_45 r d) (g264_280_40_43 r d) 72971 74755 (by decide +kernel)
theorem j10336 (r : Rules) (d : Data r) : r.good 72113 75070 1831 2054 1178 :=
  r.join (g280_295_37_40 r d) (g295_309_35_38 r d) 72113 75070 (by decide +kernel)
theorem j10337 (r : Rules) (d : Data r) : r.good 72971 74755 1627 2054 2166 :=
  r.join (j10335 r d) (j10336 r d) 72971 74755 (by decide +kernel)
theorem j10338 (r : Rules) (d : Data r) : r.good 72587 75004 2143 2504 1878 :=
  r.join (g322_346_31_34 r d) (g346_367_29_31 r d) 72587 75004 (by decide +kernel)
theorem j10339 (r : Rules) (d : Data r) : r.good 72794 75004 2063 2504 2407 :=
  r.join (g309_322_34_36 r d) (j10338 r d) 72794 75004 (by decide +kernel)
theorem j10340 (r : Rules) (d : Data r) : r.good 72971 74755 1627 2504 4573 :=
  r.join (j10337 r d) (j10339 r d) 72971 74755 (by decide +kernel)
theorem j10341 (r : Rules) (d : Data r) : r.good 72514 75356 2521 3012 2833 :=
  r.join (g367_404_26_29 r d) (g404_431_24_26 r d) 72514 75356 (by decide +kernel)
theorem j10342 (r : Rules) (d : Data r) : r.good 73460 75474 3019 3674 3747 :=
  r.join (g431_472_21_24 r d) (g472_512_20_22 r d) 73460 75474 (by decide +kernel)
theorem j10343 (r : Rules) (d : Data r) : r.good 73460 75356 2521 3674 6580 :=
  r.join (j10341 r d) (j10342 r d) 73460 75356 (by decide +kernel)
theorem j10344 (r : Rules) (d : Data r) : r.good 73460 74755 1627 3674 11153 :=
  r.join (j10340 r d) (j10343 r d) 73460 74755 (by decide +kernel)
theorem j10345 (r : Rules) (d : Data r) : r.good 73473 74649 1151 3674 13945 :=
  r.join (j10334 r d) (j10344 r d) 73473 74649 (by decide +kernel)
theorem j10346 (r : Rules) (d : Data r) : r.good 73503 75344 3677 8168 25265 :=
  r.join (j10312 r d) (g768_1024_9_12 r d) 73503 75344 (by decide +kernel)
theorem j10347 (r : Rules) (d : Data r) : r.good 73503 74649 1151 8168 39210 :=
  r.join (j10345 r d) (j10346 r d) 73503 74649 (by decide +kernel)
theorem j10348 (r : Rules) (d : Data r) : r.good 73241 81709 8171 12912 27334 :=
  r.join (g1024_1280_7_9 r d) (g1280_1536_5_7 r d) 73241 81709 (by decide +kernel)
theorem j10349 (r : Rules) (d : Data r) : r.good 73241 76794 8171 17882 55803 :=
  r.join (j10348 r d) (j10282 r d) 73241 76794 (by decide +kernel)
theorem j10350 (r : Rules) (d : Data r) : r.good 73503 74649 1151 17882 95013 :=
  r.join (j10347 r d) (j10349 r d) 73503 74649 (by decide +kernel)
theorem j10351 (r : Rules) (d : Data r) : r.good 73503 74649 1151 38892 215851 :=
  r.join (j10350 r d) (j10320 r d) 73503 74649 (by decide +kernel)
theorem j10352 (r : Rules) (d : Data r) : r.good 73571 122001 61001 73572 71777 :=
  r.join (j10323 r d) (g7168_7263_1_1 r d) 73571 122001 (by decide +kernel)
theorem j10353 (r : Rules) (d : Data r) : r.good 73571 77805 38903 73572 199523 :=
  r.join (j9976 r d) (j10352 r d) 73571 77805 (by decide +kernel)
theorem j10354 (r : Rules) (d : Data r) : r.good 73571 74649 1151 73572 415374 :=
  r.join (j10351 r d) (j10353 r d) 73571 74649 (by decide +kernel)
theorem block269 (r : Rules) (d : Data r) : r.cover 73578 74552 :=
  r.finish (j10354 r d) 73578 74552 53 (by decide +kernel)
theorem j10355 (r : Rules) (d : Data r) : r.good 73966 75594 1163 1250 491 :=
  r.join (g190_195_62_64 r d) (g195_203_59_62 r d) 73966 75594 (by decide +kernel)
theorem j10356 (r : Rules) (d : Data r) : r.good 74312 75539 1259 1328 537 :=
  r.join (g203_210_57_59 r d) (g210_216_56_58 r d) 74312 75539 (by decide +kernel)
theorem j10357 (r : Rules) (d : Data r) : r.good 74312 75539 1163 1328 1028 :=
  r.join (j10355 r d) (j10356 r d) 74312 75539 (by decide +kernel)
theorem j10358 (r : Rules) (d : Data r) : r.good 74516 76215 1361 1484 712 :=
  r.join (g216_226_52_55 r d) (g226_234_50_52 r d) 74516 76215 (by decide +kernel)
theorem j10359 (r : Rules) (d : Data r) : r.good 73273 75836 1487 1622 933 :=
  r.join (g234_245_47_50 r d) (g245_256_45_48 r d) 73273 75836 (by decide +kernel)
theorem j10360 (r : Rules) (d : Data r) : r.good 74516 75836 1361 1622 1645 :=
  r.join (j10358 r d) (j10359 r d) 74516 75836 (by decide +kernel)
theorem j10361 (r : Rules) (d : Data r) : r.good 74516 75539 1163 1622 2673 :=
  r.join (j10357 r d) (j10360 r d) 74516 75539 (by decide +kernel)
theorem j10362 (r : Rules) (d : Data r) : r.good 73626 76454 1627 1754 686 :=
  r.join (g256_264_43_46 r d) (g264_272_42_44 r d) 73626 76454 (by decide +kernel)
theorem j10363 (r : Rules) (d : Data r) : r.good 73626 75636 1627 1878 1292 :=
  r.join (j10362 r d) (g272_287_39_42 r d) 73626 75636 (by decide +kernel)
theorem j10364 (r : Rules) (d : Data r) : r.good 73963 76113 1879 2100 1227 :=
  r.join (g287_302_37_40 r d) (g302_316_35_37 r d) 73963 76113 (by decide +kernel)
theorem j10365 (r : Rules) (d : Data r) : r.good 73963 75636 1627 2100 2519 :=
  r.join (j10363 r d) (j10364 r d) 73963 75636 (by decide +kernel)
theorem j10366 (r : Rules) (d : Data r) : r.good 73770 75995 2111 2460 1964 :=
  r.join (g316_341_32_35 r d) (g341_363_30_32 r d) 73770 75995 (by decide +kernel)
theorem j10367 (r : Rules) (d : Data r) : r.good 73963 75636 1627 2460 4483 :=
  r.join (j10365 r d) (j10366 r d) 73963 75636 (by decide +kernel)
theorem j10368 (r : Rules) (d : Data r) : r.good 74331 76476 2467 3000 2875 :=
  r.join (g363_401_27_30 r d) (g401_429_24_27 r d) 74331 76476 (by decide +kernel)
theorem j10369 (r : Rules) (d : Data r) : r.good 73634 77256 3001 3674 3840 :=
  r.join (g429_471_22_25 r d) (g471_512_20_22 r d) 73634 77256 (by decide +kernel)
theorem j10370 (r : Rules) (d : Data r) : r.good 74331 76476 2467 3674 6715 :=
  r.join (j10368 r d) (j10369 r d) 74331 76476 (by decide +kernel)
theorem j10371 (r : Rules) (d : Data r) : r.good 74331 75636 1627 3674 11198 :=
  r.join (j10367 r d) (j10370 r d) 74331 75636 (by decide +kernel)
theorem j10372 (r : Rules) (d : Data r) : r.good 74516 75539 1163 3674 13871 :=
  r.join (j10361 r d) (j10371 r d) 74516 75539 (by decide +kernel)
theorem j10373 (r : Rules) (d : Data r) : r.good 70294 75941 4219 5852 9390 :=
  r.join (g576_672_14_17 r d) (g672_768_12_15 r d) 70294 75941 (by decide +kernel)
theorem j10374 (r : Rules) (d : Data r) : r.good 71689 75941 3677 5852 12399 :=
  r.join (g512_576_17_20 r d) (j10373 r d) 71689 75941 (by decide +kernel)
theorem j10375 (r : Rules) (d : Data r) : r.good 73503 75941 3677 8168 25265 :=
  r.join (j10374 r d) (g768_1024_9_12 r d) 73503 75941 (by decide +kernel)
theorem j10376 (r : Rules) (d : Data r) : r.good 74516 75539 1163 8168 39136 :=
  r.join (j10372 r d) (j10375 r d) 74516 75539 (by decide +kernel)
theorem j10377 (r : Rules) (d : Data r) : r.good 74516 75539 1163 17882 94939 :=
  r.join (j10376 r d) (j10349 r d) 74516 75539 (by decide +kernel)
theorem j10378 (r : Rules) (d : Data r) : r.good 74516 75539 1163 38892 215777 :=
  r.join (j10377 r d) (j10320 r d) 74516 75539 (by decide +kernel)
theorem j10379 (r : Rules) (d : Data r) : r.good 74551 122001 61001 74552 77536 :=
  r.join (j10323 r d) (g7168_7352_1_1 r d) 74551 122001 (by decide +kernel)
theorem j10380 (r : Rules) (d : Data r) : r.good 74551 77805 38903 74552 205282 :=
  r.join (j9976 r d) (j10379 r d) 74551 77805 (by decide +kernel)
theorem j10381 (r : Rules) (d : Data r) : r.good 74551 75539 1163 74552 421059 :=
  r.join (j10378 r d) (j10380 r d) 74551 75539 (by decide +kernel)
theorem block270 (r : Rules) (d : Data r) : r.cover 74553 75527 :=
  r.finish (j10381 r d) 74553 75527 53 (by decide +kernel)
theorem j10382 (r : Rules) (d : Data r) : r.good 74969 76764 1181 1260 450 :=
  r.join (g192_200_61_64 r d) (g200_204_59_62 r d) 74969 76764 (by decide +kernel)
theorem j10383 (r : Rules) (d : Data r) : r.good 75458 76619 1277 1362 537 :=
  r.join (g204_211_58_59 r d) (g211_217_55_58 r d) 75458 76619 (by decide +kernel)
theorem j10384 (r : Rules) (d : Data r) : r.good 75458 76619 1181 1362 987 :=
  r.join (j10382 r d) (j10383 r d) 75458 76619 (by decide +kernel)
theorem j10385 (r : Rules) (d : Data r) : r.good 74828 76551 1367 1488 712 :=
  r.join (g217_227_52_55 r d) (g227_235_50_52 r d) 74828 76551 (by decide +kernel)
theorem j10386 (r : Rules) (d : Data r) : r.good 75216 76978 1489 1622 847 :=
  r.join (g235_246_48_51 r d) (g246_256_46_48 r d) 75216 76978 (by decide +kernel)
theorem j10387 (r : Rules) (d : Data r) : r.good 75216 76551 1367 1622 1559 :=
  r.join (j10385 r d) (j10386 r d) 75216 76551 (by decide +kernel)
theorem j10388 (r : Rules) (d : Data r) : r.good 75458 76551 1181 1622 2546 :=
  r.join (j10384 r d) (j10387 r d) 75458 76551 (by decide +kernel)
theorem j10389 (r : Rules) (d : Data r) : r.good 75379 78095 1627 1754 643 :=
  r.join (g256_264_44_47 r d) (g264_272_43_45 r d) 75379 78095 (by decide +kernel)
theorem j10390 (r : Rules) (d : Data r) : r.good 75379 77395 1627 1878 1249 :=
  r.join (j10389 r d) (g272_287_40_43 r d) 75379 77395 (by decide +kernel)
theorem j10391 (r : Rules) (d : Data r) : r.good 73963 77038 1879 2100 1183 :=
  r.join (g287_302_37_40 r d) (g302_316_35_38 r d) 73963 77038 (by decide +kernel)
theorem j10392 (r : Rules) (d : Data r) : r.good 75379 77038 1627 2100 2432 :=
  r.join (j10390 r d) (j10391 r d) 75379 77038 (by decide +kernel)
theorem j10393 (r : Rules) (d : Data r) : r.good 73921 77734 2221 2550 1794 :=
  r.join (g329_352_31_34 r d) (g352_372_29_32 r d) 73921 77734 (by decide +kernel)
theorem j10394 (r : Rules) (d : Data r) : r.good 75242 77734 2111 2550 2325 :=
  r.join (g316_329_34_36 r d) (j10393 r d) 75242 77734 (by decide +kernel)
theorem j10395 (r : Rules) (d : Data r) : r.good 75379 77038 1627 2550 4757 :=
  r.join (j10392 r d) (j10394 r d) 75379 77038 (by decide +kernel)
theorem j10396 (r : Rules) (d : Data r) : r.good 72888 76529 2551 3038 2791 :=
  r.join (g372_407_26_29 r d) (g407_434_24_27 r d) 72888 76529 (by decide +kernel)
theorem j10397 (r : Rules) (d : Data r) : r.good 73942 77532 3041 3674 3608 :=
  r.join (g434_473_22_25 r d) (g473_512_20_22 r d) 73942 77532 (by decide +kernel)
theorem j10398 (r : Rules) (d : Data r) : r.good 73942 76529 2551 3674 6399 :=
  r.join (j10396 r d) (j10397 r d) 73942 76529 (by decide +kernel)
theorem j10399 (r : Rules) (d : Data r) : r.good 75379 76529 1627 3674 11156 :=
  r.join (j10395 r d) (j10398 r d) 75379 76529 (by decide +kernel)
theorem j10400 (r : Rules) (d : Data r) : r.good 75458 76529 1181 3674 13702 :=
  r.join (j10388 r d) (j10399 r d) 75458 76529 (by decide +kernel)
theorem j10401 (r : Rules) (d : Data r) : r.good 75315 80160 4219 5852 9390 :=
  r.join (g576_672_15_18 r d) (g672_768_12_15 r d) 75315 80160 (by decide +kernel)
theorem j10402 (r : Rules) (d : Data r) : r.good 75315 77216 3677 5852 12399 :=
  r.join (g512_576_17_20 r d) (j10401 r d) 75315 77216 (by decide +kernel)
theorem j10403 (r : Rules) (d : Data r) : r.good 73503 76812 5857 8168 12917 :=
  r.join (g768_896_10_13 r d) (g896_1024_9_10 r d) 73503 76812 (by decide +kernel)
theorem j10404 (r : Rules) (d : Data r) : r.good 75315 76812 3677 8168 25316 :=
  r.join (j10402 r d) (j10403 r d) 75315 76812 (by decide +kernel)
theorem j10405 (r : Rules) (d : Data r) : r.good 75458 76529 1181 8168 39018 :=
  r.join (j10400 r d) (j10404 r d) 75458 76529 (by decide +kernel)
theorem j10406 (r : Rules) (d : Data r) : r.good 75458 76529 1181 17882 94821 :=
  r.join (j10405 r d) (j10349 r d) 75458 76529 (by decide +kernel)
theorem j10407 (r : Rules) (d : Data r) : r.good 75458 76529 1181 38892 215659 :=
  r.join (j10406 r d) (j10320 r d) 75458 76529 (by decide +kernel)
theorem j10408 (r : Rules) (d : Data r) : r.good 75527 144961 72481 75528 17468 :=
  r.join (g7168_7424_1_1 r d) (g7424_7438_1_1 r d) 75527 144961 (by decide +kernel)
theorem j10409 (r : Rules) (d : Data r) : r.good 75527 122001 61001 75528 83106 :=
  r.join (j10323 r d) (j10408 r d) 75527 122001 (by decide +kernel)
theorem j10410 (r : Rules) (d : Data r) : r.good 75527 77805 38903 75528 210852 :=
  r.join (j9976 r d) (j10409 r d) 75527 77805 (by decide +kernel)
theorem j10411 (r : Rules) (d : Data r) : r.good 75527 76529 1181 75528 426511 :=
  r.join (j10407 r d) (j10410 r d) 75527 76529 (by decide +kernel)
theorem block271 (r : Rules) (d : Data r) : r.cover 75528 76502 :=
  r.finish (j10411 r d) 75528 76502 53 (by decide +kernel)
theorem j10412 (r : Rules) (d : Data r) : r.good 76169 77819 1249 1322 536 :=
  r.join (g202_209_59_62 r d) (g209_215_57_59 r d) 76169 77819 (by decide +kernel)
theorem j10413 (r : Rules) (d : Data r) : r.good 75419 78260 1327 1424 291 :=
  r.join (g215_218_55_58 r d) (g218_223_53_56 r d) 75419 78260 (by decide +kernel)
theorem j10414 (r : Rules) (d : Data r) : r.good 76169 77819 1249 1424 827 :=
  r.join (j10412 r d) (j10413 r d) 76169 77819 (by decide +kernel)
theorem j10415 (r : Rules) (d : Data r) : r.good 76169 77544 1193 1424 1155 :=
  r.join (g194_202_61_64 r d) (j10414 r d) 76169 77544 (by decide +kernel)
theorem j10416 (r : Rules) (d : Data r) : r.good 76187 77949 1481 1622 1016 :=
  r.join (g232_244_49_52 r d) (g244_256_47_49 r d) 76187 77949 (by decide +kernel)
theorem j10417 (r : Rules) (d : Data r) : r.good 76492 77949 1427 1622 1309 :=
  r.join (g223_232_52_54 r d) (j10416 r d) 76492 77949 (by decide +kernel)
theorem j10418 (r : Rules) (d : Data r) : r.good 76492 77544 1193 1622 2464 :=
  r.join (j10415 r d) (j10417 r d) 76492 77544 (by decide +kernel)
theorem j10419 (r : Rules) (d : Data r) : r.good 76365 78095 1627 1754 643 :=
  r.join (g256_264_45_47 r d) (g264_272_43_45 r d) 76365 78095 (by decide +kernel)
theorem j10420 (r : Rules) (d : Data r) : r.good 76365 78095 1627 1824 945 :=
  r.join (j10419 r d) (g272_280_41_44 r d) 76365 78095 (by decide +kernel)
theorem j10421 (r : Rules) (d : Data r) : r.good 76011 78039 1831 2054 1222 :=
  r.join (g280_295_39_42 r d) (g295_309_37_39 r d) 76011 78039 (by decide +kernel)
theorem j10422 (r : Rules) (d : Data r) : r.good 76365 78039 1627 2054 2167 :=
  r.join (j10420 r d) (j10421 r d) 76365 78039 (by decide +kernel)
theorem j10423 (r : Rules) (d : Data r) : r.good 74935 78393 2063 2252 1017 :=
  r.join (g309_322_35_37 r d) (g322_334_33_36 r d) 74935 78393 (by decide +kernel)
theorem j10424 (r : Rules) (d : Data r) : r.good 75197 79344 2267 2594 1842 :=
  r.join (g334_357_31_34 r d) (g357_377_29_32 r d) 75197 79344 (by decide +kernel)
theorem j10425 (r : Rules) (d : Data r) : r.good 75197 78393 2063 2594 2859 :=
  r.join (j10423 r d) (j10424 r d) 75197 78393 (by decide +kernel)
theorem j10426 (r : Rules) (d : Data r) : r.good 76365 78039 1627 2594 5026 :=
  r.join (j10422 r d) (j10425 r d) 76365 78039 (by decide +kernel)
theorem j10427 (r : Rules) (d : Data r) : r.good 73762 78269 2609 3062 2703 :=
  r.join (g377_411_26_29 r d) (g411_437_24_27 r d) 73762 78269 (by decide +kernel)
theorem j10428 (r : Rules) (d : Data r) : r.good 74206 77946 3067 3674 3469 :=
  r.join (g437_475_22_25 r d) (g475_512_20_22 r d) 74206 77946 (by decide +kernel)
theorem j10429 (r : Rules) (d : Data r) : r.good 74206 77946 2609 3674 6172 :=
  r.join (j10427 r d) (j10428 r d) 74206 77946 (by decide +kernel)
theorem j10430 (r : Rules) (d : Data r) : r.good 76365 77946 1627 3674 11198 :=
  r.join (j10426 r d) (j10429 r d) 76365 77946 (by decide +kernel)
theorem j10431 (r : Rules) (d : Data r) : r.good 76492 77544 1193 3674 13662 :=
  r.join (j10418 r d) (j10430 r d) 76492 77544 (by decide +kernel)
theorem j10432 (r : Rules) (d : Data r) : r.good 76063 80160 4219 5852 9440 :=
  r.join (g576_672_15_18 r d) (g672_768_13_15 r d) 76063 80160 (by decide +kernel)
theorem j10433 (r : Rules) (d : Data r) : r.good 76063 80160 3677 5852 12449 :=
  r.join (g512_576_18_21 r d) (j10432 r d) 76063 80160 (by decide +kernel)
theorem j10434 (r : Rules) (d : Data r) : r.good 73503 81997 5857 8168 12917 :=
  r.join (g768_896_10_13 r d) (g896_1024_9_11 r d) 73503 81997 (by decide +kernel)
theorem j10435 (r : Rules) (d : Data r) : r.good 76063 80160 3677 8168 25366 :=
  r.join (j10433 r d) (j10434 r d) 76063 80160 (by decide +kernel)
theorem j10436 (r : Rules) (d : Data r) : r.good 76492 77544 1193 8168 39028 :=
  r.join (j10431 r d) (j10435 r d) 76492 77544 (by decide +kernel)
theorem j10437 (r : Rules) (d : Data r) : r.good 71524 77501 12917 17882 28469 :=
  r.join (g1536_1792_4_5 r d) (g1792_2048_4_5 r d) 71524 77501 (by decide +kernel)
theorem j10438 (r : Rules) (d : Data r) : r.good 73241 77501 8171 17882 55803 :=
  r.join (j10348 r d) (j10437 r d) 73241 77501 (by decide +kernel)
theorem j10439 (r : Rules) (d : Data r) : r.good 76492 77501 1193 17882 94831 :=
  r.join (j10436 r d) (j10438 r d) 76492 77501 (by decide +kernel)
theorem j10440 (r : Rules) (d : Data r) : r.good 56366 91851 22963 28184 29979 :=
  r.join (g2560_2816_2_3 r d) (g2816_3072_2_3 r d) 56366 91851 (by decide +kernel)
theorem j10441 (r : Rules) (d : Data r) : r.good 68883 81627 17891 28184 59293 :=
  r.join (j10251 r d) (j10440 r d) 68883 81627 (by decide +kernel)
theorem j10442 (r : Rules) (d : Data r) : r.good 72374 81627 17891 38892 120838 :=
  r.join (j10441 r d) (j10319 r d) 72374 81627 (by decide +kernel)
theorem j10443 (r : Rules) (d : Data r) : r.good 76492 77501 1193 38892 215669 :=
  r.join (j10439 r d) (j10442 r d) 76492 77501 (by decide +kernel)
theorem j10444 (r : Rules) (d : Data r) : r.good 76493 144961 72481 76494 23045 :=
  r.join (g7168_7424_1_1 r d) (g7424_7524_1_1 r d) 76493 144961 (by decide +kernel)
theorem j10445 (r : Rules) (d : Data r) : r.good 76493 122001 61001 76494 88683 :=
  r.join (j10323 r d) (j10444 r d) 76493 122001 (by decide +kernel)
theorem j10446 (r : Rules) (d : Data r) : r.good 76493 77805 38903 76494 216429 :=
  r.join (j9976 r d) (j10445 r d) 76493 77805 (by decide +kernel)
theorem j10447 (r : Rules) (d : Data r) : r.good 76493 77501 1193 76494 432098 :=
  r.join (j10443 r d) (j10446 r d) 76493 77501 (by decide +kernel)
theorem block272 (r : Rules) (d : Data r) : r.cover 76503 77477 :=
  r.finish (j10447 r d) 76503 77477 53 (by decide +kernel)
theorem j10448 (r : Rules) (d : Data r) : r.good 77336 79259 1303 1382 332 :=
  r.join (g211_214_58_60 r d) (g214_220_56_59 r d) 77336 79259 (by decide +kernel)
theorem j10449 (r : Rules) (d : Data r) : r.good 77336 79173 1277 1382 621 :=
  r.join (g204_211_59_61 r d) (j10448 r d) 77336 79173 (by decide +kernel)
theorem j10450 (r : Rules) (d : Data r) : r.good 77336 78844 1213 1382 949 :=
  r.join (g196_204_61_64 r d) (j10449 r d) 77336 78844 (by decide +kernel)
theorem j10451 (r : Rules) (d : Data r) : r.good 77450 78461 1453 1622 1143 :=
  r.join (g229_243_50_53 r d) (g243_256_47_50 r d) 77450 78461 (by decide +kernel)
theorem j10452 (r : Rules) (d : Data r) : r.good 77450 78461 1399 1622 1436 :=
  r.join (g220_229_53_56 r d) (j10451 r d) 77450 78461 (by decide +kernel)
theorem j10453 (r : Rules) (d : Data r) : r.good 77450 78461 1213 1622 2385 :=
  r.join (j10450 r d) (j10452 r d) 77450 78461 (by decide +kernel)
theorem j10454 (r : Rules) (d : Data r) : r.good 77132 79722 1627 1754 643 :=
  r.join (g256_264_45_48 r d) (g264_272_44_46 r d) 77132 79722 (by decide +kernel)
theorem j10455 (r : Rules) (d : Data r) : r.good 77132 79154 1627 1878 1249 :=
  r.join (j10454 r d) (g272_287_41_44 r d) 77132 79154 (by decide +kernel)
theorem j10456 (r : Rules) (d : Data r) : r.good 75962 78917 1879 2100 1183 :=
  r.join (g287_302_38_41 r d) (g302_316_36_39 r d) 75962 78917 (by decide +kernel)
theorem j10457 (r : Rules) (d : Data r) : r.good 77132 78917 1627 2100 2432 :=
  r.join (j10455 r d) (j10456 r d) 77132 78917 (by decide +kernel)
theorem j10458 (r : Rules) (d : Data r) : r.good 76470 78638 2221 2550 1884 :=
  r.join (g329_352_32_35 r d) (g352_372_30_32 r d) 76470 78638 (by decide +kernel)
theorem j10459 (r : Rules) (d : Data r) : r.good 77455 78638 2111 2550 2415 :=
  r.join (g316_329_35_37 r d) (j10458 r d) 77455 78638 (by decide +kernel)
theorem j10460 (r : Rules) (d : Data r) : r.good 77455 78638 1627 2550 4847 :=
  r.join (j10457 r d) (j10459 r d) 77455 78638 (by decide +kernel)
theorem j10461 (r : Rules) (d : Data r) : r.good 75925 78483 2551 3038 2746 :=
  r.join (g372_407_27_30 r d) (g407_434_25_27 r d) 75925 78483 (by decide +kernel)
theorem j10462 (r : Rules) (d : Data r) : r.good 77303 79065 3041 3674 3655 :=
  r.join (g434_473_23_25 r d) (g473_512_21_23 r d) 77303 79065 (by decide +kernel)
theorem j10463 (r : Rules) (d : Data r) : r.good 77303 78483 2551 3674 6401 :=
  r.join (j10461 r d) (j10462 r d) 77303 78483 (by decide +kernel)
theorem j10464 (r : Rules) (d : Data r) : r.good 77455 78483 1627 3674 11248 :=
  r.join (j10460 r d) (j10463 r d) 77455 78483 (by decide +kernel)
theorem j10465 (r : Rules) (d : Data r) : r.good 77455 78461 1213 3674 13633 :=
  r.join (j10453 r d) (j10464 r d) 77455 78461 (by decide +kernel)
theorem j10466 (r : Rules) (d : Data r) : r.good 76747 81997 5857 8168 12917 :=
  r.join (g768_896_11_13 r d) (g896_1024_9_11 r d) 76747 81997 (by decide +kernel)
theorem j10467 (r : Rules) (d : Data r) : r.good 76747 80160 3677 8168 25366 :=
  r.join (j10433 r d) (j10466 r d) 76747 80160 (by decide +kernel)
theorem j10468 (r : Rules) (d : Data r) : r.good 77455 78461 1213 8168 38999 :=
  r.join (j10465 r d) (j10467 r d) 77455 78461 (by decide +kernel)
theorem j10469 (r : Rules) (d : Data r) : r.good 77466 81709 8171 12912 27334 :=
  r.join (g1024_1280_7_9 r d) (g1280_1536_6_7 r d) 77466 81709 (by decide +kernel)
theorem j10470 (r : Rules) (d : Data r) : r.good 76745 90418 12917 17882 28469 :=
  r.join (g1536_1792_5_6 r d) (g1792_2048_4_5 r d) 76745 90418 (by decide +kernel)
theorem j10471 (r : Rules) (d : Data r) : r.good 77466 81709 8171 17882 55803 :=
  r.join (j10469 r d) (j10470 r d) 77466 81709 (by decide +kernel)
theorem j10472 (r : Rules) (d : Data r) : r.good 77466 78461 1213 17882 94802 :=
  r.join (j10468 r d) (j10471 r d) 77466 78461 (by decide +kernel)
theorem j10473 (r : Rules) (d : Data r) : r.good 76749 91851 22963 28184 29979 :=
  r.join (g2560_2816_3_3 r d) (g2816_3072_2_3 r d) 76749 91851 (by decide +kernel)
theorem j10474 (r : Rules) (d : Data r) : r.good 76749 81627 17891 28184 59293 :=
  r.join (j10251 r d) (j10473 r d) 76749 81627 (by decide +kernel)
theorem j10475 (r : Rules) (d : Data r) : r.good 76749 81627 17891 38892 120838 :=
  r.join (j10474 r d) (j10319 r d) 76749 81627 (by decide +kernel)
theorem j10476 (r : Rules) (d : Data r) : r.good 77466 78461 1213 38892 215640 :=
  r.join (j10472 r d) (j10475 r d) 77466 78461 (by decide +kernel)
theorem j10477 (r : Rules) (d : Data r) : r.good 44273 83241 38903 44274 31421 :=
  r.join (g4096_4352_1_2 r d) (g4352_4608_1_1 r d) 44273 83241 (by decide +kernel)
theorem j10478 (r : Rules) (d : Data r) : r.good 49871 83241 38903 49872 63211 :=
  r.join (j10477 r d) (j9579 r d) 49871 83241 (by decide +kernel)
theorem j10479 (r : Rules) (d : Data r) : r.good 60961 83241 38903 60962 127746 :=
  r.join (j10478 r d) (j9975 r d) 60961 83241 (by decide +kernel)
theorem j10480 (r : Rules) (d : Data r) : r.good 77477 144961 72481 77478 28564 :=
  r.join (g7168_7424_1_1 r d) (g7424_7609_1_1 r d) 77477 144961 (by decide +kernel)
theorem j10481 (r : Rules) (d : Data r) : r.good 77477 122001 61001 77478 94202 :=
  r.join (j10323 r d) (j10480 r d) 77477 122001 (by decide +kernel)
theorem j10482 (r : Rules) (d : Data r) : r.good 77477 83241 38903 77478 221948 :=
  r.join (j10479 r d) (j10481 r d) 77477 83241 (by decide +kernel)
theorem j10483 (r : Rules) (d : Data r) : r.good 77477 78461 1213 77478 437588 :=
  r.join (j10476 r d) (j10482 r d) 77477 78461 (by decide +kernel)
theorem block273 (r : Rules) (d : Data r) : r.cover 77478 78452 :=
  r.finish (j10483 r d) 77478 78452 53 (by decide +kernel)
theorem j10484 (r : Rules) (d : Data r) : r.good 78420 79545 1283 1374 496 :=
  r.join (g206_213_60_61 r d) (g213_219_57_60 r d) 78420 79545 (by decide +kernel)
theorem j10485 (r : Rules) (d : Data r) : r.good 78420 79494 1223 1374 825 :=
  r.join (g198_206_61_64 r d) (j10484 r d) 78420 79494 (by decide +kernel)
theorem j10486 (r : Rules) (d : Data r) : r.good 78354 79914 1381 1490 629 :=
  r.join (g219_229_54_57 r d) (g229_236_52_54 r d) 78354 79914 (by decide +kernel)
theorem j10487 (r : Rules) (d : Data r) : r.good 78350 80120 1493 1622 805 :=
  r.join (g236_246_50_53 r d) (g246_256_48_50 r d) 78350 80120 (by decide +kernel)
theorem j10488 (r : Rules) (d : Data r) : r.good 78354 79914 1381 1622 1434 :=
  r.join (j10486 r d) (j10487 r d) 78354 79914 (by decide +kernel)
theorem j10489 (r : Rules) (d : Data r) : r.good 78420 79494 1223 1622 2259 :=
  r.join (j10485 r d) (j10488 r d) 78420 79494 (by decide +kernel)
theorem j10490 (r : Rules) (d : Data r) : r.good 78389 79722 1627 1824 945 :=
  r.join (g256_264_46_48 r d) (g264_280_43_46 r d) 78389 79722 (by decide +kernel)
theorem j10491 (r : Rules) (d : Data r) : r.good 78014 79990 1831 2054 1222 :=
  r.join (g280_295_40_43 r d) (g295_309_38_40 r d) 78014 79990 (by decide +kernel)
theorem j10492 (r : Rules) (d : Data r) : r.good 78389 79722 1627 2054 2167 :=
  r.join (j10490 r d) (j10491 r d) 78389 79722 (by decide +kernel)
theorem j10493 (r : Rules) (d : Data r) : r.good 77076 80456 2063 2252 1061 :=
  r.join (g309_322_36_38 r d) (g322_334_34_37 r d) 77076 80456 (by decide +kernel)
theorem j10494 (r : Rules) (d : Data r) : r.good 77790 79760 2267 2594 1932 :=
  r.join (g334_357_32_35 r d) (g357_377_30_32 r d) 77790 79760 (by decide +kernel)
theorem j10495 (r : Rules) (d : Data r) : r.good 77790 79760 2063 2594 2993 :=
  r.join (j10493 r d) (j10494 r d) 77790 79760 (by decide +kernel)
theorem j10496 (r : Rules) (d : Data r) : r.good 78389 79722 1627 2594 5160 :=
  r.join (j10492 r d) (j10495 r d) 78389 79722 (by decide +kernel)
theorem j10497 (r : Rules) (d : Data r) : r.good 76599 79603 2609 3062 2657 :=
  r.join (g377_411_27_30 r d) (g411_437_25_27 r d) 76599 79603 (by decide +kernel)
theorem j10498 (r : Rules) (d : Data r) : r.good 77579 79741 3067 3674 3516 :=
  r.join (g437_475_23_25 r d) (g475_512_21_23 r d) 77579 79741 (by decide +kernel)
theorem j10499 (r : Rules) (d : Data r) : r.good 77579 79603 2609 3674 6173 :=
  r.join (j10497 r d) (j10498 r d) 77579 79603 (by decide +kernel)
theorem j10500 (r : Rules) (d : Data r) : r.good 78389 79603 1627 3674 11333 :=
  r.join (j10496 r d) (j10499 r d) 78389 79603 (by decide +kernel)
theorem j10501 (r : Rules) (d : Data r) : r.good 78420 79494 1223 3674 13592 :=
  r.join (j10489 r d) (j10500 r d) 78420 79494 (by decide +kernel)
theorem j10502 (r : Rules) (d : Data r) : r.good 78420 79494 1223 8168 38958 :=
  r.join (j10501 r d) (j10467 r d) 78420 79494 (by decide +kernel)
theorem j10503 (r : Rules) (d : Data r) : r.good 78420 79494 1223 17882 94761 :=
  r.join (j10502 r d) (j10471 r d) 78420 79494 (by decide +kernel)
theorem j10504 (r : Rules) (d : Data r) : r.good 77782 100478 33493 38892 31007 :=
  r.join (g3584_3840_2_2 r d) (g3840_4096_2_2 r d) 77782 100478 (by decide +kernel)
theorem j10505 (r : Rules) (d : Data r) : r.good 77782 84602 28201 38892 61545 :=
  r.join (j10157 r d) (j10504 r d) 77782 84602 (by decide +kernel)
theorem j10506 (r : Rules) (d : Data r) : r.good 77782 81627 17891 38892 120838 :=
  r.join (j10474 r d) (j10505 r d) 77782 81627 (by decide +kernel)
theorem j10507 (r : Rules) (d : Data r) : r.good 78420 79494 1223 38892 215599 :=
  r.join (j10503 r d) (j10506 r d) 78420 79494 (by decide +kernel)
theorem j10508 (r : Rules) (d : Data r) : r.good 78203 144961 72481 78204 33179 :=
  r.join (g7168_7424_1_1 r d) (g7424_7680_1_1 r d) 78203 144961 (by decide +kernel)
theorem j10509 (r : Rules) (d : Data r) : r.good 78439 144961 72481 78440 34284 :=
  r.join (j10508 r d) (g7680_7697_1_1 r d) 78439 144961 (by decide +kernel)
theorem j10510 (r : Rules) (d : Data r) : r.good 78439 122001 61001 78440 99922 :=
  r.join (j10323 r d) (j10509 r d) 78439 122001 (by decide +kernel)
theorem j10511 (r : Rules) (d : Data r) : r.good 78439 83241 38903 78440 227668 :=
  r.join (j10479 r d) (j10510 r d) 78439 83241 (by decide +kernel)
theorem j10512 (r : Rules) (d : Data r) : r.good 78439 79494 1223 78440 443267 :=
  r.join (j10507 r d) (j10511 r d) 78439 79494 (by decide +kernel)
theorem block274 (r : Rules) (d : Data r) : r.cover 78453 79427 :=
  r.finish (j10512 r d) 78453 79427 53 (by decide +kernel)
theorem j10513 (r : Rules) (d : Data r) : r.good 79140 80580 1291 1382 456 :=
  r.join (g208_214_60_62 r d) (g214_220_57_60 r d) 79140 80580 (by decide +kernel)
theorem j10514 (r : Rules) (d : Data r) : r.good 79140 80404 1237 1382 744 :=
  r.join (g201_208_61_64 r d) (j10513 r d) 79140 80404 (by decide +kernel)
theorem j10515 (r : Rules) (d : Data r) : r.good 78917 81141 1399 1490 587 :=
  r.join (g220_229_54_57 r d) (g229_236_53_55 r d) 78917 81141 (by decide +kernel)
theorem j10516 (r : Rules) (d : Data r) : r.good 78350 80621 1493 1622 805 :=
  r.join (g236_246_50_53 r d) (g246_256_48_51 r d) 78350 80621 (by decide +kernel)
theorem j10517 (r : Rules) (d : Data r) : r.good 78917 80621 1399 1622 1392 :=
  r.join (j10515 r d) (j10516 r d) 78917 80621 (by decide +kernel)
theorem j10518 (r : Rules) (d : Data r) : r.good 79140 80404 1237 1622 2136 :=
  r.join (j10514 r d) (j10517 r d) 79140 80404 (by decide +kernel)
theorem j10519 (r : Rules) (d : Data r) : r.good 78885 81349 1627 1754 643 :=
  r.join (g256_264_46_49 r d) (g264_272_45_47 r d) 78885 81349 (by decide +kernel)
theorem j10520 (r : Rules) (d : Data r) : r.good 78885 80913 1627 1878 1249 :=
  r.join (j10519 r d) (g272_287_42_45 r d) 78885 80913 (by decide +kernel)
theorem j10521 (r : Rules) (d : Data r) : r.good 77961 80796 1879 2100 1183 :=
  r.join (g287_302_39_42 r d) (g302_316_37_40 r d) 77961 80796 (by decide +kernel)
theorem j10522 (r : Rules) (d : Data r) : r.good 78885 80796 1627 2100 2432 :=
  r.join (j10520 r d) (j10521 r d) 78885 80796 (by decide +kernel)
theorem j10523 (r : Rules) (d : Data r) : r.good 79019 81021 2221 2550 1884 :=
  r.join (g329_352_33_36 r d) (g352_372_31_33 r d) 79019 81021 (by decide +kernel)
theorem j10524 (r : Rules) (d : Data r) : r.good 79019 81021 2111 2550 2415 :=
  r.join (g316_329_35_38 r d) (j10523 r d) 79019 81021 (by decide +kernel)
theorem j10525 (r : Rules) (d : Data r) : r.good 79019 80796 1627 2550 4847 :=
  r.join (j10522 r d) (j10524 r d) 79019 80796 (by decide +kernel)
end PiIntegral.Bulk

module

public import classify.finite.GeneratedJoin21

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j12870 (r : Rules) (d : Data r) : r.good 182883 232675 55511 60962 32415 :=
  r.join (g5632_5888_3_4 r d) (g5888_6144_3_3 r d) 182883 232675 (by decide +kernel)
theorem j12871 (r : Rules) (d : Data r) : r.good 210692 232675 49877 60962 64535 :=
  r.join (j12774 r d) (j12870 r d) 210692 232675 (by decide +kernel)
theorem j12872 (r : Rules) (d : Data r) : r.good 210692 232675 38903 60962 127746 :=
  r.join (j12869 r d) (j12871 r d) 210692 232675 (by decide +kernel)
theorem j12873 (r : Rules) (d : Data r) : r.good 217407 267235 66809 72470 32946 :=
  r.join (g6656_6912_3_3 r d) (g6912_7168_3_3 r d) 217407 267235 (by decide +kernel)
theorem j12874 (r : Rules) (d : Data r) : r.good 217407 244003 61001 72470 65638 :=
  r.join (j12636 r d) (j12873 r d) 217407 244003 (by decide +kernel)
theorem j12875 (r : Rules) (d : Data r) : r.good 217407 226100 61001 84048 132214 :=
  r.join (j12874 r d) (j12825 r d) 217407 226100 (by decide +kernel)
theorem j12876 (r : Rules) (d : Data r) : r.good 217407 226100 38903 84048 259960 :=
  r.join (j12872 r d) (j12875 r d) 217407 226100 (by decide +kernel)
theorem j12877 (r : Rules) (d : Data r) : r.good 220574 224958 3461 84048 462877 :=
  r.join (j12867 r d) (j12876 r d) 220574 224958 (by decide +kernel)
theorem j12878 (r : Rules) (d : Data r) : r.good 113537 322862 107621 113538 34312 :=
  r.join (g10240_10496_1_2 r d) (g10496_10752_1_2 r d) 113537 322862 (by decide +kernel)
theorem j12879 (r : Rules) (d : Data r) : r.good 119633 227077 107621 119634 68780 :=
  r.join (j12878 r d) (j11446 r d) 119633 227077 (by decide +kernel)
theorem j12880 (r : Rules) (d : Data r) : r.good 131543 227077 107621 131544 138152 :=
  r.join (j12879 r d) (j11685 r d) 131543 227077 (by decide +kernel)
theorem j12881 (r : Rules) (d : Data r) : r.good 215218 227077 84053 131544 273671 :=
  r.join (j12831 r d) (j12880 r d) 215218 227077 (by decide +kernel)
theorem j12882 (r : Rules) (d : Data r) : r.good 215218 227077 84053 180512 556202 :=
  r.join (j12881 r d) (j12406 r d) 215218 227077 (by decide +kernel)
theorem j12883 (r : Rules) (d : Data r) : r.good 220574 224958 3461 180512 1019079 :=
  r.join (j12877 r d) (j12882 r d) 220574 224958 (by decide +kernel)
theorem j12884 (r : Rules) (d : Data r) : r.good 218143 423313 211657 218144 36276 :=
  r.join (g18944_19200_1_1 r d) (g19200_19456_1_1 r d) 218143 423313 (by decide +kernel)
theorem j12885 (r : Rules) (d : Data r) : r.good 218143 411177 205589 218144 72465 :=
  r.join (j12791 r d) (j12884 r d) 218143 411177 (by decide +kernel)
theorem j12886 (r : Rules) (d : Data r) : r.good 220807 411177 205589 220808 88221 :=
  r.join (j12885 r d) (g19456_19678_1_1 r d) 220807 411177 (by decide +kernel)
theorem j12887 (r : Rules) (d : Data r) : r.good 220807 361065 180533 220808 232048 :=
  r.join (j12739 r d) (j12886 r d) 220807 361065 (by decide +kernel)
theorem j12888 (r : Rules) (d : Data r) : r.good 220807 224958 3461 220808 1251127 :=
  r.join (j12883 r d) (j12887 r d) 220807 224958 (by decide +kernel)
theorem block331 (r : Rules) (d : Data r) : r.cover 220807 224706 :=
  r.finish (j12888 r d) 220807 224706 58 (by decide +kernel)
theorem j12889 (r : Rules) (d : Data r) : r.good 224377 229259 3677 3924 1426 :=
  r.join (g512_528_59_62 r d) (g528_543_57_59 r d) 224377 229259 (by decide +kernel)
theorem j12890 (r : Rules) (d : Data r) : r.good 224586 231248 3929 4160 1389 :=
  r.join (g543_558_55_58 r d) (g558_572_54_56 r d) 224586 231248 (by decide +kernel)
theorem j12891 (r : Rules) (d : Data r) : r.good 224586 229259 3677 4160 2815 :=
  r.join (j12889 r d) (j12890 r d) 224586 229259 (by decide +kernel)
theorem j12892 (r : Rules) (d : Data r) : r.good 224567 228643 4397 4734 1993 :=
  r.join (g597_619_49_51 r d) (g619_638_47_49 r d) 224567 228643 (by decide +kernel)
theorem j12893 (r : Rules) (d : Data r) : r.good 224567 228643 4177 4734 3151 :=
  r.join (g572_597_51_54 r d) (j12892 r d) 224567 228643 (by decide +kernel)
theorem j12894 (r : Rules) (d : Data r) : r.good 224586 228643 3677 4734 5966 :=
  r.join (j12891 r d) (j12893 r d) 224586 228643 (by decide +kernel)
theorem j12895 (r : Rules) (d : Data r) : r.good 220905 231192 4751 5120 2110 :=
  r.join (g638_655_45_48 r d) (g655_684_43_46 r d) 220905 231192 (by decide +kernel)
theorem j12896 (r : Rules) (d : Data r) : r.good 223640 229920 5347 5852 3087 :=
  r.join (g705_737_40_42 r d) (g737_768_38_40 r d) 223640 229920 (by decide +kernel)
theorem j12897 (r : Rules) (d : Data r) : r.good 223986 229920 5147 5852 4124 :=
  r.join (g684_705_42_44 r d) (j12896 r d) 223986 229920 (by decide +kernel)
theorem j12898 (r : Rules) (d : Data r) : r.good 223986 229920 4751 5852 6234 :=
  r.join (j12895 r d) (j12897 r d) 223986 229920 (by decide +kernel)
theorem j12899 (r : Rules) (d : Data r) : r.good 224586 228643 3677 5852 12200 :=
  r.join (j12894 r d) (j12898 r d) 224586 228643 (by decide +kernel)
theorem j12900 (r : Rules) (d : Data r) : r.good 222635 233737 5857 6362 2918 :=
  r.join (g768_800_36_39 r d) (g800_828_35_37 r d) 222635 233737 (by decide +kernel)
theorem j12901 (r : Rules) (d : Data r) : r.good 222635 229211 5857 6828 5354 :=
  r.join (j12900 r d) (g828_877_32_35 r d) 222635 229211 (by decide +kernel)
theorem j12902 (r : Rules) (d : Data r) : r.good 221647 229087 7159 8168 5676 :=
  r.join (g914_969_29_31 r d) (g969_1024_27_29 r d) 221647 229087 (by decide +kernel)
theorem j12903 (r : Rules) (d : Data r) : r.good 221681 229087 6829 8168 7565 :=
  r.join (g877_914_31_33 r d) (j12902 r d) 221681 229087 (by decide +kernel)
theorem j12904 (r : Rules) (d : Data r) : r.good 222635 229087 5857 8168 12919 :=
  r.join (j12901 r d) (j12903 r d) 222635 229087 (by decide +kernel)
theorem j12905 (r : Rules) (d : Data r) : r.good 224586 228643 3677 8168 25119 :=
  r.join (j12899 r d) (j12904 r d) 224586 228643 (by decide +kernel)
theorem j12906 (r : Rules) (d : Data r) : r.good 224586 228643 3527 8168 26063 :=
  r.join (g490_512_61_64 r d) (j12905 r d) 224586 228643 (by decide +kernel)
theorem j12907 (r : Rules) (d : Data r) : r.good 223656 228787 8171 10464 13338 :=
  r.join (g1024_1152_24_27 r d) (g1152_1280_21_24 r d) 223656 228787 (by decide +kernel)
theorem j12908 (r : Rules) (d : Data r) : r.good 223117 230493 10477 12912 13837 :=
  r.join (g1280_1408_19_21 r d) (g1408_1536_17_19 r d) 223117 230493 (by decide +kernel)
theorem j12909 (r : Rules) (d : Data r) : r.good 223656 228787 8171 12912 27175 :=
  r.join (j12907 r d) (j12908 r d) 223656 228787 (by decide +kernel)
theorem j12910 (r : Rules) (d : Data r) : r.good 223656 228787 8171 17882 55644 :=
  r.join (j12909 r d) (j12816 r d) 223656 228787 (by decide +kernel)
theorem j12911 (r : Rules) (d : Data r) : r.good 224586 228643 3527 17882 81707 :=
  r.join (j12906 r d) (j12910 r d) 224586 228643 (by decide +kernel)
theorem j12912 (r : Rules) (d : Data r) : r.good 224389 232582 17891 22962 29314 :=
  r.join (g2048_2304_11_12 r d) (g2304_2560_9_11 r d) 224389 232582 (by decide +kernel)
theorem j12913 (r : Rules) (d : Data r) : r.good 224389 229629 17891 28184 59293 :=
  r.join (j12912 r d) (j12674 r d) 224389 229629 (by decide +kernel)
theorem j12914 (r : Rules) (d : Data r) : r.good 216083 246967 28201 33488 30538 :=
  r.join (g3072_3328_7_8 r d) (g3328_3584_6_7 r d) 216083 246967 (by decide +kernel)
theorem j12915 (r : Rules) (d : Data r) : r.good 217122 234450 28201 38892 61545 :=
  r.join (j12914 r d) (j12864 r d) 217122 234450 (by decide +kernel)
theorem j12916 (r : Rules) (d : Data r) : r.good 224389 229629 17891 38892 120838 :=
  r.join (j12913 r d) (j12915 r d) 224389 229629 (by decide +kernel)
theorem j12917 (r : Rules) (d : Data r) : r.good 224586 228643 3527 38892 202545 :=
  r.join (j12911 r d) (j12916 r d) 224586 228643 (by decide +kernel)
theorem j12918 (r : Rules) (d : Data r) : r.good 221365 233417 38903 44274 31421 :=
  r.join (g4096_4352_5_5 r d) (g4352_4608_5_5 r d) 221365 233417 (by decide +kernel)
theorem j12919 (r : Rules) (d : Data r) : r.good 221365 233417 38903 49872 63211 :=
  r.join (j12918 r d) (j12868 r d) 221365 233417 (by decide +kernel)
theorem j12920 (r : Rules) (d : Data r) : r.good 222004 249384 49877 55502 32120 :=
  r.join (g5120_5376_4_4 r d) (g5376_5632_4_4 r d) 222004 249384 (by decide +kernel)
theorem j12921 (r : Rules) (d : Data r) : r.good 222004 232675 49877 60962 64535 :=
  r.join (j12920 r d) (j12870 r d) 222004 232675 (by decide +kernel)
theorem j12922 (r : Rules) (d : Data r) : r.good 222004 232675 38903 60962 127746 :=
  r.join (j12919 r d) (j12921 r d) 222004 232675 (by decide +kernel)
theorem j12923 (r : Rules) (d : Data r) : r.good 156406 289923 72481 78204 33179 :=
  r.join (g7168_7424_2_3 r d) (g7424_7680_2_3 r d) 156406 289923 (by decide +kernel)
theorem j12924 (r : Rules) (d : Data r) : r.good 168094 234686 72481 84048 66576 :=
  r.join (j12923 r d) (j12249 r d) 168094 234686 (by decide +kernel)
theorem j12925 (r : Rules) (d : Data r) : r.good 217407 234686 61001 84048 132214 :=
  r.join (j12874 r d) (j12924 r d) 217407 234686 (by decide +kernel)
theorem j12926 (r : Rules) (d : Data r) : r.good 222004 232675 38903 84048 259960 :=
  r.join (j12922 r d) (j12925 r d) 222004 232675 (by decide +kernel)
theorem j12927 (r : Rules) (d : Data r) : r.good 224586 228643 3527 84048 462505 :=
  r.join (j12917 r d) (j12926 r d) 224586 228643 (by decide +kernel)
theorem j12928 (r : Rules) (d : Data r) : r.good 221146 322862 107621 113538 34312 :=
  r.join (g10240_10496_2_2 r d) (g10496_10752_1_2 r d) 221146 322862 (by decide +kernel)
theorem j12929 (r : Rules) (d : Data r) : r.good 119633 233097 113539 119634 34468 :=
  r.join (g10752_11008_1_2 r d) (g11008_11264_1_1 r d) 119633 233097 (by decide +kernel)
theorem j12930 (r : Rules) (d : Data r) : r.good 221146 233097 107621 119634 68780 :=
  r.join (j12928 r d) (j12929 r d) 221146 233097 (by decide +kernel)
theorem j12931 (r : Rules) (d : Data r) : r.good 221146 233097 107621 131544 138152 :=
  r.join (j12930 r d) (j11685 r d) 221146 233097 (by decide +kernel)
theorem j12932 (r : Rules) (d : Data r) : r.good 221146 233097 84053 131544 273671 :=
  r.join (j12831 r d) (j12931 r d) 221146 233097 (by decide +kernel)
theorem j12933 (r : Rules) (d : Data r) : r.good 221146 233097 84053 180512 556202 :=
  r.join (j12932 r d) (j12406 r d) 221146 233097 (by decide +kernel)
theorem j12934 (r : Rules) (d : Data r) : r.good 224586 228643 3527 180512 1018707 :=
  r.join (j12927 r d) (j12933 r d) 224586 228643 (by decide +kernel)
theorem j12935 (r : Rules) (d : Data r) : r.good 224351 436297 218149 224352 36361 :=
  r.join (g19456_19712_1_1 r d) (g19712_19968_1_1 r d) 224351 436297 (by decide +kernel)
theorem j12936 (r : Rules) (d : Data r) : r.good 224699 436297 218149 224700 38280 :=
  r.join (j12935 r d) (g19968_19995_1_1 r d) 224699 436297 (by decide +kernel)
theorem j12937 (r : Rules) (d : Data r) : r.good 224699 411177 205589 224700 110745 :=
  r.join (j12885 r d) (j12936 r d) 224699 411177 (by decide +kernel)
theorem j12938 (r : Rules) (d : Data r) : r.good 224699 361065 180533 224700 254572 :=
  r.join (j12739 r d) (j12937 r d) 224699 361065 (by decide +kernel)
theorem j12939 (r : Rules) (d : Data r) : r.good 224699 228643 3527 224700 1273279 :=
  r.join (j12934 r d) (j12938 r d) 224699 228643 (by decide +kernel)
theorem block332 (r : Rules) (d : Data r) : r.cover 224707 228606 :=
  r.finish (j12939 r d) 224707 228606 58 (by decide +kernel)
theorem j12940 (r : Rules) (d : Data r) : r.good 228180 233080 3677 3924 1426 :=
  r.join (g512_528_60_63 r d) (g528_543_58_60 r d) 228180 233080 (by decide +kernel)
theorem j12941 (r : Rules) (d : Data r) : r.good 226856 235305 3929 4160 1389 :=
  r.join (g543_558_56_59 r d) (g558_572_54_57 r d) 226856 235305 (by decide +kernel)
theorem j12942 (r : Rules) (d : Data r) : r.good 228180 233080 3677 4160 2815 :=
  r.join (j12940 r d) (j12941 r d) 228180 233080 (by decide +kernel)
theorem j12943 (r : Rules) (d : Data r) : r.good 227184 233040 4397 4734 1993 :=
  r.join (g597_619_49_52 r d) (g619_638_48_50 r d) 227184 233040 (by decide +kernel)
theorem j12944 (r : Rules) (d : Data r) : r.good 228332 233040 4177 4734 3054 :=
  r.join (g572_597_52_55 r d) (j12943 r d) 228332 233040 (by decide +kernel)
theorem j12945 (r : Rules) (d : Data r) : r.good 228332 233040 3677 4734 5869 :=
  r.join (j12942 r d) (j12944 r d) 228332 233040 (by decide +kernel)
theorem j12946 (r : Rules) (d : Data r) : r.good 225495 232798 4751 5238 2751 :=
  r.join (g638_671_45_48 r d) (g671_696_43_46 r d) 225495 232798 (by decide +kernel)
theorem j12947 (r : Rules) (d : Data r) : r.good 228189 233645 5261 5852 3582 :=
  r.join (g696_732_41_44 r d) (g732_768_39_41 r d) 228189 233645 (by decide +kernel)
theorem j12948 (r : Rules) (d : Data r) : r.good 228189 232798 4751 5852 6333 :=
  r.join (j12946 r d) (j12947 r d) 228189 232798 (by decide +kernel)
theorem j12949 (r : Rules) (d : Data r) : r.good 228332 232798 3677 5852 12202 :=
  r.join (j12945 r d) (j12948 r d) 228332 232798 (by decide +kernel)
theorem j12950 (r : Rules) (d : Data r) : r.good 227291 233737 5857 6654 4337 :=
  r.join (g768_800_37_39 r d) (g800_856_34_37 r d) 227291 233737 (by decide +kernel)
theorem j12951 (r : Rules) (d : Data r) : r.good 227310 235072 6997 8168 6443 :=
  r.join (g898_961_30_33 r d) (g961_1024_27_30 r d) 227310 235072 (by decide +kernel)
theorem j12952 (r : Rules) (d : Data r) : r.good 227310 233064 6659 8168 8531 :=
  r.join (g856_898_32_34 r d) (j12951 r d) 227310 233064 (by decide +kernel)
theorem j12953 (r : Rules) (d : Data r) : r.good 227310 233064 5857 8168 12868 :=
  r.join (j12950 r d) (j12952 r d) 227310 233064 (by decide +kernel)
theorem j12954 (r : Rules) (d : Data r) : r.good 228332 232798 3677 8168 25070 :=
  r.join (j12949 r d) (j12953 r d) 228332 232798 (by decide +kernel)
theorem j12955 (r : Rules) (d : Data r) : r.good 228332 232764 3581 8168 25637 :=
  r.join (g499_512_62_64 r d) (j12954 r d) 228332 232764 (by decide +kernel)
theorem j12956 (r : Rules) (d : Data r) : r.good 220823 236006 8741 10464 9998 :=
  r.join (g1088_1184_23_26 r d) (g1184_1280_21_24 r d) 220823 236006 (by decide +kernel)
theorem j12957 (r : Rules) (d : Data r) : r.good 227162 236006 8171 10464 13285 :=
  r.join (g1024_1088_26_28 r d) (j12956 r d) 227162 236006 (by decide +kernel)
theorem j12958 (r : Rules) (d : Data r) : r.good 223117 235539 10477 12912 13837 :=
  r.join (g1280_1408_19_22 r d) (g1408_1536_17_19 r d) 223117 235539 (by decide +kernel)
theorem j12959 (r : Rules) (d : Data r) : r.good 227162 235539 8171 12912 27122 :=
  r.join (j12957 r d) (j12958 r d) 227162 235539 (by decide +kernel)
theorem j12960 (r : Rules) (d : Data r) : r.good 226384 240600 12917 15350 14116 :=
  r.join (g1536_1664_16_18 r d) (g1664_1792_14_16 r d) 226384 240600 (by decide +kernel)
theorem j12961 (r : Rules) (d : Data r) : r.good 226384 240600 12917 17882 28413 :=
  r.join (j12960 r d) (g1792_2048_12_15 r d) 226384 240600 (by decide +kernel)
theorem j12962 (r : Rules) (d : Data r) : r.good 227162 235539 8171 17882 55535 :=
  r.join (j12959 r d) (j12961 r d) 227162 235539 (by decide +kernel)
theorem j12963 (r : Rules) (d : Data r) : r.good 228332 232764 3581 17882 81172 :=
  r.join (j12955 r d) (j12962 r d) 228332 232764 (by decide +kernel)
theorem j12964 (r : Rules) (d : Data r) : r.good 225464 252592 22963 28184 29979 :=
  r.join (g2560_2816_8_10 r d) (g2816_3072_8_9 r d) 225464 252592 (by decide +kernel)
theorem j12965 (r : Rules) (d : Data r) : r.good 225464 232582 17891 28184 59293 :=
  r.join (j12912 r d) (j12964 r d) 225464 232582 (by decide +kernel)
theorem j12966 (r : Rules) (d : Data r) : r.good 225464 232582 17891 38892 120838 :=
  r.join (j12965 r d) (j12915 r d) 225464 232582 (by decide +kernel)
theorem j12967 (r : Rules) (d : Data r) : r.good 228332 232582 3581 38892 202010 :=
  r.join (j12963 r d) (j12966 r d) 228332 232582 (by decide +kernel)
theorem j12968 (r : Rules) (d : Data r) : r.good 226059 289923 72481 78204 33179 :=
  r.join (g7168_7424_3_3 r d) (g7424_7680_2_3 r d) 226059 289923 (by decide +kernel)
theorem j12969 (r : Rules) (d : Data r) : r.good 226059 234686 72481 84048 66576 :=
  r.join (j12968 r d) (j12249 r d) 226059 234686 (by decide +kernel)
theorem j12970 (r : Rules) (d : Data r) : r.good 226059 234686 61001 84048 132214 :=
  r.join (j12874 r d) (j12969 r d) 226059 234686 (by decide +kernel)
theorem j12971 (r : Rules) (d : Data r) : r.good 226059 232675 38903 84048 259960 :=
  r.join (j12922 r d) (j12970 r d) 226059 232675 (by decide +kernel)
theorem j12972 (r : Rules) (d : Data r) : r.good 228332 232582 3581 84048 461970 :=
  r.join (j12967 r d) (j12971 r d) 228332 232582 (by decide +kernel)
theorem j12973 (r : Rules) (d : Data r) : r.good 227074 322862 107621 113538 34312 :=
  r.join (g10240_10496_2_2 r d) (g10496_10752_2_2 r d) 227074 322862 (by decide +kernel)
theorem j12974 (r : Rules) (d : Data r) : r.good 227074 233097 107621 119634 68780 :=
  r.join (j12973 r d) (j12929 r d) 227074 233097 (by decide +kernel)
theorem j12975 (r : Rules) (d : Data r) : r.good 227074 233097 107621 131544 138152 :=
  r.join (j12974 r d) (j11685 r d) 227074 233097 (by decide +kernel)
theorem j12976 (r : Rules) (d : Data r) : r.good 227074 233097 84053 131544 273671 :=
  r.join (j12831 r d) (j12975 r d) 227074 233097 (by decide +kernel)
theorem j12977 (r : Rules) (d : Data r) : r.good 227074 233097 84053 180512 556202 :=
  r.join (j12976 r d) (j12406 r d) 227074 233097 (by decide +kernel)
theorem j12978 (r : Rules) (d : Data r) : r.good 228332 232582 3581 180512 1018172 :=
  r.join (j12972 r d) (j12977 r d) 228332 232582 (by decide +kernel)
theorem j12979 (r : Rules) (d : Data r) : r.good 228601 448717 224359 228602 24477 :=
  r.join (g19968_20224_1_1 r d) (g20224_20312_1_1 r d) 228601 448717 (by decide +kernel)
theorem j12980 (r : Rules) (d : Data r) : r.good 228601 436297 218149 228602 60838 :=
  r.join (j12935 r d) (j12979 r d) 228601 436297 (by decide +kernel)
theorem j12981 (r : Rules) (d : Data r) : r.good 228601 411177 205589 228602 133303 :=
  r.join (j12885 r d) (j12980 r d) 228601 411177 (by decide +kernel)
theorem j12982 (r : Rules) (d : Data r) : r.good 228601 361065 180533 228602 277130 :=
  r.join (j12739 r d) (j12981 r d) 228601 361065 (by decide +kernel)
theorem j12983 (r : Rules) (d : Data r) : r.good 228601 232582 3581 228602 1295302 :=
  r.join (j12978 r d) (j12982 r d) 228601 232582 (by decide +kernel)
theorem block333 (r : Rules) (d : Data r) : r.cover 228607 232506 :=
  r.finish (j12983 r d) 228607 232506 58 (by decide +kernel)
theorem j12984 (r : Rules) (d : Data r) : r.good 231983 236901 3677 3924 1426 :=
  r.join (g512_528_61_64 r d) (g528_543_59_61 r d) 231983 236901 (by decide +kernel)
theorem j12985 (r : Rules) (d : Data r) : r.good 230907 239362 3929 4160 1389 :=
  r.join (g543_558_57_60 r d) (g558_572_55_58 r d) 230907 239362 (by decide +kernel)
theorem j12986 (r : Rules) (d : Data r) : r.good 231983 236901 3677 4160 2815 :=
  r.join (j12984 r d) (j12985 r d) 231983 236901 (by decide +kernel)
theorem j12987 (r : Rules) (d : Data r) : r.good 230634 238088 4177 4392 1109 :=
  r.join (g572_585_54_56 r d) (g585_597_52_55 r d) 230634 238088 (by decide +kernel)
theorem j12988 (r : Rules) (d : Data r) : r.good 231917 237437 4397 4734 1993 :=
  r.join (g597_619_50_53 r d) (g619_638_49_51 r d) 231917 237437 (by decide +kernel)
theorem j12989 (r : Rules) (d : Data r) : r.good 231917 237437 4177 4734 3102 :=
  r.join (j12987 r d) (j12988 r d) 231917 237437 (by decide +kernel)
theorem j12990 (r : Rules) (d : Data r) : r.good 231983 236901 3677 4734 5917 :=
  r.join (j12986 r d) (j12989 r d) 231983 236901 (by decide +kernel)
theorem j12991 (r : Rules) (d : Data r) : r.good 230506 237549 4751 5238 2751 :=
  r.join (g638_671_46_49 r d) (g671_696_44_47 r d) 230506 237549 (by decide +kernel)
theorem j12992 (r : Rules) (d : Data r) : r.good 228189 236744 5261 5852 3482 :=
  r.join (g696_732_41_44 r d) (g732_768_39_42 r d) 228189 236744 (by decide +kernel)
theorem j12993 (r : Rules) (d : Data r) : r.good 230506 236744 4751 5852 6233 :=
  r.join (j12991 r d) (j12992 r d) 230506 236744 (by decide +kernel)
theorem j12994 (r : Rules) (d : Data r) : r.good 231983 236744 3677 5852 12150 :=
  r.join (j12990 r d) (j12993 r d) 231983 236744 (by decide +kernel)
theorem j12995 (r : Rules) (d : Data r) : r.good 228996 239888 5857 6362 2918 :=
  r.join (g768_800_37_40 r d) (g800_828_36_38 r d) 228996 239888 (by decide +kernel)
theorem j12996 (r : Rules) (d : Data r) : r.good 232118 239888 5857 6828 5405 :=
  r.join (j12995 r d) (g828_877_34_37 r d) 232118 239888 (by decide +kernel)
theorem j12997 (r : Rules) (d : Data r) : r.good 229290 237118 7159 8168 5676 :=
  r.join (g914_969_30_33 r d) (g969_1024_28_30 r d) 229290 237118 (by decide +kernel)
theorem j12998 (r : Rules) (d : Data r) : r.good 229290 237118 6829 8168 7514 :=
  r.join (g877_914_32_34 r d) (j12997 r d) 229290 237118 (by decide +kernel)
theorem j12999 (r : Rules) (d : Data r) : r.good 232118 237118 5857 8168 12919 :=
  r.join (j12996 r d) (j12998 r d) 232118 237118 (by decide +kernel)
theorem j13000 (r : Rules) (d : Data r) : r.good 232118 236744 3677 8168 25069 :=
  r.join (j12994 r d) (j12999 r d) 232118 236744 (by decide +kernel)
theorem j13001 (r : Rules) (d : Data r) : r.good 232118 236744 3643 8168 25258 :=
  r.join (g508_512_63_64 r d) (j13000 r d) 232118 236744 (by decide +kernel)
theorem j13002 (r : Rules) (d : Data r) : r.good 230424 240324 8741 10464 9945 :=
  r.join (g1088_1184_24_27 r d) (g1184_1280_22_24 r d) 230424 240324 (by decide +kernel)
theorem j13003 (r : Rules) (d : Data r) : r.good 230424 236958 8171 10464 13232 :=
  r.join (g1024_1088_26_28 r d) (j13002 r d) 230424 236958 (by decide +kernel)
theorem j13004 (r : Rules) (d : Data r) : r.good 232398 240970 10477 12912 13782 :=
  r.join (g1280_1408_19_22 r d) (g1408_1536_18_20 r d) 232398 240970 (by decide +kernel)
theorem j13005 (r : Rules) (d : Data r) : r.good 232398 236958 8171 12912 27014 :=
  r.join (j13003 r d) (j13004 r d) 232398 236958 (by decide +kernel)
theorem j13006 (r : Rules) (d : Data r) : r.good 232453 245422 12917 17882 28413 :=
  r.join (g1536_1792_15_18 r d) (g1792_2048_13_15 r d) 232453 245422 (by decide +kernel)
theorem j13007 (r : Rules) (d : Data r) : r.good 232453 236958 8171 17882 55427 :=
  r.join (j13005 r d) (j13006 r d) 232453 236958 (by decide +kernel)
theorem j13008 (r : Rules) (d : Data r) : r.good 232453 236744 3643 17882 80685 :=
  r.join (j13001 r d) (j13007 r d) 232453 236744 (by decide +kernel)
theorem j13009 (r : Rules) (d : Data r) : r.good 229610 244883 17891 22962 29314 :=
  r.join (g2048_2304_11_13 r d) (g2304_2560_10_11 r d) 229610 244883 (by decide +kernel)
theorem j13010 (r : Rules) (d : Data r) : r.good 230247 252592 22963 28184 29979 :=
  r.join (g2560_2816_9_10 r d) (g2816_3072_8_9 r d) 230247 252592 (by decide +kernel)
theorem j13011 (r : Rules) (d : Data r) : r.good 230247 244883 17891 28184 59293 :=
  r.join (j13009 r d) (j13010 r d) 230247 244883 (by decide +kernel)
theorem j13012 (r : Rules) (d : Data r) : r.good 217122 253336 33493 38892 31007 :=
  r.join (g3584_3840_6_7 r d) (g3840_4096_5_6 r d) 217122 253336 (by decide +kernel)
theorem j13013 (r : Rules) (d : Data r) : r.good 217122 246967 28201 38892 61545 :=
  r.join (j12914 r d) (j13012 r d) 217122 246967 (by decide +kernel)
theorem j13014 (r : Rules) (d : Data r) : r.good 230247 244883 17891 38892 120838 :=
  r.join (j13011 r d) (j13013 r d) 230247 244883 (by decide +kernel)
theorem j13015 (r : Rules) (d : Data r) : r.good 232453 236744 3643 38892 201523 :=
  r.join (j13008 r d) (j13014 r d) 232453 236744 (by decide +kernel)
theorem j13016 (r : Rules) (d : Data r) : r.good 221365 249725 38903 44274 31421 :=
  r.join (g4096_4352_5_6 r d) (g4352_4608_5_5 r d) 221365 249725 (by decide +kernel)
theorem j13017 (r : Rules) (d : Data r) : r.good 199484 265673 44279 49872 31790 :=
  r.join (g4608_4864_4_5 r d) (g4864_5120_4_5 r d) 199484 265673 (by decide +kernel)
theorem j13018 (r : Rules) (d : Data r) : r.good 221365 249725 38903 49872 63211 :=
  r.join (j13016 r d) (j13017 r d) 221365 249725 (by decide +kernel)
theorem j13019 (r : Rules) (d : Data r) : r.good 182883 277554 55511 60962 32415 :=
  r.join (g5632_5888_3_4 r d) (g5888_6144_3_4 r d) 182883 277554 (by decide +kernel)
theorem j13020 (r : Rules) (d : Data r) : r.good 222004 249384 49877 60962 64535 :=
  r.join (j12920 r d) (j13019 r d) 222004 249384 (by decide +kernel)
theorem j13021 (r : Rules) (d : Data r) : r.good 222004 249384 38903 60962 127746 :=
  r.join (j13018 r d) (j13020 r d) 222004 249384 (by decide +kernel)
theorem j13022 (r : Rules) (d : Data r) : r.good 168094 243248 78229 84048 33397 :=
  r.join (g7680_7936_2_3 r d) (g7936_8192_2_2 r d) 168094 243248 (by decide +kernel)
theorem j13023 (r : Rules) (d : Data r) : r.good 226059 243248 72481 84048 66576 :=
  r.join (j12968 r d) (j13022 r d) 226059 243248 (by decide +kernel)
theorem j13024 (r : Rules) (d : Data r) : r.good 226059 243248 61001 84048 132214 :=
  r.join (j12874 r d) (j13023 r d) 226059 243248 (by decide +kernel)
theorem j13025 (r : Rules) (d : Data r) : r.good 226059 243248 38903 84048 259960 :=
  r.join (j13021 r d) (j13024 r d) 226059 243248 (by decide +kernel)
theorem j13026 (r : Rules) (d : Data r) : r.good 232453 236744 3643 84048 461483 :=
  r.join (j13015 r d) (j13025 r d) 232453 236744 (by decide +kernel)
theorem j13027 (r : Rules) (d : Data r) : r.good 119633 340616 113539 119634 34468 :=
  r.join (g10752_11008_1_2 r d) (g11008_11264_1_2 r d) 119633 340616 (by decide +kernel)
theorem j13028 (r : Rules) (d : Data r) : r.good 227074 322862 107621 119634 68780 :=
  r.join (j12973 r d) (j13027 r d) 227074 322862 (by decide +kernel)
theorem j13029 (r : Rules) (d : Data r) : r.good 227074 239305 107621 131544 138152 :=
  r.join (j13028 r d) (j11685 r d) 227074 239305 (by decide +kernel)
theorem j13030 (r : Rules) (d : Data r) : r.good 227074 239305 84053 131544 273671 :=
  r.join (j12831 r d) (j13029 r d) 227074 239305 (by decide +kernel)
theorem j13031 (r : Rules) (d : Data r) : r.good 227074 239305 84053 180512 556202 :=
  r.join (j13030 r d) (j12406 r d) 227074 239305 (by decide +kernel)
theorem j13032 (r : Rules) (d : Data r) : r.good 232453 236744 3643 180512 1017685 :=
  r.join (j13026 r d) (j13031 r d) 232453 236744 (by decide +kernel)
theorem j13033 (r : Rules) (d : Data r) : r.good 230471 448717 224359 230472 36444 :=
  r.join (g19968_20224_1_1 r d) (g20224_20480_1_1 r d) 230471 448717 (by decide +kernel)
theorem j13034 (r : Rules) (d : Data r) : r.good 230471 436297 218149 230472 72805 :=
  r.join (j12935 r d) (j13033 r d) 230471 436297 (by decide +kernel)
theorem j13035 (r : Rules) (d : Data r) : r.good 230471 411177 205589 230472 145270 :=
  r.join (j12885 r d) (j13034 r d) 230471 411177 (by decide +kernel)
theorem j13036 (r : Rules) (d : Data r) : r.good 230471 361065 180533 230472 289097 :=
  r.join (j12739 r d) (j13035 r d) 230471 361065 (by decide +kernel)
theorem j13037 (r : Rules) (d : Data r) : r.good 232499 361065 180533 232500 300217 :=
  r.join (j13036 r d) (g20480_20636_1_1 r d) 232499 361065 (by decide +kernel)
theorem j13038 (r : Rules) (d : Data r) : r.good 232499 236744 3643 232500 1317902 :=
  r.join (j13032 r d) (j13037 r d) 232499 236744 (by decide +kernel)
theorem block334 (r : Rules) (d : Data r) : r.cover 232507 236406 :=
  r.finish (j13038 r d) 232507 236406 58 (by decide +kernel)
theorem j13039 (r : Rules) (d : Data r) : r.good 236234 240766 3847 4074 1337 :=
  r.join (g531_546_59_62 r d) (g546_560_58_60 r d) 236234 240766 (by decide +kernel)
theorem j13040 (r : Rules) (d : Data r) : r.good 236234 240564 3701 4074 2097 :=
  r.join (g515_531_61_64 r d) (j13039 r d) 236234 240564 (by decide +kernel)
theorem j13041 (r : Rules) (d : Data r) : r.good 235015 240660 4079 4398 1733 :=
  r.join (g560_586_55_58 r d) (g586_598_53_56 r d) 235015 240660 (by decide +kernel)
theorem j13042 (r : Rules) (d : Data r) : r.good 234141 242494 4409 4752 1993 :=
  r.join (g598_620_51_54 r d) (g620_639_49_52 r d) 234141 242494 (by decide +kernel)
theorem j13043 (r : Rules) (d : Data r) : r.good 235015 240660 4079 4752 3726 :=
  r.join (j13041 r d) (j13042 r d) 235015 240660 (by decide +kernel)
theorem j13044 (r : Rules) (d : Data r) : r.good 236234 240564 3701 4752 5823 :=
  r.join (j13040 r d) (j13043 r d) 236234 240564 (by decide +kernel)
theorem j13045 (r : Rules) (d : Data r) : r.good 235987 241103 4759 5238 2703 :=
  r.join (g639_672_47_50 r d) (g672_696_45_47 r d) 235987 241103 (by decide +kernel)
theorem j13046 (r : Rules) (d : Data r) : r.good 234040 242005 5261 5852 3382 :=
  r.join (g696_732_42_45 r d) (g732_768_40_43 r d) 234040 242005 (by decide +kernel)
theorem j13047 (r : Rules) (d : Data r) : r.good 235987 241103 4759 5852 6085 :=
  r.join (j13045 r d) (j13046 r d) 235987 241103 (by decide +kernel)
theorem j13048 (r : Rules) (d : Data r) : r.good 236234 240564 3701 5852 11908 :=
  r.join (j13044 r d) (j13047 r d) 236234 240564 (by decide +kernel)
theorem j13049 (r : Rules) (d : Data r) : r.good 235357 245993 5857 6362 2918 :=
  r.join (g768_800_38_41 r d) (g800_828_37_39 r d) 235357 245993 (by decide +kernel)
theorem j13050 (r : Rules) (d : Data r) : r.good 235357 241945 5857 6828 5405 :=
  r.join (j13049 r d) (g828_877_34_37 r d) 235357 241945 (by decide +kernel)
theorem j13051 (r : Rules) (d : Data r) : r.good 229290 243405 7159 8168 5676 :=
  r.join (g914_969_30_33 r d) (g969_1024_28_31 r d) 229290 243405 (by decide +kernel)
theorem j13052 (r : Rules) (d : Data r) : r.good 235983 243405 6829 8168 7514 :=
  r.join (g877_914_33_35 r d) (j13051 r d) 235983 243405 (by decide +kernel)
theorem j13053 (r : Rules) (d : Data r) : r.good 235983 241945 5857 8168 12919 :=
  r.join (j13050 r d) (j13052 r d) 235983 241945 (by decide +kernel)
theorem j13054 (r : Rules) (d : Data r) : r.good 236234 240564 3701 8168 24827 :=
  r.join (j13048 r d) (j13053 r d) 236234 240564 (by decide +kernel)
theorem j13055 (r : Rules) (d : Data r) : r.good 235899 240324 8171 10464 13232 :=
  r.join (g1024_1088_27_29 r d) (j13002 r d) 235899 240324 (by decide +kernel)
theorem j13056 (r : Rules) (d : Data r) : r.good 234860 240970 10477 12912 13782 :=
  r.join (g1280_1408_20_22 r d) (g1408_1536_18_20 r d) 234860 240970 (by decide +kernel)
theorem j13057 (r : Rules) (d : Data r) : r.good 235899 240324 8171 12912 27014 :=
  r.join (j13055 r d) (j13056 r d) 235899 240324 (by decide +kernel)
theorem j13058 (r : Rules) (d : Data r) : r.good 235899 240324 8171 17882 55427 :=
  r.join (j13057 r d) (j13006 r d) 235899 240324 (by decide +kernel)
theorem j13059 (r : Rules) (d : Data r) : r.good 236234 240324 3701 17882 80254 :=
  r.join (j13054 r d) (j13058 r d) 236234 240324 (by decide +kernel)
theorem j13060 (r : Rules) (d : Data r) : r.good 234409 246967 28201 33488 30538 :=
  r.join (g3072_3328_7_8 r d) (g3328_3584_7_7 r d) 234409 246967 (by decide +kernel)
theorem j13061 (r : Rules) (d : Data r) : r.good 233346 253336 33493 38892 31007 :=
  r.join (g3584_3840_6_7 r d) (g3840_4096_6_6 r d) 233346 253336 (by decide +kernel)
theorem j13062 (r : Rules) (d : Data r) : r.good 234409 246967 28201 38892 61545 :=
  r.join (j13060 r d) (j13061 r d) 234409 246967 (by decide +kernel)
theorem j13063 (r : Rules) (d : Data r) : r.good 234409 244883 17891 38892 120838 :=
  r.join (j13011 r d) (j13062 r d) 234409 244883 (by decide +kernel)
theorem j13064 (r : Rules) (d : Data r) : r.good 236234 240324 3701 38892 201092 :=
  r.join (j13059 r d) (j13063 r d) 236234 240324 (by decide +kernel)
theorem j13065 (r : Rules) (d : Data r) : r.good 235735 265673 44279 49872 31790 :=
  r.join (g4608_4864_5_5 r d) (g4864_5120_4_5 r d) 235735 265673 (by decide +kernel)
theorem j13066 (r : Rules) (d : Data r) : r.good 235735 249725 38903 49872 63211 :=
  r.join (j13016 r d) (j13065 r d) 235735 249725 (by decide +kernel)
theorem j13067 (r : Rules) (d : Data r) : r.good 232612 277554 55511 60962 32415 :=
  r.join (g5632_5888_4_4 r d) (g5888_6144_3_4 r d) 232612 277554 (by decide +kernel)
theorem j13068 (r : Rules) (d : Data r) : r.good 232612 249384 49877 60962 64535 :=
  r.join (j12920 r d) (j13067 r d) 232612 249384 (by decide +kernel)
theorem j13069 (r : Rules) (d : Data r) : r.good 235735 249384 38903 60962 127746 :=
  r.join (j13066 r d) (j13068 r d) 235735 249384 (by decide +kernel)
theorem j13070 (r : Rules) (d : Data r) : r.good 234609 289923 72481 78204 33179 :=
  r.join (g7168_7424_3_3 r d) (g7424_7680_3_3 r d) 234609 289923 (by decide +kernel)
theorem j13071 (r : Rules) (d : Data r) : r.good 234609 243248 72481 84048 66576 :=
  r.join (j13070 r d) (j13022 r d) 234609 243248 (by decide +kernel)
theorem j13072 (r : Rules) (d : Data r) : r.good 234609 243248 61001 84048 132214 :=
  r.join (j12874 r d) (j13071 r d) 234609 243248 (by decide +kernel)
theorem j13073 (r : Rules) (d : Data r) : r.good 235735 243248 38903 84048 259960 :=
  r.join (j13069 r d) (j13072 r d) 235735 243248 (by decide +kernel)
theorem j13074 (r : Rules) (d : Data r) : r.good 236234 240324 3701 84048 461052 :=
  r.join (j13064 r d) (j13073 r d) 236234 240324 (by decide +kernel)
theorem j13075 (r : Rules) (d : Data r) : r.good 233078 340616 113539 119634 34468 :=
  r.join (g10752_11008_2_2 r d) (g11008_11264_1_2 r d) 233078 340616 (by decide +kernel)
theorem j13076 (r : Rules) (d : Data r) : r.good 233078 322862 107621 119634 68780 :=
  r.join (j12973 r d) (j13075 r d) 233078 322862 (by decide +kernel)
theorem j13077 (r : Rules) (d : Data r) : r.good 125507 244993 119653 125508 34616 :=
  r.join (g11264_11520_1_2 r d) (g11520_11776_1_1 r d) 125507 244993 (by decide +kernel)
theorem j13078 (r : Rules) (d : Data r) : r.good 131543 244993 119653 131544 69372 :=
  r.join (j13077 r d) (j11684 r d) 131543 244993 (by decide +kernel)
theorem j13079 (r : Rules) (d : Data r) : r.good 233078 244993 107621 131544 138152 :=
  r.join (j13076 r d) (j13078 r d) 233078 244993 (by decide +kernel)
theorem j13080 (r : Rules) (d : Data r) : r.good 233078 244993 84053 131544 273671 :=
  r.join (j12831 r d) (j13079 r d) 233078 244993 (by decide +kernel)
theorem j13081 (r : Rules) (d : Data r) : r.good 233078 244993 84053 180512 556202 :=
  r.join (j13080 r d) (j12406 r d) 233078 244993 (by decide +kernel)
theorem j13082 (r : Rules) (d : Data r) : r.good 236234 240324 3701 180512 1017254 :=
  r.join (j13074 r d) (j13081 r d) 236234 240324 (by decide +kernel)
theorem j13083 (r : Rules) (d : Data r) : r.good 236407 460957 230479 236408 32454 :=
  r.join (g20480_20736_1_1 r d) (g20736_20935_1_1 r d) 236407 460957 (by decide +kernel)
theorem j13084 (r : Rules) (d : Data r) : r.good 236407 361065 180533 236408 321551 :=
  r.join (j13036 r d) (j13083 r d) 236407 361065 (by decide +kernel)
theorem j13085 (r : Rules) (d : Data r) : r.good 236407 240324 3701 236408 1338805 :=
  r.join (j13082 r d) (j13084 r d) 236407 240324 (by decide +kernel)
theorem block335 (r : Rules) (d : Data r) : r.cover 236407 240306 :=
  r.finish (j13085 r d) 236407 240306 58 (by decide +kernel)
theorem j13086 (r : Rules) (d : Data r) : r.good 239366 244792 3889 4128 1340 :=
  r.join (g537_552_59_62 r d) (g552_566_58_60 r d) 239366 244792 (by decide +kernel)
theorem j13087 (r : Rules) (d : Data r) : r.good 239366 244464 3761 4128 2053 :=
  r.join (g521_537_61_64 r d) (j13086 r d) 239366 244464 (by decide +kernel)
theorem j13088 (r : Rules) (d : Data r) : r.good 240138 244804 4241 4638 2083 :=
  r.join (g579_603_54_57 r d) (g603_624_51_54 r d) 240138 244804 (by decide +kernel)
theorem j13089 (r : Rules) (d : Data r) : r.good 240138 244804 4129 4638 2708 :=
  r.join (g566_579_56_59 r d) (j13088 r d) 240138 244804 (by decide +kernel)
theorem j13090 (r : Rules) (d : Data r) : r.good 240138 244464 3761 4638 4761 :=
  r.join (j13087 r d) (j13089 r d) 240138 244464 (by decide +kernel)
theorem j13091 (r : Rules) (d : Data r) : r.good 239350 244238 4639 5040 2349 :=
  r.join (g624_642_50_52 r d) (g642_674_47_50 r d) 239350 244238 (by decide +kernel)
theorem j13092 (r : Rules) (d : Data r) : r.good 239891 245035 5279 5852 3234 :=
  r.join (g698_733_43_46 r d) (g733_768_41_43 r d) 239891 245035 (by decide +kernel)
theorem j13093 (r : Rules) (d : Data r) : r.good 239891 245035 5051 5852 4368 :=
  r.join (g674_698_45_48 r d) (j13092 r d) 239891 245035 (by decide +kernel)
theorem j13094 (r : Rules) (d : Data r) : r.good 239891 244238 4639 5852 6717 :=
  r.join (j13091 r d) (j13093 r d) 239891 244238 (by decide +kernel)
theorem j13095 (r : Rules) (d : Data r) : r.good 240138 244238 3761 5852 11478 :=
  r.join (j13090 r d) (j13094 r d) 240138 244238 (by decide +kernel)
theorem j13096 (r : Rules) (d : Data r) : r.good 239577 245993 5857 6654 4336 :=
  r.join (g768_800_39_41 r d) (g800_856_36_39 r d) 239577 245993 (by decide +kernel)
theorem j13097 (r : Rules) (d : Data r) : r.good 236843 244894 6997 8168 6443 :=
  r.join (g898_961_31_34 r d) (g961_1024_29_32 r d) 236843 244894 (by decide +kernel)
theorem j13098 (r : Rules) (d : Data r) : r.good 237694 244894 6659 8168 8531 :=
  r.join (g856_898_34_36 r d) (j13097 r d) 237694 244894 (by decide +kernel)
theorem j13099 (r : Rules) (d : Data r) : r.good 239577 244894 5857 8168 12867 :=
  r.join (j13096 r d) (j13098 r d) 239577 244894 (by decide +kernel)
theorem j13100 (r : Rules) (d : Data r) : r.good 240138 244238 3761 8168 24345 :=
  r.join (j13095 r d) (j13099 r d) 240138 244238 (by decide +kernel)
theorem j13101 (r : Rules) (d : Data r) : r.good 240025 244747 8741 10464 9892 :=
  r.join (g1088_1184_25_27 r d) (g1184_1280_22_25 r d) 240025 244747 (by decide +kernel)
theorem j13102 (r : Rules) (d : Data r) : r.good 240025 244747 8171 10464 13179 :=
  r.join (g1024_1088_27_29 r d) (j13101 r d) 240025 244747 (by decide +kernel)
theorem j13103 (r : Rules) (d : Data r) : r.good 234860 247316 10477 12912 13782 :=
  r.join (g1280_1408_20_23 r d) (g1408_1536_18_20 r d) 234860 247316 (by decide +kernel)
theorem j13104 (r : Rules) (d : Data r) : r.good 240025 244747 8171 12912 26961 :=
  r.join (j13102 r d) (j13103 r d) 240025 244747 (by decide +kernel)
theorem j13105 (r : Rules) (d : Data r) : r.good 240025 244747 8171 17882 55374 :=
  r.join (j13104 r d) (j13006 r d) 240025 244747 (by decide +kernel)
theorem j13106 (r : Rules) (d : Data r) : r.good 240138 244238 3761 17882 79719 :=
  r.join (j13100 r d) (j13105 r d) 240138 244238 (by decide +kernel)
theorem j13107 (r : Rules) (d : Data r) : r.good 240138 244238 3761 38892 200557 :=
  r.join (j13106 r d) (j13063 r d) 240138 244238 (by decide +kernel)
theorem j13108 (r : Rules) (d : Data r) : r.good 200391 255355 61001 66798 32692 :=
  r.join (g6144_6400_3_4 r d) (g6400_6656_3_3 r d) 200391 255355 (by decide +kernel)
theorem j13109 (r : Rules) (d : Data r) : r.good 217407 255355 61001 72470 65638 :=
  r.join (j13108 r d) (j12873 r d) 217407 255355 (by decide +kernel)
theorem j13110 (r : Rules) (d : Data r) : r.good 168094 312915 78229 84048 33397 :=
  r.join (g7680_7936_2_3 r d) (g7936_8192_2_3 r d) 168094 312915 (by decide +kernel)
theorem j13111 (r : Rules) (d : Data r) : r.good 234609 289923 72481 84048 66576 :=
  r.join (j13070 r d) (j13110 r d) 234609 289923 (by decide +kernel)
theorem j13112 (r : Rules) (d : Data r) : r.good 234609 255355 61001 84048 132214 :=
  r.join (j13109 r d) (j13111 r d) 234609 255355 (by decide +kernel)
theorem j13113 (r : Rules) (d : Data r) : r.good 235735 249384 38903 84048 259960 :=
  r.join (j13069 r d) (j13112 r d) 235735 249384 (by decide +kernel)
theorem j13114 (r : Rules) (d : Data r) : r.good 240138 244238 3761 84048 460517 :=
  r.join (j13107 r d) (j13113 r d) 240138 244238 (by decide +kernel)
theorem j13115 (r : Rules) (d : Data r) : r.good 239266 340616 113539 119634 34468 :=
  r.join (g10752_11008_2_2 r d) (g11008_11264_2_2 r d) 239266 340616 (by decide +kernel)
theorem j13116 (r : Rules) (d : Data r) : r.good 239266 322862 107621 119634 68780 :=
  r.join (j12973 r d) (j13115 r d) 239266 322862 (by decide +kernel)
theorem j13117 (r : Rules) (d : Data r) : r.good 239266 244993 107621 131544 138152 :=
  r.join (j13116 r d) (j13078 r d) 239266 244993 (by decide +kernel)
theorem j13118 (r : Rules) (d : Data r) : r.good 239266 244993 84053 131544 273671 :=
  r.join (j12831 r d) (j13117 r d) 239266 244993 (by decide +kernel)
theorem j13119 (r : Rules) (d : Data r) : r.good 239266 244993 84053 180512 556202 :=
  r.join (j13118 r d) (j12406 r d) 239266 244993 (by decide +kernel)
theorem j13120 (r : Rules) (d : Data r) : r.good 240138 244238 3761 180512 1016719 :=
  r.join (j13114 r d) (j13119 r d) 240138 244238 (by decide +kernel)
theorem j13121 (r : Rules) (d : Data r) : r.good 237143 460957 230479 237144 36525 :=
  r.join (g20480_20736_1_1 r d) (g20736_20992_1_1 r d) 237143 460957 (by decide +kernel)
theorem j13122 (r : Rules) (d : Data r) : r.good 240287 460957 230479 240288 54747 :=
  r.join (j13121 r d) (g20992_21247_1_1 r d) 240287 460957 (by decide +kernel)
theorem j13123 (r : Rules) (d : Data r) : r.good 240287 361065 180533 240288 343844 :=
  r.join (j13036 r d) (j13122 r d) 240287 361065 (by decide +kernel)
theorem j13124 (r : Rules) (d : Data r) : r.good 240287 244238 3761 240288 1360563 :=
  r.join (j13120 r d) (j13123 r d) 240287 244238 (by decide +kernel)
theorem block336 (r : Rules) (d : Data r) : r.cover 240307 244206 :=
  r.finish (j13124 r d) 240307 244206 58 (by decide +kernel)
theorem j13125 (r : Rules) (d : Data r) : r.good 243060 251455 3929 4160 1389 :=
  r.join (g543_558_60_63 r d) (g558_572_58_61 r d) 243060 251455 (by decide +kernel)
theorem j13126 (r : Rules) (d : Data r) : r.good 243226 248364 3821 4160 2008 :=
  r.join (g528_543_62_64 r d) (j13125 r d) 243226 248364 (by decide +kernel)
theorem j13127 (r : Rules) (d : Data r) : r.good 243447 250619 4177 4392 1157 :=
  r.join (g572_585_57_59 r d) (g585_597_55_58 r d) 243447 250619 (by decide +kernel)
theorem j13128 (r : Rules) (d : Data r) : r.good 242899 250628 4397 4734 1896 :=
  r.join (g597_619_53_56 r d) (g619_638_51_54 r d) 242899 250628 (by decide +kernel)
theorem j13129 (r : Rules) (d : Data r) : r.good 243447 250619 4177 4734 3053 :=
  r.join (j13127 r d) (j13128 r d) 243447 250619 (by decide +kernel)
theorem j13130 (r : Rules) (d : Data r) : r.good 243447 248364 3821 4734 5061 :=
  r.join (j13126 r d) (j13129 r d) 243447 248364 (by decide +kernel)
theorem j13131 (r : Rules) (d : Data r) : r.good 240593 250868 4751 5120 2159 :=
  r.join (g638_655_49_52 r d) (g655_684_47_50 r d) 240593 250868 (by decide +kernel)
theorem j13132 (r : Rules) (d : Data r) : r.good 240413 251308 5347 5852 2887 :=
  r.join (g705_737_43_46 r d) (g737_768_41_44 r d) 240413 251308 (by decide +kernel)
theorem j13133 (r : Rules) (d : Data r) : r.good 240413 251308 5147 5852 3875 :=
  r.join (g684_705_45_48 r d) (j13132 r d) 240413 251308 (by decide +kernel)
theorem j13134 (r : Rules) (d : Data r) : r.good 240593 250868 4751 5852 6034 :=
  r.join (j13131 r d) (j13133 r d) 240593 250868 (by decide +kernel)
theorem j13135 (r : Rules) (d : Data r) : r.good 243447 248364 3821 5852 11095 :=
  r.join (j13130 r d) (j13134 r d) 243447 248364 (by decide +kernel)
theorem j13136 (r : Rules) (d : Data r) : r.good 241718 251850 5857 6362 3018 :=
  r.join (g768_800_39_42 r d) (g800_828_38_40 r d) 241718 251850 (by decide +kernel)
theorem j13137 (r : Rules) (d : Data r) : r.good 241718 248312 5857 6828 5454 :=
  r.join (j13136 r d) (g828_877_35_38 r d) 241718 248312 (by decide +kernel)
theorem j13138 (r : Rules) (d : Data r) : r.good 236933 250564 7159 8168 5624 :=
  r.join (g914_969_31_34 r d) (g969_1024_29_32 r d) 236933 250564 (by decide +kernel)
theorem j13139 (r : Rules) (d : Data r) : r.good 243134 250564 6829 8168 7462 :=
  r.join (g877_914_34_36 r d) (j13138 r d) 243134 250564 (by decide +kernel)
theorem j13140 (r : Rules) (d : Data r) : r.good 243134 248312 5857 8168 12916 :=
  r.join (j13137 r d) (j13139 r d) 243134 248312 (by decide +kernel)
theorem j13141 (r : Rules) (d : Data r) : r.good 243447 248312 3821 8168 24011 :=
  r.join (j13135 r d) (j13140 r d) 243447 248312 (by decide +kernel)
theorem j13142 (r : Rules) (d : Data r) : r.good 240649 249937 8741 10464 9945 :=
  r.join (g1088_1184_25_28 r d) (g1184_1280_23_25 r d) 240649 249937 (by decide +kernel)
theorem j13143 (r : Rules) (d : Data r) : r.good 240649 249937 8171 10464 13232 :=
  r.join (g1024_1088_27_30 r d) (j13142 r d) 240649 249937 (by decide +kernel)
theorem j13144 (r : Rules) (d : Data r) : r.good 234860 251447 10477 12912 13782 :=
  r.join (g1280_1408_20_23 r d) (g1408_1536_18_21 r d) 234860 251447 (by decide +kernel)
theorem j13145 (r : Rules) (d : Data r) : r.good 240649 249937 8171 12912 27014 :=
  r.join (j13143 r d) (j13144 r d) 240649 249937 (by decide +kernel)
theorem j13146 (r : Rules) (d : Data r) : r.good 240533 254753 12917 15350 14116 :=
  r.join (g1536_1664_17_19 r d) (g1664_1792_15_17 r d) 240533 254753 (by decide +kernel)
theorem j13147 (r : Rules) (d : Data r) : r.good 240533 254753 12917 17882 28413 :=
  r.join (j13146 r d) (g1792_2048_13_16 r d) 240533 254753 (by decide +kernel)
theorem j13148 (r : Rules) (d : Data r) : r.good 240649 249937 8171 17882 55427 :=
  r.join (j13145 r d) (j13147 r d) 240649 249937 (by decide +kernel)
theorem j13149 (r : Rules) (d : Data r) : r.good 243447 248312 3821 17882 79438 :=
  r.join (j13141 r d) (j13148 r d) 243447 248312 (by decide +kernel)
theorem j13150 (r : Rules) (d : Data r) : r.good 229610 250473 17891 22962 29314 :=
  r.join (g2048_2304_11_13 r d) (g2304_2560_10_12 r d) 229610 250473 (by decide +kernel)
theorem j13151 (r : Rules) (d : Data r) : r.good 230247 250473 17891 28184 59293 :=
  r.join (j13150 r d) (j13010 r d) 230247 250473 (by decide +kernel)
theorem j13152 (r : Rules) (d : Data r) : r.good 234409 253808 28201 33488 30538 :=
  r.join (g3072_3328_7_8 r d) (g3328_3584_7_8 r d) 234409 253808 (by decide +kernel)
theorem j13153 (r : Rules) (d : Data r) : r.good 234409 253336 28201 38892 61545 :=
  r.join (j13152 r d) (j13061 r d) 234409 253336 (by decide +kernel)
theorem j13154 (r : Rules) (d : Data r) : r.good 234409 250473 17891 38892 120838 :=
  r.join (j13151 r d) (j13153 r d) 234409 250473 (by decide +kernel)
theorem j13155 (r : Rules) (d : Data r) : r.good 243447 248312 3821 38892 200276 :=
  r.join (j13149 r d) (j13154 r d) 243447 248312 (by decide +kernel)
theorem j13156 (r : Rules) (d : Data r) : r.good 243844 277554 55511 60962 32415 :=
  r.join (g5632_5888_4_4 r d) (g5888_6144_4_4 r d) 243844 277554 (by decide +kernel)
theorem j13157 (r : Rules) (d : Data r) : r.good 243844 249384 49877 60962 64535 :=
  r.join (j12920 r d) (j13156 r d) 243844 249384 (by decide +kernel)
theorem j13158 (r : Rules) (d : Data r) : r.good 243844 249384 38903 60962 127746 :=
  r.join (j13066 r d) (j13157 r d) 243844 249384 (by decide +kernel)
theorem j13159 (r : Rules) (d : Data r) : r.good 243231 312915 78229 84048 33397 :=
  r.join (g7680_7936_3_3 r d) (g7936_8192_2_3 r d) 243231 312915 (by decide +kernel)
theorem j13160 (r : Rules) (d : Data r) : r.good 243231 289923 72481 84048 66576 :=
  r.join (j13070 r d) (j13159 r d) 243231 289923 (by decide +kernel)
theorem j13161 (r : Rules) (d : Data r) : r.good 243231 255355 61001 84048 132214 :=
  r.join (j13109 r d) (j13160 r d) 243231 255355 (by decide +kernel)
theorem j13162 (r : Rules) (d : Data r) : r.good 243844 249384 38903 84048 259960 :=
  r.join (j13158 r d) (j13161 r d) 243844 249384 (by decide +kernel)
theorem j13163 (r : Rules) (d : Data r) : r.good 243844 248312 3821 84048 460236 :=
  r.join (j13155 r d) (j13162 r d) 243844 248312 (by decide +kernel)
theorem j13164 (r : Rules) (d : Data r) : r.good 125507 358958 119653 125508 34616 :=
  r.join (g11264_11520_1_2 r d) (g11520_11776_1_2 r d) 125507 358958 (by decide +kernel)
theorem j13165 (r : Rules) (d : Data r) : r.good 131543 251017 119653 131544 69372 :=
  r.join (j13164 r d) (j11684 r d) 131543 251017 (by decide +kernel)
theorem j13166 (r : Rules) (d : Data r) : r.good 239266 251017 107621 131544 138152 :=
  r.join (j13116 r d) (j13165 r d) 239266 251017 (by decide +kernel)
theorem j13167 (r : Rules) (d : Data r) : r.good 239266 251017 84053 131544 273671 :=
  r.join (j12831 r d) (j13166 r d) 239266 251017 (by decide +kernel)
theorem j13168 (r : Rules) (d : Data r) : r.good 239266 251017 84053 180512 556202 :=
  r.join (j13167 r d) (j12406 r d) 239266 251017 (by decide +kernel)
theorem j13169 (r : Rules) (d : Data r) : r.good 243844 248312 3821 180512 1016438 :=
  r.join (j13163 r d) (j13168 r d) 243844 248312 (by decide +kernel)
theorem j13170 (r : Rules) (d : Data r) : r.good 243479 474301 237151 243480 36606 :=
  r.join (g20992_21248_1_1 r d) (g21248_21504_1_1 r d) 243479 474301 (by decide +kernel)
theorem j13171 (r : Rules) (d : Data r) : r.good 243479 460957 230479 243480 73131 :=
  r.join (j13121 r d) (j13170 r d) 243479 460957 (by decide +kernel)
theorem j13172 (r : Rules) (d : Data r) : r.good 244199 460957 230479 244200 77139 :=
  r.join (j13171 r d) (g21504_21560_1_1 r d) 244199 460957 (by decide +kernel)
theorem j13173 (r : Rules) (d : Data r) : r.good 244199 361065 180533 244200 366236 :=
  r.join (j13036 r d) (j13172 r d) 244199 361065 (by decide +kernel)
theorem j13174 (r : Rules) (d : Data r) : r.good 244199 248312 3821 244200 1382674 :=
  r.join (j13169 r d) (j13173 r d) 244199 248312 (by decide +kernel)
theorem block337 (r : Rules) (d : Data r) : r.cover 244207 248106 :=
  r.finish (j13174 r d) 244207 248106 58 (by decide +kernel)
theorem j13175 (r : Rules) (d : Data r) : r.good 246660 252264 3881 4112 1339 :=
  r.join (g536_551_61_64 r d) (g551_565_60_62 r d) 246660 252264 (by decide +kernel)
theorem j13176 (r : Rules) (d : Data r) : r.good 246639 253859 4127 4328 1203 :=
  r.join (g565_578_58_61 r d) (g578_590_57_59 r d) 246639 253859 (by decide +kernel)
theorem j13177 (r : Rules) (d : Data r) : r.good 244913 253478 4337 4622 1503 :=
  r.join (g590_602_55_58 r d) (g602_623_53_56 r d) 244913 253478 (by decide +kernel)
theorem j13178 (r : Rules) (d : Data r) : r.good 246639 253478 4127 4622 2706 :=
  r.join (j13176 r d) (j13177 r d) 246639 253478 (by decide +kernel)
theorem j13179 (r : Rules) (d : Data r) : r.good 246660 252264 3881 4622 4045 :=
  r.join (j13175 r d) (j13178 r d) 246660 252264 (by decide +kernel)
theorem j13180 (r : Rules) (d : Data r) : r.good 246911 253816 4637 5040 2447 :=
  r.join (g623_642_51_54 r d) (g642_674_49_52 r d) 246911 253816 (by decide +kernel)
theorem j13181 (r : Rules) (d : Data r) : r.good 245742 253391 5279 5852 3184 :=
  r.join (g698_733_44_47 r d) (g733_768_42_45 r d) 245742 253391 (by decide +kernel)
theorem j13182 (r : Rules) (d : Data r) : r.good 247831 252549 5051 5852 4318 :=
  r.join (g674_698_47_49 r d) (j13181 r d) 247831 252549 (by decide +kernel)
theorem j13183 (r : Rules) (d : Data r) : r.good 247831 252549 4637 5852 6765 :=
  r.join (j13180 r d) (j13182 r d) 247831 252549 (by decide +kernel)
theorem j13184 (r : Rules) (d : Data r) : r.good 247831 252264 3881 5852 10810 :=
  r.join (j13179 r d) (j13183 r d) 247831 252264 (by decide +kernel)
theorem j13185 (r : Rules) (d : Data r) : r.good 246161 252190 5857 6654 4336 :=
  r.join (g768_800_40_43 r d) (g800_856_37_40 r d) 246161 252190 (by decide +kernel)
theorem j13186 (r : Rules) (d : Data r) : r.good 244685 253041 6659 7308 3777 :=
  r.join (g856_898_35_37 r d) (g898_930_33_36 r d) 244685 253041 (by decide +kernel)
theorem j13187 (r : Rules) (d : Data r) : r.good 246496 254660 7309 8168 4803 :=
  r.join (g930_977_32_34 r d) (g977_1024_30_32 r d) 246496 254660 (by decide +kernel)
theorem j13188 (r : Rules) (d : Data r) : r.good 246496 253041 6659 8168 8580 :=
  r.join (j13186 r d) (j13187 r d) 246496 253041 (by decide +kernel)
theorem j13189 (r : Rules) (d : Data r) : r.good 246496 252190 5857 8168 12916 :=
  r.join (j13185 r d) (j13188 r d) 246496 252190 (by decide +kernel)
theorem j13190 (r : Rules) (d : Data r) : r.good 247831 252190 3881 8168 23726 :=
  r.join (j13184 r d) (j13189 r d) 247831 252190 (by decide +kernel)
theorem j13191 (r : Rules) (d : Data r) : r.good 240649 253488 8741 10464 9945 :=
  r.join (g1088_1184_25_28 r d) (g1184_1280_23_26 r d) 240649 253488 (by decide +kernel)
theorem j13192 (r : Rules) (d : Data r) : r.good 244636 253300 8171 10464 13232 :=
  r.join (g1024_1088_28_30 r d) (j13191 r d) 244636 253300 (by decide +kernel)
theorem j13193 (r : Rules) (d : Data r) : r.good 246603 259093 10477 12912 13782 :=
  r.join (g1280_1408_21_24 r d) (g1408_1536_19_21 r d) 246603 259093 (by decide +kernel)
theorem j13194 (r : Rules) (d : Data r) : r.good 246603 253300 8171 12912 27014 :=
  r.join (j13192 r d) (j13193 r d) 246603 253300 (by decide +kernel)
theorem j13195 (r : Rules) (d : Data r) : r.good 245584 258339 12917 17882 28413 :=
  r.join (g1536_1792_16_19 r d) (g1792_2048_13_16 r d) 245584 258339 (by decide +kernel)
theorem j13196 (r : Rules) (d : Data r) : r.good 246603 253300 8171 17882 55427 :=
  r.join (j13194 r d) (j13195 r d) 246603 253300 (by decide +kernel)
theorem j13197 (r : Rules) (d : Data r) : r.good 247831 252190 3881 17882 79153 :=
  r.join (j13190 r d) (j13196 r d) 247831 252190 (by decide +kernel)
theorem j13198 (r : Rules) (d : Data r) : r.good 244788 265290 17891 22962 29314 :=
  r.join (g2048_2304_12_14 r d) (g2304_2560_10_12 r d) 244788 265290 (by decide +kernel)
theorem j13199 (r : Rules) (d : Data r) : r.good 244788 252592 17891 28184 59293 :=
  r.join (j13198 r d) (j13010 r d) 244788 252592 (by decide +kernel)
theorem j13200 (r : Rules) (d : Data r) : r.good 246952 253808 28201 33488 30538 :=
  r.join (g3072_3328_8_8 r d) (g3328_3584_7_8 r d) 246952 253808 (by decide +kernel)
theorem j13201 (r : Rules) (d : Data r) : r.good 246952 253336 28201 38892 61545 :=
  r.join (j13200 r d) (j13061 r d) 246952 253336 (by decide +kernel)
theorem j13202 (r : Rules) (d : Data r) : r.good 246952 252592 17891 38892 120838 :=
  r.join (j13199 r d) (j13201 r d) 246952 252592 (by decide +kernel)
theorem j13203 (r : Rules) (d : Data r) : r.good 247831 252190 3881 38892 199991 :=
  r.join (j13197 r d) (j13202 r d) 247831 252190 (by decide +kernel)
theorem j13204 (r : Rules) (d : Data r) : r.good 221365 272320 38903 44274 31421 :=
  r.join (g4096_4352_5_6 r d) (g4352_4608_5_6 r d) 221365 272320 (by decide +kernel)
theorem j13205 (r : Rules) (d : Data r) : r.good 235735 265673 38903 49872 63211 :=
  r.join (j13204 r d) (j13065 r d) 235735 265673 (by decide +kernel)
theorem j13206 (r : Rules) (d : Data r) : r.good 222004 263454 49877 55502 32120 :=
  r.join (g5120_5376_4_5 r d) (g5376_5632_4_4 r d) 222004 263454 (by decide +kernel)
theorem j13207 (r : Rules) (d : Data r) : r.good 243844 263454 49877 60962 64535 :=
  r.join (j13206 r d) (j13156 r d) 243844 263454 (by decide +kernel)
theorem j13208 (r : Rules) (d : Data r) : r.good 243844 263454 38903 60962 127746 :=
  r.join (j13205 r d) (j13207 r d) 243844 263454 (by decide +kernel)
theorem j13209 (r : Rules) (d : Data r) : r.good 243844 255355 38903 84048 259960 :=
  r.join (j13208 r d) (j13161 r d) 243844 255355 (by decide +kernel)
theorem j13210 (r : Rules) (d : Data r) : r.good 247831 252190 3881 84048 459951 :=
  r.join (j13203 r d) (j13209 r d) 247831 252190 (by decide +kernel)
theorem j13211 (r : Rules) (d : Data r) : r.good 244978 358958 119653 125508 34616 :=
  r.join (g11264_11520_2_2 r d) (g11520_11776_1_2 r d) 244978 358958 (by decide +kernel)
theorem j13212 (r : Rules) (d : Data r) : r.good 131543 257037 125509 131544 34756 :=
  r.join (g11776_12032_1_2 r d) (g12032_12288_1_1 r d) 131543 257037 (by decide +kernel)
theorem j13213 (r : Rules) (d : Data r) : r.good 244978 257037 119653 131544 69372 :=
  r.join (j13211 r d) (j13212 r d) 244978 257037 (by decide +kernel)
theorem j13214 (r : Rules) (d : Data r) : r.good 244978 257037 107621 131544 138152 :=
  r.join (j13116 r d) (j13213 r d) 244978 257037 (by decide +kernel)
theorem j13215 (r : Rules) (d : Data r) : r.good 244978 252158 84053 131544 273671 :=
  r.join (j12831 r d) (j13214 r d) 244978 252158 (by decide +kernel)
theorem j13216 (r : Rules) (d : Data r) : r.good 244978 252158 84053 180512 556202 :=
  r.join (j13215 r d) (j12406 r d) 244978 252158 (by decide +kernel)
theorem j13217 (r : Rules) (d : Data r) : r.good 247831 252158 3881 180512 1016153 :=
  r.join (j13210 r d) (j13216 r d) 247831 252158 (by decide +kernel)
theorem j13218 (r : Rules) (d : Data r) : r.good 248099 486973 243487 248100 27290 :=
  r.join (g21504_21760_1_1 r d) (g21760_21885_1_1 r d) 248099 486973 (by decide +kernel)
theorem j13219 (r : Rules) (d : Data r) : r.good 248099 460957 230479 248100 100421 :=
  r.join (j13171 r d) (j13218 r d) 248099 460957 (by decide +kernel)
theorem j13220 (r : Rules) (d : Data r) : r.good 248099 361065 180533 248100 389518 :=
  r.join (j13036 r d) (j13219 r d) 248099 361065 (by decide +kernel)
theorem j13221 (r : Rules) (d : Data r) : r.good 248099 252158 3881 248100 1405671 :=
  r.join (j13217 r d) (j13220 r d) 248099 252158 (by decide +kernel)
theorem block338 (r : Rules) (d : Data r) : r.cover 248107 252006 :=
  r.finish (j13221 r d) 248107 252006 58 (by decide +kernel)
theorem j13222 (r : Rules) (d : Data r) : r.good 251534 256294 3943 4178 1342 :=
  r.join (g545_559_62_64 r d) (g559_573_60_62 r d) 251534 256294 (by decide +kernel)
theorem j13223 (r : Rules) (d : Data r) : r.good 251608 256898 4409 4658 1456 :=
  r.join (g598_609_56_58 r d) (g609_629_54_56 r d) 251608 256898 (by decide +kernel)
theorem j13224 (r : Rules) (d : Data r) : r.good 251608 256260 4201 4658 2662 :=
  r.join (g573_598_57_60 r d) (j13223 r d) 251608 256260 (by decide +kernel)
theorem j13225 (r : Rules) (d : Data r) : r.good 251608 256260 3943 4658 4004 :=
  r.join (j13222 r d) (j13224 r d) 251608 256260 (by decide +kernel)
theorem j13226 (r : Rules) (d : Data r) : r.good 249072 258387 4817 5190 2063 :=
  r.join (g647_663_50_53 r d) (g663_690_48_51 r d) 249072 258387 (by decide +kernel)
theorem j13227 (r : Rules) (d : Data r) : r.good 250276 256464 4663 5190 2893 :=
  r.join (g629_647_52_54 r d) (j13226 r d) 250276 256464 (by decide +kernel)
theorem j13228 (r : Rules) (d : Data r) : r.good 251593 259151 5399 5852 2639 :=
  r.join (g710_739_44_47 r d) (g739_768_43_45 r d) 251593 259151 (by decide +kernel)
theorem j13229 (r : Rules) (d : Data r) : r.good 251593 259151 5197 5852 3628 :=
  r.join (g690_710_46_49 r d) (j13228 r d) 251593 259151 (by decide +kernel)
theorem j13230 (r : Rules) (d : Data r) : r.good 251593 256464 4663 5852 6521 :=
  r.join (j13227 r d) (j13229 r d) 251593 256464 (by decide +kernel)
theorem j13231 (r : Rules) (d : Data r) : r.good 251608 256260 3943 5852 10525 :=
  r.join (j13225 r d) (j13230 r d) 251608 256260 (by decide +kernel)
theorem j13232 (r : Rules) (d : Data r) : r.good 251863 257707 5857 6362 3018 :=
  r.join (g768_800_41_43 r d) (g800_828_39_41 r d) 251863 257707 (by decide +kernel)
theorem j13233 (r : Rules) (d : Data r) : r.good 251172 258140 6367 6978 3404 :=
  r.join (g828_853_38_40 r d) (g853_896_36_38 r d) 251172 258140 (by decide +kernel)
theorem j13234 (r : Rules) (d : Data r) : r.good 251863 257707 5857 6978 6422 :=
  r.join (j13232 r d) (j13233 r d) 251863 257707 (by decide +kernel)
theorem j13235 (r : Rules) (d : Data r) : r.good 249909 257617 6983 8168 6544 :=
  r.join (g896_960_33_36 r d) (g960_1024_30_33 r d) 249909 257617 (by decide +kernel)
theorem j13236 (r : Rules) (d : Data r) : r.good 251863 257617 5857 8168 12966 :=
  r.join (j13234 r d) (j13235 r d) 251863 257617 (by decide +kernel)
theorem j13237 (r : Rules) (d : Data r) : r.good 251863 256260 3943 8168 23491 :=
  r.join (j13231 r d) (j13236 r d) 251863 256260 (by decide +kernel)
theorem j13238 (r : Rules) (d : Data r) : r.good 251112 259550 8741 10464 9945 :=
  r.join (g1088_1184_26_29 r d) (g1184_1280_24_26 r d) 251112 259550 (by decide +kernel)
theorem j13239 (r : Rules) (d : Data r) : r.good 251112 259550 8171 10464 13232 :=
  r.join (g1024_1088_28_31 r d) (j13238 r d) 251112 259550 (by decide +kernel)
theorem j13240 (r : Rules) (d : Data r) : r.good 251112 259093 8171 12912 27014 :=
  r.join (j13239 r d) (j13193 r d) 251112 259093 (by decide +kernel)
theorem j13241 (r : Rules) (d : Data r) : r.good 250334 258339 12917 17882 28413 :=
  r.join (g1536_1792_16_19 r d) (g1792_2048_14_16 r d) 250334 258339 (by decide +kernel)
theorem j13242 (r : Rules) (d : Data r) : r.good 251112 258339 8171 17882 55427 :=
  r.join (j13240 r d) (j13241 r d) 251112 258339 (by decide +kernel)
theorem j13243 (r : Rules) (d : Data r) : r.good 251863 256260 3943 17882 78918 :=
  r.join (j13237 r d) (j13242 r d) 251863 256260 (by decide +kernel)
theorem j13244 (r : Rules) (d : Data r) : r.good 230247 275555 22963 28184 29979 :=
  r.join (g2560_2816_9_11 r d) (g2816_3072_8_10 r d) 230247 275555 (by decide +kernel)
theorem j13245 (r : Rules) (d : Data r) : r.good 244788 265290 17891 28184 59293 :=
  r.join (j13198 r d) (j13244 r d) 244788 265290 (by decide +kernel)
theorem j13246 (r : Rules) (d : Data r) : r.good 246952 277838 28201 33488 30538 :=
  r.join (g3072_3328_8_9 r d) (g3328_3584_7_8 r d) 246952 277838 (by decide +kernel)
theorem j13247 (r : Rules) (d : Data r) : r.good 233346 267943 33493 38892 31007 :=
  r.join (g3584_3840_6_7 r d) (g3840_4096_6_7 r d) 233346 267943 (by decide +kernel)
theorem j13248 (r : Rules) (d : Data r) : r.good 246952 267943 28201 38892 61545 :=
  r.join (j13246 r d) (j13247 r d) 246952 267943 (by decide +kernel)
theorem j13249 (r : Rules) (d : Data r) : r.good 246952 265290 17891 38892 120838 :=
  r.join (j13245 r d) (j13248 r d) 246952 265290 (by decide +kernel)
theorem j13250 (r : Rules) (d : Data r) : r.good 251863 256260 3943 38892 199756 :=
  r.join (j13243 r d) (j13249 r d) 251863 256260 (by decide +kernel)
theorem j13251 (r : Rules) (d : Data r) : r.good 249702 272320 38903 44274 31421 :=
  r.join (g4096_4352_6_6 r d) (g4352_4608_5_6 r d) 249702 272320 (by decide +kernel)
theorem j13252 (r : Rules) (d : Data r) : r.good 249355 265673 44279 49872 31790 :=
  r.join (g4608_4864_5_5 r d) (g4864_5120_5_5 r d) 249355 265673 (by decide +kernel)
theorem j13253 (r : Rules) (d : Data r) : r.good 249702 265673 38903 49872 63211 :=
  r.join (j13251 r d) (j13252 r d) 249702 265673 (by decide +kernel)
theorem j13254 (r : Rules) (d : Data r) : r.good 249702 263454 38903 60962 127746 :=
  r.join (j13253 r d) (j13207 r d) 249702 263454 (by decide +kernel)
theorem j13255 (r : Rules) (d : Data r) : r.good 200391 305004 61001 66798 32692 :=
  r.join (g6144_6400_3_4 r d) (g6400_6656_3_4 r d) 200391 305004 (by decide +kernel)
theorem j13256 (r : Rules) (d : Data r) : r.good 217407 267235 61001 72470 65638 :=
  r.join (j13255 r d) (j12873 r d) 217407 267235 (by decide +kernel)
theorem j13257 (r : Rules) (d : Data r) : r.good 243231 267235 61001 84048 132214 :=
  r.join (j13256 r d) (j13160 r d) 243231 267235 (by decide +kernel)
theorem j13258 (r : Rules) (d : Data r) : r.good 249702 263454 38903 84048 259960 :=
  r.join (j13254 r d) (j13257 r d) 249702 263454 (by decide +kernel)
theorem j13259 (r : Rules) (d : Data r) : r.good 251863 256260 3943 84048 459716 :=
  r.join (j13250 r d) (j13258 r d) 251863 256260 (by decide +kernel)
theorem j13260 (r : Rules) (d : Data r) : r.good 179818 260978 84053 89910 33603 :=
  r.join (g8192_8448_2_3 r d) (g8448_8704_2_2 r d) 179818 260978 (by decide +kernel)
theorem j13261 (r : Rules) (d : Data r) : r.good 191234 260978 84053 95618 67397 :=
  r.join (j13260 r d) (j12538 r d) 191234 260978 (by decide +kernel)
theorem j13262 (r : Rules) (d : Data r) : r.good 215218 260978 84053 107610 135519 :=
  r.join (j13261 r d) (j12830 r d) 215218 260978 (by decide +kernel)
theorem j13263 (r : Rules) (d : Data r) : r.good 251014 358958 119653 125508 34616 :=
  r.join (g11264_11520_2_2 r d) (g11520_11776_2_2 r d) 251014 358958 (by decide +kernel)
theorem j13264 (r : Rules) (d : Data r) : r.good 251014 257037 119653 131544 69372 :=
  r.join (j13263 r d) (j13212 r d) 251014 257037 (by decide +kernel)
theorem j13265 (r : Rules) (d : Data r) : r.good 251014 257037 107621 131544 138152 :=
  r.join (j13116 r d) (j13264 r d) 251014 257037 (by decide +kernel)
theorem j13266 (r : Rules) (d : Data r) : r.good 251014 257037 84053 131544 273671 :=
  r.join (j13262 r d) (j13265 r d) 251014 257037 (by decide +kernel)
theorem j13267 (r : Rules) (d : Data r) : r.good 251014 257037 84053 180512 556202 :=
  r.join (j13266 r d) (j12406 r d) 251014 257037 (by decide +kernel)
theorem j13268 (r : Rules) (d : Data r) : r.good 251863 256260 3943 180512 1015918 :=
  r.join (j13259 r d) (j13267 r d) 251863 256260 (by decide +kernel)
theorem j13269 (r : Rules) (d : Data r) : r.good 249659 486973 243487 249660 36682 :=
  r.join (g21504_21760_1_1 r d) (g21760_22016_1_1 r d) 249659 486973 (by decide +kernel)
theorem j13270 (r : Rules) (d : Data r) : r.good 252001 486973 243487 252002 50098 :=
  r.join (j13269 r d) (g22016_22203_1_1 r d) 252001 486973 (by decide +kernel)
theorem j13271 (r : Rules) (d : Data r) : r.good 252001 460957 230479 252002 123229 :=
  r.join (j13171 r d) (j13270 r d) 252001 460957 (by decide +kernel)
theorem j13272 (r : Rules) (d : Data r) : r.good 252001 361065 180533 252002 412326 :=
  r.join (j13036 r d) (j13271 r d) 252001 361065 (by decide +kernel)
theorem j13273 (r : Rules) (d : Data r) : r.good 252001 256260 3943 252002 1428244 :=
  r.join (j13268 r d) (j13272 r d) 252001 256260 (by decide +kernel)
theorem block339 (r : Rules) (d : Data r) : r.cover 252007 255906 :=
  r.finish (j13273 r d) 252007 255906 58 (by decide +kernel)
theorem j13274 (r : Rules) (d : Data r) : r.good 253766 260064 4001 4218 1295 :=
  r.join (g549_563_62_64 r d) (g563_576_60_63 r d) 253766 260064 (by decide +kernel)
theorem j13275 (r : Rules) (d : Data r) : r.good 253051 261577 4219 4422 1158 :=
  r.join (g576_588_59_61 r d) (g588_600_57_60 r d) 253051 261577 (by decide +kernel)
theorem j13276 (r : Rules) (d : Data r) : r.good 252835 260956 4423 4760 1848 :=
  r.join (g600_621_55_58 r d) (g621_640_53_56 r d) 252835 260956 (by decide +kernel)
theorem j13277 (r : Rules) (d : Data r) : r.good 253051 260956 4219 4760 3006 :=
  r.join (j13275 r d) (j13276 r d) 253051 260956 (by decide +kernel)
theorem j13278 (r : Rules) (d : Data r) : r.good 253766 260064 4001 4760 4301 :=
  r.join (j13274 r d) (j13277 r d) 253766 260064 (by decide +kernel)
theorem j13279 (r : Rules) (d : Data r) : r.good 255788 261342 4783 5120 2159 :=
  r.join (g640_656_52_54 r d) (g656_684_49_52 r d) 255788 261342 (by decide +kernel)
theorem j13280 (r : Rules) (d : Data r) : r.good 251595 262002 5347 5852 2887 :=
  r.join (g705_737_45_48 r d) (g737_768_43_46 r d) 251595 262002 (by decide +kernel)
theorem j13281 (r : Rules) (d : Data r) : r.good 251595 262002 5147 5852 3875 :=
  r.join (g684_705_47_50 r d) (j13280 r d) 251595 262002 (by decide +kernel)
theorem j13282 (r : Rules) (d : Data r) : r.good 255788 261342 4783 5852 6034 :=
  r.join (j13279 r d) (j13281 r d) 255788 261342 (by decide +kernel)
theorem j13283 (r : Rules) (d : Data r) : r.good 255788 260064 4001 5852 10335 :=
  r.join (j13278 r d) (j13282 r d) 255788 260064 (by decide +kernel)
theorem j13284 (r : Rules) (d : Data r) : r.good 254440 263564 5857 6362 3018 :=
  r.join (g768_800_41_44 r d) (g800_828_40_42 r d) 254440 263564 (by decide +kernel)
theorem j13285 (r : Rules) (d : Data r) : r.good 254440 261046 5857 6828 5454 :=
  r.join (j13284 r d) (g828_877_37_40 r d) 254440 261046 (by decide +kernel)
theorem j13286 (r : Rules) (d : Data r) : r.good 253177 260065 7159 8168 5624 :=
  r.join (g914_969_33_36 r d) (g969_1024_31_33 r d) 253177 260065 (by decide +kernel)
theorem j13287 (r : Rules) (d : Data r) : r.good 253177 260065 6829 8168 7513 :=
  r.join (g877_914_35_38 r d) (j13286 r d) 253177 260065 (by decide +kernel)
theorem j13288 (r : Rules) (d : Data r) : r.good 254440 260065 5857 8168 12967 :=
  r.join (j13285 r d) (j13287 r d) 254440 260065 (by decide +kernel)
theorem j13289 (r : Rules) (d : Data r) : r.good 255788 260064 4001 8168 23302 :=
  r.join (j13283 r d) (j13288 r d) 255788 260064 (by decide +kernel)
theorem j13290 (r : Rules) (d : Data r) : r.good 251112 262229 8741 10464 9945 :=
  r.join (g1088_1184_26_29 r d) (g1184_1280_24_27 r d) 251112 262229 (by decide +kernel)
theorem j13291 (r : Rules) (d : Data r) : r.good 253373 261471 8171 10464 13284 :=
  r.join (g1024_1088_29_31 r d) (j13290 r d) 253373 261471 (by decide +kernel)
theorem j13292 (r : Rules) (d : Data r) : r.good 246603 261924 10477 12912 13728 :=
  r.join (g1280_1408_21_24 r d) (g1408_1536_19_22 r d) 246603 261924 (by decide +kernel)
theorem j13293 (r : Rules) (d : Data r) : r.good 253373 261471 8171 12912 27012 :=
  r.join (j13291 r d) (j13292 r d) 253373 261471 (by decide +kernel)
theorem j13294 (r : Rules) (d : Data r) : r.good 254682 268906 12917 15350 14116 :=
  r.join (g1536_1664_18_20 r d) (g1664_1792_16_18 r d) 254682 268906 (by decide +kernel)
theorem j13295 (r : Rules) (d : Data r) : r.good 254682 261102 12917 17882 28413 :=
  r.join (j13294 r d) (g1792_2048_14_16 r d) 254682 261102 (by decide +kernel)
theorem j13296 (r : Rules) (d : Data r) : r.good 254682 261102 8171 17882 55425 :=
  r.join (j13293 r d) (j13295 r d) 254682 261102 (by decide +kernel)
theorem j13297 (r : Rules) (d : Data r) : r.good 255788 260064 4001 17882 78727 :=
  r.join (j13289 r d) (j13296 r d) 255788 260064 (by decide +kernel)
theorem j13298 (r : Rules) (d : Data r) : r.good 252571 265290 17891 22962 29314 :=
  r.join (g2048_2304_12_14 r d) (g2304_2560_11_12 r d) 252571 265290 (by decide +kernel)
theorem j13299 (r : Rules) (d : Data r) : r.good 255830 275555 22963 28184 29979 :=
  r.join (g2560_2816_10_11 r d) (g2816_3072_9_10 r d) 255830 275555 (by decide +kernel)
theorem j13300 (r : Rules) (d : Data r) : r.good 255830 265290 17891 28184 59293 :=
  r.join (j13298 r d) (j13299 r d) 255830 265290 (by decide +kernel)
theorem j13301 (r : Rules) (d : Data r) : r.good 253309 267943 33493 38892 31007 :=
  r.join (g3584_3840_7_7 r d) (g3840_4096_6_7 r d) 253309 267943 (by decide +kernel)
theorem j13302 (r : Rules) (d : Data r) : r.good 253309 267943 28201 38892 61545 :=
  r.join (j13246 r d) (j13301 r d) 253309 267943 (by decide +kernel)
theorem j13303 (r : Rules) (d : Data r) : r.good 255830 265290 17891 38892 120838 :=
  r.join (j13300 r d) (j13302 r d) 255830 265290 (by decide +kernel)
theorem j13304 (r : Rules) (d : Data r) : r.good 255830 260064 4001 38892 199565 :=
  r.join (j13297 r d) (j13303 r d) 255830 260064 (by decide +kernel)
theorem j13305 (r : Rules) (d : Data r) : r.good 255292 305004 61001 66798 32692 :=
  r.join (g6144_6400_4_4 r d) (g6400_6656_3_4 r d) 255292 305004 (by decide +kernel)
theorem j13306 (r : Rules) (d : Data r) : r.good 255292 267235 61001 72470 65638 :=
  r.join (j13305 r d) (j12873 r d) 255292 267235 (by decide +kernel)
theorem j13307 (r : Rules) (d : Data r) : r.good 252141 312915 78229 84048 33397 :=
  r.join (g7680_7936_3_3 r d) (g7936_8192_3_3 r d) 252141 312915 (by decide +kernel)
theorem j13308 (r : Rules) (d : Data r) : r.good 252141 289923 72481 84048 66576 :=
  r.join (j13070 r d) (j13307 r d) 252141 289923 (by decide +kernel)
theorem j13309 (r : Rules) (d : Data r) : r.good 255292 267235 61001 84048 132214 :=
  r.join (j13306 r d) (j13308 r d) 255292 267235 (by decide +kernel)
theorem j13310 (r : Rules) (d : Data r) : r.good 255292 263454 38903 84048 259960 :=
  r.join (j13254 r d) (j13309 r d) 255292 263454 (by decide +kernel)
theorem j13311 (r : Rules) (d : Data r) : r.good 255830 260064 4001 84048 459525 :=
  r.join (j13304 r d) (j13310 r d) 255830 260064 (by decide +kernel)
theorem j13312 (r : Rules) (d : Data r) : r.good 131543 376526 125509 131544 34756 :=
  r.join (g11776_12032_1_2 r d) (g12032_12288_1_2 r d) 131543 376526 (by decide +kernel)
theorem j13313 (r : Rules) (d : Data r) : r.good 251014 358958 119653 131544 69372 :=
  r.join (j13263 r d) (j13312 r d) 251014 358958 (by decide +kernel)
theorem j13314 (r : Rules) (d : Data r) : r.good 251014 322862 107621 131544 138152 :=
  r.join (j13116 r d) (j13313 r d) 251014 322862 (by decide +kernel)
theorem j13315 (r : Rules) (d : Data r) : r.good 251014 260978 84053 131544 273671 :=
  r.join (j13262 r d) (j13314 r d) 251014 260978 (by decide +kernel)
theorem j13316 (r : Rules) (d : Data r) : r.good 251014 260978 84053 180512 556202 :=
  r.join (j13315 r d) (j12406 r d) 251014 260978 (by decide +kernel)
theorem j13317 (r : Rules) (d : Data r) : r.good 255830 260064 4001 180512 1015727 :=
  r.join (j13311 r d) (j13316 r d) 255830 260064 (by decide +kernel)
theorem j13318 (r : Rules) (d : Data r) : r.good 255907 499341 249671 255908 35823 :=
  r.join (g22016_22272_1_1 r d) (g22272_22515_1_1 r d) 255907 499341 (by decide +kernel)
theorem j13319 (r : Rules) (d : Data r) : r.good 255907 486973 243487 255908 72505 :=
  r.join (j13269 r d) (j13318 r d) 255907 486973 (by decide +kernel)
theorem j13320 (r : Rules) (d : Data r) : r.good 255907 460957 230479 255908 145636 :=
  r.join (j13171 r d) (j13319 r d) 255907 460957 (by decide +kernel)
theorem j13321 (r : Rules) (d : Data r) : r.good 255907 361065 180533 255908 434733 :=
  r.join (j13036 r d) (j13320 r d) 255907 361065 (by decide +kernel)
theorem j13322 (r : Rules) (d : Data r) : r.good 255907 260064 4001 255908 1450460 :=
  r.join (j13317 r d) (j13321 r d) 255907 260064 (by decide +kernel)
theorem block340 (r : Rules) (d : Data r) : r.cover 255907 259807 :=
  r.finish (j13322 r d) 255907 259807 58 (by decide +kernel)
theorem j13323 (r : Rules) (d : Data r) : r.good 257096 264539 4409 4752 1896 :=
  r.join (g598_620_56_59 r d) (g620_639_54_57 r d) 257096 264539 (by decide +kernel)
theorem j13324 (r : Rules) (d : Data r) : r.good 259423 264539 4201 4752 3054 :=
  r.join (g573_598_59_62 r d) (j13323 r d) 259423 264539 (by decide +kernel)
theorem j13325 (r : Rules) (d : Data r) : r.good 259423 264539 4073 4752 3726 :=
  r.join (g559_573_62_64 r d) (j13324 r d) 259423 264539 (by decide +kernel)
theorem j13326 (r : Rules) (d : Data r) : r.good 255950 266273 4759 5120 2208 :=
  r.join (g639_656_52_55 r d) (g656_684_50_53 r d) 255950 266273 (by decide +kernel)
theorem j13327 (r : Rules) (d : Data r) : r.good 257444 264280 5347 5852 2987 :=
  r.join (g705_737_46_49 r d) (g737_768_44_46 r d) 257444 264280 (by decide +kernel)
theorem j13328 (r : Rules) (d : Data r) : r.good 257444 264280 5147 5852 3925 :=
  r.join (g684_705_48_51 r d) (j13327 r d) 257444 264280 (by decide +kernel)
theorem j13329 (r : Rules) (d : Data r) : r.good 257444 264280 4759 5852 6133 :=
  r.join (j13326 r d) (j13328 r d) 257444 264280 (by decide +kernel)
theorem j13330 (r : Rules) (d : Data r) : r.good 259423 264280 4073 5852 9859 :=
  r.join (j13325 r d) (j13329 r d) 259423 264280 (by decide +kernel)
theorem j13331 (r : Rules) (d : Data r) : r.good 259467 264492 5857 6654 4386 :=
  r.join (g768_800_42_45 r d) (g800_856_39_42 r d) 259467 264492 (by decide +kernel)
theorem j13332 (r : Rules) (d : Data r) : r.good 257618 265404 6997 8168 6443 :=
  r.join (g898_961_34_37 r d) (g961_1024_31_34 r d) 257618 265404 (by decide +kernel)
theorem j13333 (r : Rules) (d : Data r) : r.good 258667 265404 6659 8168 8582 :=
  r.join (g856_898_37_39 r d) (j13332 r d) 258667 265404 (by decide +kernel)
theorem j13334 (r : Rules) (d : Data r) : r.good 259467 264492 5857 8168 12968 :=
  r.join (j13331 r d) (j13333 r d) 259467 264492 (by decide +kernel)
theorem j13335 (r : Rules) (d : Data r) : r.good 259467 264280 4073 8168 22827 :=
  r.join (j13330 r d) (j13334 r d) 259467 264280 (by decide +kernel)
theorem j13336 (r : Rules) (d : Data r) : r.good 259227 269163 8741 10464 9945 :=
  r.join (g1088_1184_27_30 r d) (g1184_1280_24_27 r d) 259227 269163 (by decide +kernel)
theorem j13337 (r : Rules) (d : Data r) : r.good 259227 269163 8171 10464 13284 :=
  r.join (g1024_1088_29_32 r d) (j13336 r d) 259227 269163 (by decide +kernel)
theorem j13338 (r : Rules) (d : Data r) : r.good 258346 270870 10477 12912 13728 :=
  r.join (g1280_1408_22_25 r d) (g1408_1536_20_22 r d) 258346 270870 (by decide +kernel)
theorem j13339 (r : Rules) (d : Data r) : r.good 259227 269163 8171 12912 27012 :=
  r.join (j13337 r d) (j13338 r d) 259227 269163 (by decide +kernel)
theorem j13340 (r : Rules) (d : Data r) : r.good 254682 268906 12917 17882 28413 :=
  r.join (j13294 r d) (g1792_2048_14_17 r d) 254682 268906 (by decide +kernel)
theorem j13341 (r : Rules) (d : Data r) : r.good 259227 268906 8171 17882 55425 :=
  r.join (j13339 r d) (j13340 r d) 259227 268906 (by decide +kernel)
theorem j13342 (r : Rules) (d : Data r) : r.good 259467 264280 4073 17882 78252 :=
  r.join (j13335 r d) (j13341 r d) 259467 264280 (by decide +kernel)
theorem j13343 (r : Rules) (d : Data r) : r.good 259467 264280 4073 38892 199090 :=
  r.join (j13342 r d) (j13303 r d) 259467 264280 (by decide +kernel)
theorem j13344 (r : Rules) (d : Data r) : r.good 222004 299261 49877 55502 32120 :=
  r.join (g5120_5376_4_5 r d) (g5376_5632_4_5 r d) 222004 299261 (by decide +kernel)
theorem j13345 (r : Rules) (d : Data r) : r.good 243844 277554 49877 60962 64535 :=
  r.join (j13344 r d) (j13156 r d) 243844 277554 (by decide +kernel)
theorem j13346 (r : Rules) (d : Data r) : r.good 249702 265673 38903 60962 127746 :=
  r.join (j13253 r d) (j13345 r d) 249702 265673 (by decide +kernel)
theorem j13347 (r : Rules) (d : Data r) : r.good 255292 265673 38903 84048 259960 :=
  r.join (j13346 r d) (j13309 r d) 255292 265673 (by decide +kernel)
theorem j13348 (r : Rules) (d : Data r) : r.good 259467 264280 4073 84048 459050 :=
  r.join (j13343 r d) (j13347 r d) 259467 264280 (by decide +kernel)
theorem j13349 (r : Rules) (d : Data r) : r.good 179818 336211 84053 89910 33603 :=
  r.join (g8192_8448_2_3 r d) (g8448_8704_2_3 r d) 179818 336211 (by decide +kernel)
theorem j13350 (r : Rules) (d : Data r) : r.good 191234 269750 84053 95618 67397 :=
  r.join (j13349 r d) (j12538 r d) 191234 269750 (by decide +kernel)
theorem j13351 (r : Rules) (d : Data r) : r.good 215218 269750 84053 107610 135519 :=
  r.join (j13350 r d) (j12830 r d) 215218 269750 (by decide +kernel)
theorem j13352 (r : Rules) (d : Data r) : r.good 257018 376526 125509 131544 34756 :=
  r.join (g11776_12032_2_2 r d) (g12032_12288_1_2 r d) 257018 376526 (by decide +kernel)
theorem j13353 (r : Rules) (d : Data r) : r.good 257018 358958 119653 131544 69372 :=
  r.join (j13263 r d) (j13352 r d) 257018 358958 (by decide +kernel)
theorem j13354 (r : Rules) (d : Data r) : r.good 257018 322862 107621 131544 138152 :=
  r.join (j13116 r d) (j13353 r d) 257018 322862 (by decide +kernel)
theorem j13355 (r : Rules) (d : Data r) : r.good 257018 269750 84053 131544 273671 :=
  r.join (j13351 r d) (j13354 r d) 257018 269750 (by decide +kernel)
theorem j13356 (r : Rules) (d : Data r) : r.good 137483 269185 131561 137484 34893 :=
  r.join (g12288_12544_1_2 r d) (g12544_12800_1_1 r d) 137483 269185 (by decide +kernel)
theorem j13357 (r : Rules) (d : Data r) : r.good 143617 269185 131561 143618 69914 :=
  r.join (j13356 r d) (j11903 r d) 143617 269185 (by decide +kernel)
theorem j13358 (r : Rules) (d : Data r) : r.good 155719 269185 131561 155720 140330 :=
  r.join (j13357 r d) (j12116 r d) 155719 269185 (by decide +kernel)
theorem j13359 (r : Rules) (d : Data r) : r.good 180511 269185 131561 180512 282531 :=
  r.join (j13358 r d) (j12405 r d) 180511 269185 (by decide +kernel)
theorem j13360 (r : Rules) (d : Data r) : r.good 257018 269185 84053 180512 556202 :=
  r.join (j13355 r d) (j13359 r d) 257018 269185 (by decide +kernel)
theorem j13361 (r : Rules) (d : Data r) : r.good 259467 264280 4073 180512 1015252 :=
  r.join (j13348 r d) (j13360 r d) 259467 264280 (by decide +kernel)
theorem j13362 (r : Rules) (d : Data r) : r.good 256033 499341 249671 256034 36757 :=
  r.join (g22016_22272_1_1 r d) (g22272_22528_1_1 r d) 256033 499341 (by decide +kernel)
theorem j13363 (r : Rules) (d : Data r) : r.good 256033 486973 243487 256034 73439 :=
  r.join (j13269 r d) (j13362 r d) 256033 486973 (by decide +kernel)
theorem j13364 (r : Rules) (d : Data r) : r.good 256033 460957 230479 256034 146570 :=
  r.join (j13171 r d) (j13363 r d) 256033 460957 (by decide +kernel)
theorem j13365 (r : Rules) (d : Data r) : r.good 259801 512097 256049 259802 21139 :=
  r.join (g22528_22784_1_1 r d) (g22784_22822_1_1 r d) 259801 512097 (by decide +kernel)
theorem j13366 (r : Rules) (d : Data r) : r.good 259801 460957 230479 259802 167709 :=
  r.join (j13364 r d) (j13365 r d) 259801 460957 (by decide +kernel)
theorem j13367 (r : Rules) (d : Data r) : r.good 259801 361065 180533 259802 456806 :=
  r.join (j13036 r d) (j13366 r d) 259801 361065 (by decide +kernel)
theorem j13368 (r : Rules) (d : Data r) : r.good 259801 264280 4073 259802 1472058 :=
  r.join (j13361 r d) (j13367 r d) 259801 264280 (by decide +kernel)
theorem block341 (r : Rules) (d : Data r) : r.cover 259808 263707 :=
  r.finish (j13368 r d) 259808 263707 59 (by decide +kernel)
theorem j13369 (r : Rules) (d : Data r) : r.good 262198 268254 4127 4328 1155 :=
  r.join (g565_578_62_64 r d) (g578_590_60_63 r d) 262198 268254 (by decide +kernel)
theorem j13370 (r : Rules) (d : Data r) : r.good 262696 268893 4337 4692 2087 :=
  r.join (g590_613_58_61 r d) (g613_633_56_59 r d) 262696 268893 (by decide +kernel)
theorem j13371 (r : Rules) (d : Data r) : r.good 262696 268254 4127 4692 3242 :=
  r.join (j13369 r d) (j13370 r d) 262696 268254 (by decide +kernel)
theorem j13372 (r : Rules) (d : Data r) : r.good 262494 267904 4703 5100 2255 :=
  r.join (g633_650_54_56 r d) (g650_680_51_54 r d) 262494 267904 (by decide +kernel)
theorem j13373 (r : Rules) (d : Data r) : r.good 263295 267887 5309 5852 3235 :=
  r.join (g702_735_47_50 r d) (g735_768_45_47 r d) 263295 267887 (by decide +kernel)
theorem j13374 (r : Rules) (d : Data r) : r.good 263295 267887 5101 5852 4271 :=
  r.join (g680_702_49_52 r d) (j13373 r d) 263295 267887 (by decide +kernel)
theorem j13375 (r : Rules) (d : Data r) : r.good 263295 267887 4703 5852 6526 :=
  r.join (j13372 r d) (j13374 r d) 263295 267887 (by decide +kernel)
theorem j13376 (r : Rules) (d : Data r) : r.good 263295 267887 4127 5852 9768 :=
  r.join (j13371 r d) (j13375 r d) 263295 267887 (by decide +kernel)
theorem j13377 (r : Rules) (d : Data r) : r.good 260801 269421 5857 6362 3018 :=
  r.join (g768_800_42_45 r d) (g800_828_41_43 r d) 260801 269421 (by decide +kernel)
theorem j13378 (r : Rules) (d : Data r) : r.good 258149 271378 6367 6978 3404 :=
  r.join (g828_853_39_42 r d) (g853_896_37_40 r d) 258149 271378 (by decide +kernel)
theorem j13379 (r : Rules) (d : Data r) : r.good 260801 269421 5857 6978 6422 :=
  r.join (j13377 r d) (j13378 r d) 260801 269421 (by decide +kernel)
theorem j13380 (r : Rules) (d : Data r) : r.good 261766 269604 7297 8168 4906 :=
  r.join (g928_976_34_36 r d) (g976_1024_32_34 r d) 261766 269604 (by decide +kernel)
theorem j13381 (r : Rules) (d : Data r) : r.good 262188 269604 6983 8168 6544 :=
  r.join (g896_928_36_38 r d) (j13380 r d) 262188 269604 (by decide +kernel)
theorem j13382 (r : Rules) (d : Data r) : r.good 262188 269421 5857 8168 12966 :=
  r.join (j13379 r d) (j13381 r d) 262188 269421 (by decide +kernel)
theorem j13383 (r : Rules) (d : Data r) : r.good 263295 267887 4127 8168 22734 :=
  r.join (j13376 r d) (j13382 r d) 263295 267887 (by decide +kernel)
theorem j13384 (r : Rules) (d : Data r) : r.good 261575 269163 8741 10464 9998 :=
  r.join (g1088_1184_27_30 r d) (g1184_1280_25_27 r d) 261575 269163 (by decide +kernel)
theorem j13385 (r : Rules) (d : Data r) : r.good 262110 269163 8171 10464 13337 :=
  r.join (g1024_1088_30_32 r d) (j13384 r d) 262110 269163 (by decide +kernel)
theorem j13386 (r : Rules) (d : Data r) : r.good 262110 269163 8171 12912 27065 :=
  r.join (j13385 r d) (j13338 r d) 262110 269163 (by decide +kernel)
theorem j13387 (r : Rules) (d : Data r) : r.good 260933 271256 12917 17882 28413 :=
  r.join (g1536_1792_17_20 r d) (g1792_2048_14_17 r d) 260933 271256 (by decide +kernel)
theorem j13388 (r : Rules) (d : Data r) : r.good 262110 269163 8171 17882 55478 :=
  r.join (j13386 r d) (j13387 r d) 262110 269163 (by decide +kernel)
theorem j13389 (r : Rules) (d : Data r) : r.good 263295 267887 4127 17882 78212 :=
  r.join (j13383 r d) (j13388 r d) 263295 267887 (by decide +kernel)
theorem j13390 (r : Rules) (d : Data r) : r.good 252571 268364 17891 22962 29314 :=
  r.join (g2048_2304_12_14 r d) (g2304_2560_11_13 r d) 252571 268364 (by decide +kernel)
theorem j13391 (r : Rules) (d : Data r) : r.good 255830 268364 17891 28184 59293 :=
  r.join (j13390 r d) (j13299 r d) 255830 268364 (by decide +kernel)
theorem j13392 (r : Rules) (d : Data r) : r.good 255830 267943 17891 38892 120838 :=
  r.join (j13391 r d) (j13302 r d) 255830 267943 (by decide +kernel)
theorem j13393 (r : Rules) (d : Data r) : r.good 263295 267887 4127 38892 199050 :=
  r.join (j13389 r d) (j13392 r d) 263295 267887 (by decide +kernel)
theorem j13394 (r : Rules) (d : Data r) : r.good 249355 282893 44279 49872 31790 :=
  r.join (g4608_4864_5_6 r d) (g4864_5120_5_5 r d) 249355 282893 (by decide +kernel)
theorem j13395 (r : Rules) (d : Data r) : r.good 249702 272320 38903 49872 63211 :=
  r.join (j13251 r d) (j13394 r d) 249702 272320 (by decide +kernel)
theorem j13396 (r : Rules) (d : Data r) : r.good 263365 299261 49877 55502 32120 :=
  r.join (g5120_5376_5_5 r d) (g5376_5632_4_5 r d) 263365 299261 (by decide +kernel)
theorem j13397 (r : Rules) (d : Data r) : r.good 263365 277554 49877 60962 64535 :=
  r.join (j13396 r d) (j13156 r d) 263365 277554 (by decide +kernel)
theorem j13398 (r : Rules) (d : Data r) : r.good 263365 272320 38903 60962 127746 :=
  r.join (j13395 r d) (j13397 r d) 263365 272320 (by decide +kernel)
theorem j13399 (r : Rules) (d : Data r) : r.good 217407 278955 66809 72470 32946 :=
  r.join (g6656_6912_3_4 r d) (g6912_7168_3_3 r d) 217407 278955 (by decide +kernel)
theorem j13400 (r : Rules) (d : Data r) : r.good 255292 278955 61001 72470 65638 :=
  r.join (j13305 r d) (j13399 r d) 255292 278955 (by decide +kernel)
theorem j13401 (r : Rules) (d : Data r) : r.good 255292 278955 61001 84048 132214 :=
  r.join (j13400 r d) (j13308 r d) 255292 278955 (by decide +kernel)
theorem j13402 (r : Rules) (d : Data r) : r.good 263365 272320 38903 84048 259960 :=
  r.join (j13398 r d) (j13401 r d) 263365 272320 (by decide +kernel)
theorem j13403 (r : Rules) (d : Data r) : r.good 263365 267887 4127 84048 459010 :=
  r.join (j13393 r d) (j13402 r d) 263365 267887 (by decide +kernel)
theorem j13404 (r : Rules) (d : Data r) : r.good 260943 336211 84053 89910 33603 :=
  r.join (g8192_8448_3_3 r d) (g8448_8704_2_3 r d) 260943 336211 (by decide +kernel)
theorem j13405 (r : Rules) (d : Data r) : r.good 260943 269750 84053 95618 67397 :=
  r.join (j13404 r d) (j12538 r d) 260943 269750 (by decide +kernel)
theorem j13406 (r : Rules) (d : Data r) : r.good 260943 269750 84053 107610 135519 :=
  r.join (j13405 r d) (j12830 r d) 260943 269750 (by decide +kernel)
theorem j13407 (r : Rules) (d : Data r) : r.good 263086 376526 125509 131544 34756 :=
  r.join (g11776_12032_2_2 r d) (g12032_12288_2_2 r d) 263086 376526 (by decide +kernel)
theorem j13408 (r : Rules) (d : Data r) : r.good 263086 358958 119653 131544 69372 :=
  r.join (j13263 r d) (j13407 r d) 263086 358958 (by decide +kernel)
theorem j13409 (r : Rules) (d : Data r) : r.good 263086 322862 107621 131544 138152 :=
  r.join (j13116 r d) (j13408 r d) 263086 322862 (by decide +kernel)
theorem j13410 (r : Rules) (d : Data r) : r.good 263086 269750 84053 131544 273671 :=
  r.join (j13406 r d) (j13409 r d) 263086 269750 (by decide +kernel)
theorem j13411 (r : Rules) (d : Data r) : r.good 263086 269185 84053 180512 556202 :=
  r.join (j13410 r d) (j13359 r d) 263086 269185 (by decide +kernel)
theorem j13412 (r : Rules) (d : Data r) : r.good 263365 267887 4127 180512 1015212 :=
  r.join (j13403 r d) (j13411 r d) 263365 267887 (by decide +kernel)
theorem j13413 (r : Rules) (d : Data r) : r.good 262649 512097 256049 262650 36831 :=
  r.join (g22528_22784_1_1 r d) (g22784_23040_1_1 r d) 262649 512097 (by decide +kernel)
theorem j13414 (r : Rules) (d : Data r) : r.good 263677 512097 256049 263678 42880 :=
  r.join (j13413 r d) (g23040_23124_1_1 r d) 263677 512097 (by decide +kernel)
theorem j13415 (r : Rules) (d : Data r) : r.good 263677 460957 230479 263678 189450 :=
  r.join (j13364 r d) (j13414 r d) 263677 460957 (by decide +kernel)
theorem j13416 (r : Rules) (d : Data r) : r.good 263677 361065 180533 263678 478547 :=
  r.join (j13036 r d) (j13415 r d) 263677 361065 (by decide +kernel)
theorem j13417 (r : Rules) (d : Data r) : r.good 263677 267887 4127 263678 1493759 :=
  r.join (j13412 r d) (j13416 r d) 263677 267887 (by decide +kernel)
theorem block342 (r : Rules) (d : Data r) : r.cover 263708 267607 :=
  r.finish (j13417 r d) 263708 267607 59 (by decide +kernel)
theorem j13418 (r : Rules) (d : Data r) : r.good 8167 273064 4201 8168 18942 :=
  r.join (g573_768_1_64 r d) (g768_1024_1_64 r d) 8167 273064 (by decide +kernel)
theorem j13419 (r : Rules) (d : Data r) : r.good 12911 531114 8171 12912 24728 :=
  r.join (g1024_1280_1_64 r d) (g1280_1536_1_64 r d) 12911 531114 (by decide +kernel)
theorem j13420 (r : Rules) (d : Data r) : r.good 17881 839604 12917 17882 26468 :=
  r.join (g1536_1792_1_64 r d) (g1792_2048_1_64 r d) 17881 839604 (by decide +kernel)
theorem j13421 (r : Rules) (d : Data r) : r.good 17881 531114 8171 17882 51196 :=
  r.join (j13419 r d) (j13420 r d) 17881 531114 (by decide +kernel)
theorem j13422 (r : Rules) (d : Data r) : r.good 17881 273064 4201 17882 70138 :=
  r.join (j13418 r d) (j13421 r d) 17881 273064 (by decide +kernel)
theorem j13423 (r : Rules) (d : Data r) : r.good 22961 1162914 17891 22962 27943 :=
  r.join (g2048_2304_1_64 r d) (g2304_2560_1_64 r d) 22961 1162914 (by decide +kernel)
theorem j13424 (r : Rules) (d : Data r) : r.good 28183 1492594 22963 28184 28573 :=
  r.join (g2560_2816_1_64 r d) (g2816_3072_1_64 r d) 28183 1492594 (by decide +kernel)
theorem j13425 (r : Rules) (d : Data r) : r.good 28183 1162914 17891 28184 56516 :=
  r.join (j13423 r d) (j13424 r d) 28183 1162914 (by decide +kernel)
theorem j13426 (r : Rules) (d : Data r) : r.good 33487 1833064 28201 33488 29704 :=
  r.join (g3072_3328_1_64 r d) (g3328_3584_1_64 r d) 33487 1833064 (by decide +kernel)
theorem j13427 (r : Rules) (d : Data r) : r.good 38891 2177044 33493 38892 30100 :=
  r.join (g3584_3840_1_64 r d) (g3840_4096_1_64 r d) 38891 2177044 (by decide +kernel)
theorem j13428 (r : Rules) (d : Data r) : r.good 38891 1833064 28201 38892 59804 :=
  r.join (j13426 r d) (j13427 r d) 38891 1833064 (by decide +kernel)
theorem j13429 (r : Rules) (d : Data r) : r.good 38891 1162914 17891 38892 116320 :=
  r.join (j13425 r d) (j13428 r d) 38891 1162914 (by decide +kernel)
theorem j13430 (r : Rules) (d : Data r) : r.good 38891 273064 4201 38892 186458 :=
  r.join (j13422 r d) (j13429 r d) 38891 273064 (by decide +kernel)
theorem j13431 (r : Rules) (d : Data r) : r.good 44273 2528694 38903 44274 30992 :=
  r.join (g4096_4352_1_64 r d) (g4352_4608_1_64 r d) 44273 2528694 (by decide +kernel)
theorem j13432 (r : Rules) (d : Data r) : r.good 49871 2878134 44279 49872 31108 :=
  r.join (g4608_4864_1_64 r d) (g4864_5120_1_64 r d) 49871 2878134 (by decide +kernel)
theorem j13433 (r : Rules) (d : Data r) : r.good 49871 2528694 38903 49872 62100 :=
  r.join (j13431 r d) (j13432 r d) 49871 2528694 (by decide +kernel)
theorem j13434 (r : Rules) (d : Data r) : r.good 55501 3242004 49877 55502 31617 :=
  r.join (g5120_5376_1_64 r d) (g5376_5632_1_64 r d) 55501 3242004 (by decide +kernel)
theorem j13435 (r : Rules) (d : Data r) : r.good 60961 3608214 55511 60962 31845 :=
  r.join (g5632_5888_1_64 r d) (g5888_6144_1_64 r d) 60961 3608214 (by decide +kernel)
theorem j13436 (r : Rules) (d : Data r) : r.good 60961 3242004 49877 60962 63462 :=
  r.join (j13434 r d) (j13435 r d) 60961 3242004 (by decide +kernel)
theorem j13437 (r : Rules) (d : Data r) : r.good 60961 2528694 38903 60962 125562 :=
  r.join (j13433 r d) (j13436 r d) 60961 2528694 (by decide +kernel)
theorem j13438 (r : Rules) (d : Data r) : r.good 66797 3965064 61001 66798 31926 :=
  r.join (g6144_6400_1_64 r d) (g6400_6656_1_62 r d) 66797 3965064 (by decide +kernel)
theorem j13439 (r : Rules) (d : Data r) : r.good 72469 4008539 66809 72470 32624 :=
  r.join (g6656_6912_1_59 r d) (g6912_7168_1_57 r d) 72469 4008539 (by decide +kernel)
theorem j13440 (r : Rules) (d : Data r) : r.good 72469 3965064 61001 72470 64550 :=
  r.join (j13438 r d) (j13439 r d) 72469 3965064 (by decide +kernel)
theorem j13441 (r : Rules) (d : Data r) : r.good 78203 4058935 72481 78204 33050 :=
  r.join (g7168_7424_1_55 r d) (g7424_7680_1_53 r d) 78203 4058935 (by decide +kernel)
theorem j13442 (r : Rules) (d : Data r) : r.good 84047 4054149 78229 84048 33071 :=
  r.join (g7680_7936_1_51 r d) (g7936_8192_1_49 r d) 84047 4054149 (by decide +kernel)
theorem j13443 (r : Rules) (d : Data r) : r.good 84047 4054149 72481 84048 66121 :=
  r.join (j13441 r d) (j13442 r d) 84047 4054149 (by decide +kernel)
theorem j13444 (r : Rules) (d : Data r) : r.good 84047 3965064 61001 84048 130671 :=
  r.join (j13440 r d) (j13443 r d) 84047 3965064 (by decide +kernel)
theorem j13445 (r : Rules) (d : Data r) : r.good 84047 2528694 38903 84048 256233 :=
  r.join (j13437 r d) (j13444 r d) 84047 2528694 (by decide +kernel)
theorem j13446 (r : Rules) (d : Data r) : r.good 84047 273064 4201 84048 442691 :=
  r.join (j13430 r d) (j13445 r d) 84047 273064 (by decide +kernel)
theorem j13447 (r : Rules) (d : Data r) : r.good 89909 4001677 84053 89910 33275 :=
  r.join (g8192_8448_1_47 r d) (g8448_8704_1_45 r d) 89909 4001677 (by decide +kernel)
theorem j13448 (r : Rules) (d : Data r) : r.good 95617 4046264 89917 95618 33397 :=
  r.join (g8704_8960_1_44 r d) (g8960_9216_1_43 r d) 95617 4046264 (by decide +kernel)
theorem j13449 (r : Rules) (d : Data r) : r.good 95617 4001677 84053 95618 66672 :=
  r.join (j13447 r d) (j13448 r d) 95617 4001677 (by decide +kernel)
theorem j13450 (r : Rules) (d : Data r) : r.good 101581 4016081 95621 101582 33975 :=
  r.join (g9216_9472_1_41 r d) (g9472_9728_1_40 r d) 101581 4016081 (by decide +kernel)
theorem j13451 (r : Rules) (d : Data r) : r.good 107609 4063959 101599 107610 34081 :=
  r.join (g9728_9984_1_39 r d) (g9984_10240_1_38 r d) 107609 4063959 (by decide +kernel)
theorem j13452 (r : Rules) (d : Data r) : r.good 107609 4016081 95621 107610 68056 :=
  r.join (j13450 r d) (j13451 r d) 107609 4016081 (by decide +kernel)
theorem j13453 (r : Rules) (d : Data r) : r.good 107609 4001677 84053 107610 134728 :=
  r.join (j13449 r d) (j13452 r d) 107609 4001677 (by decide +kernel)
theorem j13454 (r : Rules) (d : Data r) : r.good 113537 4089597 107621 113538 34245 :=
  r.join (g10240_10496_1_37 r d) (g10496_10752_1_36 r d) 113537 4089597 (by decide +kernel)
theorem j13455 (r : Rules) (d : Data r) : r.good 119633 4079214 113539 119634 34468 :=
  r.join (g10752_11008_1_35 r d) (g11008_11264_1_34 r d) 119633 4079214 (by decide +kernel)
theorem j13456 (r : Rules) (d : Data r) : r.good 119633 4079214 107621 119634 68713 :=
  r.join (j13454 r d) (j13455 r d) 119633 4079214 (by decide +kernel)
theorem j13457 (r : Rules) (d : Data r) : r.good 125507 4042400 119653 125508 34413 :=
  r.join (g11264_11520_1_33 r d) (g11520_11776_1_32 r d) 125507 4042400 (by decide +kernel)
end PiIntegral.Bulk

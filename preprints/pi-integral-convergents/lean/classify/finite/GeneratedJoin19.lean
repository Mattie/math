module

public import classify.finite.GeneratedJoin18

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j11112 (r : Rules) (d : Data r) : r.good 103801 168105 84053 103802 113690 :=
  r.join (j10960 r d) (j11111 r d) 103801 168105 (by decide +kernel)
theorem j11113 (r : Rules) (d : Data r) : r.good 103801 105754 1627 103802 586844 :=
  r.join (j11110 r d) (j11112 r d) 103801 105754 (by decide +kernel)
theorem block289 (r : Rules) (d : Data r) : r.cover 103804 105753 :=
  r.finish (j11113 r d) 103804 105753 55 (by decide +kernel)
theorem j11114 (r : Rules) (d : Data r) : r.good 105279 108422 1721 1848 603 :=
  r.join (g266_274_59_62 r d) (g274_282_57_60 r d) 105279 108422 (by decide +kernel)
theorem j11115 (r : Rules) (d : Data r) : r.good 105279 107704 1657 1848 945 :=
  r.join (g258_266_61_64 r d) (j11114 r d) 105279 107704 (by decide +kernel)
theorem j11116 (r : Rules) (d : Data r) : r.good 105519 108698 1907 2070 876 :=
  r.join (g290_297_53_56 r d) (g297_311_51_54 r d) 105519 108698 (by decide +kernel)
theorem j11117 (r : Rules) (d : Data r) : r.good 105519 107937 1861 2070 1223 :=
  r.join (g282_290_55_57 r d) (j11116 r d) 105519 107937 (by decide +kernel)
theorem j11118 (r : Rules) (d : Data r) : r.good 105519 107704 1657 2070 2168 :=
  r.join (j11115 r d) (j11117 r d) 105519 107704 (by decide +kernel)
theorem j11119 (r : Rules) (d : Data r) : r.good 105497 108049 2081 2270 1063 :=
  r.join (g311_324_49_51 r d) (g324_336_46_49 r d) 105497 108049 (by decide +kernel)
theorem j11120 (r : Rules) (d : Data r) : r.good 103931 108145 2351 2522 943 :=
  r.join (g347_358_43_45 r d) (g358_368_41_44 r d) 103931 108145 (by decide +kernel)
theorem j11121 (r : Rules) (d : Data r) : r.good 105615 108145 2273 2522 1389 :=
  r.join (g336_347_45_47 r d) (j11120 r d) 105615 108145 (by decide +kernel)
theorem j11122 (r : Rules) (d : Data r) : r.good 105615 108049 2081 2522 2452 :=
  r.join (j11119 r d) (j11121 r d) 105615 108049 (by decide +kernel)
theorem j11123 (r : Rules) (d : Data r) : r.good 105615 107704 1657 2522 4620 :=
  r.join (j11118 r d) (j11122 r d) 105615 107704 (by decide +kernel)
theorem j11124 (r : Rules) (d : Data r) : r.good 105146 108302 2677 3002 1971 :=
  r.join (g386_402_38_40 r d) (g402_430_35_38 r d) 105146 108302 (by decide +kernel)
theorem j11125 (r : Rules) (d : Data r) : r.good 105146 108302 2531 3002 2787 :=
  r.join (g368_386_39_42 r d) (j11124 r d) 105146 108302 (by decide +kernel)
theorem j11126 (r : Rules) (d : Data r) : r.good 103710 108901 3203 3674 2818 :=
  r.join (g451_482_30_33 r d) (g482_512_28_31 r d) 103710 108901 (by decide +kernel)
theorem j11127 (r : Rules) (d : Data r) : r.good 105303 108395 3011 3674 3792 :=
  r.join (g430_451_33_35 r d) (j11126 r d) 105303 108395 (by decide +kernel)
theorem j11128 (r : Rules) (d : Data r) : r.good 105303 108302 2531 3674 6579 :=
  r.join (j11125 r d) (j11127 r d) 105303 108302 (by decide +kernel)
theorem j11129 (r : Rules) (d : Data r) : r.good 105615 107704 1657 3674 11199 :=
  r.join (j11123 r d) (j11128 r d) 105615 107704 (by decide +kernel)
theorem j11130 (r : Rules) (d : Data r) : r.good 103975 110067 3677 4160 2817 :=
  r.join (g512_544_26_29 r d) (g544_572_25_27 r d) 103975 110067 (by decide +kernel)
theorem j11131 (r : Rules) (d : Data r) : r.good 105731 108601 3677 4598 5188 :=
  r.join (j11130 r d) (g572_621_23_25 r d) 105731 108601 (by decide +kernel)
theorem j11132 (r : Rules) (d : Data r) : r.good 105318 109976 4603 5852 7261 :=
  r.join (g621_695_20_23 r d) (g695_768_18_20 r d) 105318 109976 (by decide +kernel)
theorem j11133 (r : Rules) (d : Data r) : r.good 105731 108601 3677 5852 12449 :=
  r.join (j11131 r d) (j11132 r d) 105731 108601 (by decide +kernel)
theorem j11134 (r : Rules) (d : Data r) : r.good 104655 111282 5857 8168 12917 :=
  r.join (g768_896_15_18 r d) (g896_1024_12_15 r d) 104655 111282 (by decide +kernel)
theorem j11135 (r : Rules) (d : Data r) : r.good 105731 108601 3677 8168 25366 :=
  r.join (j11133 r d) (j11134 r d) 105731 108601 (by decide +kernel)
theorem j11136 (r : Rules) (d : Data r) : r.good 105731 107704 1657 8168 36565 :=
  r.join (j11129 r d) (j11135 r d) 105731 107704 (by decide +kernel)
theorem j11137 (r : Rules) (d : Data r) : r.good 104630 114393 8171 12912 27229 :=
  r.join (g1024_1280_10_13 r d) (g1280_1536_8_10 r d) 104630 114393 (by decide +kernel)
theorem j11138 (r : Rules) (d : Data r) : r.good 92094 116252 12917 17882 28469 :=
  r.join (g1536_1792_6_8 r d) (g1792_2048_5_7 r d) 92094 116252 (by decide +kernel)
theorem j11139 (r : Rules) (d : Data r) : r.good 104630 114393 8171 17882 55698 :=
  r.join (j11137 r d) (j11138 r d) 104630 114393 (by decide +kernel)
theorem j11140 (r : Rules) (d : Data r) : r.good 105731 107704 1657 17882 92263 :=
  r.join (j11136 r d) (j11139 r d) 105731 107704 (by decide +kernel)
theorem j11141 (r : Rules) (d : Data r) : r.good 101995 122441 17891 22962 29314 :=
  r.join (g2048_2304_5_6 r d) (g2304_2560_4_5 r d) 101995 122441 (by decide +kernel)
theorem j11142 (r : Rules) (d : Data r) : r.good 102332 114814 17891 28184 59293 :=
  r.join (j11141 r d) (j11102 r d) 102332 114814 (by decide +kernel)
theorem j11143 (r : Rules) (d : Data r) : r.good 102332 108572 17891 38892 120838 :=
  r.join (j11142 r d) (j11066 r d) 102332 108572 (by decide +kernel)
theorem j11144 (r : Rules) (d : Data r) : r.good 105731 107704 1657 38892 213101 :=
  r.join (j11140 r d) (j11143 r d) 105731 107704 (by decide +kernel)
theorem j11145 (r : Rules) (d : Data r) : r.good 105346 149630 49877 55502 32120 :=
  r.join (g5120_5376_2_2 r d) (g5376_5632_1_2 r d) 105346 149630 (by decide +kernel)
theorem j11146 (r : Rules) (d : Data r) : r.good 105346 111021 49877 60962 64535 :=
  r.join (j11145 r d) (j9974 r d) 105346 111021 (by decide +kernel)
theorem j11147 (r : Rules) (d : Data r) : r.good 105346 111021 38903 60962 127746 :=
  r.join (j11027 r d) (j11146 r d) 105346 111021 (by decide +kernel)
theorem j11148 (r : Rules) (d : Data r) : r.good 105346 111021 38903 84048 259960 :=
  r.join (j11147 r d) (j10738 r d) 105346 111021 (by decide +kernel)
theorem j11149 (r : Rules) (d : Data r) : r.good 105731 107704 1657 84048 473061 :=
  r.join (j11144 r d) (j11148 r d) 105731 107704 (by decide +kernel)
theorem j11150 (r : Rules) (d : Data r) : r.good 105751 203197 101599 105752 23858 :=
  r.join (g9728_9984_1_1 r d) (g9984_10086_1_1 r d) 105751 203197 (by decide +kernel)
theorem j11151 (r : Rules) (d : Data r) : r.good 105751 191241 95621 105752 57833 :=
  r.join (j11070 r d) (j11150 r d) 105751 191241 (by decide +kernel)
theorem j11152 (r : Rules) (d : Data r) : r.good 105751 168105 84053 105752 125230 :=
  r.join (j10960 r d) (j11151 r d) 105751 168105 (by decide +kernel)
theorem j11153 (r : Rules) (d : Data r) : r.good 105751 107704 1657 105752 598291 :=
  r.join (j11149 r d) (j11152 r d) 105751 107704 (by decide +kernel)
theorem block290 (r : Rules) (d : Data r) : r.cover 105754 107703 :=
  r.finish (j11153 r d) 105754 107703 55 (by decide +kernel)
theorem j11154 (r : Rules) (d : Data r) : r.good 106761 110060 1747 1874 605 :=
  r.join (g270_278_59_62 r d) (g278_286_57_60 r d) 106761 110060 (by decide +kernel)
theorem j11155 (r : Rules) (d : Data r) : r.good 106761 110044 1693 1874 948 :=
  r.join (g262_270_61_64 r d) (j11154 r d) 106761 110044 (by decide +kernel)
theorem j11156 (r : Rules) (d : Data r) : r.good 106539 109944 1949 2090 921 :=
  r.join (g294_301_53_56 r d) (g301_315_51_54 r d) 106539 109944 (by decide +kernel)
theorem j11157 (r : Rules) (d : Data r) : r.good 106539 109944 1877 2090 1269 :=
  r.join (g286_294_55_58 r d) (j11156 r d) 106539 109944 (by decide +kernel)
theorem j11158 (r : Rules) (d : Data r) : r.good 106761 109944 1693 2090 2217 :=
  r.join (j11155 r d) (j11157 r d) 106761 109944 (by decide +kernel)
theorem j11159 (r : Rules) (d : Data r) : r.good 107050 111246 2099 2208 530 :=
  r.join (g315_322_50_52 r d) (g322_328_48_51 r d) 107050 111246 (by decide +kernel)
theorem j11160 (r : Rules) (d : Data r) : r.good 107668 110255 2297 2550 1393 :=
  r.join (g340_362_44_47 r d) (g362_372_42_44 r d) 107668 110255 (by decide +kernel)
theorem j11161 (r : Rules) (d : Data r) : r.good 107668 110255 2213 2550 1927 :=
  r.join (g328_340_46_49 r d) (j11160 r d) 107668 110255 (by decide +kernel)
theorem j11162 (r : Rules) (d : Data r) : r.good 107668 110255 2099 2550 2457 :=
  r.join (j11159 r d) (j11161 r d) 107668 110255 (by decide +kernel)
theorem j11163 (r : Rules) (d : Data r) : r.good 107668 109944 1693 2550 4674 :=
  r.join (j11158 r d) (j11162 r d) 107668 109944 (by decide +kernel)
theorem j11164 (r : Rules) (d : Data r) : r.good 107633 110412 2693 2910 1326 :=
  r.join (g390_406_38_40 r d) (g406_420_37_39 r d) 107633 110412 (by decide +kernel)
theorem j11165 (r : Rules) (d : Data r) : r.good 107633 109692 2551 2910 2144 :=
  r.join (g372_390_40_42 r d) (j11164 r d) 107633 109692 (by decide +kernel)
theorem j11166 (r : Rules) (d : Data r) : r.good 106517 111967 3299 3674 2352 :=
  r.join (g461_487_30_33 r d) (g487_512_29_31 r d) 106517 111967 (by decide +kernel)
theorem j11167 (r : Rules) (d : Data r) : r.good 106517 111967 3121 3674 3190 :=
  r.join (g443_461_32_35 r d) (j11166 r d) 106517 111967 (by decide +kernel)
theorem j11168 (r : Rules) (d : Data r) : r.good 106517 110845 2917 3674 4253 :=
  r.join (g420_443_34_37 r d) (j11167 r d) 106517 110845 (by decide +kernel)
theorem j11169 (r : Rules) (d : Data r) : r.good 107633 109692 2551 3674 6397 :=
  r.join (j11165 r d) (j11168 r d) 107633 109692 (by decide +kernel)
theorem j11170 (r : Rules) (d : Data r) : r.good 107668 109692 1693 3674 11071 :=
  r.join (j11163 r d) (j11169 r d) 107668 109692 (by decide +kernel)
theorem j11171 (r : Rules) (d : Data r) : r.good 106104 110067 3677 4422 4168 :=
  r.join (g512_544_27_29 r d) (g544_600_24_27 r d) 106104 110067 (by decide +kernel)
theorem j11172 (r : Rules) (d : Data r) : r.good 107499 110574 4423 5852 8281 :=
  r.join (g600_684_21_24 r d) (g684_768_18_21 r d) 107499 110574 (by decide +kernel)
theorem j11173 (r : Rules) (d : Data r) : r.good 107499 110067 3677 5852 12449 :=
  r.join (j11171 r d) (j11172 r d) 107499 110067 (by decide +kernel)
theorem j11174 (r : Rules) (d : Data r) : r.good 106171 111282 5857 8168 12917 :=
  r.join (g768_896_15_18 r d) (g896_1024_13_15 r d) 106171 111282 (by decide +kernel)
theorem j11175 (r : Rules) (d : Data r) : r.good 107499 110067 3677 8168 25366 :=
  r.join (j11173 r d) (j11174 r d) 107499 110067 (by decide +kernel)
theorem j11176 (r : Rules) (d : Data r) : r.good 107668 109692 1693 8168 36437 :=
  r.join (j11170 r d) (j11175 r d) 107668 109692 (by decide +kernel)
theorem j11177 (r : Rules) (d : Data r) : r.good 107443 116252 12917 17882 28469 :=
  r.join (g1536_1792_7_8 r d) (g1792_2048_6_7 r d) 107443 116252 (by decide +kernel)
theorem j11178 (r : Rules) (d : Data r) : r.good 107443 114393 8171 17882 55698 :=
  r.join (j11137 r d) (j11177 r d) 107443 114393 (by decide +kernel)
theorem j11179 (r : Rules) (d : Data r) : r.good 107668 109692 1693 17882 92135 :=
  r.join (j11176 r d) (j11178 r d) 107668 109692 (by decide +kernel)
theorem j11180 (r : Rules) (d : Data r) : r.good 77782 133971 33493 38892 31007 :=
  r.join (g3584_3840_2_3 r d) (g3840_4096_2_3 r d) 77782 133971 (by decide +kernel)
theorem j11181 (r : Rules) (d : Data r) : r.good 100461 112803 28201 38892 61545 :=
  r.join (j11065 r d) (j11180 r d) 100461 112803 (by decide +kernel)
theorem j11182 (r : Rules) (d : Data r) : r.good 102332 112803 17891 38892 120838 :=
  r.join (j11142 r d) (j11181 r d) 102332 112803 (by decide +kernel)
theorem j11183 (r : Rules) (d : Data r) : r.good 107668 109692 1693 38892 212973 :=
  r.join (j11179 r d) (j11182 r d) 107668 109692 (by decide +kernel)
theorem j11184 (r : Rules) (d : Data r) : r.good 107668 109692 1693 84048 472933 :=
  r.join (j11183 r d) (j11148 r d) 107668 109692 (by decide +kernel)
theorem j11185 (r : Rules) (d : Data r) : r.good 107609 203197 101599 107610 34147 :=
  r.join (g9728_9984_1_1 r d) (g9984_10240_1_1 r d) 107609 203197 (by decide +kernel)
theorem j11186 (r : Rules) (d : Data r) : r.good 107609 191241 95621 107610 68122 :=
  r.join (j11070 r d) (j11185 r d) 107609 191241 (by decide +kernel)
theorem j11187 (r : Rules) (d : Data r) : r.good 107609 168105 84053 107610 135519 :=
  r.join (j10960 r d) (j11186 r d) 107609 168105 (by decide +kernel)
theorem j11188 (r : Rules) (d : Data r) : r.good 107699 168105 84053 107700 135987 :=
  r.join (j11187 r d) (g10240_10247_1_1 r d) 107699 168105 (by decide +kernel)
theorem j11189 (r : Rules) (d : Data r) : r.good 107699 109692 1693 107700 608920 :=
  r.join (j11184 r d) (j11188 r d) 107699 109692 (by decide +kernel)
theorem block291 (r : Rules) (d : Data r) : r.cover 107704 109653 :=
  r.finish (j11189 r d) 107704 109653 55 (by decide +kernel)
theorem j11190 (r : Rules) (d : Data r) : r.good 108973 111864 1721 1848 690 :=
  r.join (g266_274_61_64 r d) (g274_282_59_62 r d) 108973 111864 (by decide +kernel)
theorem j11191 (r : Rules) (d : Data r) : r.good 108515 111659 1861 1974 652 :=
  r.join (g282_290_57_59 r d) (g290_297_55_58 r d) 108515 111659 (by decide +kernel)
theorem j11192 (r : Rules) (d : Data r) : r.good 108594 112802 1979 2070 613 :=
  r.join (g297_304_54_56 r d) (g304_311_52_55 r d) 108594 112802 (by decide +kernel)
theorem j11193 (r : Rules) (d : Data r) : r.good 108594 111659 1861 2070 1265 :=
  r.join (j11191 r d) (j11192 r d) 108594 111659 (by decide +kernel)
theorem j11194 (r : Rules) (d : Data r) : r.good 108973 111659 1721 2070 1955 :=
  r.join (j11190 r d) (j11193 r d) 108973 111659 (by decide +kernel)
theorem j11195 (r : Rules) (d : Data r) : r.good 108912 112371 2081 2270 1019 :=
  r.join (g311_324_50_53 r d) (g324_336_48_51 r d) 108912 112371 (by decide +kernel)
theorem j11196 (r : Rules) (d : Data r) : r.good 108765 112847 2351 2522 943 :=
  r.join (g347_358_45_47 r d) (g358_368_43_46 r d) 108765 112847 (by decide +kernel)
theorem j11197 (r : Rules) (d : Data r) : r.good 108765 112847 2273 2522 1389 :=
  r.join (g336_347_46_49 r d) (j11196 r d) 108765 112847 (by decide +kernel)
theorem j11198 (r : Rules) (d : Data r) : r.good 108912 112371 2081 2522 2408 :=
  r.join (j11195 r d) (j11197 r d) 108912 112371 (by decide +kernel)
theorem j11199 (r : Rules) (d : Data r) : r.good 108973 111659 1721 2522 4363 :=
  r.join (j11194 r d) (j11198 r d) 108973 111659 (by decide +kernel)
theorem j11200 (r : Rules) (d : Data r) : r.good 109402 112433 2677 2880 1371 :=
  r.join (g386_402_39_41 r d) (g402_416_38_40 r d) 109402 112433 (by decide +kernel)
theorem j11201 (r : Rules) (d : Data r) : r.good 109511 112433 2531 2880 2187 :=
  r.join (g368_386_41_44 r d) (j11200 r d) 109511 112433 (by decide +kernel)
theorem j11202 (r : Rules) (d : Data r) : r.good 107477 113994 3257 3674 2539 :=
  r.join (g458_485_31_34 r d) (g485_512_29_32 r d) 107477 113994 (by decide +kernel)
theorem j11203 (r : Rules) (d : Data r) : r.good 107477 113994 3089 3674 3376 :=
  r.join (g440_458_33_36 r d) (j11202 r d) 107477 113994 (by decide +kernel)
theorem j11204 (r : Rules) (d : Data r) : r.good 107905 112592 2887 3674 4391 :=
  r.join (g416_440_35_38 r d) (j11203 r d) 107905 112592 (by decide +kernel)
theorem j11205 (r : Rules) (d : Data r) : r.good 109511 112433 2531 3674 6578 :=
  r.join (j11201 r d) (j11204 r d) 109511 112433 (by decide +kernel)
theorem j11206 (r : Rules) (d : Data r) : r.good 109511 111659 1721 3674 10941 :=
  r.join (j11199 r d) (j11205 r d) 109511 111659 (by decide +kernel)
theorem j11207 (r : Rules) (d : Data r) : r.good 108134 113986 3677 4160 2769 :=
  r.join (g512_544_27_30 r d) (g544_572_26_28 r d) 108134 113986 (by decide +kernel)
theorem j11208 (r : Rules) (d : Data r) : r.good 108134 112778 3677 4598 5091 :=
  r.join (j11207 r d) (g572_621_23_26 r d) 108134 112778 (by decide +kernel)
theorem j11209 (r : Rules) (d : Data r) : r.good 108260 113550 4937 5852 5454 :=
  r.join (g658_713_20_22 r d) (g713_768_18_20 r d) 108260 113550 (by decide +kernel)
theorem j11210 (r : Rules) (d : Data r) : r.good 108526 113550 4603 5852 7262 :=
  r.join (g621_658_22_24 r d) (j11209 r d) 108526 113550 (by decide +kernel)
theorem j11211 (r : Rules) (d : Data r) : r.good 108526 112778 3677 5852 12353 :=
  r.join (j11208 r d) (j11210 r d) 108526 112778 (by decide +kernel)
theorem j11212 (r : Rules) (d : Data r) : r.good 109245 115145 6397 8168 9645 :=
  r.join (g832_928_15_17 r d) (g928_1024_13_15 r d) 109245 115145 (by decide +kernel)
theorem j11213 (r : Rules) (d : Data r) : r.good 109245 115145 5857 8168 12866 :=
  r.join (g768_832_17_19 r d) (j11212 r d) 109245 115145 (by decide +kernel)
theorem j11214 (r : Rules) (d : Data r) : r.good 109245 112778 3677 8168 25219 :=
  r.join (j11211 r d) (j11213 r d) 109245 112778 (by decide +kernel)
theorem j11215 (r : Rules) (d : Data r) : r.good 109511 111659 1721 8168 36160 :=
  r.join (j11206 r d) (j11214 r d) 109511 111659 (by decide +kernel)
theorem j11216 (r : Rules) (d : Data r) : r.good 109511 111659 1721 17882 91858 :=
  r.join (j11215 r d) (j11178 r d) 109511 111659 (by decide +kernel)
theorem j11217 (r : Rules) (d : Data r) : r.good 108561 133971 33493 38892 31007 :=
  r.join (g3584_3840_3_3 r d) (g3840_4096_2_3 r d) 108561 133971 (by decide +kernel)
theorem j11218 (r : Rules) (d : Data r) : r.good 108561 112803 28201 38892 61545 :=
  r.join (j11065 r d) (j11217 r d) 108561 112803 (by decide +kernel)
theorem j11219 (r : Rules) (d : Data r) : r.good 108561 112803 17891 38892 120838 :=
  r.join (j11142 r d) (j11218 r d) 108561 112803 (by decide +kernel)
theorem j11220 (r : Rules) (d : Data r) : r.good 109511 111659 1721 38892 212696 :=
  r.join (j11216 r d) (j11219 r d) 109511 111659 (by decide +kernel)
theorem j11221 (r : Rules) (d : Data r) : r.good 60961 116337 55511 60962 32415 :=
  r.join (g5632_5888_1_2 r d) (g5888_6144_1_1 r d) 60961 116337 (by decide +kernel)
theorem j11222 (r : Rules) (d : Data r) : r.good 105346 116337 49877 60962 64535 :=
  r.join (j11145 r d) (j11221 r d) 105346 116337 (by decide +kernel)
theorem j11223 (r : Rules) (d : Data r) : r.good 105346 116337 38903 60962 127746 :=
  r.join (j11027 r d) (j11222 r d) 105346 116337 (by decide +kernel)
theorem j11224 (r : Rules) (d : Data r) : r.good 105346 116337 38903 84048 259960 :=
  r.join (j11223 r d) (j10738 r d) 105346 116337 (by decide +kernel)
theorem j11225 (r : Rules) (d : Data r) : r.good 109511 111659 1721 84048 472656 :=
  r.join (j11220 r d) (j11224 r d) 109511 111659 (by decide +kernel)
theorem j11226 (r : Rules) (d : Data r) : r.good 109639 168105 84053 109640 147764 :=
  r.join (j11187 r d) (g10240_10423_1_1 r d) 109639 168105 (by decide +kernel)
theorem j11227 (r : Rules) (d : Data r) : r.good 109639 111659 1721 109640 620420 :=
  r.join (j11225 r d) (j11226 r d) 109639 111659 (by decide +kernel)
theorem block292 (r : Rules) (d : Data r) : r.cover 109654 111603 :=
  r.finish (j11227 r d) 109654 111603 55 (by decide +kernel)
theorem j11228 (r : Rules) (d : Data r) : r.good 110507 113554 1747 1874 692 :=
  r.join (g270_278_61_64 r d) (g278_286_59_62 r d) 110507 113554 (by decide +kernel)
theorem j11229 (r : Rules) (d : Data r) : r.good 110717 113942 1949 2090 921 :=
  r.join (g294_301_55_58 r d) (g301_315_53_56 r d) 110717 113942 (by decide +kernel)
theorem j11230 (r : Rules) (d : Data r) : r.good 110717 113942 1877 2090 1269 :=
  r.join (g286_294_57_60 r d) (j11229 r d) 110717 113942 (by decide +kernel)
theorem j11231 (r : Rules) (d : Data r) : r.good 110717 113554 1747 2090 1961 :=
  r.join (j11228 r d) (j11230 r d) 110717 113554 (by decide +kernel)
theorem j11232 (r : Rules) (d : Data r) : r.good 111332 113578 2099 2252 798 :=
  r.join (g315_322_52_54 r d) (g322_334_49_52 r d) 111332 113578 (by decide +kernel)
theorem j11233 (r : Rules) (d : Data r) : r.good 111499 113598 2347 2594 1396 :=
  r.join (g346_357_46_48 r d) (g357_377_43_46 r d) 111499 113598 (by decide +kernel)
theorem j11234 (r : Rules) (d : Data r) : r.good 111499 113598 2267 2594 1842 :=
  r.join (g334_346_47_50 r d) (j11233 r d) 111499 113598 (by decide +kernel)
theorem j11235 (r : Rules) (d : Data r) : r.good 111499 113578 2099 2594 2640 :=
  r.join (j11232 r d) (j11234 r d) 111499 113578 (by decide +kernel)
theorem j11236 (r : Rules) (d : Data r) : r.good 111499 113554 1747 2594 4601 :=
  r.join (j11231 r d) (j11235 r d) 111499 113554 (by decide +kernel)
theorem j11237 (r : Rules) (d : Data r) : r.good 111226 113945 2713 2928 1236 :=
  r.join (g394_409_39_41 r d) (g409_422_38_40 r d) 111226 113945 (by decide +kernel)
theorem j11238 (r : Rules) (d : Data r) : r.good 111226 113945 2609 2928 2009 :=
  r.join (g377_394_41_43 r d) (j11237 r d) 111226 113945 (by decide +kernel)
theorem j11239 (r : Rules) (d : Data r) : r.good 110190 113867 3163 3674 3144 :=
  r.join (g445_479_32_35 r d) (g479_512_30_33 r d) 110190 113867 (by decide +kernel)
theorem j11240 (r : Rules) (d : Data r) : r.good 110190 113867 2939 3674 4161 :=
  r.join (g422_445_35_38 r d) (j11239 r d) 110190 113867 (by decide +kernel)
theorem j11241 (r : Rules) (d : Data r) : r.good 111226 113867 2609 3674 6170 :=
  r.join (j11238 r d) (j11240 r d) 111226 113867 (by decide +kernel)
theorem j11242 (r : Rules) (d : Data r) : r.good 111499 113554 1747 3674 10771 :=
  r.join (j11236 r d) (j11241 r d) 111499 113554 (by decide +kernel)
theorem j11243 (r : Rules) (d : Data r) : r.good 110525 113986 3677 4422 4167 :=
  r.join (g512_544_28_30 r d) (g544_600_25_28 r d) 110525 113986 (by decide +kernel)
theorem j11244 (r : Rules) (d : Data r) : r.good 111169 114935 4789 5852 6237 :=
  r.join (g642_705_20_23 r d) (g705_768_19_21 r d) 111169 114935 (by decide +kernel)
theorem j11245 (r : Rules) (d : Data r) : r.good 111169 114935 4423 5852 8281 :=
  r.join (g600_642_23_25 r d) (j11244 r d) 111169 114935 (by decide +kernel)
theorem j11246 (r : Rules) (d : Data r) : r.good 111169 113986 3677 5852 12448 :=
  r.join (j11243 r d) (j11245 r d) 111169 113986 (by decide +kernel)
theorem j11247 (r : Rules) (d : Data r) : r.good 111169 113986 3677 8168 25314 :=
  r.join (j11246 r d) (j11213 r d) 111169 113986 (by decide +kernel)
theorem j11248 (r : Rules) (d : Data r) : r.good 111499 113554 1747 8168 36085 :=
  r.join (j11242 r d) (j11247 r d) 111499 113554 (by decide +kernel)
theorem j11249 (r : Rules) (d : Data r) : r.good 111499 113554 1747 17882 91783 :=
  r.join (j11248 r d) (j11178 r d) 111499 113554 (by decide +kernel)
theorem j11250 (r : Rules) (d : Data r) : r.good 100461 123483 28201 33488 30538 :=
  r.join (g3072_3328_3_4 r d) (g3328_3584_3_3 r d) 100461 123483 (by decide +kernel)
theorem j11251 (r : Rules) (d : Data r) : r.good 108561 123483 28201 38892 61545 :=
  r.join (j11250 r d) (j11217 r d) 108561 123483 (by decide +kernel)
theorem j11252 (r : Rules) (d : Data r) : r.good 108561 114814 17891 38892 120838 :=
  r.join (j11142 r d) (j11251 r d) 108561 114814 (by decide +kernel)
theorem j11253 (r : Rules) (d : Data r) : r.good 111499 113554 1747 38892 212621 :=
  r.join (j11249 r d) (j11252 r d) 111499 113554 (by decide +kernel)
theorem j11254 (r : Rules) (d : Data r) : r.good 111002 149630 49877 55502 32120 :=
  r.join (g5120_5376_2_2 r d) (g5376_5632_2_2 r d) 111002 149630 (by decide +kernel)
theorem j11255 (r : Rules) (d : Data r) : r.good 111002 116337 49877 60962 64535 :=
  r.join (j11254 r d) (j11221 r d) 111002 116337 (by decide +kernel)
theorem j11256 (r : Rules) (d : Data r) : r.good 111002 116337 38903 60962 127746 :=
  r.join (j11027 r d) (j11255 r d) 111002 116337 (by decide +kernel)
theorem j11257 (r : Rules) (d : Data r) : r.good 111002 116337 38903 84048 259960 :=
  r.join (j11256 r d) (j10738 r d) 111002 116337 (by decide +kernel)
theorem j11258 (r : Rules) (d : Data r) : r.good 111499 113554 1747 84048 472581 :=
  r.join (j11253 r d) (j11257 r d) 111499 113554 (by decide +kernel)
theorem j11259 (r : Rules) (d : Data r) : r.good 111599 215241 107621 111600 22968 :=
  r.join (g10240_10496_1_1 r d) (g10496_10583_1_1 r d) 111599 215241 (by decide +kernel)
theorem j11260 (r : Rules) (d : Data r) : r.good 111599 168105 84053 111600 158487 :=
  r.join (j11187 r d) (j11259 r d) 111599 168105 (by decide +kernel)
theorem j11261 (r : Rules) (d : Data r) : r.good 111599 113554 1747 111600 631068 :=
  r.join (j11258 r d) (j11260 r d) 111599 113554 (by decide +kernel)
theorem block293 (r : Rules) (d : Data r) : r.cover 111604 113553 :=
  r.finish (j11261 r d) 111604 113553 55 (by decide +kernel)
theorem j11262 (r : Rules) (d : Data r) : r.good 113465 115960 1901 2064 919 :=
  r.join (g289_296_58_60 r d) (g296_310_55_58 r d) 113465 115960 (by decide +kernel)
theorem j11263 (r : Rules) (d : Data r) : r.good 113465 115960 1847 2064 1266 :=
  r.join (g281_289_60_62 r d) (j11262 r d) 113465 115960 (by decide +kernel)
theorem j11264 (r : Rules) (d : Data r) : r.good 113522 115504 1777 2064 1612 :=
  r.join (g273_281_62_64 r d) (j11263 r d) 113522 115504 (by decide +kernel)
theorem j11265 (r : Rules) (d : Data r) : r.good 113350 115863 2069 2268 1062 :=
  r.join (g310_323_52_55 r d) (g323_335_50_53 r d) 113350 115863 (by decide +kernel)
theorem j11266 (r : Rules) (d : Data r) : r.good 113445 116303 2351 2522 943 :=
  r.join (g347_358_46_49 r d) (g358_368_45_47 r d) 113445 116303 (by decide +kernel)
theorem j11267 (r : Rules) (d : Data r) : r.good 113445 115718 2269 2522 1434 :=
  r.join (g335_347_48_50 r d) (j11266 r d) 113445 115718 (by decide +kernel)
theorem j11268 (r : Rules) (d : Data r) : r.good 113445 115718 2069 2522 2496 :=
  r.join (j11265 r d) (j11267 r d) 113445 115718 (by decide +kernel)
theorem j11269 (r : Rules) (d : Data r) : r.good 113522 115504 1777 2522 4108 :=
  r.join (j11264 r d) (j11268 r d) 113522 115504 (by decide +kernel)
theorem j11270 (r : Rules) (d : Data r) : r.good 113447 116425 2531 2768 1546 :=
  r.join (g368_386_42_45 r d) (g386_402_41_43 r d) 113447 116425 (by decide +kernel)
theorem j11271 (r : Rules) (d : Data r) : r.good 112898 116633 2777 2972 1147 :=
  r.join (g402_416_39_41 r d) (g416_428_38_40 r d) 112898 116633 (by decide +kernel)
theorem j11272 (r : Rules) (d : Data r) : r.good 113447 116425 2531 2972 2693 :=
  r.join (j11270 r d) (j11271 r d) 113447 116425 (by decide +kernel)
theorem j11273 (r : Rules) (d : Data r) : r.good 112642 116960 2999 3314 1673 :=
  r.join (g428_449_35_38 r d) (g449_465_34_36 r d) 112642 116960 (by decide +kernel)
theorem j11274 (r : Rules) (d : Data r) : r.good 112352 116060 3319 3674 2212 :=
  r.join (g465_489_32_34 r d) (g489_512_30_32 r d) 112352 116060 (by decide +kernel)
theorem j11275 (r : Rules) (d : Data r) : r.good 112642 116060 2999 3674 3885 :=
  r.join (j11273 r d) (j11274 r d) 112642 116060 (by decide +kernel)
theorem j11276 (r : Rules) (d : Data r) : r.good 113447 116060 2531 3674 6578 :=
  r.join (j11272 r d) (j11275 r d) 113447 116060 (by decide +kernel)
theorem j11277 (r : Rules) (d : Data r) : r.good 113522 115504 1777 3674 10686 :=
  r.join (j11269 r d) (j11276 r d) 113522 115504 (by decide +kernel)
theorem j11278 (r : Rules) (d : Data r) : r.good 112293 117663 3677 4160 2768 :=
  r.join (g512_544_28_31 r d) (g544_572_27_29 r d) 112293 117663 (by decide +kernel)
theorem j11279 (r : Rules) (d : Data r) : r.good 112293 116955 3677 4598 5090 :=
  r.join (j11278 r d) (g572_621_24_27 r d) 112293 116955 (by decide +kernel)
theorem j11280 (r : Rules) (d : Data r) : r.good 111169 118487 4937 5852 5454 :=
  r.join (g658_713_20_23 r d) (g713_768_19_21 r d) 111169 118487 (by decide +kernel)
theorem j11281 (r : Rules) (d : Data r) : r.good 113459 118487 4603 5852 7262 :=
  r.join (g621_658_23_25 r d) (j11280 r d) 113459 118487 (by decide +kernel)
theorem j11282 (r : Rules) (d : Data r) : r.good 113459 116955 3677 5852 12352 :=
  r.join (j11279 r d) (j11281 r d) 113459 116955 (by decide +kernel)
theorem j11283 (r : Rules) (d : Data r) : r.good 111632 117139 5857 8168 12917 :=
  r.join (g768_896_16_19 r d) (g896_1024_13_16 r d) 111632 117139 (by decide +kernel)
theorem j11284 (r : Rules) (d : Data r) : r.good 113459 116955 3677 8168 25269 :=
  r.join (j11282 r d) (j11283 r d) 113459 116955 (by decide +kernel)
theorem j11285 (r : Rules) (d : Data r) : r.good 113522 115504 1777 8168 35955 :=
  r.join (j11277 r d) (j11284 r d) 113522 115504 (by decide +kernel)
theorem j11286 (r : Rules) (d : Data r) : r.good 111828 121198 8171 10464 13444 :=
  r.join (g1024_1152_12_14 r d) (g1152_1280_10_12 r d) 111828 121198 (by decide +kernel)
theorem j11287 (r : Rules) (d : Data r) : r.good 111828 121198 8171 12912 27281 :=
  r.join (j11286 r d) (g1280_1536_8_11 r d) 111828 121198 (by decide +kernel)
theorem j11288 (r : Rules) (d : Data r) : r.good 111828 116252 8171 17882 55750 :=
  r.join (j11287 r d) (j11177 r d) 111828 116252 (by decide +kernel)
theorem j11289 (r : Rules) (d : Data r) : r.good 113522 115504 1777 17882 91705 :=
  r.join (j11285 r d) (j11288 r d) 113522 115504 (by decide +kernel)
theorem j11290 (r : Rules) (d : Data r) : r.good 112732 127944 22963 28184 29979 :=
  r.join (g2560_2816_4_5 r d) (g2816_3072_4_4 r d) 112732 127944 (by decide +kernel)
theorem j11291 (r : Rules) (d : Data r) : r.good 112732 122441 17891 28184 59293 :=
  r.join (j11141 r d) (j11290 r d) 112732 122441 (by decide +kernel)
theorem j11292 (r : Rules) (d : Data r) : r.good 112732 122441 17891 38892 120838 :=
  r.join (j11291 r d) (j11251 r d) 112732 122441 (by decide +kernel)
theorem j11293 (r : Rules) (d : Data r) : r.good 113522 115504 1777 38892 212543 :=
  r.join (j11289 r d) (j11292 r d) 113522 115504 (by decide +kernel)
theorem j11294 (r : Rules) (d : Data r) : r.good 113522 115504 1777 84048 472503 :=
  r.join (j11293 r d) (j11257 r d) 113522 115504 (by decide +kernel)
theorem j11295 (r : Rules) (d : Data r) : r.good 113537 215241 107621 113538 34312 :=
  r.join (g10240_10496_1_1 r d) (g10496_10752_1_1 r d) 113537 215241 (by decide +kernel)
theorem j11296 (r : Rules) (d : Data r) : r.good 113539 215241 107621 113540 34379 :=
  r.join (j11295 r d) (g10752_10753_1_1 r d) 113539 215241 (by decide +kernel)
theorem j11297 (r : Rules) (d : Data r) : r.good 113539 168105 84053 113540 169898 :=
  r.join (j11187 r d) (j11296 r d) 113539 168105 (by decide +kernel)
theorem j11298 (r : Rules) (d : Data r) : r.good 113539 115504 1777 113540 642401 :=
  r.join (j11294 r d) (j11297 r d) 113539 115504 (by decide +kernel)
theorem block294 (r : Rules) (d : Data r) : r.cover 113554 115503 :=
  r.finish (j11298 r d) 113554 115503 55 (by decide +kernel)
theorem j11299 (r : Rules) (d : Data r) : r.good 114895 117940 1949 2090 921 :=
  r.join (g294_301_57_60 r d) (g301_315_55_58 r d) 114895 117940 (by decide +kernel)
theorem j11300 (r : Rules) (d : Data r) : r.good 114895 117940 1877 2090 1269 :=
  r.join (g286_294_59_62 r d) (j11299 r d) 114895 117940 (by decide +kernel)
theorem j11301 (r : Rules) (d : Data r) : r.good 114895 117714 1811 2090 1616 :=
  r.join (g278_286_61_64 r d) (j11300 r d) 114895 117714 (by decide +kernel)
theorem j11302 (r : Rules) (d : Data r) : r.good 114650 119443 2213 2378 936 :=
  r.join (g328_340_50_53 r d) (g340_351_48_51 r d) 114650 119443 (by decide +kernel)
theorem j11303 (r : Rules) (d : Data r) : r.good 114764 117543 2099 2378 1467 :=
  r.join (g315_328_52_55 r d) (j11302 r d) 114764 117543 (by decide +kernel)
theorem j11304 (r : Rules) (d : Data r) : r.good 114705 118031 2459 2634 859 :=
  r.join (g362_372_45_47 r d) (g372_381_43_46 r d) 114705 118031 (by decide +kernel)
theorem j11305 (r : Rules) (d : Data r) : r.good 115009 118031 2381 2634 1353 :=
  r.join (g351_362_47_49 r d) (j11304 r d) 115009 118031 (by decide +kernel)
theorem j11306 (r : Rules) (d : Data r) : r.good 115009 117543 2099 2634 2820 :=
  r.join (j11303 r d) (j11305 r d) 115009 117543 (by decide +kernel)
theorem j11307 (r : Rules) (d : Data r) : r.good 115009 117543 1811 2634 4436 :=
  r.join (j11301 r d) (j11306 r d) 115009 117543 (by decide +kernel)
theorem j11308 (r : Rules) (d : Data r) : r.good 114040 117862 2741 2964 1238 :=
  r.join (g398_413_40_42 r d) (g413_426_38_41 r d) 114040 117862 (by decide +kernel)
theorem j11309 (r : Rules) (d : Data r) : r.good 114702 117862 2647 2964 2012 :=
  r.join (g381_398_42_44 r d) (j11308 r d) 114702 117862 (by decide +kernel)
theorem j11310 (r : Rules) (d : Data r) : r.good 113863 117696 3181 3674 3005 :=
  r.join (g448_480_33_36 r d) (g480_512_31_34 r d) 113863 117696 (by decide +kernel)
theorem j11311 (r : Rules) (d : Data r) : r.good 114084 117696 2969 3674 3978 :=
  r.join (g426_448_36_39 r d) (j11310 r d) 114084 117696 (by decide +kernel)
theorem j11312 (r : Rules) (d : Data r) : r.good 114702 117696 2647 3674 5990 :=
  r.join (j11309 r d) (j11311 r d) 114702 117696 (by decide +kernel)
theorem j11313 (r : Rules) (d : Data r) : r.good 115009 117543 1811 3674 10426 :=
  r.join (j11307 r d) (j11312 r d) 115009 117543 (by decide +kernel)
theorem j11314 (r : Rules) (d : Data r) : r.good 114946 117663 3677 4422 4119 :=
  r.join (g512_544_29_31 r d) (g544_600_26_29 r d) 114946 117663 (by decide +kernel)
theorem j11315 (r : Rules) (d : Data r) : r.good 111993 117633 4789 5852 6237 :=
  r.join (g642_705_21_24 r d) (g705_768_19_21 r d) 111993 117633 (by decide +kernel)
theorem j11316 (r : Rules) (d : Data r) : r.good 114888 117633 4423 5852 8232 :=
  r.join (g600_642_24_26 r d) (j11315 r d) 114888 117633 (by decide +kernel)
theorem j11317 (r : Rules) (d : Data r) : r.good 114946 117633 3677 5852 12351 :=
  r.join (j11314 r d) (j11316 r d) 114946 117633 (by decide +kernel)
theorem j11318 (r : Rules) (d : Data r) : r.good 114338 121542 6397 8168 9646 :=
  r.join (g832_928_15_18 r d) (g928_1024_14_16 r d) 114338 121542 (by decide +kernel)
theorem j11319 (r : Rules) (d : Data r) : r.good 115002 121542 5857 8168 12867 :=
  r.join (g768_832_18_20 r d) (j11318 r d) 115002 121542 (by decide +kernel)
theorem j11320 (r : Rules) (d : Data r) : r.good 115002 117633 3677 8168 25218 :=
  r.join (j11317 r d) (j11319 r d) 115002 117633 (by decide +kernel)
theorem j11321 (r : Rules) (d : Data r) : r.good 115009 117543 1811 8168 35644 :=
  r.join (j11313 r d) (j11320 r d) 115009 117543 (by decide +kernel)
theorem j11322 (r : Rules) (d : Data r) : r.good 115093 122564 8171 12912 27229 :=
  r.join (g1024_1280_11_14 r d) (g1280_1536_8_11 r d) 115093 122564 (by decide +kernel)
theorem j11323 (r : Rules) (d : Data r) : r.good 107443 122871 12917 17882 28469 :=
  r.join (g1536_1792_7_9 r d) (g1792_2048_6_7 r d) 107443 122871 (by decide +kernel)
theorem j11324 (r : Rules) (d : Data r) : r.good 115093 122564 8171 17882 55698 :=
  r.join (j11322 r d) (j11323 r d) 115093 122564 (by decide +kernel)
theorem j11325 (r : Rules) (d : Data r) : r.good 115093 117543 1811 17882 91342 :=
  r.join (j11321 r d) (j11324 r d) 115093 117543 (by decide +kernel)
theorem j11326 (r : Rules) (d : Data r) : r.good 114805 122441 17891 22962 29314 :=
  r.join (g2048_2304_5_6 r d) (g2304_2560_5_5 r d) 114805 122441 (by decide +kernel)
theorem j11327 (r : Rules) (d : Data r) : r.good 114805 122441 17891 28184 59293 :=
  r.join (j11326 r d) (j11290 r d) 114805 122441 (by decide +kernel)
theorem j11328 (r : Rules) (d : Data r) : r.good 114805 122441 17891 38892 120838 :=
  r.join (j11327 r d) (j11251 r d) 114805 122441 (by decide +kernel)
theorem j11329 (r : Rules) (d : Data r) : r.good 115093 117543 1811 38892 212180 :=
  r.join (j11325 r d) (j11328 r d) 115093 117543 (by decide +kernel)
theorem j11330 (r : Rules) (d : Data r) : r.good 88546 124862 38903 44274 31421 :=
  r.join (g4096_4352_2_3 r d) (g4352_4608_2_2 r d) 88546 124862 (by decide +kernel)
theorem j11331 (r : Rules) (d : Data r) : r.good 99742 124862 38903 49872 63211 :=
  r.join (j11330 r d) (j11026 r d) 99742 124862 (by decide +kernel)
theorem j11332 (r : Rules) (d : Data r) : r.good 60961 166532 55511 60962 32415 :=
  r.join (g5632_5888_1_2 r d) (g5888_6144_1_2 r d) 60961 166532 (by decide +kernel)
theorem j11333 (r : Rules) (d : Data r) : r.good 111002 149630 49877 60962 64535 :=
  r.join (j11254 r d) (j11332 r d) 111002 149630 (by decide +kernel)
theorem j11334 (r : Rules) (d : Data r) : r.good 111002 124862 38903 60962 127746 :=
  r.join (j11331 r d) (j11333 r d) 111002 124862 (by decide +kernel)
theorem j11335 (r : Rules) (d : Data r) : r.good 111002 122001 38903 84048 259960 :=
  r.join (j11334 r d) (j10738 r d) 111002 122001 (by decide +kernel)
theorem j11336 (r : Rules) (d : Data r) : r.good 115093 117543 1811 84048 472140 :=
  r.join (j11329 r d) (j11335 r d) 115093 117543 (by decide +kernel)
theorem j11337 (r : Rules) (d : Data r) : r.good 115499 215241 107621 115500 45067 :=
  r.join (j11295 r d) (g10752_10912_1_1 r d) 115499 215241 (by decide +kernel)
theorem j11338 (r : Rules) (d : Data r) : r.good 115499 168105 84053 115500 180586 :=
  r.join (j11187 r d) (j11337 r d) 115499 168105 (by decide +kernel)
theorem j11339 (r : Rules) (d : Data r) : r.good 115499 117543 1811 115500 652726 :=
  r.join (j11336 r d) (j11338 r d) 115499 117543 (by decide +kernel)
theorem block295 (r : Rules) (d : Data r) : r.cover 115504 117453 :=
  r.finish (j11339 r d) 115504 117453 55 (by decide +kernel)
theorem j11340 (r : Rules) (d : Data r) : r.good 117118 119762 1847 1952 652 :=
  r.join (g281_289_62_64 r d) (g289_296_60_62 r d) 117118 119762 (by decide +kernel)
theorem j11341 (r : Rules) (d : Data r) : r.good 116174 120352 1973 2064 569 :=
  r.join (g296_303_58_60 r d) (g303_310_56_59 r d) 116174 120352 (by decide +kernel)
theorem j11342 (r : Rules) (d : Data r) : r.good 117118 119762 1847 2064 1221 :=
  r.join (j11340 r d) (j11341 r d) 117118 119762 (by decide +kernel)
theorem j11343 (r : Rules) (d : Data r) : r.good 117289 119933 2153 2298 800 :=
  r.join (g323_329_53_55 r d) (g329_341_51_53 r d) 117289 119933 (by decide +kernel)
theorem j11344 (r : Rules) (d : Data r) : r.good 117289 119933 2069 2298 1330 :=
  r.join (g310_323_54_57 r d) (j11343 r d) 117289 119933 (by decide +kernel)
theorem j11345 (r : Rules) (d : Data r) : r.good 117254 120490 2383 2550 900 :=
  r.join (g352_362_47_50 r d) (g362_372_46_48 r d) 117254 120490 (by decide +kernel)
theorem j11346 (r : Rules) (d : Data r) : r.good 117254 120067 2309 2550 1303 :=
  r.join (g341_352_49_51 r d) (j11345 r d) 117254 120067 (by decide +kernel)
theorem j11347 (r : Rules) (d : Data r) : r.good 117289 119933 2069 2550 2633 :=
  r.join (j11344 r d) (j11346 r d) 117289 119933 (by decide +kernel)
theorem j11348 (r : Rules) (d : Data r) : r.good 117289 119762 1847 2550 3854 :=
  r.join (j11342 r d) (j11347 r d) 117289 119762 (by decide +kernel)
theorem j11349 (r : Rules) (d : Data r) : r.good 116360 120442 2693 2910 1372 :=
  r.join (g390_406_41_44 r d) (g406_420_40_42 r d) 116360 120442 (by decide +kernel)
theorem j11350 (r : Rules) (d : Data r) : r.good 116360 119896 2551 2910 2190 :=
  r.join (g372_390_43_46 r d) (j11349 r d) 116360 119896 (by decide +kernel)
theorem j11351 (r : Rules) (d : Data r) : r.good 115203 122062 3299 3674 2352 :=
  r.join (g461_487_33_36 r d) (g487_512_31_34 r d) 115203 122062 (by decide +kernel)
theorem j11352 (r : Rules) (d : Data r) : r.good 115203 121718 3121 3674 3190 :=
  r.join (g443_461_35_38 r d) (j11351 r d) 115203 121718 (by decide +kernel)
theorem j11353 (r : Rules) (d : Data r) : r.good 115403 119596 2917 3674 4207 :=
  r.join (g420_443_37_40 r d) (j11352 r d) 115403 119596 (by decide +kernel)
theorem j11354 (r : Rules) (d : Data r) : r.good 116360 119596 2551 3674 6397 :=
  r.join (j11350 r d) (j11353 r d) 116360 119596 (by decide +kernel)
theorem j11355 (r : Rules) (d : Data r) : r.good 117289 119596 1847 3674 10251 :=
  r.join (j11348 r d) (j11354 r d) 117289 119596 (by decide +kernel)
theorem j11356 (r : Rules) (d : Data r) : r.good 116452 121340 3677 4160 2768 :=
  r.join (g512_544_29_32 r d) (g544_572_28_30 r d) 116452 121340 (by decide +kernel)
theorem j11357 (r : Rules) (d : Data r) : r.good 116452 121132 3677 4598 5090 :=
  r.join (j11356 r d) (g572_621_25_28 r d) 116452 121132 (by decide +kernel)
theorem j11358 (r : Rules) (d : Data r) : r.good 117020 119677 4603 5852 7211 :=
  r.join (g621_695_22_25 r d) (g695_768_20_22 r d) 117020 119677 (by decide +kernel)
theorem j11359 (r : Rules) (d : Data r) : r.good 117020 119677 3677 5852 12301 :=
  r.join (j11357 r d) (j11358 r d) 117020 119677 (by decide +kernel)
theorem j11360 (r : Rules) (d : Data r) : r.good 116528 121542 6397 8168 9646 :=
  r.join (g832_928_16_18 r d) (g928_1024_14_16 r d) 116528 121542 (by decide +kernel)
theorem j11361 (r : Rules) (d : Data r) : r.good 116528 121542 5857 8168 12867 :=
  r.join (g768_832_18_20 r d) (j11360 r d) 116528 121542 (by decide +kernel)
theorem j11362 (r : Rules) (d : Data r) : r.good 117020 119677 3677 8168 25168 :=
  r.join (j11359 r d) (j11361 r d) 117020 119677 (by decide +kernel)
theorem j11363 (r : Rules) (d : Data r) : r.good 117289 119596 1847 8168 35419 :=
  r.join (j11355 r d) (j11362 r d) 117289 119596 (by decide +kernel)
theorem j11364 (r : Rules) (d : Data r) : r.good 116199 122564 8171 12912 27229 :=
  r.join (g1024_1280_11_14 r d) (g1280_1536_9_11 r d) 116199 122564 (by decide +kernel)
theorem j11365 (r : Rules) (d : Data r) : r.good 116199 122564 8171 17882 55698 :=
  r.join (j11364 r d) (j11323 r d) 116199 122564 (by decide +kernel)
theorem j11366 (r : Rules) (d : Data r) : r.good 117289 119596 1847 17882 91117 :=
  r.join (j11363 r d) (j11365 r d) 117289 119596 (by decide +kernel)
theorem j11367 (r : Rules) (d : Data r) : r.good 116673 133971 33493 38892 31007 :=
  r.join (g3584_3840_3_3 r d) (g3840_4096_3_3 r d) 116673 133971 (by decide +kernel)
theorem j11368 (r : Rules) (d : Data r) : r.good 116673 123483 28201 38892 61545 :=
  r.join (j11250 r d) (j11367 r d) 116673 123483 (by decide +kernel)
theorem j11369 (r : Rules) (d : Data r) : r.good 116673 122441 17891 38892 120838 :=
  r.join (j11327 r d) (j11368 r d) 116673 122441 (by decide +kernel)
theorem j11370 (r : Rules) (d : Data r) : r.good 117289 119596 1847 38892 211955 :=
  r.join (j11366 r d) (j11369 r d) 117289 119596 (by decide +kernel)
theorem j11371 (r : Rules) (d : Data r) : r.good 116306 166532 55511 60962 32415 :=
  r.join (g5632_5888_2_2 r d) (g5888_6144_1_2 r d) 116306 166532 (by decide +kernel)
theorem j11372 (r : Rules) (d : Data r) : r.good 116306 149630 49877 60962 64535 :=
  r.join (j11254 r d) (j11371 r d) 116306 149630 (by decide +kernel)
theorem j11373 (r : Rules) (d : Data r) : r.good 116306 124862 38903 60962 127746 :=
  r.join (j11331 r d) (j11372 r d) 116306 124862 (by decide +kernel)
theorem j11374 (r : Rules) (d : Data r) : r.good 116306 122001 38903 84048 259960 :=
  r.join (j11373 r d) (j10738 r d) 116306 122001 (by decide +kernel)
theorem j11375 (r : Rules) (d : Data r) : r.good 117289 119596 1847 84048 471915 :=
  r.join (j11370 r d) (j11374 r d) 117289 119596 (by decide +kernel)
theorem j11376 (r : Rules) (d : Data r) : r.good 117443 227077 113539 117444 22265 :=
  r.join (g10752_11008_1_1 r d) (g11008_11083_1_1 r d) 117443 227077 (by decide +kernel)
theorem j11377 (r : Rules) (d : Data r) : r.good 117443 215241 107621 117444 56577 :=
  r.join (j11295 r d) (j11376 r d) 117443 215241 (by decide +kernel)
theorem j11378 (r : Rules) (d : Data r) : r.good 117443 168105 84053 117444 192096 :=
  r.join (j11187 r d) (j11377 r d) 117443 168105 (by decide +kernel)
theorem j11379 (r : Rules) (d : Data r) : r.good 117443 119596 1847 117444 664011 :=
  r.join (j11375 r d) (j11378 r d) 117443 119596 (by decide +kernel)
theorem block296 (r : Rules) (d : Data r) : r.cover 117454 119403 :=
  r.finish (j11379 r d) 117454 119403 55 (by decide +kernel)
theorem j11380 (r : Rules) (d : Data r) : r.good 118740 121354 1867 1980 653 :=
  r.join (g283_291_62_64 r d) (g291_298_60_63 r d) 118740 121354 (by decide +kernel)
theorem j11381 (r : Rules) (d : Data r) : r.good 119003 121619 1987 2114 791 :=
  r.join (g298_305_59_61 r d) (g305_318_56_59 r d) 119003 121619 (by decide +kernel)
theorem j11382 (r : Rules) (d : Data r) : r.good 119003 121354 1867 2114 1444 :=
  r.join (j11380 r d) (j11381 r d) 119003 121354 (by decide +kernel)
theorem j11383 (r : Rules) (d : Data r) : r.good 118855 122023 2129 2274 798 :=
  r.join (g318_325_55_57 r d) (g325_337_52_55 r d) 118855 122023 (by decide +kernel)
theorem j11384 (r : Rules) (d : Data r) : r.good 118957 121849 2357 2532 898 :=
  r.join (g348_359_49_51 r d) (g359_369_47_49 r d) 118957 121849 (by decide +kernel)
theorem j11385 (r : Rules) (d : Data r) : r.good 118957 121849 2281 2532 1345 :=
  r.join (g337_348_50_53 r d) (j11384 r d) 118957 121849 (by decide +kernel)
theorem j11386 (r : Rules) (d : Data r) : r.good 118957 121849 2129 2532 2143 :=
  r.join (j11383 r d) (j11385 r d) 118957 121849 (by decide +kernel)
theorem j11387 (r : Rules) (d : Data r) : r.good 119003 121354 1867 2532 3587 :=
  r.join (j11382 r d) (j11386 r d) 119003 121354 (by decide +kernel)
theorem j11388 (r : Rules) (d : Data r) : r.good 118367 122715 2683 2888 1372 :=
  r.join (g387_403_42_45 r d) (g403_417_41_43 r d) 118367 122715 (by decide +kernel)
theorem j11389 (r : Rules) (d : Data r) : r.good 118367 121871 2539 2888 2189 :=
  r.join (g369_387_44_47 r d) (j11388 r d) 118367 121871 (by decide +kernel)
theorem j11390 (r : Rules) (d : Data r) : r.good 117946 122184 3259 3674 2445 :=
  r.join (g459_486_34_37 r d) (g486_512_32_34 r d) 117946 122184 (by decide +kernel)
theorem j11391 (r : Rules) (d : Data r) : r.good 117946 122184 3109 3674 3282 :=
  r.join (g441_459_36_39 r d) (j11390 r d) 117946 122184 (by decide +kernel)
theorem j11392 (r : Rules) (d : Data r) : r.good 117946 121673 2897 3674 4298 :=
  r.join (g417_441_38_41 r d) (j11391 r d) 117946 121673 (by decide +kernel)
theorem j11393 (r : Rules) (d : Data r) : r.good 118367 121673 2539 3674 6487 :=
  r.join (j11389 r d) (j11392 r d) 118367 121673 (by decide +kernel)
theorem j11394 (r : Rules) (d : Data r) : r.good 119003 121354 1867 3674 10074 :=
  r.join (j11387 r d) (j11393 r d) 119003 121354 (by decide +kernel)
theorem j11395 (r : Rules) (d : Data r) : r.good 119367 121860 3677 4422 4119 :=
  r.join (g512_544_30_33 r d) (g544_600_27_30 r d) 119367 121860 (by decide +kernel)
theorem j11396 (r : Rules) (d : Data r) : r.good 117326 122980 4789 5852 6187 :=
  r.join (g642_705_22_25 r d) (g705_768_20_22 r d) 117326 122980 (by decide +kernel)
theorem j11397 (r : Rules) (d : Data r) : r.good 117326 122980 4423 5852 8182 :=
  r.join (g600_642_24_27 r d) (j11396 r d) 117326 122980 (by decide +kernel)
theorem j11398 (r : Rules) (d : Data r) : r.good 119367 121860 3677 5852 12301 :=
  r.join (j11395 r d) (j11397 r d) 119367 121860 (by decide +kernel)
theorem j11399 (r : Rules) (d : Data r) : r.good 118609 122996 5857 8168 12969 :=
  r.join (g768_896_17_20 r d) (g896_1024_14_17 r d) 118609 122996 (by decide +kernel)
theorem j11400 (r : Rules) (d : Data r) : r.good 119367 121860 3677 8168 25270 :=
  r.join (j11398 r d) (j11399 r d) 119367 121860 (by decide +kernel)
theorem j11401 (r : Rules) (d : Data r) : r.good 119367 121354 1867 8168 35344 :=
  r.join (j11394 r d) (j11400 r d) 119367 121354 (by decide +kernel)
theorem j11402 (r : Rules) (d : Data r) : r.good 119367 121354 1867 17882 91042 :=
  r.join (j11401 r d) (j11365 r d) 119367 121354 (by decide +kernel)
theorem j11403 (r : Rules) (d : Data r) : r.good 119367 121354 1867 38892 211880 :=
  r.join (j11402 r d) (j11369 r d) 119367 121354 (by decide +kernel)
theorem j11404 (r : Rules) (d : Data r) : r.good 119367 121354 1867 84048 471840 :=
  r.join (j11403 r d) (j11374 r d) 119367 121354 (by decide +kernel)
theorem j11405 (r : Rules) (d : Data r) : r.good 119389 227077 113539 119390 33254 :=
  r.join (g10752_11008_1_1 r d) (g11008_11246_1_1 r d) 119389 227077 (by decide +kernel)
theorem j11406 (r : Rules) (d : Data r) : r.good 119389 215241 107621 119390 67566 :=
  r.join (j11295 r d) (j11405 r d) 119389 215241 (by decide +kernel)
theorem j11407 (r : Rules) (d : Data r) : r.good 119389 168105 84053 119390 203085 :=
  r.join (j11187 r d) (j11406 r d) 119389 168105 (by decide +kernel)
theorem j11408 (r : Rules) (d : Data r) : r.good 119389 121354 1867 119390 674925 :=
  r.join (j11404 r d) (j11407 r d) 119389 121354 (by decide +kernel)
theorem block297 (r : Rules) (d : Data r) : r.cover 119404 121353 :=
  r.finish (j11408 r d) 119404 121353 55 (by decide +kernel)
theorem j11409 (r : Rules) (d : Data r) : r.good 120962 123564 1901 2004 611 :=
  r.join (g289_296_62_64 r d) (g296_303_60_62 r d) 120962 123564 (by decide +kernel)
theorem j11410 (r : Rules) (d : Data r) : r.good 120962 123564 1901 2064 918 :=
  r.join (j11409 r d) (g303_310_58_61 r d) 120962 123564 (by decide +kernel)
theorem j11411 (r : Rules) (d : Data r) : r.good 119502 124375 2153 2298 755 :=
  r.join (g323_329_54_57 r d) (g329_341_52_55 r d) 119502 124375 (by decide +kernel)
theorem j11412 (r : Rules) (d : Data r) : r.good 120008 124139 2069 2298 1240 :=
  r.join (g310_323_56_59 r d) (j11411 r d) 120008 124139 (by decide +kernel)
theorem j11413 (r : Rules) (d : Data r) : r.good 119903 123915 2383 2550 900 :=
  r.join (g352_362_49_51 r d) (g362_372_47_50 r d) 119903 123915 (by decide +kernel)
theorem j11414 (r : Rules) (d : Data r) : r.good 119903 123915 2309 2550 1303 :=
  r.join (g341_352_50_53 r d) (j11413 r d) 119903 123915 (by decide +kernel)
theorem j11415 (r : Rules) (d : Data r) : r.good 120008 123915 2069 2550 2543 :=
  r.join (j11412 r d) (j11414 r d) 120008 123915 (by decide +kernel)
theorem j11416 (r : Rules) (d : Data r) : r.good 120962 123564 1901 2550 3461 :=
  r.join (j11410 r d) (j11415 r d) 120962 123564 (by decide +kernel)
theorem j11417 (r : Rules) (d : Data r) : r.good 120271 123877 2693 2910 1326 :=
  r.join (g390_406_43_45 r d) (g406_420_41_44 r d) 120271 123877 (by decide +kernel)
theorem j11418 (r : Rules) (d : Data r) : r.good 121005 123877 2551 2910 2053 :=
  r.join (g372_390_45_48 r d) (j11417 r d) 121005 123877 (by decide +kernel)
theorem j11419 (r : Rules) (d : Data r) : r.good 121209 124595 3209 3674 2818 :=
  r.join (g452_482_35_38 r d) (g482_512_33_35 r d) 121209 124595 (by decide +kernel)
theorem j11420 (r : Rules) (d : Data r) : r.good 121209 123942 3023 3674 3700 :=
  r.join (g432_452_37_40 r d) (j11419 r d) 121209 123942 (by decide +kernel)
theorem j11421 (r : Rules) (d : Data r) : r.good 121209 123942 2917 3674 4253 :=
  r.join (g420_432_40_42 r d) (j11420 r d) 121209 123942 (by decide +kernel)
theorem j11422 (r : Rules) (d : Data r) : r.good 121209 123877 2551 3674 6306 :=
  r.join (j11418 r d) (j11421 r d) 121209 123877 (by decide +kernel)
theorem j11423 (r : Rules) (d : Data r) : r.good 121209 123564 1901 3674 9767 :=
  r.join (j11416 r d) (j11422 r d) 121209 123564 (by decide +kernel)
theorem j11424 (r : Rules) (d : Data r) : r.good 120611 125017 3677 4160 2768 :=
  r.join (g512_544_30_33 r d) (g544_572_29_31 r d) 120611 125017 (by decide +kernel)
theorem j11425 (r : Rules) (d : Data r) : r.good 120611 125017 3677 4598 5090 :=
  r.join (j11424 r d) (g572_621_26_29 r d) 120611 125017 (by decide +kernel)
theorem j11426 (r : Rules) (d : Data r) : r.good 120359 124280 4603 5852 7211 :=
  r.join (g621_695_23_26 r d) (g695_768_20_23 r d) 120359 124280 (by decide +kernel)
theorem j11427 (r : Rules) (d : Data r) : r.good 120611 124280 3677 5852 12301 :=
  r.join (j11425 r d) (j11426 r d) 120611 124280 (by decide +kernel)
theorem j11428 (r : Rules) (d : Data r) : r.good 116528 124048 6397 8168 9646 :=
  r.join (g832_928_16_19 r d) (g928_1024_14_16 r d) 116528 124048 (by decide +kernel)
theorem j11429 (r : Rules) (d : Data r) : r.good 116528 124048 5857 8168 12867 :=
  r.join (g768_832_18_21 r d) (j11428 r d) 116528 124048 (by decide +kernel)
theorem j11430 (r : Rules) (d : Data r) : r.good 120611 124048 3677 8168 25168 :=
  r.join (j11427 r d) (j11429 r d) 120611 124048 (by decide +kernel)
theorem j11431 (r : Rules) (d : Data r) : r.good 121209 123564 1901 8168 34935 :=
  r.join (j11423 r d) (j11430 r d) 121209 123564 (by decide +kernel)
theorem j11432 (r : Rules) (d : Data r) : r.good 121147 130521 8171 10464 13391 :=
  r.join (g1024_1152_13_15 r d) (g1152_1280_11_13 r d) 121147 130521 (by decide +kernel)
theorem j11433 (r : Rules) (d : Data r) : r.good 121147 125723 8171 12912 27228 :=
  r.join (j11432 r d) (g1280_1536_9_11 r d) 121147 125723 (by decide +kernel)
theorem j11434 (r : Rules) (d : Data r) : r.good 107443 129169 12917 17882 28469 :=
  r.join (g1536_1792_7_9 r d) (g1792_2048_6_8 r d) 107443 129169 (by decide +kernel)
theorem j11435 (r : Rules) (d : Data r) : r.good 121147 125723 8171 17882 55697 :=
  r.join (j11433 r d) (j11434 r d) 121147 125723 (by decide +kernel)
theorem j11436 (r : Rules) (d : Data r) : r.good 121209 123564 1901 17882 90632 :=
  r.join (j11431 r d) (j11435 r d) 121209 123564 (by decide +kernel)
theorem j11437 (r : Rules) (d : Data r) : r.good 114805 125236 17891 22962 29314 :=
  r.join (g2048_2304_5_6 r d) (g2304_2560_5_6 r d) 114805 125236 (by decide +kernel)
theorem j11438 (r : Rules) (d : Data r) : r.good 114805 125236 17891 28184 59293 :=
  r.join (j11437 r d) (j11290 r d) 114805 125236 (by decide +kernel)
theorem j11439 (r : Rules) (d : Data r) : r.good 116673 123483 17891 38892 120838 :=
  r.join (j11438 r d) (j11368 r d) 116673 123483 (by decide +kernel)
theorem j11440 (r : Rules) (d : Data r) : r.good 121209 123483 1901 38892 211470 :=
  r.join (j11436 r d) (j11439 r d) 121209 123483 (by decide +kernel)
theorem j11441 (r : Rules) (d : Data r) : r.good 66797 127677 61001 66798 32692 :=
  r.join (g6144_6400_1_2 r d) (g6400_6656_1_1 r d) 66797 127677 (by decide +kernel)
theorem j11442 (r : Rules) (d : Data r) : r.good 72469 127677 61001 72470 65638 :=
  r.join (j11441 r d) (j10322 r d) 72469 127677 (by decide +kernel)
theorem j11443 (r : Rules) (d : Data r) : r.good 84047 127677 61001 84048 132214 :=
  r.join (j11442 r d) (j10737 r d) 84047 127677 (by decide +kernel)
theorem j11444 (r : Rules) (d : Data r) : r.good 116306 124862 38903 84048 259960 :=
  r.join (j11373 r d) (j11443 r d) 116306 124862 (by decide +kernel)
theorem j11445 (r : Rules) (d : Data r) : r.good 121209 123483 1901 84048 471430 :=
  r.join (j11440 r d) (j11444 r d) 121209 123483 (by decide +kernel)
theorem j11446 (r : Rules) (d : Data r) : r.good 119633 227077 113539 119634 34468 :=
  r.join (g10752_11008_1_1 r d) (g11008_11264_1_1 r d) 119633 227077 (by decide +kernel)
theorem j11447 (r : Rules) (d : Data r) : r.good 119633 215241 107621 119634 68780 :=
  r.join (j11295 r d) (j11446 r d) 119633 215241 (by decide +kernel)
theorem j11448 (r : Rules) (d : Data r) : r.good 121351 215241 107621 121352 79312 :=
  r.join (j11447 r d) (g11264_11420_1_1 r d) 121351 215241 (by decide +kernel)
theorem j11449 (r : Rules) (d : Data r) : r.good 121351 168105 84053 121352 214831 :=
  r.join (j11187 r d) (j11448 r d) 121351 168105 (by decide +kernel)
theorem j11450 (r : Rules) (d : Data r) : r.good 121351 123483 1901 121352 686261 :=
  r.join (j11445 r d) (j11449 r d) 121351 123483 (by decide +kernel)
theorem block298 (r : Rules) (d : Data r) : r.cover 121354 123303 :=
  r.finish (j11450 r d) 121354 123303 55 (by decide +kernel)
theorem j11451 (r : Rules) (d : Data r) : r.good 122897 125558 1993 2132 836 :=
  r.join (g299_313_59_62 r d) (g313_320_57_60 r d) 122897 125558 (by decide +kernel)
theorem j11452 (r : Rules) (d : Data r) : r.good 123194 125514 1931 2132 1142 :=
  r.join (g292_299_62_64 r d) (j11451 r d) 123194 125514 (by decide +kernel)
theorem j11453 (r : Rules) (d : Data r) : r.good 123145 125607 2137 2334 933 :=
  r.join (g320_332_55_58 r d) (g332_344_52_55 r d) 123145 125607 (by decide +kernel)
theorem j11454 (r : Rules) (d : Data r) : r.good 121213 126326 2399 2580 857 :=
  r.join (g355_365_49_52 r d) (g365_375_47_50 r d) 121213 126326 (by decide +kernel)
theorem j11455 (r : Rules) (d : Data r) : r.good 122043 126305 2339 2580 1260 :=
  r.join (g344_355_51_53 r d) (j11454 r d) 122043 126305 (by decide +kernel)
theorem j11456 (r : Rules) (d : Data r) : r.good 123145 125607 2137 2580 2193 :=
  r.join (j11453 r d) (j11455 r d) 123145 125607 (by decide +kernel)
theorem j11457 (r : Rules) (d : Data r) : r.good 123194 125514 1931 2580 3335 :=
  r.join (j11452 r d) (j11456 r d) 123194 125514 (by decide +kernel)
theorem j11458 (r : Rules) (d : Data r) : r.good 122514 126854 2711 2918 1191 :=
  r.join (g393_408_43_46 r d) (g408_421_42_44 r d) 122514 126854 (by decide +kernel)
theorem j11459 (r : Rules) (d : Data r) : r.good 122514 126854 2591 2918 1964 :=
  r.join (g375_393_45_48 r d) (j11458 r d) 122514 126854 (by decide +kernel)
theorem j11460 (r : Rules) (d : Data r) : r.good 122652 125479 3137 3674 3144 :=
  r.join (g444_478_36_39 r d) (g478_512_33_36 r d) 122652 125479 (by decide +kernel)
theorem j11461 (r : Rules) (d : Data r) : r.good 122652 125479 2927 3674 4207 :=
  r.join (g421_444_39_42 r d) (j11460 r d) 122652 125479 (by decide +kernel)
theorem j11462 (r : Rules) (d : Data r) : r.good 122652 125479 2591 3674 6171 :=
  r.join (j11459 r d) (j11461 r d) 122652 125479 (by decide +kernel)
theorem j11463 (r : Rules) (d : Data r) : r.good 123194 125479 1931 3674 9506 :=
  r.join (j11457 r d) (j11462 r d) 123194 125479 (by decide +kernel)
theorem j11464 (r : Rules) (d : Data r) : r.good 121799 125791 3677 4160 2768 :=
  r.join (g512_544_31_34 r d) (g544_572_29_31 r d) 121799 125791 (by decide +kernel)
theorem j11465 (r : Rules) (d : Data r) : r.good 121799 125309 3677 4598 5090 :=
  r.join (j11464 r d) (g572_621_26_29 r d) 121799 125309 (by decide +kernel)
theorem j11466 (r : Rules) (d : Data r) : r.good 122871 128361 4937 5852 5403 :=
  r.join (g658_713_22_25 r d) (g713_768_21_23 r d) 122871 128361 (by decide +kernel)
theorem j11467 (r : Rules) (d : Data r) : r.good 122871 128361 4603 5852 7211 :=
  r.join (g621_658_24_27 r d) (j11466 r d) 122871 128361 (by decide +kernel)
theorem j11468 (r : Rules) (d : Data r) : r.good 122871 125309 3677 5852 12301 :=
  r.join (j11465 r d) (j11467 r d) 122871 125309 (by decide +kernel)
theorem j11469 (r : Rules) (d : Data r) : r.good 122505 127939 6397 8168 9646 :=
  r.join (g832_928_16_19 r d) (g928_1024_15_17 r d) 122505 127939 (by decide +kernel)
theorem j11470 (r : Rules) (d : Data r) : r.good 122505 127939 5857 8168 12867 :=
  r.join (g768_832_19_21 r d) (j11469 r d) 122505 127939 (by decide +kernel)
theorem j11471 (r : Rules) (d : Data r) : r.good 122871 125309 3677 8168 25168 :=
  r.join (j11468 r d) (j11470 r d) 122871 125309 (by decide +kernel)
theorem j11472 (r : Rules) (d : Data r) : r.good 123194 125309 1931 8168 34674 :=
  r.join (j11463 r d) (j11471 r d) 123194 125309 (by decide +kernel)
theorem j11473 (r : Rules) (d : Data r) : r.good 122792 129169 12917 17882 28469 :=
  r.join (g1536_1792_8_9 r d) (g1792_2048_6_8 r d) 122792 129169 (by decide +kernel)
theorem j11474 (r : Rules) (d : Data r) : r.good 122792 125723 8171 17882 55697 :=
  r.join (j11433 r d) (j11473 r d) 122792 125723 (by decide +kernel)
theorem j11475 (r : Rules) (d : Data r) : r.good 123194 125309 1931 17882 90371 :=
  r.join (j11472 r d) (j11474 r d) 123194 125309 (by decide +kernel)
theorem j11476 (r : Rules) (d : Data r) : r.good 122394 142848 17891 22962 29314 :=
  r.join (g2048_2304_6_7 r d) (g2304_2560_5_6 r d) 122394 142848 (by decide +kernel)
theorem j11477 (r : Rules) (d : Data r) : r.good 122394 127944 17891 28184 59293 :=
  r.join (j11476 r d) (j11290 r d) 122394 127944 (by decide +kernel)
theorem j11478 (r : Rules) (d : Data r) : r.good 100461 141004 28201 33488 30538 :=
  r.join (g3072_3328_3_4 r d) (g3328_3584_3_4 r d) 100461 141004 (by decide +kernel)
theorem j11479 (r : Rules) (d : Data r) : r.good 116673 133971 28201 38892 61545 :=
  r.join (j11478 r d) (j11367 r d) 116673 133971 (by decide +kernel)
theorem j11480 (r : Rules) (d : Data r) : r.good 122394 127944 17891 38892 120838 :=
  r.join (j11477 r d) (j11479 r d) 122394 127944 (by decide +kernel)
theorem j11481 (r : Rules) (d : Data r) : r.good 123194 125309 1931 38892 211209 :=
  r.join (j11475 r d) (j11480 r d) 123194 125309 (by decide +kernel)
theorem j11482 (r : Rules) (d : Data r) : r.good 88546 155611 38903 44274 31421 :=
  r.join (g4096_4352_2_3 r d) (g4352_4608_2_3 r d) 88546 155611 (by decide +kernel)
theorem j11483 (r : Rules) (d : Data r) : r.good 99742 132836 38903 49872 63211 :=
  r.join (j11482 r d) (j11026 r d) 99742 132836 (by decide +kernel)
theorem j11484 (r : Rules) (d : Data r) : r.good 121922 166532 55511 60962 32415 :=
  r.join (g5632_5888_2_2 r d) (g5888_6144_2_2 r d) 121922 166532 (by decide +kernel)
theorem j11485 (r : Rules) (d : Data r) : r.good 121922 149630 49877 60962 64535 :=
  r.join (j11254 r d) (j11484 r d) 121922 149630 (by decide +kernel)
theorem j11486 (r : Rules) (d : Data r) : r.good 121922 132836 38903 60962 127746 :=
  r.join (j11483 r d) (j11485 r d) 121922 132836 (by decide +kernel)
theorem j11487 (r : Rules) (d : Data r) : r.good 121922 127677 38903 84048 259960 :=
  r.join (j11486 r d) (j11443 r d) 121922 127677 (by decide +kernel)
theorem j11488 (r : Rules) (d : Data r) : r.good 123194 125309 1931 84048 471169 :=
  r.join (j11481 r d) (j11487 r d) 123194 125309 (by decide +kernel)
theorem j11489 (r : Rules) (d : Data r) : r.good 123289 239305 119653 123290 21685 :=
  r.join (g11264_11520_1_1 r d) (g11520_11585_1_1 r d) 123289 239305 (by decide +kernel)
theorem j11490 (r : Rules) (d : Data r) : r.good 123289 215241 107621 123290 90465 :=
  r.join (j11447 r d) (j11489 r d) 123289 215241 (by decide +kernel)
theorem j11491 (r : Rules) (d : Data r) : r.good 123289 168105 84053 123290 225984 :=
  r.join (j11187 r d) (j11490 r d) 123289 168105 (by decide +kernel)
theorem j11492 (r : Rules) (d : Data r) : r.good 123289 125309 1931 123290 697153 :=
  r.join (j11488 r d) (j11491 r d) 123289 125309 (by decide +kernel)
theorem block299 (r : Rules) (d : Data r) : r.cover 123304 125253 :=
  r.finish (j11492 r d) 123304 125253 55 (by decide +kernel)
theorem j11493 (r : Rules) (d : Data r) : r.good 124186 128244 1973 2064 613 :=
  r.join (g296_303_62_64 r d) (g303_310_60_63 r d) 124186 128244 (by decide +kernel)
theorem j11494 (r : Rules) (d : Data r) : r.good 124038 128817 2153 2298 755 :=
  r.join (g323_329_56_59 r d) (g329_341_54_57 r d) 124038 128817 (by decide +kernel)
theorem j11495 (r : Rules) (d : Data r) : r.good 124294 128277 2069 2298 1240 :=
  r.join (g310_323_58_61 r d) (j11494 r d) 124294 128277 (by decide +kernel)
theorem j11496 (r : Rules) (d : Data r) : r.good 124901 127867 2383 2550 900 :=
  r.join (g352_362_51_53 r d) (g362_372_49_51 r d) 124901 127867 (by decide +kernel)
theorem j11497 (r : Rules) (d : Data r) : r.good 124901 127867 2309 2550 1303 :=
  r.join (g341_352_52_55 r d) (j11496 r d) 124901 127867 (by decide +kernel)
theorem j11498 (r : Rules) (d : Data r) : r.good 124901 127867 2069 2550 2543 :=
  r.join (j11495 r d) (j11497 r d) 124901 127867 (by decide +kernel)
theorem j11499 (r : Rules) (d : Data r) : r.good 124901 127867 1973 2550 3156 :=
  r.join (j11493 r d) (j11498 r d) 124901 127867 (by decide +kernel)
theorem j11500 (r : Rules) (d : Data r) : r.good 125087 128845 2693 2910 1281 :=
  r.join (g390_406_44_47 r d) (g406_420_43_45 r d) 125087 128845 (by decide +kernel)
theorem j11501 (r : Rules) (d : Data r) : r.good 125087 127549 2551 2910 2008 :=
  r.join (g372_390_46_49 r d) (j11500 r d) 125087 127549 (by decide +kernel)
theorem j11502 (r : Rules) (d : Data r) : r.good 124882 128660 3299 3674 2352 :=
  r.join (g461_487_35_38 r d) (g487_512_34_36 r d) 124882 128660 (by decide +kernel)
theorem j11503 (r : Rules) (d : Data r) : r.good 124882 127960 3121 3674 3190 :=
  r.join (g443_461_38_40 r d) (j11502 r d) 124882 127960 (by decide +kernel)
theorem j11504 (r : Rules) (d : Data r) : r.good 124882 127960 2917 3674 4253 :=
  r.join (g420_443_40_43 r d) (j11503 r d) 124882 127960 (by decide +kernel)
theorem j11505 (r : Rules) (d : Data r) : r.good 125087 127549 2551 3674 6261 :=
  r.join (j11501 r d) (j11504 r d) 125087 127549 (by decide +kernel)
theorem j11506 (r : Rules) (d : Data r) : r.good 125087 127549 1973 3674 9417 :=
  r.join (j11499 r d) (j11505 r d) 125087 127549 (by decide +kernel)
theorem j11507 (r : Rules) (d : Data r) : r.good 124770 128694 3677 4160 2816 :=
  r.join (g512_544_31_34 r d) (g544_572_30_32 r d) 124770 128694 (by decide +kernel)
theorem j11508 (r : Rules) (d : Data r) : r.good 124770 128694 3677 4598 5138 :=
  r.join (j11507 r d) (g572_621_27_30 r d) 124770 128694 (by decide +kernel)
theorem j11509 (r : Rules) (d : Data r) : r.good 124499 128361 4937 5852 5403 :=
  r.join (g658_713_23_25 r d) (g713_768_21_23 r d) 124499 128361 (by decide +kernel)
theorem j11510 (r : Rules) (d : Data r) : r.good 124499 128361 4603 5852 7211 :=
  r.join (g621_658_25_27 r d) (j11509 r d) 124499 128361 (by decide +kernel)
theorem j11511 (r : Rules) (d : Data r) : r.good 124770 128361 3677 5852 12349 :=
  r.join (j11508 r d) (j11510 r d) 124770 128361 (by decide +kernel)
theorem j11512 (r : Rules) (d : Data r) : r.good 123811 127939 6397 8168 9696 :=
  r.join (g832_928_17_19 r d) (g928_1024_15_17 r d) 123811 127939 (by decide +kernel)
theorem j11513 (r : Rules) (d : Data r) : r.good 123811 127939 5857 8168 12917 :=
  r.join (g768_832_19_21 r d) (j11512 r d) 123811 127939 (by decide +kernel)
theorem j11514 (r : Rules) (d : Data r) : r.good 124770 127939 3677 8168 25266 :=
  r.join (j11511 r d) (j11513 r d) 124770 127939 (by decide +kernel)
theorem j11515 (r : Rules) (d : Data r) : r.good 125087 127549 1973 8168 34683 :=
  r.join (j11506 r d) (j11514 r d) 125087 127549 (by decide +kernel)
theorem j11516 (r : Rules) (d : Data r) : r.good 121147 130521 8171 12912 27228 :=
  r.join (j11432 r d) (g1280_1536_9_12 r d) 121147 130521 (by decide +kernel)
theorem j11517 (r : Rules) (d : Data r) : r.good 125167 129169 12917 17882 28469 :=
  r.join (g1536_1792_8_9 r d) (g1792_2048_7_8 r d) 125167 129169 (by decide +kernel)
theorem j11518 (r : Rules) (d : Data r) : r.good 125167 129169 8171 17882 55697 :=
  r.join (j11516 r d) (j11517 r d) 125167 129169 (by decide +kernel)
theorem j11519 (r : Rules) (d : Data r) : r.good 125167 127549 1973 17882 90380 :=
  r.join (j11515 r d) (j11518 r d) 125167 127549 (by decide +kernel)
theorem j11520 (r : Rules) (d : Data r) : r.good 123476 141004 28201 33488 30538 :=
  r.join (g3072_3328_4_4 r d) (g3328_3584_3_4 r d) 123476 141004 (by decide +kernel)
theorem j11521 (r : Rules) (d : Data r) : r.good 123476 133971 28201 38892 61545 :=
  r.join (j11520 r d) (j11367 r d) 123476 133971 (by decide +kernel)
theorem j11522 (r : Rules) (d : Data r) : r.good 123476 127944 17891 38892 120838 :=
  r.join (j11477 r d) (j11521 r d) 123476 127944 (by decide +kernel)
theorem j11523 (r : Rules) (d : Data r) : r.good 125167 127549 1973 38892 211218 :=
  r.join (j11519 r d) (j11522 r d) 125167 127549 (by decide +kernel)
theorem j11524 (r : Rules) (d : Data r) : r.good 124851 155611 38903 44274 31421 :=
  r.join (g4096_4352_3_3 r d) (g4352_4608_2_3 r d) 124851 155611 (by decide +kernel)
theorem j11525 (r : Rules) (d : Data r) : r.good 124851 132836 38903 49872 63211 :=
  r.join (j11524 r d) (j11026 r d) 124851 132836 (by decide +kernel)
theorem j11526 (r : Rules) (d : Data r) : r.good 124851 132836 38903 60962 127746 :=
  r.join (j11525 r d) (j11485 r d) 124851 132836 (by decide +kernel)
theorem j11527 (r : Rules) (d : Data r) : r.good 124851 127677 38903 84048 259960 :=
  r.join (j11526 r d) (j11443 r d) 124851 127677 (by decide +kernel)
theorem j11528 (r : Rules) (d : Data r) : r.good 125167 127549 1973 84048 471178 :=
  r.join (j11523 r d) (j11527 r d) 125167 127549 (by decide +kernel)
theorem j11529 (r : Rules) (d : Data r) : r.good 125243 239305 119653 125244 33193 :=
  r.join (g11264_11520_1_1 r d) (g11520_11755_1_1 r d) 125243 239305 (by decide +kernel)
theorem j11530 (r : Rules) (d : Data r) : r.good 125243 215241 107621 125244 101973 :=
  r.join (j11447 r d) (j11529 r d) 125243 215241 (by decide +kernel)
theorem j11531 (r : Rules) (d : Data r) : r.good 125243 168105 84053 125244 237492 :=
  r.join (j11187 r d) (j11530 r d) 125243 168105 (by decide +kernel)
theorem j11532 (r : Rules) (d : Data r) : r.good 125243 127549 1973 125244 708670 :=
  r.join (j11528 r d) (j11531 r d) 125243 127549 (by decide +kernel)
theorem block300 (r : Rules) (d : Data r) : r.cover 125254 127203 :=
  r.finish (j11532 r d) 125254 127203 55 (by decide +kernel)
theorem j11533 (r : Rules) (d : Data r) : r.good 126941 129154 1987 2130 924 :=
  r.join (g298_312_61_64 r d) (g312_319_59_62 r d) 126941 129154 (by decide +kernel)
theorem j11534 (r : Rules) (d : Data r) : r.good 126382 129976 2131 2282 799 :=
  r.join (g319_326_58_60 r d) (g326_338_55_58 r d) 126382 129976 (by decide +kernel)
theorem j11535 (r : Rules) (d : Data r) : r.good 126950 129372 2371 2540 855 :=
  r.join (g349_360_52_54 r d) (g360_370_50_52 r d) 126950 129372 (by decide +kernel)
theorem j11536 (r : Rules) (d : Data r) : r.good 126950 129372 2287 2540 1302 :=
  r.join (g338_349_53_56 r d) (j11535 r d) 126950 129372 (by decide +kernel)
theorem j11537 (r : Rules) (d : Data r) : r.good 126950 129372 2131 2540 2101 :=
  r.join (j11534 r d) (j11536 r d) 126950 129372 (by decide +kernel)
theorem j11538 (r : Rules) (d : Data r) : r.good 126950 129154 1987 2540 3025 :=
  r.join (j11533 r d) (j11537 r d) 126950 129154 (by decide +kernel)
theorem j11539 (r : Rules) (d : Data r) : r.good 126101 129692 2543 2790 1410 :=
  r.join (g370_388_47_50 r d) (g388_404_45_48 r d) 126101 129692 (by decide +kernel)
theorem j11540 (r : Rules) (d : Data r) : r.good 126042 130634 2791 3002 1103 :=
  r.join (g404_418_43_46 r d) (g418_430_42_44 r d) 126042 130634 (by decide +kernel)
theorem j11541 (r : Rules) (d : Data r) : r.good 126101 129692 2543 3002 2513 :=
  r.join (j11539 r d) (j11540 r d) 126101 129692 (by decide +kernel)
theorem j11542 (r : Rules) (d : Data r) : r.good 126274 129472 3011 3324 1721 :=
  r.join (g430_451_39_42 r d) (g451_467_38_40 r d) 126274 129472 (by decide +kernel)
theorem j11543 (r : Rules) (d : Data r) : r.good 126612 129830 3329 3674 2071 :=
  r.join (g467_490_36_38 r d) (g490_512_34_36 r d) 126612 129830 (by decide +kernel)
theorem j11544 (r : Rules) (d : Data r) : r.good 126612 129472 3011 3674 3792 :=
  r.join (j11542 r d) (j11543 r d) 126612 129472 (by decide +kernel)
theorem j11545 (r : Rules) (d : Data r) : r.good 126612 129472 2543 3674 6305 :=
  r.join (j11541 r d) (j11544 r d) 126612 129472 (by decide +kernel)
theorem j11546 (r : Rules) (d : Data r) : r.good 126950 129154 1987 3674 9330 :=
  r.join (j11538 r d) (j11545 r d) 126950 129154 (by decide +kernel)
theorem j11547 (r : Rules) (d : Data r) : r.good 125728 129722 3677 4160 2864 :=
  r.join (g512_544_32_35 r d) (g544_572_30_32 r d) 125728 129722 (by decide +kernel)
theorem j11548 (r : Rules) (d : Data r) : r.good 125728 129486 3677 4598 5186 :=
  r.join (j11547 r d) (g572_621_27_30 r d) 125728 129486 (by decide +kernel)
theorem j11549 (r : Rules) (d : Data r) : r.good 124499 130007 4937 5852 5403 :=
  r.join (g658_713_23_26 r d) (g713_768_21_23 r d) 124499 130007 (by decide +kernel)
theorem j11550 (r : Rules) (d : Data r) : r.good 124499 130007 4603 5852 7211 :=
  r.join (g621_658_25_28 r d) (j11549 r d) 124499 130007 (by decide +kernel)
theorem j11551 (r : Rules) (d : Data r) : r.good 125728 129486 3677 5852 12397 :=
  r.join (j11548 r d) (j11550 r d) 125728 129486 (by decide +kernel)
theorem j11552 (r : Rules) (d : Data r) : r.good 123811 131345 6397 8168 9696 :=
  r.join (g832_928_17_20 r d) (g928_1024_15_17 r d) 123811 131345 (by decide +kernel)
theorem j11553 (r : Rules) (d : Data r) : r.good 123811 131345 5857 8168 12917 :=
  r.join (g768_832_19_22 r d) (j11552 r d) 123811 131345 (by decide +kernel)
theorem j11554 (r : Rules) (d : Data r) : r.good 125728 129486 3677 8168 25314 :=
  r.join (j11551 r d) (j11553 r d) 125728 129486 (by decide +kernel)
theorem j11555 (r : Rules) (d : Data r) : r.good 126950 129154 1987 8168 34644 :=
  r.join (j11546 r d) (j11554 r d) 126950 129154 (by decide +kernel)
theorem j11556 (r : Rules) (d : Data r) : r.good 125556 130735 8171 12912 27229 :=
  r.join (g1024_1280_12_15 r d) (g1280_1536_9_12 r d) 125556 130735 (by decide +kernel)
theorem j11557 (r : Rules) (d : Data r) : r.good 125556 129169 8171 17882 55698 :=
  r.join (j11556 r d) (j11517 r d) 125556 129169 (by decide +kernel)
theorem j11558 (r : Rules) (d : Data r) : r.good 126950 129154 1987 17882 90342 :=
  r.join (j11555 r d) (j11557 r d) 126950 129154 (by decide +kernel)
theorem j11559 (r : Rules) (d : Data r) : r.good 112732 137777 22963 28184 29979 :=
  r.join (g2560_2816_4_5 r d) (g2816_3072_4_5 r d) 112732 137777 (by decide +kernel)
theorem j11560 (r : Rules) (d : Data r) : r.good 122394 137777 17891 28184 59293 :=
  r.join (j11476 r d) (j11559 r d) 122394 137777 (by decide +kernel)
theorem j11561 (r : Rules) (d : Data r) : r.good 123476 133971 17891 38892 120838 :=
  r.join (j11560 r d) (j11521 r d) 123476 133971 (by decide +kernel)
theorem j11562 (r : Rules) (d : Data r) : r.good 126950 129154 1987 38892 211180 :=
  r.join (j11558 r d) (j11561 r d) 126950 129154 (by decide +kernel)
theorem j11563 (r : Rules) (d : Data r) : r.good 66797 183002 61001 66798 32692 :=
  r.join (g6144_6400_1_2 r d) (g6400_6656_1_2 r d) 66797 183002 (by decide +kernel)
theorem j11564 (r : Rules) (d : Data r) : r.good 72469 133617 61001 72470 65638 :=
  r.join (j11563 r d) (j10322 r d) 72469 133617 (by decide +kernel)
theorem j11565 (r : Rules) (d : Data r) : r.good 84047 133617 61001 84048 132214 :=
  r.join (j11564 r d) (j10737 r d) 84047 133617 (by decide +kernel)
theorem j11566 (r : Rules) (d : Data r) : r.good 124851 132836 38903 84048 259960 :=
  r.join (j11526 r d) (j11565 r d) 124851 132836 (by decide +kernel)
theorem j11567 (r : Rules) (d : Data r) : r.good 126950 129154 1987 84048 471140 :=
  r.join (j11562 r d) (j11566 r d) 126950 129154 (by decide +kernel)
theorem j11568 (r : Rules) (d : Data r) : r.good 125507 239305 119653 125508 34616 :=
  r.join (g11264_11520_1_1 r d) (g11520_11776_1_1 r d) 125507 239305 (by decide +kernel)
theorem j11569 (r : Rules) (d : Data r) : r.good 127189 239305 119653 127190 43902 :=
  r.join (j11568 r d) (g11776_11913_1_1 r d) 127189 239305 (by decide +kernel)
theorem j11570 (r : Rules) (d : Data r) : r.good 127189 215241 107621 127190 112682 :=
  r.join (j11447 r d) (j11569 r d) 127189 215241 (by decide +kernel)
theorem j11571 (r : Rules) (d : Data r) : r.good 127189 168105 84053 127190 248201 :=
  r.join (j11187 r d) (j11570 r d) 127189 168105 (by decide +kernel)
theorem j11572 (r : Rules) (d : Data r) : r.good 127189 129154 1987 127190 719341 :=
  r.join (j11567 r d) (j11571 r d) 127189 129154 (by decide +kernel)
theorem block301 (r : Rules) (d : Data r) : r.cover 127204 129153 :=
  r.finish (j11572 r d) 127204 129153 55 (by decide +kernel)
theorem j11573 (r : Rules) (d : Data r) : r.good 128818 131820 2161 2310 756 :=
  r.join (g324_330_58_60 r d) (g330_342_55_58 r d) 128818 131820 (by decide +kernel)
theorem j11574 (r : Rules) (d : Data r) : r.good 128818 131820 2113 2310 1021 :=
  r.join (g317_324_59_62 r d) (j11573 r d) 128818 131820 (by decide +kernel)
theorem j11575 (r : Rules) (d : Data r) : r.good 128682 131394 2311 2460 851 :=
  r.join (g342_353_54_56 r d) (g353_363_52_54 r d) 128682 131394 (by decide +kernel)
theorem j11576 (r : Rules) (d : Data r) : r.good 127550 132963 2467 2648 723 :=
  r.join (g363_373_50_53 r d) (g373_382_48_51 r d) 127550 132963 (by decide +kernel)
theorem j11577 (r : Rules) (d : Data r) : r.good 128682 131394 2311 2648 1574 :=
  r.join (j11575 r d) (j11576 r d) 128682 131394 (by decide +kernel)
theorem j11578 (r : Rules) (d : Data r) : r.good 128818 131394 2113 2648 2595 :=
  r.join (j11574 r d) (j11577 r d) 128818 131394 (by decide +kernel)
theorem j11579 (r : Rules) (d : Data r) : r.good 128818 131104 2017 2648 3167 :=
  r.join (g304_317_61_64 r d) (j11578 r d) 128818 131104 (by decide +kernel)
theorem j11580 (r : Rules) (d : Data r) : r.good 128565 131605 2749 2970 1193 :=
  r.join (g399_414_45_47 r d) (g414_427_43_45 r d) 128565 131605 (by decide +kernel)
theorem j11581 (r : Rules) (d : Data r) : r.good 128827 131605 2657 2970 1967 :=
  r.join (g382_399_47_49 r d) (j11580 r d) 128827 131605 (by decide +kernel)
theorem j11582 (r : Rules) (d : Data r) : r.good 128555 131821 3253 3674 2538 :=
  r.join (g457_485_37_40 r d) (g485_512_35_37 r d) 128555 131821 (by decide +kernel)
theorem j11583 (r : Rules) (d : Data r) : r.good 128555 131821 3079 3674 3421 :=
  r.join (g438_457_39_42 r d) (j11582 r d) 128555 131821 (by decide +kernel)
theorem j11584 (r : Rules) (d : Data r) : r.good 128814 131821 2971 3674 3883 :=
  r.join (g427_438_42_44 r d) (j11583 r d) 128814 131821 (by decide +kernel)
theorem j11585 (r : Rules) (d : Data r) : r.good 128827 131605 2657 3674 5850 :=
  r.join (j11581 r d) (j11584 r d) 128827 131605 (by decide +kernel)
theorem j11586 (r : Rules) (d : Data r) : r.good 128827 131104 2017 3674 9017 :=
  r.join (j11579 r d) (j11585 r d) 128827 131104 (by decide +kernel)
theorem j11587 (r : Rules) (d : Data r) : r.good 128929 132371 3677 4160 2864 :=
  r.join (g512_544_32_35 r d) (g544_572_31_33 r d) 128929 132371 (by decide +kernel)
theorem j11588 (r : Rules) (d : Data r) : r.good 128929 132371 3677 4598 5235 :=
  r.join (j11587 r d) (g572_621_28_31 r d) 128929 132371 (by decide +kernel)
theorem j11589 (r : Rules) (d : Data r) : r.good 128722 133298 4937 5852 5403 :=
  r.join (g658_713_23_26 r d) (g713_768_22_24 r d) 128722 133298 (by decide +kernel)
theorem j11590 (r : Rules) (d : Data r) : r.good 128722 133298 4603 5852 7211 :=
  r.join (g621_658_26_28 r d) (j11589 r d) 128722 133298 (by decide +kernel)
theorem j11591 (r : Rules) (d : Data r) : r.good 128929 132371 3677 5852 12446 :=
  r.join (j11588 r d) (j11590 r d) 128929 132371 (by decide +kernel)
theorem j11592 (r : Rules) (d : Data r) : r.good 127780 131345 5857 8168 12917 :=
  r.join (g768_832_20_22 r d) (j11552 r d) 127780 131345 (by decide +kernel)
theorem j11593 (r : Rules) (d : Data r) : r.good 128929 131345 3677 8168 25363 :=
  r.join (j11591 r d) (j11592 r d) 128929 131345 (by decide +kernel)
theorem j11594 (r : Rules) (d : Data r) : r.good 128929 131104 2017 8168 34380 :=
  r.join (j11586 r d) (j11593 r d) 128929 131104 (by decide +kernel)
theorem j11595 (r : Rules) (d : Data r) : r.good 125556 138906 8171 10464 13391 :=
  r.join (g1024_1152_13_16 r d) (g1152_1280_12_14 r d) 125556 138906 (by decide +kernel)
theorem j11596 (r : Rules) (d : Data r) : r.good 129110 136200 8171 12912 27228 :=
  r.join (j11595 r d) (g1280_1536_10_12 r d) 129110 136200 (by decide +kernel)
theorem j11597 (r : Rules) (d : Data r) : r.good 125167 138230 12917 17882 28469 :=
  r.join (g1536_1792_8_10 r d) (g1792_2048_7_8 r d) 125167 138230 (by decide +kernel)
theorem j11598 (r : Rules) (d : Data r) : r.good 129110 136200 8171 17882 55697 :=
  r.join (j11596 r d) (j11597 r d) 129110 136200 (by decide +kernel)
theorem j11599 (r : Rules) (d : Data r) : r.good 129110 131104 2017 17882 90077 :=
  r.join (j11594 r d) (j11598 r d) 129110 131104 (by decide +kernel)
theorem j11600 (r : Rules) (d : Data r) : r.good 127915 137777 22963 28184 29979 :=
  r.join (g2560_2816_5_5 r d) (g2816_3072_4_5 r d) 127915 137777 (by decide +kernel)
theorem j11601 (r : Rules) (d : Data r) : r.good 127915 137777 17891 28184 59293 :=
  r.join (j11476 r d) (j11600 r d) 127915 137777 (by decide +kernel)
theorem j11602 (r : Rules) (d : Data r) : r.good 127915 133971 17891 38892 120838 :=
  r.join (j11601 r d) (j11521 r d) 127915 133971 (by decide +kernel)
theorem j11603 (r : Rules) (d : Data r) : r.good 129110 131104 2017 38892 210915 :=
  r.join (j11599 r d) (j11602 r d) 129110 131104 (by decide +kernel)
theorem j11604 (r : Rules) (d : Data r) : r.good 127646 183002 61001 66798 32692 :=
  r.join (g6144_6400_2_2 r d) (g6400_6656_1_2 r d) 127646 183002 (by decide +kernel)
theorem j11605 (r : Rules) (d : Data r) : r.good 127646 133617 61001 72470 65638 :=
  r.join (j11604 r d) (j10322 r d) 127646 133617 (by decide +kernel)
theorem j11606 (r : Rules) (d : Data r) : r.good 127646 133617 61001 84048 132214 :=
  r.join (j11605 r d) (j10737 r d) 127646 133617 (by decide +kernel)
theorem j11607 (r : Rules) (d : Data r) : r.good 127646 132836 38903 84048 259960 :=
  r.join (j11526 r d) (j11606 r d) 127646 132836 (by decide +kernel)
theorem j11608 (r : Rules) (d : Data r) : r.good 129110 131104 2017 84048 470875 :=
  r.join (j11603 r d) (j11607 r d) 129110 131104 (by decide +kernel)
theorem j11609 (r : Rules) (d : Data r) : r.good 129127 251017 125509 129128 21163 :=
  r.join (g11776_12032_1_1 r d) (g12032_12088_1_1 r d) 129127 251017 (by decide +kernel)
theorem j11610 (r : Rules) (d : Data r) : r.good 129127 239305 119653 129128 55779 :=
  r.join (j11568 r d) (j11609 r d) 129127 239305 (by decide +kernel)
theorem j11611 (r : Rules) (d : Data r) : r.good 129127 215241 107621 129128 124559 :=
  r.join (j11447 r d) (j11610 r d) 129127 215241 (by decide +kernel)
theorem j11612 (r : Rules) (d : Data r) : r.good 129127 168105 84053 129128 260078 :=
  r.join (j11187 r d) (j11611 r d) 129127 168105 (by decide +kernel)
theorem j11613 (r : Rules) (d : Data r) : r.good 129127 131104 2017 129128 730953 :=
  r.join (j11608 r d) (j11612 r d) 129127 131104 (by decide +kernel)
theorem block302 (r : Rules) (d : Data r) : r.cover 129154 131103 :=
  r.finish (j11613 r d) 129154 131103 56 (by decide +kernel)
theorem j11614 (r : Rules) (d : Data r) : r.good 130359 134626 2141 2288 755 :=
  r.join (g321_327_59_62 r d) (g327_339_57_60 r d) 130359 134626 (by decide +kernel)
theorem j11615 (r : Rules) (d : Data r) : r.good 130359 133444 2053 2288 1328 :=
  r.join (g308_321_61_64 r d) (j11614 r d) 130359 133444 (by decide +kernel)
theorem j11616 (r : Rules) (d : Data r) : r.good 131050 134584 2447 2622 768 :=
  r.join (g361_371_51_54 r d) (g371_380_50_52 r d) 131050 134584 (by decide +kernel)
theorem j11617 (r : Rules) (d : Data r) : r.good 131050 133111 2377 2622 1217 :=
  r.join (g350_361_53_55 r d) (j11616 r d) 131050 133111 (by decide +kernel)
theorem j11618 (r : Rules) (d : Data r) : r.good 131050 133111 2293 2622 1664 :=
  r.join (g339_350_55_58 r d) (j11617 r d) 131050 133111 (by decide +kernel)
theorem j11619 (r : Rules) (d : Data r) : r.good 131050 133111 2053 2622 2992 :=
  r.join (j11615 r d) (j11618 r d) 131050 133111 (by decide +kernel)
theorem j11620 (r : Rules) (d : Data r) : r.good 130778 133818 2731 2958 1193 :=
  r.join (g397_412_46_48 r d) (g412_425_44_46 r d) 130778 133818 (by decide +kernel)
theorem j11621 (r : Rules) (d : Data r) : r.good 130992 133818 2633 2958 1922 :=
  r.join (g380_397_48_50 r d) (j11620 r d) 130992 133818 (by decide +kernel)
theorem j11622 (r : Rules) (d : Data r) : r.good 130454 133097 3169 3674 3004 :=
  r.join (g447_480_38_41 r d) (g480_512_35_38 r d) 130454 133097 (by decide +kernel)
theorem j11623 (r : Rules) (d : Data r) : r.good 130454 133097 2963 3674 3976 :=
  r.join (g425_447_41_44 r d) (j11622 r d) 130454 133097 (by decide +kernel)
theorem j11624 (r : Rules) (d : Data r) : r.good 130992 133097 2633 3674 5898 :=
  r.join (j11621 r d) (j11623 r d) 130992 133097 (by decide +kernel)
theorem j11625 (r : Rules) (d : Data r) : r.good 131050 133097 2053 3674 8890 :=
  r.join (j11619 r d) (j11624 r d) 131050 133097 (by decide +kernel)
theorem j11626 (r : Rules) (d : Data r) : r.good 129657 133653 3677 4160 2864 :=
  r.join (g512_544_33_36 r d) (g544_572_31_33 r d) 129657 133653 (by decide +kernel)
theorem j11627 (r : Rules) (d : Data r) : r.good 129657 133653 3677 4598 5235 :=
  r.join (j11626 r d) (g572_621_28_31 r d) 129657 133653 (by decide +kernel)
theorem j11628 (r : Rules) (d : Data r) : r.good 130825 133486 4603 5852 7211 :=
  r.join (g621_695_25_28 r d) (g695_768_22_25 r d) 130825 133486 (by decide +kernel)
theorem j11629 (r : Rules) (d : Data r) : r.good 130825 133486 3677 5852 12446 :=
  r.join (j11627 r d) (j11628 r d) 130825 133486 (by decide +kernel)
theorem j11630 (r : Rules) (d : Data r) : r.good 131094 134336 6397 8168 9800 :=
  r.join (g832_928_18_20 r d) (g928_1024_16_18 r d) 131094 134336 (by decide +kernel)
theorem j11631 (r : Rules) (d : Data r) : r.good 131094 134336 5857 8168 13021 :=
  r.join (g768_832_20_22 r d) (j11630 r d) 131094 134336 (by decide +kernel)
theorem j11632 (r : Rules) (d : Data r) : r.good 131094 133486 3677 8168 25467 :=
  r.join (j11629 r d) (j11631 r d) 131094 133486 (by decide +kernel)
theorem j11633 (r : Rules) (d : Data r) : r.good 131094 133097 2053 8168 34357 :=
  r.join (j11625 r d) (j11632 r d) 131094 133097 (by decide +kernel)
theorem j11634 (r : Rules) (d : Data r) : r.good 130466 138906 8171 10464 13391 :=
  r.join (g1024_1152_14_16 r d) (g1152_1280_12_14 r d) 130466 138906 (by decide +kernel)
theorem j11635 (r : Rules) (d : Data r) : r.good 130466 136200 8171 12912 27228 :=
  r.join (j11634 r d) (g1280_1536_10_12 r d) 130466 136200 (by decide +kernel)
theorem j11636 (r : Rules) (d : Data r) : r.good 130466 136200 8171 17882 55697 :=
  r.join (j11635 r d) (j11597 r d) 130466 136200 (by decide +kernel)
theorem j11637 (r : Rules) (d : Data r) : r.good 131094 133097 2053 17882 90054 :=
  r.join (j11633 r d) (j11636 r d) 131094 133097 (by decide +kernel)
theorem j11638 (r : Rules) (d : Data r) : r.good 131094 133097 2053 38892 210892 :=
  r.join (j11637 r d) (j11602 r d) 131094 133097 (by decide +kernel)
theorem j11639 (r : Rules) (d : Data r) : r.good 99742 141446 44279 49872 31790 :=
  r.join (g4608_4864_2_3 r d) (g4864_5120_2_2 r d) 99742 141446 (by decide +kernel)
theorem j11640 (r : Rules) (d : Data r) : r.good 124851 141446 38903 49872 63211 :=
  r.join (j11524 r d) (j11639 r d) 124851 141446 (by decide +kernel)
theorem j11641 (r : Rules) (d : Data r) : r.good 124851 141446 38903 60962 127746 :=
  r.join (j11640 r d) (j11485 r d) 124851 141446 (by decide +kernel)
theorem j11642 (r : Rules) (d : Data r) : r.good 127646 133617 38903 84048 259960 :=
  r.join (j11641 r d) (j11606 r d) 127646 133617 (by decide +kernel)
theorem j11643 (r : Rules) (d : Data r) : r.good 131094 133097 2053 84048 470852 :=
  r.join (j11638 r d) (j11642 r d) 131094 133097 (by decide +kernel)
theorem j11644 (r : Rules) (d : Data r) : r.good 131101 251017 125509 131102 32240 :=
  r.join (g11776_12032_1_1 r d) (g12032_12251_1_1 r d) 131101 251017 (by decide +kernel)
theorem j11645 (r : Rules) (d : Data r) : r.good 131101 239305 119653 131102 66856 :=
  r.join (j11568 r d) (j11644 r d) 131101 239305 (by decide +kernel)
theorem j11646 (r : Rules) (d : Data r) : r.good 131101 215241 107621 131102 135636 :=
  r.join (j11447 r d) (j11645 r d) 131101 215241 (by decide +kernel)
theorem j11647 (r : Rules) (d : Data r) : r.good 131101 168105 84053 131102 271155 :=
  r.join (j11187 r d) (j11646 r d) 131101 168105 (by decide +kernel)
theorem j11648 (r : Rules) (d : Data r) : r.good 131101 133097 2053 131102 742007 :=
  r.join (j11643 r d) (j11647 r d) 131101 133097 (by decide +kernel)
theorem block303 (r : Rules) (d : Data r) : r.cover 131104 133054 :=
  r.finish (j11648 r d) 131104 133054 56 (by decide +kernel)
theorem j11649 (r : Rules) (d : Data r) : r.good 131613 136142 2161 2310 756 :=
  r.join (g324_330_59_62 r d) (g330_342_57_60 r d) 131613 136142 (by decide +kernel)
theorem j11650 (r : Rules) (d : Data r) : r.good 131613 135264 2081 2310 1330 :=
  r.join (g311_324_61_64 r d) (j11649 r d) 131613 135264 (by decide +kernel)
theorem j11651 (r : Rules) (d : Data r) : r.good 132786 135684 2389 2552 810 :=
  r.join (g353_363_54_56 r d) (g363_373_52_54 r d) 132786 135684 (by decide +kernel)
theorem j11652 (r : Rules) (d : Data r) : r.good 132786 135684 2311 2552 1302 :=
  r.join (g342_353_55_58 r d) (j11651 r d) 132786 135684 (by decide +kernel)
theorem j11653 (r : Rules) (d : Data r) : r.good 132786 135264 2081 2552 2632 :=
  r.join (j11650 r d) (j11652 r d) 132786 135264 (by decide +kernel)
theorem j11654 (r : Rules) (d : Data r) : r.good 131647 137346 2699 2918 1282 :=
  r.join (g391_407_47_50 r d) (g407_421_45_48 r d) 131647 137346 (by decide +kernel)
theorem j11655 (r : Rules) (d : Data r) : r.good 131957 135520 2557 2918 2009 :=
  r.join (g373_391_49_52 r d) (j11654 r d) 131957 135520 (by decide +kernel)
theorem j11656 (r : Rules) (d : Data r) : r.good 132228 135056 3217 3674 2725 :=
  r.join (g453_483_38_41 r d) (g483_512_36_38 r d) 132228 135056 (by decide +kernel)
theorem j11657 (r : Rules) (d : Data r) : r.good 132228 135056 3037 3674 3653 :=
  r.join (g433_453_41_44 r d) (j11656 r d) 132228 135056 (by decide +kernel)
theorem j11658 (r : Rules) (d : Data r) : r.good 133012 135056 2927 3674 4160 :=
  r.join (g421_433_44_46 r d) (j11657 r d) 133012 135056 (by decide +kernel)
theorem j11659 (r : Rules) (d : Data r) : r.good 133012 135056 2557 3674 6169 :=
  r.join (j11655 r d) (j11658 r d) 133012 135056 (by decide +kernel)
theorem j11660 (r : Rules) (d : Data r) : r.good 133012 135056 2081 3674 8801 :=
  r.join (j11653 r d) (j11659 r d) 133012 135056 (by decide +kernel)
theorem j11661 (r : Rules) (d : Data r) : r.good 129657 136048 3677 4160 2864 :=
  r.join (g512_544_33_36 r d) (g544_572_31_34 r d) 129657 136048 (by decide +kernel)
theorem j11662 (r : Rules) (d : Data r) : r.good 131730 136306 4177 4760 3249 :=
  r.join (g572_597_30_32 r d) (g597_640_27_30 r d) 131730 136306 (by decide +kernel)
theorem j11663 (r : Rules) (d : Data r) : r.good 131730 136048 3677 4760 6113 :=
  r.join (j11661 r d) (j11662 r d) 131730 136048 (by decide +kernel)
theorem j11664 (r : Rules) (d : Data r) : r.good 130776 135620 5023 5852 4715 :=
  r.join (g672_720_24_26 r d) (g720_768_22_24 r d) 130776 135620 (by decide +kernel)
theorem j11665 (r : Rules) (d : Data r) : r.good 130776 135620 4783 5852 6284 :=
  r.join (g640_672_26_28 r d) (j11664 r d) 130776 135620 (by decide +kernel)
theorem j11666 (r : Rules) (d : Data r) : r.good 131730 135620 3677 5852 12397 :=
  r.join (j11663 r d) (j11665 r d) 131730 135620 (by decide +kernel)
theorem j11667 (r : Rules) (d : Data r) : r.good 131094 138642 6397 8168 9800 :=
  r.join (g832_928_18_21 r d) (g928_1024_16_18 r d) 131094 138642 (by decide +kernel)
theorem j11668 (r : Rules) (d : Data r) : r.good 131094 138642 5857 8168 12971 :=
  r.join (g768_832_20_23 r d) (j11667 r d) 131094 138642 (by decide +kernel)
theorem j11669 (r : Rules) (d : Data r) : r.good 131730 135620 3677 8168 25368 :=
  r.join (j11666 r d) (j11668 r d) 131730 135620 (by decide +kernel)
theorem j11670 (r : Rules) (d : Data r) : r.good 133012 135056 2081 8168 34169 :=
  r.join (j11660 r d) (j11669 r d) 133012 135056 (by decide +kernel)
theorem j11671 (r : Rules) (d : Data r) : r.good 133012 135056 2081 17882 89866 :=
  r.join (j11670 r d) (j11636 r d) 133012 135056 (by decide +kernel)
theorem j11672 (r : Rules) (d : Data r) : r.good 116673 144763 33493 38892 31007 :=
  r.join (g3584_3840_3_4 r d) (g3840_4096_3_3 r d) 116673 144763 (by decide +kernel)
theorem j11673 (r : Rules) (d : Data r) : r.good 123476 141004 28201 38892 61545 :=
  r.join (j11520 r d) (j11672 r d) 123476 141004 (by decide +kernel)
theorem j11674 (r : Rules) (d : Data r) : r.good 127915 137777 17891 38892 120838 :=
  r.join (j11601 r d) (j11673 r d) 127915 137777 (by decide +kernel)
theorem j11675 (r : Rules) (d : Data r) : r.good 133012 135056 2081 38892 210704 :=
  r.join (j11671 r d) (j11674 r d) 133012 135056 (by decide +kernel)
theorem j11676 (r : Rules) (d : Data r) : r.good 132819 155611 38903 44274 31421 :=
  r.join (g4096_4352_3_3 r d) (g4352_4608_3_3 r d) 132819 155611 (by decide +kernel)
theorem j11677 (r : Rules) (d : Data r) : r.good 132819 141446 38903 49872 63211 :=
  r.join (j11676 r d) (j11639 r d) 132819 141446 (by decide +kernel)
theorem j11678 (r : Rules) (d : Data r) : r.good 132819 141446 38903 60962 127746 :=
  r.join (j11677 r d) (j11485 r d) 132819 141446 (by decide +kernel)
theorem j11679 (r : Rules) (d : Data r) : r.good 72469 139477 66809 72470 32946 :=
  r.join (g6656_6912_1_2 r d) (g6912_7168_1_1 r d) 72469 139477 (by decide +kernel)
theorem j11680 (r : Rules) (d : Data r) : r.good 127646 139477 61001 72470 65638 :=
  r.join (j11604 r d) (j11679 r d) 127646 139477 (by decide +kernel)
theorem j11681 (r : Rules) (d : Data r) : r.good 127646 139477 61001 84048 132214 :=
  r.join (j11680 r d) (j10737 r d) 127646 139477 (by decide +kernel)
theorem j11682 (r : Rules) (d : Data r) : r.good 132819 139477 38903 84048 259960 :=
  r.join (j11678 r d) (j11681 r d) 132819 139477 (by decide +kernel)
theorem j11683 (r : Rules) (d : Data r) : r.good 133012 135056 2081 84048 470664 :=
  r.join (j11675 r d) (j11682 r d) 133012 135056 (by decide +kernel)
theorem j11684 (r : Rules) (d : Data r) : r.good 131543 251017 125509 131544 34756 :=
  r.join (g11776_12032_1_1 r d) (g12032_12288_1_1 r d) 131543 251017 (by decide +kernel)
theorem j11685 (r : Rules) (d : Data r) : r.good 131543 239305 119653 131544 69372 :=
  r.join (j11568 r d) (j11684 r d) 131543 239305 (by decide +kernel)
theorem j11686 (r : Rules) (d : Data r) : r.good 131543 215241 107621 131544 138152 :=
  r.join (j11447 r d) (j11685 r d) 131543 215241 (by decide +kernel)
theorem j11687 (r : Rules) (d : Data r) : r.good 131543 168105 84053 131544 273671 :=
  r.join (j11187 r d) (j11686 r d) 131543 168105 (by decide +kernel)
theorem j11688 (r : Rules) (d : Data r) : r.good 133051 168105 84053 133052 282450 :=
  r.join (j11687 r d) (g12288_12417_1_1 r d) 133051 168105 (by decide +kernel)
theorem j11689 (r : Rules) (d : Data r) : r.good 133051 135056 2081 133052 753114 :=
  r.join (j11683 r d) (j11688 r d) 133051 135056 (by decide +kernel)
theorem block304 (r : Rules) (d : Data r) : r.cover 133055 135004 :=
  r.finish (j11689 r d) 133055 135004 56 (by decide +kernel)
theorem j11690 (r : Rules) (d : Data r) : r.good 134993 137214 2111 2298 1065 :=
  r.join (g316_329_61_64 r d) (g329_341_58_61 r d) 134993 137214 (by decide +kernel)
theorem j11691 (r : Rules) (d : Data r) : r.good 134585 137703 2383 2550 765 :=
  r.join (g352_362_55_57 r d) (g362_372_52_55 r d) 134585 137703 (by decide +kernel)
theorem j11692 (r : Rules) (d : Data r) : r.good 134585 137703 2309 2550 1212 :=
  r.join (g341_352_56_59 r d) (j11691 r d) 134585 137703 (by decide +kernel)
theorem j11693 (r : Rules) (d : Data r) : r.good 134993 137214 2111 2550 2277 :=
  r.join (j11690 r d) (j11692 r d) 134993 137214 (by decide +kernel)
theorem j11694 (r : Rules) (d : Data r) : r.good 134256 137248 2693 2910 1326 :=
  r.join (g390_406_48_50 r d) (g406_420_46_48 r d) 134256 137248 (by decide +kernel)
theorem j11695 (r : Rules) (d : Data r) : r.good 134450 137248 2551 2910 2098 :=
  r.join (g372_390_50_53 r d) (j11694 r d) 134450 137248 (by decide +kernel)
end PiIntegral.Bulk

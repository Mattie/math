module

public import classify.finite.GeneratedJoin11

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j7036 (r : Rules) (d : Data r) : r.good 17267 17602 521 618 581 :=
  r.join (j7030 r d) (j7035 r d) 17267 17602 (by decide +kernel)
theorem j7037 (r : Rules) (d : Data r) : r.good 17037 17667 619 632 74 :=
  r.join (g112_113_27_28 r d) (g113_114_27_27 r d) 17037 17667 (by decide +kernel)
theorem j7038 (r : Rules) (d : Data r) : r.good 16718 17947 641 644 74 :=
  r.join (g114_115_26_27 r d) (g115_116_26_27 r d) 16718 17947 (by decide +kernel)
theorem j7039 (r : Rules) (d : Data r) : r.good 17037 17667 619 644 148 :=
  r.join (j7037 r d) (j7038 r d) 17037 17667 (by decide +kernel)
theorem j7040 (r : Rules) (d : Data r) : r.good 17186 17630 647 662 149 :=
  r.join (g116_117_26_27 r d) (g117_120_26_26 r d) 17186 17630 (by decide +kernel)
theorem j7041 (r : Rules) (d : Data r) : r.good 17186 17630 619 662 297 :=
  r.join (j7039 r d) (j7040 r d) 17186 17630 (by decide +kernel)
theorem j7042 (r : Rules) (d : Data r) : r.good 17075 17601 677 692 112 :=
  r.join (g121_123_25_25 r d) (g123_124_24_25 r d) 17075 17601 (by decide +kernel)
theorem j7043 (r : Rules) (d : Data r) : r.good 17075 17601 673 692 149 :=
  r.join (g120_121_25_26 r d) (j7042 r d) 17075 17601 (by decide +kernel)
theorem j7044 (r : Rules) (d : Data r) : r.good 17256 17524 701 728 151 :=
  r.join (g124_127_24_24 r d) (g127_128_23_24 r d) 17256 17524 (by decide +kernel)
theorem j7045 (r : Rules) (d : Data r) : r.good 17256 17524 673 728 300 :=
  r.join (j7043 r d) (j7044 r d) 17256 17524 (by decide +kernel)
theorem j7046 (r : Rules) (d : Data r) : r.good 17256 17524 619 728 597 :=
  r.join (j7041 r d) (j7045 r d) 17256 17524 (by decide +kernel)
theorem j7047 (r : Rules) (d : Data r) : r.good 17267 17524 521 728 1178 :=
  r.join (j7036 r d) (j7046 r d) 17267 17524 (by decide +kernel)
theorem j7048 (r : Rules) (d : Data r) : r.good 17267 17517 317 728 2105 :=
  r.join (j7025 r d) (j7047 r d) 17267 17517 (by decide +kernel)
theorem j7049 (r : Rules) (d : Data r) : r.good 17267 17517 271 728 2332 :=
  r.join (j6997 r d) (j7048 r d) 17267 17517 (by decide +kernel)
theorem j7050 (r : Rules) (d : Data r) : r.good 17089 17831 743 752 76 :=
  r.join (g130_131_23_23 r d) (g131_132_22_23 r d) 17089 17831 (by decide +kernel)
theorem j7051 (r : Rules) (d : Data r) : r.good 17089 17591 733 752 152 :=
  r.join (g128_130_23_23 r d) (j7050 r d) 17089 17591 (by decide +kernel)
theorem j7052 (r : Rules) (d : Data r) : r.good 16742 18167 757 762 76 :=
  r.join (g132_133_22_23 r d) (g133_134_22_23 r d) 16742 18167 (by decide +kernel)
theorem j7053 (r : Rules) (d : Data r) : r.good 17006 17686 757 774 152 :=
  r.join (j7052 r d) (g134_136_22_22 r d) 17006 17686 (by decide +kernel)
theorem j7054 (r : Rules) (d : Data r) : r.good 17089 17591 733 774 304 :=
  r.join (j7051 r d) (j7053 r d) 17089 17591 (by decide +kernel)
theorem j7055 (r : Rules) (d : Data r) : r.good 17241 17533 797 824 192 :=
  r.join (g137_141_21_21 r d) (g141_142_20_21 r d) 17241 17533 (by decide +kernel)
theorem j7056 (r : Rules) (d : Data r) : r.good 16580 18193 827 830 76 :=
  r.join (g142_143_20_21 r d) (g143_144_20_21 r d) 16580 18193 (by decide +kernel)
theorem j7057 (r : Rules) (d : Data r) : r.good 17241 17533 797 830 268 :=
  r.join (j7055 r d) (j7056 r d) 17241 17533 (by decide +kernel)
theorem j7058 (r : Rules) (d : Data r) : r.good 17241 17533 787 830 306 :=
  r.join (g136_137_21_22 r d) (j7057 r d) 17241 17533 (by decide +kernel)
theorem j7059 (r : Rules) (d : Data r) : r.good 17241 17533 733 830 610 :=
  r.join (j7054 r d) (j7058 r d) 17241 17533 (by decide +kernel)
theorem j7060 (r : Rules) (d : Data r) : r.good 17260 17618 839 864 194 :=
  r.join (g144_148_20_20 r d) (g148_149_20_20 r d) 17260 17618 (by decide +kernel)
theorem j7061 (r : Rules) (d : Data r) : r.good 17233 17539 877 908 195 :=
  r.join (g149_153_19_19 r d) (g153_154_19_19 r d) 17233 17539 (by decide +kernel)
theorem j7062 (r : Rules) (d : Data r) : r.good 16542 18219 911 920 78 :=
  r.join (g154_155_18_19 r d) (g155_156_18_19 r d) 16542 18219 (by decide +kernel)
theorem j7063 (r : Rules) (d : Data r) : r.good 17046 17650 911 948 235 :=
  r.join (j7062 r d) (g156_160_18_18 r d) 17046 17650 (by decide +kernel)
theorem j7064 (r : Rules) (d : Data r) : r.good 17233 17539 877 948 430 :=
  r.join (j7061 r d) (j7063 r d) 17233 17539 (by decide +kernel)
theorem j7065 (r : Rules) (d : Data r) : r.good 17260 17539 839 948 624 :=
  r.join (j7060 r d) (j7064 r d) 17260 17539 (by decide +kernel)
theorem j7066 (r : Rules) (d : Data r) : r.good 17260 17533 733 948 1234 :=
  r.join (j7059 r d) (j7065 r d) 17260 17533 (by decide +kernel)
theorem j7067 (r : Rules) (d : Data r) : r.good 17154 18106 953 968 78 :=
  r.join (g160_161_18_18 r d) (g161_162_17_18 r d) 17154 18106 (by decide +kernel)
theorem j7068 (r : Rules) (d : Data r) : r.good 17154 18106 953 972 117 :=
  r.join (j7067 r d) (g162_163_17_18 r d) 17154 18106 (by decide +kernel)
theorem j7069 (r : Rules) (d : Data r) : r.good 16336 18341 1019 1022 78 :=
  r.join (g169_170_16_17 r d) (g170_171_16_17 r d) 16336 18341 (by decide +kernel)
theorem j7070 (r : Rules) (d : Data r) : r.good 17221 17585 977 1022 317 :=
  r.join (g163_169_17_17 r d) (j7069 r d) 17221 17585 (by decide +kernel)
theorem j7071 (r : Rules) (d : Data r) : r.good 17221 17585 953 1022 434 :=
  r.join (j7068 r d) (j7070 r d) 17221 17585 (by decide +kernel)
theorem j7072 (r : Rules) (d : Data r) : r.good 17104 17526 1031 1070 320 :=
  r.join (g171_177_16_16 r d) (g177_179_16_16 r d) 17104 17526 (by decide +kernel)
theorem j7073 (r : Rules) (d : Data r) : r.good 16365 18478 1087 1092 80 :=
  r.join (g179_180_15_16 r d) (g180_181_15_16 r d) 16365 18478 (by decide +kernel)
theorem j7074 (r : Rules) (d : Data r) : r.good 17104 17526 1031 1092 400 :=
  r.join (j7072 r d) (j7073 r d) 17104 17526 (by decide +kernel)
theorem j7075 (r : Rules) (d : Data r) : r.good 17265 17551 1097 1152 202 :=
  r.join (g182_187_15_15 r d) (g187_189_15_15 r d) 17265 17551 (by decide +kernel)
theorem j7076 (r : Rules) (d : Data r) : r.good 16282 18447 1153 1164 80 :=
  r.join (g189_190_14_15 r d) (g190_191_14_15 r d) 16282 18447 (by decide +kernel)
theorem j7077 (r : Rules) (d : Data r) : r.good 17265 17551 1097 1164 282 :=
  r.join (j7075 r d) (j7076 r d) 17265 17551 (by decide +kernel)
theorem j7078 (r : Rules) (d : Data r) : r.good 17265 17551 1093 1164 322 :=
  r.join (g181_182_15_16 r d) (j7077 r d) 17265 17551 (by decide +kernel)
theorem j7079 (r : Rules) (d : Data r) : r.good 17265 17526 1031 1164 722 :=
  r.join (j7074 r d) (j7078 r d) 17265 17526 (by decide +kernel)
theorem j7080 (r : Rules) (d : Data r) : r.good 17265 17526 953 1164 1156 :=
  r.join (j7071 r d) (j7079 r d) 17265 17526 (by decide +kernel)
theorem j7081 (r : Rules) (d : Data r) : r.good 17265 17526 733 1164 2390 :=
  r.join (j7066 r d) (j7080 r d) 17265 17526 (by decide +kernel)
theorem j7082 (r : Rules) (d : Data r) : r.good 17234 17564 1171 1232 409 :=
  r.join (g191_200_14_14 r d) (g200_201_14_14 r d) 17234 17564 (by decide +kernel)
theorem j7083 (r : Rules) (d : Data r) : r.good 16237 18554 1237 1250 82 :=
  r.join (g201_202_13_14 r d) (g202_203_13_14 r d) 16237 18554 (by decide +kernel)
theorem j7084 (r : Rules) (d : Data r) : r.good 17234 17564 1171 1250 491 :=
  r.join (j7082 r d) (j7083 r d) 17234 17564 (by decide +kernel)
theorem j7085 (r : Rules) (d : Data r) : r.good 17251 17625 1259 1328 537 :=
  r.join (g203_210_13_13 r d) (g210_216_13_13 r d) 17251 17625 (by decide +kernel)
theorem j7086 (r : Rules) (d : Data r) : r.good 17268 18706 1439 1448 82 :=
  r.join (g226_227_12_12 r d) (g227_228_11_12 r d) 17268 18706 (by decide +kernel)
theorem j7087 (r : Rules) (d : Data r) : r.good 17268 17692 1361 1448 500 :=
  r.join (g216_226_12_12 r d) (j7086 r d) 17268 17692 (by decide +kernel)
theorem j7088 (r : Rules) (d : Data r) : r.good 17268 17625 1259 1448 1037 :=
  r.join (j7085 r d) (j7087 r d) 17268 17625 (by decide +kernel)
theorem j7089 (r : Rules) (d : Data r) : r.good 17268 17564 1171 1448 1528 :=
  r.join (j7084 r d) (j7088 r d) 17268 17564 (by decide +kernel)
theorem j7090 (r : Rules) (d : Data r) : r.good 15983 18862 1451 1454 84 :=
  r.join (g228_229_11_12 r d) (g229_230_11_12 r d) 15983 18862 (by decide +kernel)
theorem j7091 (r : Rules) (d : Data r) : r.good 16049 18862 1451 1460 126 :=
  r.join (j7090 r d) (g230_231_11_12 r d) 16049 18862 (by decide +kernel)
theorem j7092 (r : Rules) (d : Data r) : r.good 17237 18707 1559 1572 126 :=
  r.join (g244_246_11_11 r d) (g246_247_10_11 r d) 17237 18707 (by decide +kernel)
theorem j7093 (r : Rules) (d : Data r) : r.good 17237 17651 1471 1572 675 :=
  r.join (g231_244_11_11 r d) (j7092 r d) 17237 17651 (by decide +kernel)
theorem j7094 (r : Rules) (d : Data r) : r.good 16210 17566 1583 1622 340 :=
  r.join (g248_249_10_11 r d) (g249_256_10_10 r d) 16210 17566 (by decide +kernel)
theorem j7095 (r : Rules) (d : Data r) : r.good 16210 17566 1579 1622 382 :=
  r.join (g247_248_10_11 r d) (j7094 r d) 16210 17566 (by decide +kernel)
theorem j7096 (r : Rules) (d : Data r) : r.good 17237 17566 1471 1622 1057 :=
  r.join (j7093 r d) (j7095 r d) 17237 17566 (by decide +kernel)
theorem j7097 (r : Rules) (d : Data r) : r.good 17237 17566 1451 1622 1183 :=
  r.join (j7091 r d) (j7096 r d) 17237 17566 (by decide +kernel)
theorem j7098 (r : Rules) (d : Data r) : r.good 17268 17564 1171 1622 2711 :=
  r.join (j7089 r d) (j7097 r d) 17268 17564 (by decide +kernel)
theorem j7099 (r : Rules) (d : Data r) : r.good 17268 17526 733 1622 5101 :=
  r.join (j7081 r d) (j7098 r d) 17268 17526 (by decide +kernel)
theorem j7100 (r : Rules) (d : Data r) : r.good 17268 17517 271 1622 7433 :=
  r.join (j7049 r d) (j7099 r d) 17268 17517 (by decide +kernel)
theorem j7101 (r : Rules) (d : Data r) : r.good 15669 19062 1733 1742 86 :=
  r.join (g268_269_9_10 r d) (g269_270_9_10 r d) 15669 19062 (by decide +kernel)
theorem j7102 (r : Rules) (d : Data r) : r.good 15723 19062 1733 1748 129 :=
  r.join (j7101 r d) (g270_271_9_10 r d) 15723 19062 (by decide +kernel)
theorem j7103 (r : Rules) (d : Data r) : r.good 17230 18688 1699 1748 300 :=
  r.join (g264_268_10_10 r d) (j7102 r d) 17230 18688 (by decide +kernel)
theorem j7104 (r : Rules) (d : Data r) : r.good 17230 17896 1627 1748 642 :=
  r.join (g256_264_10_10 r d) (j7103 r d) 17230 17896 (by decide +kernel)
theorem j7105 (r : Rules) (d : Data r) : r.good 17230 17529 1627 1878 1291 :=
  r.join (j7104 r d) (g271_287_9_9 r d) 17230 17529 (by decide +kernel)
theorem j7106 (r : Rules) (d : Data r) : r.good 17217 18789 1879 1914 217 :=
  r.join (g287_291_9_9 r d) (g291_292_9_9 r d) 17217 18789 (by decide +kernel)
theorem j7107 (r : Rules) (d : Data r) : r.good 15464 19309 1931 1934 86 :=
  r.join (g292_293_8_9 r d) (g293_294_8_9 r d) 15464 19309 (by decide +kernel)
theorem j7108 (r : Rules) (d : Data r) : r.good 17217 18789 1879 1934 303 :=
  r.join (j7106 r d) (j7107 r d) 17217 18789 (by decide +kernel)
theorem j7109 (r : Rules) (d : Data r) : r.good 17230 17529 1627 1934 1594 :=
  r.join (j7105 r d) (j7108 r d) 17230 17529 (by decide +kernel)
theorem j7110 (r : Rules) (d : Data r) : r.good 17224 17540 1949 2154 1319 :=
  r.join (g294_322_8_8 r d) (g322_324_8_8 r d) 17224 17540 (by decide +kernel)
theorem j7111 (r : Rules) (d : Data r) : r.good 15253 19448 2161 2180 88 :=
  r.join (g324_325_7_8 r d) (g325_326_7_8 r d) 15253 19448 (by decide +kernel)
theorem j7112 (r : Rules) (d : Data r) : r.good 17224 17540 1949 2180 1407 :=
  r.join (j7110 r d) (j7111 r d) 17224 17540 (by decide +kernel)
theorem j7113 (r : Rules) (d : Data r) : r.good 17269 19015 2377 2468 629 :=
  r.join (g350_361_7_7 r d) (g361_364_7_7 r d) 17269 19015 (by decide +kernel)
theorem j7114 (r : Rules) (d : Data r) : r.good 14862 19783 2473 2478 90 :=
  r.join (g364_365_6_7 r d) (g365_366_6_7 r d) 14862 19783 (by decide +kernel)
theorem j7115 (r : Rules) (d : Data r) : r.good 17269 19015 2377 2478 719 :=
  r.join (j7113 r d) (j7114 r d) 17269 19015 (by decide +kernel)
theorem j7116 (r : Rules) (d : Data r) : r.good 17269 17623 2203 2478 1790 :=
  r.join (g326_350_7_7 r d) (j7115 r d) 17269 17623 (by decide +kernel)
theorem j7117 (r : Rules) (d : Data r) : r.good 17269 17540 1949 2478 3197 :=
  r.join (j7112 r d) (j7116 r d) 17269 17540 (by decide +kernel)
theorem j7118 (r : Rules) (d : Data r) : r.good 17269 17529 1627 2478 4791 :=
  r.join (j7109 r d) (j7117 r d) 17269 17529 (by decide +kernel)
theorem j7119 (r : Rules) (d : Data r) : r.good 16998 17520 2503 2834 2002 :=
  r.join (g366_403_6_6 r d) (g403_410_6_6 r d) 16998 17520 (by decide +kernel)
theorem j7120 (r : Rules) (d : Data r) : r.good 17166 20026 2861 2880 90 :=
  r.join (g414_415_6_6 r d) (g415_416_5_6 r d) 17166 20026 (by decide +kernel)
theorem j7121 (r : Rules) (d : Data r) : r.good 17166 19858 2837 2880 273 :=
  r.join (g410_414_6_6 r d) (j7120 r d) 17166 19858 (by decide +kernel)
theorem j7122 (r : Rules) (d : Data r) : r.good 17166 17520 2503 2880 2275 :=
  r.join (j7119 r d) (j7121 r d) 17166 17520 (by decide +kernel)
theorem j7123 (r : Rules) (d : Data r) : r.good 14485 20208 2887 2898 91 :=
  r.join (g416_417_5_6 r d) (g417_418_5_6 r d) 14485 20208 (by decide +kernel)
theorem j7124 (r : Rules) (d : Data r) : r.good 14545 20320 2903 2910 92 :=
  r.join (g418_419_5_6 r d) (g419_420_5_6 r d) 14545 20320 (by decide +kernel)
theorem j7125 (r : Rules) (d : Data r) : r.good 14545 20208 2887 2910 183 :=
  r.join (j7123 r d) (j7124 r d) 14545 20208 (by decide +kernel)
theorem j7126 (r : Rules) (d : Data r) : r.good 14585 20208 2887 2918 229 :=
  r.join (j7125 r d) (g420_421_5_6 r d) 14585 20208 (by decide +kernel)
theorem j7127 (r : Rules) (d : Data r) : r.good 17166 17520 2503 2918 2504 :=
  r.join (j7122 r d) (j7126 r d) 17166 17520 (by decide +kernel)
theorem j7128 (r : Rules) (d : Data r) : r.good 17065 17561 2927 3414 2698 :=
  r.join (g421_467_5_5 r d) (g467_479_5_5 r d) 17065 17561 (by decide +kernel)
theorem j7129 (r : Rules) (d : Data r) : r.good 13844 20741 3457 3462 94 :=
  r.join (g481_482_4_5 r d) (g482_483_4_5 r d) 13844 20741 (by decide +kernel)
theorem j7130 (r : Rules) (d : Data r) : r.good 17245 20597 3433 3462 187 :=
  r.join (g479_481_5_5 r d) (j7129 r d) 17245 20597 (by decide +kernel)
theorem j7131 (r : Rules) (d : Data r) : r.good 17245 17561 2927 3462 2885 :=
  r.join (j7128 r d) (j7130 r d) 17245 17561 (by decide +kernel)
theorem j7132 (r : Rules) (d : Data r) : r.good 13876 20801 3467 3470 94 :=
  r.join (g484_485_4_5 r d) (g485_486_4_5 r d) 13876 20801 (by decide +kernel)
theorem j7133 (r : Rules) (d : Data r) : r.good 13996 20945 3491 3500 94 :=
  r.join (g486_487_4_5 r d) (g487_488_4_5 r d) 13996 20945 (by decide +kernel)
theorem j7134 (r : Rules) (d : Data r) : r.good 13996 20801 3467 3500 188 :=
  r.join (j7132 r d) (j7133 r d) 13996 20801 (by decide +kernel)
theorem j7135 (r : Rules) (d : Data r) : r.good 13996 20777 3463 3500 235 :=
  r.join (g483_484_4_5 r d) (j7134 r d) 13996 20777 (by decide +kernel)
theorem j7136 (r : Rules) (d : Data r) : r.good 14692 17554 3463 3674 1368 :=
  r.join (j7135 r d) (g488_512_4_4 r d) 14692 17554 (by decide +kernel)
theorem j7137 (r : Rules) (d : Data r) : r.good 17245 17554 2927 3674 4253 :=
  r.join (j7131 r d) (j7136 r d) 17245 17554 (by decide +kernel)
theorem j7138 (r : Rules) (d : Data r) : r.good 17245 17520 2503 3674 6757 :=
  r.join (j7127 r d) (j7137 r d) 17245 17520 (by decide +kernel)
theorem j7139 (r : Rules) (d : Data r) : r.good 17269 17520 1627 3674 11548 :=
  r.join (j7118 r d) (j7138 r d) 17269 17520 (by decide +kernel)
theorem j7140 (r : Rules) (d : Data r) : r.good 17269 17517 271 3674 18981 :=
  r.join (j7100 r d) (j7139 r d) 17269 17517 (by decide +kernel)
theorem j7141 (r : Rules) (d : Data r) : r.good 17188 21094 4219 4298 626 :=
  r.join (g576_588_4_4 r d) (g588_589_4_4 r d) 17188 21094 (by decide +kernel)
theorem j7142 (r : Rules) (d : Data r) : r.good 13017 21684 4337 4340 96 :=
  r.join (g590_591_3_4 r d) (g591_592_3_4 r d) 13017 21684 (by decide +kernel)
theorem j7143 (r : Rules) (d : Data r) : r.good 13017 21634 4327 4340 144 :=
  r.join (g589_590_3_4 r d) (j7142 r d) 13017 21634 (by decide +kernel)
theorem j7144 (r : Rules) (d : Data r) : r.good 17188 21094 4219 4340 770 :=
  r.join (j7141 r d) (j7143 r d) 17188 21094 (by decide +kernel)
theorem j7145 (r : Rules) (d : Data r) : r.good 13071 21744 4349 4358 96 :=
  r.join (g592_593_3_4 r d) (g593_594_3_4 r d) 13071 21744 (by decide +kernel)
theorem j7146 (r : Rules) (d : Data r) : r.good 13119 21814 4363 4374 96 :=
  r.join (g594_595_3_4 r d) (g595_596_3_4 r d) 13119 21814 (by decide +kernel)
theorem j7147 (r : Rules) (d : Data r) : r.good 13119 21744 4349 4374 192 :=
  r.join (j7145 r d) (j7146 r d) 13119 21744 (by decide +kernel)
theorem j7148 (r : Rules) (d : Data r) : r.good 17188 21094 4219 4374 962 :=
  r.join (j7144 r d) (j7147 r d) 17188 21094 (by decide +kernel)
theorem j7149 (r : Rules) (d : Data r) : r.good 17188 18384 3677 4374 4019 :=
  r.join (g512_576_4_4 r d) (j7148 r d) 17188 18384 (by decide +kernel)
theorem j7150 (r : Rules) (d : Data r) : r.good 17049 20451 5113 5684 3223 :=
  r.join (g682_725_3_3 r d) (g725_747_3_3 r d) 17049 20451 (by decide +kernel)
theorem j7151 (r : Rules) (d : Data r) : r.good 17049 17563 4391 5684 7424 :=
  r.join (g596_682_3_3 r d) (j7150 r d) 17049 17563 (by decide +kernel)
theorem j7152 (r : Rules) (d : Data r) : r.good 17229 22755 5689 5744 398 :=
  r.join (g747_753_3_3 r d) (g753_755_3_3 r d) 17229 22755 (by decide +kernel)
theorem j7153 (r : Rules) (d : Data r) : r.good 17247 22995 5749 5780 98 :=
  r.join (g755_756_3_3 r d) (g756_757_2_3 r d) 17247 22995 (by decide +kernel)
theorem j7154 (r : Rules) (d : Data r) : r.good 17247 22755 5689 5780 496 :=
  r.join (j7152 r d) (j7153 r d) 17247 22755 (by decide +kernel)
theorem j7155 (r : Rules) (d : Data r) : r.good 17247 17563 4391 5780 7920 :=
  r.join (j7151 r d) (j7154 r d) 17247 17563 (by decide +kernel)
theorem j7156 (r : Rules) (d : Data r) : r.good 11602 23163 5791 5802 99 :=
  r.join (g758_759_2_3 r d) (g759_760_2_3 r d) 11602 23163 (by decide +kernel)
theorem j7157 (r : Rules) (d : Data r) : r.good 11602 23131 5783 5802 148 :=
  r.join (g757_758_2_3 r d) (j7156 r d) 11602 23131 (by decide +kernel)
theorem j7158 (r : Rules) (d : Data r) : r.good 11626 23227 5807 5814 100 :=
  r.join (g760_761_2_3 r d) (g761_762_2_3 r d) 11626 23227 (by decide +kernel)
theorem j7159 (r : Rules) (d : Data r) : r.good 11654 23283 5821 5828 100 :=
  r.join (g762_763_2_3 r d) (g763_764_2_3 r d) 11654 23283 (by decide +kernel)
theorem j7160 (r : Rules) (d : Data r) : r.good 11654 23227 5807 5828 200 :=
  r.join (j7158 r d) (j7159 r d) 11654 23227 (by decide +kernel)
theorem j7161 (r : Rules) (d : Data r) : r.good 11702 17516 5807 5852 400 :=
  r.join (j7160 r d) (g764_768_2_2 r d) 11702 17516 (by decide +kernel)
theorem j7162 (r : Rules) (d : Data r) : r.good 11702 17516 5783 5852 548 :=
  r.join (j7157 r d) (j7161 r d) 11702 17516 (by decide +kernel)
theorem j7163 (r : Rules) (d : Data r) : r.good 17247 17516 4391 5852 8468 :=
  r.join (j7155 r d) (j7162 r d) 17247 17516 (by decide +kernel)
theorem j7164 (r : Rules) (d : Data r) : r.good 17247 17516 3677 5852 12487 :=
  r.join (j7149 r d) (j7163 r d) 17247 17516 (by decide +kernel)
theorem j7165 (r : Rules) (d : Data r) : r.good 17247 17516 3677 8168 25560 :=
  r.join (j7164 r d) (g768_1024_2_2 r d) 17247 17516 (by decide +kernel)
theorem j7166 (r : Rules) (d : Data r) : r.good 17269 17516 271 8168 44541 :=
  r.join (j7140 r d) (j7165 r d) 17269 17516 (by decide +kernel)
theorem j7167 (r : Rules) (d : Data r) : r.good 8647 25922 8641 8648 104 :=
  r.join (g1074_1075_1_2 r d) (g1075_1076_1_2 r d) 8647 25922 (by decide +kernel)
theorem j7168 (r : Rules) (d : Data r) : r.good 17258 25826 8609 8648 313 :=
  r.join (g1070_1074_2_2 r d) (j7167 r d) 17258 25826 (by decide +kernel)
theorem j7169 (r : Rules) (d : Data r) : r.good 8669 25988 8663 8670 104 :=
  r.join (g1076_1077_1_2 r d) (g1077_1078_1_2 r d) 8669 25988 (by decide +kernel)
theorem j7170 (r : Rules) (d : Data r) : r.good 8681 26030 8677 8682 104 :=
  r.join (g1078_1079_1_2 r d) (g1079_1080_1_2 r d) 8681 26030 (by decide +kernel)
theorem j7171 (r : Rules) (d : Data r) : r.good 8681 25988 8663 8682 208 :=
  r.join (j7169 r d) (j7170 r d) 8681 25988 (by decide +kernel)
theorem j7172 (r : Rules) (d : Data r) : r.good 17258 25826 8609 8682 521 :=
  r.join (j7168 r d) (j7171 r d) 17258 25826 (by decide +kernel)
theorem j7173 (r : Rules) (d : Data r) : r.good 8693 26066 8689 8694 104 :=
  r.join (g1080_1081_1_2 r d) (g1081_1082_1_2 r d) 8693 26066 (by decide +kernel)
theorem j7174 (r : Rules) (d : Data r) : r.good 8707 26096 8699 8708 104 :=
  r.join (g1082_1083_1_2 r d) (g1083_1084_1_2 r d) 8707 26096 (by decide +kernel)
theorem j7175 (r : Rules) (d : Data r) : r.good 8707 26066 8689 8708 208 :=
  r.join (j7173 r d) (j7174 r d) 8707 26066 (by decide +kernel)
theorem j7176 (r : Rules) (d : Data r) : r.good 8719 26138 8713 8720 104 :=
  r.join (g1084_1085_1_2 r d) (g1085_1086_1_2 r d) 8719 26138 (by decide +kernel)
theorem j7177 (r : Rules) (d : Data r) : r.good 8737 26192 8731 8738 104 :=
  r.join (g1086_1087_1_2 r d) (g1087_1088_1_2 r d) 8737 26192 (by decide +kernel)
theorem j7178 (r : Rules) (d : Data r) : r.good 8737 26138 8713 8738 208 :=
  r.join (j7176 r d) (j7177 r d) 8737 26138 (by decide +kernel)
theorem j7179 (r : Rules) (d : Data r) : r.good 8737 26066 8689 8738 416 :=
  r.join (j7175 r d) (j7178 r d) 8737 26066 (by decide +kernel)
theorem j7180 (r : Rules) (d : Data r) : r.good 17258 25826 8609 8738 937 :=
  r.join (j7172 r d) (j7179 r d) 17258 25826 (by decide +kernel)
theorem j7181 (r : Rules) (d : Data r) : r.good 17258 25382 8461 8738 1668 :=
  r.join (g1056_1070_2_2 r d) (j7180 r d) 17258 25382 (by decide +kernel)
theorem j7182 (r : Rules) (d : Data r) : r.good 17258 24512 8171 8738 3334 :=
  r.join (g1024_1056_2_2 r d) (j7181 r d) 17258 24512 (by decide +kernel)
theorem j7183 (r : Rules) (d : Data r) : r.good 8747 26222 8741 8748 104 :=
  r.join (g1088_1089_1_2 r d) (g1089_1090_1_2 r d) 8747 26222 (by decide +kernel)
theorem j7184 (r : Rules) (d : Data r) : r.good 8753 26222 8741 8754 156 :=
  r.join (j7183 r d) (g1090_1091_1_2 r d) 8753 26222 (by decide +kernel)
theorem j7185 (r : Rules) (d : Data r) : r.good 17258 24512 8171 8754 3490 :=
  r.join (j7182 r d) (j7184 r d) 17258 24512 (by decide +kernel)
theorem j7186 (r : Rules) (d : Data r) : r.good 17258 17521 8171 10464 13490 :=
  r.join (j7185 r d) (g1091_1280_1_1 r d) 17258 17521 (by decide +kernel)
theorem j7187 (r : Rules) (d : Data r) : r.good 17258 17521 8171 12912 27327 :=
  r.join (j7186 r d) (g1280_1536_1_1 r d) 17258 17521 (by decide +kernel)
theorem j7188 (r : Rules) (d : Data r) : r.good 17257 25833 12917 17258 24916 :=
  r.join (g1536_1792_1_1 r d) (g1792_1985_1_1 r d) 17257 25833 (by decide +kernel)
theorem j7189 (r : Rules) (d : Data r) : r.good 17258 17521 8171 17258 52243 :=
  r.join (j7187 r d) (j7188 r d) 17258 17521 (by decide +kernel)
theorem j7190 (r : Rules) (d : Data r) : r.good 17269 17516 271 17258 96784 :=
  r.join (j7166 r d) (j7189 r d) 17269 17516 (by decide +kernel)
theorem block165 (r : Rules) (d : Data r) : r.cover 17270 17513 :=
  r.finish (j7190 r d) 17270 17513 47 (by decide +kernel)
theorem j7191 (r : Rules) (d : Data r) : r.good 17422 17828 277 294 64 :=
  r.join (g57_59_62_64 r d) (g59_61_59_62 r d) 17422 17828 (by decide +kernel)
theorem j7192 (r : Rules) (d : Data r) : r.good 17350 17798 331 360 167 :=
  r.join (g65_68_50_53 r d) (g68_71_48_50 r d) 17350 17798 (by decide +kernel)
theorem j7193 (r : Rules) (d : Data r) : r.good 17435 17798 307 360 299 :=
  r.join (g61_65_55_57 r d) (j7192 r d) 17435 17798 (by decide +kernel)
theorem j7194 (r : Rules) (d : Data r) : r.good 17468 18000 383 420 103 :=
  r.join (g74_77_44_46 r d) (g77_80_41_44 r d) 17468 18000 (by decide +kernel)
theorem j7195 (r : Rules) (d : Data r) : r.good 17468 17982 367 420 205 :=
  r.join (g71_74_46_48 r d) (j7194 r d) 17468 17982 (by decide +kernel)
theorem j7196 (r : Rules) (d : Data r) : r.good 17468 17798 307 420 504 :=
  r.join (j7193 r d) (j7195 r d) 17468 17798 (by decide +kernel)
theorem j7197 (r : Rules) (d : Data r) : r.good 17511 17822 421 488 351 :=
  r.join (g80_86_39_42 r d) (g86_92_35_38 r d) 17511 17822 (by decide +kernel)
theorem j7198 (r : Rules) (d : Data r) : r.good 17371 17852 491 600 581 :=
  r.join (g92_98_33_36 r d) (g98_108_29_32 r d) 17371 17852 (by decide +kernel)
theorem j7199 (r : Rules) (d : Data r) : r.good 17256 17792 601 720 710 :=
  r.join (g108_118_26_29 r d) (g118_127_24_26 r d) 17256 17792 (by decide +kernel)
theorem j7200 (r : Rules) (d : Data r) : r.good 17371 17792 491 720 1291 :=
  r.join (j7198 r d) (j7199 r d) 17371 17792 (by decide +kernel)
theorem j7201 (r : Rules) (d : Data r) : r.good 17511 17792 421 720 1642 :=
  r.join (j7197 r d) (j7200 r d) 17511 17792 (by decide +kernel)
theorem j7202 (r : Rules) (d : Data r) : r.good 17511 17792 307 720 2146 :=
  r.join (j7196 r d) (j7201 r d) 17511 17792 (by decide +kernel)
theorem j7203 (r : Rules) (d : Data r) : r.good 17511 17792 277 720 2210 :=
  r.join (j7191 r d) (j7202 r d) 17511 17792 (by decide +kernel)
theorem j7204 (r : Rules) (d : Data r) : r.good 16866 17878 839 1098 1467 :=
  r.join (g144_158_18_21 r d) (g158_183_15_18 r d) 16866 17878 (by decide +kernel)
theorem j7205 (r : Rules) (d : Data r) : r.good 17409 17878 727 1098 2120 :=
  r.join (g127_144_21_24 r d) (j7204 r d) 17409 17878 (by decide +kernel)
theorem j7206 (r : Rules) (d : Data r) : r.good 17412 18734 1249 1622 2224 :=
  r.join (g202_229_12_14 r d) (g229_256_10_12 r d) 17412 18734 (by decide +kernel)
theorem j7207 (r : Rules) (d : Data r) : r.good 17412 18734 1103 1622 2958 :=
  r.join (g183_202_14_16 r d) (j7206 r d) 17412 18734 (by decide +kernel)
theorem j7208 (r : Rules) (d : Data r) : r.good 17412 17878 727 1622 5078 :=
  r.join (j7205 r d) (j7207 r d) 17412 17878 (by decide +kernel)
theorem j7209 (r : Rules) (d : Data r) : r.good 17511 17792 277 1622 7288 :=
  r.join (j7203 r d) (j7208 r d) 17511 17792 (by decide +kernel)
theorem j7210 (r : Rules) (d : Data r) : r.good 17274 19232 2137 3674 8820 :=
  r.join (g320_416_6_8 r d) (g416_512_4_6 r d) 17274 19232 (by decide +kernel)
theorem j7211 (r : Rules) (d : Data r) : r.good 17274 17896 1627 3674 11473 :=
  r.join (g256_320_8_10 r d) (j7210 r d) 17274 17896 (by decide +kernel)
theorem j7212 (r : Rules) (d : Data r) : r.good 17511 17792 277 3674 18761 :=
  r.join (j7209 r d) (j7211 r d) 17511 17792 (by decide +kernel)
theorem j7213 (r : Rules) (d : Data r) : r.good 16334 18384 3677 8168 25571 :=
  r.join (g512_768_2_4 r d) (g768_1024_2_3 r d) 16334 18384 (by decide +kernel)
theorem j7214 (r : Rules) (d : Data r) : r.good 17511 17792 277 8168 44332 :=
  r.join (j7212 r d) (j7213 r d) 17511 17792 (by decide +kernel)
theorem j7215 (r : Rules) (d : Data r) : r.good 17509 25833 12917 17510 26550 :=
  r.join (g1536_1792_1_1 r d) (g1792_2014_1_1 r d) 17509 25833 (by decide +kernel)
theorem j7216 (r : Rules) (d : Data r) : r.good 17509 20953 8171 17510 53884 :=
  r.join (j6687 r d) (j7215 r d) 17509 20953 (by decide +kernel)
theorem j7217 (r : Rules) (d : Data r) : r.good 17511 17792 277 17510 98216 :=
  r.join (j7214 r d) (j7216 r d) 17511 17792 (by decide +kernel)
theorem block166 (r : Rules) (d : Data r) : r.cover 17514 17757 :=
  r.finish (j7217 r d) 17514 17757 47 (by decide +kernel)
theorem j7218 (r : Rules) (d : Data r) : r.good 17703 18004 277 294 64 :=
  r.join (g57_59_63_64 r d) (g59_61_60_63 r d) 17703 18004 (by decide +kernel)
theorem j7219 (r : Rules) (d : Data r) : r.good 17697 18147 331 360 133 :=
  r.join (g65_68_51_54 r d) (g68_71_49_51 r d) 17697 18147 (by decide +kernel)
theorem j7220 (r : Rules) (d : Data r) : r.good 17752 18112 307 360 232 :=
  r.join (g61_65_56_58 r d) (j7219 r d) 17752 18112 (by decide +kernel)
theorem j7221 (r : Rules) (d : Data r) : r.good 17468 18000 367 398 136 :=
  r.join (g71_74_46_49 r d) (g74_77_44_46 r d) 17468 18000 (by decide +kernel)
theorem j7222 (r : Rules) (d : Data r) : r.good 17753 18000 367 434 310 :=
  r.join (j7221 r d) (g77_83_41_44 r d) 17753 18000 (by decide +kernel)
theorem j7223 (r : Rules) (d : Data r) : r.good 17753 18000 307 434 542 :=
  r.join (j7220 r d) (j7222 r d) 17753 18000 (by decide +kernel)
theorem j7224 (r : Rules) (d : Data r) : r.good 17605 18212 439 504 354 :=
  r.join (g83_89_38_41 r d) (g89_95_35_38 r d) 17605 18212 (by decide +kernel)
theorem j7225 (r : Rules) (d : Data r) : r.good 17639 18323 509 570 290 :=
  r.join (g95_98_33_35 r d) (g98_103_31_33 r d) 17639 18323 (by decide +kernel)
theorem j7226 (r : Rules) (d : Data r) : r.good 17602 18271 571 678 704 :=
  r.join (g103_113_28_31 r d) (g113_122_26_28 r d) 17602 18271 (by decide +kernel)
theorem j7227 (r : Rules) (d : Data r) : r.good 17639 18271 509 678 994 :=
  r.join (j7225 r d) (j7226 r d) 17639 18271 (by decide +kernel)
theorem j7228 (r : Rules) (d : Data r) : r.good 17639 18212 439 678 1348 :=
  r.join (j7224 r d) (j7227 r d) 17639 18212 (by decide +kernel)
theorem j7229 (r : Rules) (d : Data r) : r.good 17753 18000 307 678 1890 :=
  r.join (j7223 r d) (j7228 r d) 17753 18000 (by decide +kernel)
theorem j7230 (r : Rules) (d : Data r) : r.good 17753 18000 277 678 1954 :=
  r.join (j7218 r d) (j7229 r d) 17753 18000 (by decide +kernel)
theorem j7231 (r : Rules) (d : Data r) : r.good 17154 18023 751 954 1167 :=
  r.join (g131_147_20_23 r d) (g147_161_18_20 r d) 17154 18023 (by decide +kernel)
theorem j7232 (r : Rules) (d : Data r) : r.good 17154 18023 683 954 1508 :=
  r.join (g122_131_23_26 r d) (j7231 r d) 17154 18023 (by decide +kernel)
theorem j7233 (r : Rules) (d : Data r) : r.good 17436 18884 1259 1622 2183 :=
  r.join (g203_230_12_14 r d) (g230_256_10_12 r d) 17436 18884 (by decide +kernel)
theorem j7234 (r : Rules) (d : Data r) : r.good 17486 18884 1117 1622 2918 :=
  r.join (g185_203_14_16 r d) (j7233 r d) 17486 18884 (by decide +kernel)
theorem j7235 (r : Rules) (d : Data r) : r.good 17744 18372 967 1622 3839 :=
  r.join (g161_185_16_18 r d) (j7234 r d) 17744 18372 (by decide +kernel)
theorem j7236 (r : Rules) (d : Data r) : r.good 17744 18023 683 1622 5347 :=
  r.join (j7232 r d) (j7235 r d) 17744 18023 (by decide +kernel)
theorem j7237 (r : Rules) (d : Data r) : r.good 17753 18000 277 1622 7301 :=
  r.join (j7230 r d) (j7236 r d) 17753 18000 (by decide +kernel)
theorem j7238 (r : Rules) (d : Data r) : r.good 17274 19232 1627 3674 11473 :=
  r.join (g256_320_8_11 r d) (j7210 r d) 17274 19232 (by decide +kernel)
theorem j7239 (r : Rules) (d : Data r) : r.good 17753 18000 277 3674 18774 :=
  r.join (j7237 r d) (j7238 r d) 17753 18000 (by decide +kernel)
theorem j7240 (r : Rules) (d : Data r) : r.good 17553 18384 3677 8168 25571 :=
  r.join (g512_768_3_4 r d) (g768_1024_2_3 r d) 17553 18384 (by decide +kernel)
theorem j7241 (r : Rules) (d : Data r) : r.good 17753 18000 277 8168 44345 :=
  r.join (j7239 r d) (j7240 r d) 17753 18000 (by decide +kernel)
theorem j7242 (r : Rules) (d : Data r) : r.good 17749 25833 12917 17750 27848 :=
  r.join (g1536_1792_1_1 r d) (g1792_2037_1_1 r d) 17749 25833 (by decide +kernel)
theorem j7243 (r : Rules) (d : Data r) : r.good 17749 20953 8171 17750 55182 :=
  r.join (j6687 r d) (j7242 r d) 17749 20953 (by decide +kernel)
theorem j7244 (r : Rules) (d : Data r) : r.good 17753 18000 277 17750 99527 :=
  r.join (j7241 r d) (j7243 r d) 17753 18000 (by decide +kernel)
theorem block167 (r : Rules) (d : Data r) : r.cover 17758 18000 :=
  r.finish (j7244 r d) 17758 18000 47 (by decide +kernel)
theorem j7245 (r : Rules) (d : Data r) : r.good 17873 18264 281 294 97 :=
  r.join (g58_60_63_64 r d) (g60_61_61_62 r d) 17873 18264 (by decide +kernel)
theorem j7246 (r : Rules) (d : Data r) : r.good 17861 18390 331 354 134 :=
  r.join (g65_67_53_55 r d) (g67_70_50_52 r d) 17861 18390 (by decide +kernel)
theorem j7247 (r : Rules) (d : Data r) : r.good 17861 18390 307 354 200 :=
  r.join (g61_65_56_59 r d) (j7246 r d) 17861 18390 (by decide +kernel)
theorem j7248 (r : Rules) (d : Data r) : r.good 17996 18261 379 410 206 :=
  r.join (g73_76_46_48 r d) (g76_79_44_45 r d) 17996 18261 (by decide +kernel)
theorem j7249 (r : Rules) (d : Data r) : r.good 17996 18261 359 410 274 :=
  r.join (g70_73_48_50 r d) (j7248 r d) 17996 18261 (by decide +kernel)
theorem j7250 (r : Rules) (d : Data r) : r.good 17996 18261 307 410 474 :=
  r.join (j7247 r d) (j7249 r d) 17996 18261 (by decide +kernel)
theorem j7251 (r : Rules) (d : Data r) : r.good 17723 18408 419 480 387 :=
  r.join (g79_85_40_43 r d) (g85_91_37_40 r d) 17723 18408 (by decide +kernel)
theorem j7252 (r : Rules) (d : Data r) : r.good 17714 18304 487 564 324 :=
  r.join (g91_97_34_37 r d) (g97_102_31_34 r d) 17714 18304 (by decide +kernel)
theorem j7253 (r : Rules) (d : Data r) : r.good 17893 18569 569 674 704 :=
  r.join (g102_112_29_32 r d) (g112_121_26_29 r d) 17893 18569 (by decide +kernel)
theorem j7254 (r : Rules) (d : Data r) : r.good 17893 18304 487 674 1028 :=
  r.join (j7252 r d) (j7253 r d) 17893 18304 (by decide +kernel)
theorem j7255 (r : Rules) (d : Data r) : r.good 17893 18304 419 674 1415 :=
  r.join (j7251 r d) (j7254 r d) 17893 18304 (by decide +kernel)
theorem j7256 (r : Rules) (d : Data r) : r.good 17996 18261 307 674 1889 :=
  r.join (j7250 r d) (j7255 r d) 17996 18261 (by decide +kernel)
theorem j7257 (r : Rules) (d : Data r) : r.good 17996 18261 281 674 1986 :=
  r.join (j7245 r d) (j7256 r d) 17996 18261 (by decide +kernel)
theorem j7258 (r : Rules) (d : Data r) : r.good 17993 18574 743 948 1165 :=
  r.join (g130_146_21_24 r d) (g146_160_19_21 r d) 17993 18574 (by decide +kernel)
theorem j7259 (r : Rules) (d : Data r) : r.good 17993 18278 677 948 1505 :=
  r.join (g121_130_24_26 r d) (j7258 r d) 17993 18278 (by decide +kernel)
theorem j7260 (r : Rules) (d : Data r) : r.good 17953 18852 1109 1622 2918 :=
  r.join (g184_220_13_16 r d) (g220_256_11_13 r d) 17953 18852 (by decide +kernel)
theorem j7261 (r : Rules) (d : Data r) : r.good 17953 18852 953 1622 3718 :=
  r.join (g160_184_16_19 r d) (j7260 r d) 17953 18852 (by decide +kernel)
theorem j7262 (r : Rules) (d : Data r) : r.good 17993 18278 677 1622 5223 :=
  r.join (j7259 r d) (j7261 r d) 17993 18278 (by decide +kernel)
theorem j7263 (r : Rules) (d : Data r) : r.good 17996 18261 281 1622 7209 :=
  r.join (j7257 r d) (j7262 r d) 17996 18261 (by decide +kernel)
theorem j7264 (r : Rules) (d : Data r) : r.good 17996 18261 281 3674 18682 :=
  r.join (j7263 r d) (j7238 r d) 17996 18261 (by decide +kernel)
theorem j7265 (r : Rules) (d : Data r) : r.good 17996 18261 281 8168 44253 :=
  r.join (j7264 r d) (j7240 r d) 17996 18261 (by decide +kernel)
theorem j7266 (r : Rules) (d : Data r) : r.good 17881 25833 12917 17882 28469 :=
  r.join (g1536_1792_1_1 r d) (g1792_2048_1_1 r d) 17881 25833 (by decide +kernel)
theorem j7267 (r : Rules) (d : Data r) : r.good 17881 20953 8171 17882 55803 :=
  r.join (j6687 r d) (j7266 r d) 17881 20953 (by decide +kernel)
theorem j7268 (r : Rules) (d : Data r) : r.good 17996 18261 281 17882 100056 :=
  r.join (j7265 r d) (j7267 r d) 17996 18261 (by decide +kernel)
theorem j7269 (r : Rules) (d : Data r) : r.good 17996 18261 281 17990 100903 :=
  r.join (j7268 r d) (g2048_2063_1_1 r d) 17996 18261 (by decide +kernel)
theorem block168 (r : Rules) (d : Data r) : r.cover 18001 18244 :=
  r.finish (j7269 r d) 18001 18244 47 (by decide +kernel)
theorem j7270 (r : Rules) (d : Data r) : r.good 18044 18496 331 360 133 :=
  r.join (g65_68_52_55 r d) (g68_71_50_52 r d) 18044 18496 (by decide +kernel)
theorem j7271 (r : Rules) (d : Data r) : r.good 18069 18496 307 360 199 :=
  r.join (g61_65_57_60 r d) (j7270 r d) 18069 18496 (by decide +kernel)
theorem j7272 (r : Rules) (d : Data r) : r.good 18017 18766 383 420 137 :=
  r.join (g74_77_45_48 r d) (g77_80_43_46 r d) 18017 18766 (by decide +kernel)
theorem j7273 (r : Rules) (d : Data r) : r.good 18192 18716 367 420 239 :=
  r.join (g71_74_48_50 r d) (j7272 r d) 18192 18716 (by decide +kernel)
theorem j7274 (r : Rules) (d : Data r) : r.good 18192 18496 307 420 438 :=
  r.join (j7271 r d) (j7273 r d) 18192 18496 (by decide +kernel)
theorem j7275 (r : Rules) (d : Data r) : r.good 18019 18523 421 488 351 :=
  r.join (g80_86_40_43 r d) (g86_92_37_40 r d) 18019 18523 (by decide +kernel)
theorem j7276 (r : Rules) (d : Data r) : r.good 18208 18657 491 570 360 :=
  r.join (g92_98_34_37 r d) (g98_103_32_34 r d) 18208 18657 (by decide +kernel)
theorem j7277 (r : Rules) (d : Data r) : r.good 17951 18842 571 678 704 :=
  r.join (g103_113_29_32 r d) (g113_122_26_29 r d) 17951 18842 (by decide +kernel)
theorem j7278 (r : Rules) (d : Data r) : r.good 18208 18657 491 678 1064 :=
  r.join (j7276 r d) (j7277 r d) 18208 18657 (by decide +kernel)
theorem j7279 (r : Rules) (d : Data r) : r.good 18208 18523 421 678 1415 :=
  r.join (j7275 r d) (j7278 r d) 18208 18523 (by decide +kernel)
theorem j7280 (r : Rules) (d : Data r) : r.good 18208 18496 307 678 1853 :=
  r.join (j7274 r d) (j7279 r d) 18208 18496 (by decide +kernel)
theorem j7281 (r : Rules) (d : Data r) : r.good 18208 18496 293 678 1885 :=
  r.join (g60_61_62_63 r d) (j7280 r d) 18208 18496 (by decide +kernel)
theorem j7282 (r : Rules) (d : Data r) : r.good 18107 18774 751 954 1167 :=
  r.join (g131_147_21_24 r d) (g147_161_19_21 r d) 18107 18774 (by decide +kernel)
theorem j7283 (r : Rules) (d : Data r) : r.good 18107 18774 683 954 1508 :=
  r.join (g122_131_24_27 r d) (j7282 r d) 18107 18774 (by decide +kernel)
theorem j7284 (r : Rules) (d : Data r) : r.good 18187 18988 1117 1622 2918 :=
  r.join (g185_221_13_16 r d) (g221_256_11_13 r d) 18187 18988 (by decide +kernel)
theorem j7285 (r : Rules) (d : Data r) : r.good 18187 18988 967 1622 3759 :=
  r.join (g161_185_16_19 r d) (j7284 r d) 18187 18988 (by decide +kernel)
theorem j7286 (r : Rules) (d : Data r) : r.good 18187 18774 683 1622 5267 :=
  r.join (j7283 r d) (j7285 r d) 18187 18774 (by decide +kernel)
theorem j7287 (r : Rules) (d : Data r) : r.good 18208 18496 293 1622 7152 :=
  r.join (j7281 r d) (j7286 r d) 18208 18496 (by decide +kernel)
theorem j7288 (r : Rules) (d : Data r) : r.good 18208 18496 293 3674 18625 :=
  r.join (j7287 r d) (j7238 r d) 18208 18496 (by decide +kernel)
theorem j7289 (r : Rules) (d : Data r) : r.good 17553 22061 3677 8168 25571 :=
  r.join (g512_768_3_5 r d) (g768_1024_2_3 r d) 17553 22061 (by decide +kernel)
theorem j7290 (r : Rules) (d : Data r) : r.good 18208 18496 293 8168 44196 :=
  r.join (j7288 r d) (j7289 r d) 18208 18496 (by decide +kernel)
theorem j7291 (r : Rules) (d : Data r) : r.good 18208 18496 293 17882 99999 :=
  r.join (j7290 r d) (j7267 r d) 18208 18496 (by decide +kernel)
theorem j7292 (r : Rules) (d : Data r) : r.good 18233 18496 293 18234 102318 :=
  r.join (j7291 r d) (g2048_2089_1_1 r d) 18233 18496 (by decide +kernel)
theorem block169 (r : Rules) (d : Data r) : r.cover 18245 18488 :=
  r.finish (j7292 r d) 18245 18488 47 (by decide +kernel)
theorem j7293 (r : Rules) (d : Data r) : r.good 18467 18751 293 314 131 :=
  r.join (g60_62_60_63 r d) (g62_64_59_60 r d) 18467 18751 (by decide +kernel)
theorem j7294 (r : Rules) (d : Data r) : r.good 18391 18866 317 348 100 :=
  r.join (g64_65_58_59 r d) (g65_68_53_56 r d) 18391 18866 (by decide +kernel)
theorem j7295 (r : Rules) (d : Data r) : r.good 18391 18845 317 360 167 :=
  r.join (j7294 r d) (g68_71_51_53 r d) 18391 18845 (by decide +kernel)
theorem j7296 (r : Rules) (d : Data r) : r.good 18436 18766 383 420 207 :=
  r.join (g74_77_46_48 r d) (g77_80_44_46 r d) 18436 18766 (by decide +kernel)
theorem j7297 (r : Rules) (d : Data r) : r.good 18436 18766 367 420 309 :=
  r.join (g71_74_48_51 r d) (j7296 r d) 18436 18766 (by decide +kernel)
theorem j7298 (r : Rules) (d : Data r) : r.good 18436 18766 317 420 476 :=
  r.join (j7295 r d) (j7297 r d) 18436 18766 (by decide +kernel)
theorem j7299 (r : Rules) (d : Data r) : r.good 18409 18736 421 488 351 :=
  r.join (g80_86_41_44 r d) (g86_92_37_40 r d) 18409 18736 (by decide +kernel)
theorem j7300 (r : Rules) (d : Data r) : r.good 18436 18736 317 488 827 :=
  r.join (j7298 r d) (j7299 r d) 18436 18736 (by decide +kernel)
theorem j7301 (r : Rules) (d : Data r) : r.good 18305 18934 491 570 360 :=
  r.join (g92_98_35_38 r d) (g98_103_32_34 r d) 18305 18934 (by decide +kernel)
theorem j7302 (r : Rules) (d : Data r) : r.good 18279 18842 571 678 704 :=
  r.join (g103_113_29_32 r d) (g113_122_27_29 r d) 18279 18842 (by decide +kernel)
theorem j7303 (r : Rules) (d : Data r) : r.good 18305 18842 491 678 1064 :=
  r.join (j7301 r d) (j7302 r d) 18305 18842 (by decide +kernel)
theorem j7304 (r : Rules) (d : Data r) : r.good 18436 18736 317 678 1891 :=
  r.join (j7300 r d) (j7303 r d) 18436 18736 (by decide +kernel)
theorem j7305 (r : Rules) (d : Data r) : r.good 18467 18736 293 678 2022 :=
  r.join (j7293 r d) (j7304 r d) 18467 18736 (by decide +kernel)
theorem j7306 (r : Rules) (d : Data r) : r.good 18467 18736 293 1622 7289 :=
  r.join (j7305 r d) (j7286 r d) 18467 18736 (by decide +kernel)
theorem j7307 (r : Rules) (d : Data r) : r.good 18365 19232 1627 3674 11474 :=
  r.join (g256_320_8_11 r d) (g320_512_5_8 r d) 18365 19232 (by decide +kernel)
theorem j7308 (r : Rules) (d : Data r) : r.good 18467 18736 293 3674 18763 :=
  r.join (j7306 r d) (j7307 r d) 18467 18736 (by decide +kernel)
theorem j7309 (r : Rules) (d : Data r) : r.good 18467 18736 293 8168 44334 :=
  r.join (j7308 r d) (j7289 r d) 18467 18736 (by decide +kernel)
theorem j7310 (r : Rules) (d : Data r) : r.good 18467 18736 293 17882 100137 :=
  r.join (j7309 r d) (j7267 r d) 18467 18736 (by decide +kernel)
theorem j7311 (r : Rules) (d : Data r) : r.good 18481 18736 293 18482 103985 :=
  r.join (j7310 r d) (g2048_2116_1_1 r d) 18481 18736 (by decide +kernel)
theorem block170 (r : Rules) (d : Data r) : r.cover 18489 18732 :=
  r.finish (j7311 r d) 18489 18732 47 (by decide +kernel)
theorem j7312 (r : Rules) (d : Data r) : r.good 18727 19044 293 314 131 :=
  r.join (g60_62_61_64 r d) (g62_64_59_61 r d) 18727 19044 (by decide +kernel)
theorem j7313 (r : Rules) (d : Data r) : r.good 18717 19061 337 368 135 :=
  r.join (g66_69_53_56 r d) (g69_72_51_53 r d) 18717 19061 (by decide +kernel)
theorem j7314 (r : Rules) (d : Data r) : r.good 18717 19019 317 368 168 :=
  r.join (g64_66_56_59 r d) (j7313 r d) 18717 19019 (by decide +kernel)
theorem j7315 (r : Rules) (d : Data r) : r.good 18446 19022 373 402 205 :=
  r.join (g72_75_48_50 r d) (g75_78_46_48 r d) 18446 19022 (by decide +kernel)
theorem j7316 (r : Rules) (d : Data r) : r.good 18717 19019 317 402 373 :=
  r.join (j7314 r d) (j7315 r d) 18717 19019 (by decide +kernel)
theorem j7317 (r : Rules) (d : Data r) : r.good 18524 19222 409 440 209 :=
  r.join (g78_81_44_46 r d) (g81_84_42_44 r d) 18524 19222 (by decide +kernel)
theorem j7318 (r : Rules) (d : Data r) : r.good 18680 19048 443 510 355 :=
  r.join (g84_90_40_42 r d) (g90_96_36_39 r d) 18680 19048 (by decide +kernel)
theorem j7319 (r : Rules) (d : Data r) : r.good 18680 19048 409 510 564 :=
  r.join (j7317 r d) (j7318 r d) 18680 19048 (by decide +kernel)
theorem j7320 (r : Rules) (d : Data r) : r.good 18717 19019 317 510 937 :=
  r.join (j7316 r d) (j7319 r d) 18717 19019 (by decide +kernel)
theorem j7321 (r : Rules) (d : Data r) : r.good 18390 19141 521 614 511 :=
  r.join (g96_101_33_36 r d) (g101_111_30_33 r d) 18390 19141 (by decide +kernel)
theorem j7322 (r : Rules) (d : Data r) : r.good 18390 19126 521 674 884 :=
  r.join (j7321 r d) (g111_121_27_30 r d) 18390 19126 (by decide +kernel)
theorem j7323 (r : Rules) (d : Data r) : r.good 18717 19019 317 674 1821 :=
  r.join (j7320 r d) (j7322 r d) 18717 19019 (by decide +kernel)
theorem j7324 (r : Rules) (d : Data r) : r.good 18727 19019 293 674 1952 :=
  r.join (j7312 r d) (j7323 r d) 18727 19019 (by decide +kernel)
theorem j7325 (r : Rules) (d : Data r) : r.good 18627 19317 743 888 889 :=
  r.join (g130_138_23_25 r d) (g138_153_21_23 r d) 18627 19317 (by decide +kernel)
theorem j7326 (r : Rules) (d : Data r) : r.good 18627 19317 677 888 1229 :=
  r.join (g121_130_25_28 r d) (j7325 r d) 18627 19317 (by decide +kernel)
theorem j7327 (r : Rules) (d : Data r) : r.good 17831 19663 1229 1622 2347 :=
  r.join (g199_228_12_15 r d) (g228_256_11_13 r d) 17831 19663 (by decide +kernel)
theorem j7328 (r : Rules) (d : Data r) : r.good 18345 19565 1087 1622 3079 :=
  r.join (g179_199_15_17 r d) (j7327 r d) 18345 19565 (by decide +kernel)
theorem j7329 (r : Rules) (d : Data r) : r.good 18345 19046 907 1622 3994 :=
  r.join (g153_179_17_20 r d) (j7328 r d) 18345 19046 (by decide +kernel)
theorem j7330 (r : Rules) (d : Data r) : r.good 18627 19046 677 1622 5223 :=
  r.join (j7326 r d) (j7329 r d) 18627 19046 (by decide +kernel)
theorem j7331 (r : Rules) (d : Data r) : r.good 18727 19019 293 1622 7175 :=
  r.join (j7324 r d) (j7330 r d) 18727 19019 (by decide +kernel)
theorem j7332 (r : Rules) (d : Data r) : r.good 18727 19019 293 3674 18649 :=
  r.join (j7331 r d) (j7307 r d) 18727 19019 (by decide +kernel)
theorem j7333 (r : Rules) (d : Data r) : r.good 18727 19019 293 8168 44220 :=
  r.join (j7332 r d) (j7289 r d) 18727 19019 (by decide +kernel)
theorem j7334 (r : Rules) (d : Data r) : r.good 18727 19019 293 17882 100023 :=
  r.join (j7333 r d) (j7267 r d) 18727 19019 (by decide +kernel)
theorem j7335 (r : Rules) (d : Data r) : r.good 18731 19019 293 18732 105063 :=
  r.join (j7334 r d) (g2048_2137_1_1 r d) 18731 19019 (by decide +kernel)
theorem block171 (r : Rules) (d : Data r) : r.cover 18733 18975 :=
  r.finish (j7335 r d) 18733 18975 47 (by decide +kernel)
theorem j7336 (r : Rules) (d : Data r) : r.good 18971 19340 307 314 99 :=
  r.join (g61_63_61_62 r d) (g63_64_60_61 r d) 18971 19340 (by decide +kernel)
theorem j7337 (r : Rules) (d : Data r) : r.good 18867 19336 317 332 33 :=
  r.join (g64_65_59_60 r d) (g65_66_57_58 r d) 18867 19336 (by decide +kernel)
theorem j7338 (r : Rules) (d : Data r) : r.good 18872 19336 317 338 66 :=
  r.join (j7337 r d) (g66_67_56_57 r d) 18872 19336 (by decide +kernel)
theorem j7339 (r : Rules) (d : Data r) : r.good 18846 19414 347 354 67 :=
  r.join (g67_69_54_55 r d) (g69_70_53_54 r d) 18846 19414 (by decide +kernel)
theorem j7340 (r : Rules) (d : Data r) : r.good 18717 19385 359 368 67 :=
  r.join (g70_71_52_53 r d) (g71_72_51_52 r d) 18717 19385 (by decide +kernel)
theorem j7341 (r : Rules) (d : Data r) : r.good 18846 19385 347 368 134 :=
  r.join (j7339 r d) (j7340 r d) 18846 19385 (by decide +kernel)
theorem j7342 (r : Rules) (d : Data r) : r.good 18872 19336 317 368 200 :=
  r.join (j7338 r d) (j7341 r d) 18872 19336 (by decide +kernel)
theorem j7343 (r : Rules) (d : Data r) : r.good 18767 19449 383 390 68 :=
  r.join (g74_75_49_50 r d) (g75_76_48_49 r d) 18767 19449 (by decide +kernel)
theorem j7344 (r : Rules) (d : Data r) : r.good 18950 19395 373 390 136 :=
  r.join (g72_74_50_51 r d) (j7343 r d) 18950 19395 (by decide +kernel)
theorem j7345 (r : Rules) (d : Data r) : r.good 18950 19395 373 402 205 :=
  r.join (j7344 r d) (g76_78_47_48 r d) 18950 19395 (by decide +kernel)
theorem j7346 (r : Rules) (d : Data r) : r.good 18950 19336 317 402 405 :=
  r.join (j7342 r d) (j7345 r d) 18950 19336 (by decide +kernel)
theorem j7347 (r : Rules) (d : Data r) : r.good 18945 19222 409 440 209 :=
  r.join (g78_81_45_46 r d) (g81_84_43_44 r d) 18945 19222 (by decide +kernel)
theorem j7348 (r : Rules) (d : Data r) : r.good 18901 19491 443 462 140 :=
  r.join (g84_86_42_43 r d) (g86_88_41_42 r d) 18901 19491 (by decide +kernel)
theorem j7349 (r : Rules) (d : Data r) : r.good 18945 19222 409 462 349 :=
  r.join (j7347 r d) (j7348 r d) 18945 19222 (by decide +kernel)
theorem j7350 (r : Rules) (d : Data r) : r.good 18681 19445 463 480 105 :=
  r.join (g88_90_40_41 r d) (g90_91_39_40 r d) 18681 19445 (by decide +kernel)
theorem j7351 (r : Rules) (d : Data r) : r.good 18962 19479 487 510 178 :=
  r.join (g91_94_38_39 r d) (g94_96_37_38 r d) 18962 19479 (by decide +kernel)
theorem j7352 (r : Rules) (d : Data r) : r.good 18962 19445 463 510 283 :=
  r.join (j7350 r d) (j7351 r d) 18962 19445 (by decide +kernel)
theorem j7353 (r : Rules) (d : Data r) : r.good 18962 19222 409 510 632 :=
  r.join (j7349 r d) (j7352 r d) 18962 19222 (by decide +kernel)
theorem j7354 (r : Rules) (d : Data r) : r.good 18962 19222 317 510 1037 :=
  r.join (j7346 r d) (j7353 r d) 18962 19222 (by decide +kernel)
theorem j7355 (r : Rules) (d : Data r) : r.good 18938 19691 547 572 145 :=
  r.join (g99_101_34_35 r d) (g101_104_33_34 r d) 18938 19691 (by decide +kernel)
theorem j7356 (r : Rules) (d : Data r) : r.good 18938 19276 521 572 253 :=
  r.join (g96_99_35_36 r d) (j7355 r d) 18938 19276 (by decide +kernel)
theorem j7357 (r : Rules) (d : Data r) : r.good 18976 19617 577 608 220 :=
  r.join (g104_107_32_33 r d) (g107_110_31_32 r d) 18976 19617 (by decide +kernel)
theorem j7358 (r : Rules) (d : Data r) : r.good 18976 19276 521 608 473 :=
  r.join (j7356 r d) (j7357 r d) 18976 19276 (by decide +kernel)
theorem j7359 (r : Rules) (d : Data r) : r.good 18937 19560 613 654 297 :=
  r.join (g110_113_30_31 r d) (g113_118_29_30 r d) 18937 19560 (by decide +kernel)
theorem j7360 (r : Rules) (d : Data r) : r.good 18694 19627 677 720 226 :=
  r.join (g121_124_27_28 r d) (g124_127_26_27 r d) 18694 19627 (by decide +kernel)
theorem j7361 (r : Rules) (d : Data r) : r.good 18844 19627 659 720 338 :=
  r.join (g118_121_28_29 r d) (j7360 r d) 18844 19627 (by decide +kernel)
theorem j7362 (r : Rules) (d : Data r) : r.good 18937 19560 613 720 635 :=
  r.join (j7359 r d) (j7361 r d) 18937 19560 (by decide +kernel)
theorem j7363 (r : Rules) (d : Data r) : r.good 18976 19276 521 720 1108 :=
  r.join (j7358 r d) (j7362 r d) 18976 19276 (by decide +kernel)
theorem j7364 (r : Rules) (d : Data r) : r.good 18976 19222 317 720 2145 :=
  r.join (j7354 r d) (j7363 r d) 18976 19222 (by decide +kernel)
theorem j7365 (r : Rules) (d : Data r) : r.good 18976 19222 307 720 2244 :=
  r.join (j7336 r d) (j7364 r d) 18976 19222 (by decide +kernel)
theorem j7366 (r : Rules) (d : Data r) : r.good 18653 19674 757 812 307 :=
  r.join (g132_136_24_25 r d) (g136_140_23_24 r d) 18653 19674 (by decide +kernel)
theorem j7367 (r : Rules) (d : Data r) : r.good 18775 19628 727 812 497 :=
  r.join (g127_132_25_26 r d) (j7366 r d) 18775 19628 (by decide +kernel)
theorem j7368 (r : Rules) (d : Data r) : r.good 18820 19513 863 942 431 :=
  r.join (g148_152_21_22 r d) (g152_159_20_21 r d) 18820 19513 (by decide +kernel)
theorem j7369 (r : Rules) (d : Data r) : r.good 18898 19513 821 942 741 :=
  r.join (g140_148_22_23 r d) (j7368 r d) 18898 19513 (by decide +kernel)
theorem j7370 (r : Rules) (d : Data r) : r.good 18898 19513 821 992 1018 :=
  r.join (j7369 r d) (g159_166_19_20 r d) 18898 19513 (by decide +kernel)
theorem j7371 (r : Rules) (d : Data r) : r.good 18898 19513 727 992 1515 :=
  r.join (j7367 r d) (j7370 r d) 18898 19513 (by decide +kernel)
theorem j7372 (r : Rules) (d : Data r) : r.good 18649 19626 997 1098 641 :=
  r.join (g166_172_18_19 r d) (g172_183_17_18 r d) 18649 19626 (by decide +kernel)
theorem j7373 (r : Rules) (d : Data r) : r.good 18494 19791 1187 1322 905 :=
  r.join (g193_201_15_16 r d) (g201_215_14_15 r d) 18494 19791 (by decide +kernel)
theorem j7374 (r : Rules) (d : Data r) : r.good 18896 19791 1103 1322 1311 :=
  r.join (g183_193_16_17 r d) (j7373 r d) 18896 19791 (by decide +kernel)
theorem j7375 (r : Rules) (d : Data r) : r.good 18372 20058 1439 1622 1268 :=
  r.join (g226_241_12_13 r d) (g241_256_11_12 r d) 18372 20058 (by decide +kernel)
theorem j7376 (r : Rules) (d : Data r) : r.good 18629 19904 1327 1622 1727 :=
  r.join (g215_226_13_14 r d) (j7375 r d) 18629 19904 (by decide +kernel)
theorem j7377 (r : Rules) (d : Data r) : r.good 18896 19791 1103 1622 3038 :=
  r.join (j7374 r d) (j7376 r d) 18896 19791 (by decide +kernel)
theorem j7378 (r : Rules) (d : Data r) : r.good 18896 19626 997 1622 3679 :=
  r.join (j7372 r d) (j7377 r d) 18896 19626 (by decide +kernel)
theorem j7379 (r : Rules) (d : Data r) : r.good 18898 19513 727 1622 5194 :=
  r.join (j7371 r d) (j7378 r d) 18898 19513 (by decide +kernel)
theorem j7380 (r : Rules) (d : Data r) : r.good 18976 19222 307 1622 7438 :=
  r.join (j7365 r d) (j7379 r d) 18976 19222 (by decide +kernel)
theorem j7381 (r : Rules) (d : Data r) : r.good 18891 19523 1627 2100 2564 :=
  r.join (g256_288_10_11 r d) (g288_316_9_10 r d) 18891 19523 (by decide +kernel)
theorem j7382 (r : Rules) (d : Data r) : r.good 18613 20780 2111 2660 3048 :=
  r.join (g316_341_8_9 r d) (g341_384_7_8 r d) 18613 20780 (by decide +kernel)
theorem j7383 (r : Rules) (d : Data r) : r.good 18891 19523 1627 2660 5612 :=
  r.join (j7381 r d) (j7382 r d) 18891 19523 (by decide +kernel)
theorem j7384 (r : Rules) (d : Data r) : r.good 18365 20208 2663 3674 5948 :=
  r.join (g384_416_6_7 r d) (g416_512_5_6 r d) 18365 20208 (by decide +kernel)
theorem j7385 (r : Rules) (d : Data r) : r.good 18891 19523 1627 3674 11560 :=
  r.join (j7383 r d) (j7384 r d) 18891 19523 (by decide +kernel)
theorem j7386 (r : Rules) (d : Data r) : r.good 18976 19222 307 3674 18998 :=
  r.join (j7380 r d) (j7385 r d) 18976 19222 (by decide +kernel)
theorem j7387 (r : Rules) (d : Data r) : r.good 17553 21094 3677 5852 12497 :=
  r.join (g512_576_4_5 r d) (g576_768_3_4 r d) 17553 21094 (by decide +kernel)
theorem j7388 (r : Rules) (d : Data r) : r.good 17553 21094 3677 8168 25570 :=
  r.join (j7387 r d) (g768_1024_2_3 r d) 17553 21094 (by decide +kernel)
theorem j7389 (r : Rules) (d : Data r) : r.good 18976 19222 307 8168 44568 :=
  r.join (j7386 r d) (j7388 r d) 18976 19222 (by decide +kernel)
theorem j7390 (r : Rules) (d : Data r) : r.good 18976 19222 307 17882 100371 :=
  r.join (j7389 r d) (j7267 r d) 18976 19222 (by decide +kernel)
theorem j7391 (r : Rules) (d : Data r) : r.good 18976 19222 307 18974 106490 :=
  r.join (j7390 r d) (g2048_2156_1_1 r d) 18976 19222 (by decide +kernel)
theorem block172 (r : Rules) (d : Data r) : r.cover 18976 19219 :=
  r.finish (j7391 r d) 18976 19219 47 (by decide +kernel)
theorem j7392 (r : Rules) (d : Data r) : r.good 19093 19592 307 314 99 :=
  r.join (g61_62_62_63 r d) (g62_64_61_62 r d) 19093 19592 (by decide +kernel)
theorem j7393 (r : Rules) (d : Data r) : r.good 19209 19528 317 338 100 :=
  r.join (g64_65_60_61 r d) (g65_67_57_58 r d) 19209 19528 (by decide +kernel)
theorem j7394 (r : Rules) (d : Data r) : r.good 19195 19767 347 354 66 :=
  r.join (g67_69_55_56 r d) (g69_70_54_55 r d) 19195 19767 (by decide +kernel)
theorem j7395 (r : Rules) (d : Data r) : r.good 19084 19744 359 368 67 :=
  r.join (g70_71_53_54 r d) (g71_72_52_53 r d) 19084 19744 (by decide +kernel)
theorem j7396 (r : Rules) (d : Data r) : r.good 19195 19744 347 368 133 :=
  r.join (j7394 r d) (j7395 r d) 19195 19744 (by decide +kernel)
theorem j7397 (r : Rules) (d : Data r) : r.good 19209 19528 317 368 233 :=
  r.join (j7393 r d) (j7396 r d) 19209 19528 (by decide +kernel)
theorem j7398 (r : Rules) (d : Data r) : r.good 19150 19707 379 390 102 :=
  r.join (g73_75_50_51 r d) (g75_76_49_50 r d) 19150 19707 (by decide +kernel)
theorem j7399 (r : Rules) (d : Data r) : r.good 19150 19707 373 390 136 :=
  r.join (g72_73_51_52 r d) (j7398 r d) 19150 19707 (by decide +kernel)
theorem j7400 (r : Rules) (d : Data r) : r.good 19056 19648 397 402 68 :=
  r.join (g76_77_48_49 r d) (g77_78_47_48 r d) 19056 19648 (by decide +kernel)
theorem j7401 (r : Rules) (d : Data r) : r.good 19056 19631 397 410 102 :=
  r.join (j7400 r d) (g78_79_46_47 r d) 19056 19631 (by decide +kernel)
theorem j7402 (r : Rules) (d : Data r) : r.good 19150 19631 373 410 238 :=
  r.join (j7399 r d) (j7401 r d) 19150 19631 (by decide +kernel)
theorem j7403 (r : Rules) (d : Data r) : r.good 19209 19528 317 410 471 :=
  r.join (j7397 r d) (j7402 r d) 19209 19528 (by decide +kernel)
theorem j7404 (r : Rules) (d : Data r) : r.good 19052 19692 419 434 139 :=
  r.join (g79_81_45_46 r d) (g81_83_44_45 r d) 19052 19692 (by decide +kernel)
theorem j7405 (r : Rules) (d : Data r) : r.good 19194 19754 439 458 140 :=
  r.join (g83_85_43_44 r d) (g85_87_42_43 r d) 19194 19754 (by decide +kernel)
theorem j7406 (r : Rules) (d : Data r) : r.good 19194 19692 419 458 279 :=
  r.join (j7404 r d) (j7405 r d) 19194 19692 (by decide +kernel)
theorem j7407 (r : Rules) (d : Data r) : r.good 19149 19638 461 492 177 :=
  r.join (g87_90_41_42 r d) (g90_93_39_40 r d) 19149 19638 (by decide +kernel)
theorem j7408 (r : Rules) (d : Data r) : r.good 19114 19850 499 510 70 :=
  r.join (g93_95_38_39 r d) (g95_96_37_38 r d) 19114 19850 (by decide +kernel)
theorem j7409 (r : Rules) (d : Data r) : r.good 19149 19638 461 510 247 :=
  r.join (j7407 r d) (j7408 r d) 19149 19638 (by decide +kernel)
theorem j7410 (r : Rules) (d : Data r) : r.good 19194 19638 419 510 526 :=
  r.join (j7406 r d) (j7409 r d) 19194 19638 (by decide +kernel)
theorem j7411 (r : Rules) (d : Data r) : r.good 19209 19528 317 510 997 :=
  r.join (j7403 r d) (j7410 r d) 19209 19528 (by decide +kernel)
theorem j7412 (r : Rules) (d : Data r) : r.good 18938 19475 541 572 181 :=
  r.join (g98_101_34_35 r d) (g101_104_33_34 r d) 18938 19475 (by decide +kernel)
theorem j7413 (r : Rules) (d : Data r) : r.good 18938 19475 521 572 253 :=
  r.join (g96_98_36_37 r d) (j7412 r d) 18938 19475 (by decide +kernel)
theorem j7414 (r : Rules) (d : Data r) : r.good 19127 19617 577 618 294 :=
  r.join (g104_107_32_33 r d) (g107_112_31_32 r d) 19127 19617 (by decide +kernel)
theorem j7415 (r : Rules) (d : Data r) : r.good 19127 19475 521 618 547 :=
  r.join (j7413 r d) (j7414 r d) 19127 19475 (by decide +kernel)
theorem j7416 (r : Rules) (d : Data r) : r.good 19111 19807 619 660 260 :=
  r.join (g112_114_30_31 r d) (g114_119_29_30 r d) 19111 19807 (by decide +kernel)
theorem j7417 (r : Rules) (d : Data r) : r.good 18956 19806 661 702 225 :=
  r.join (g119_122_28_29 r d) (g122_125_27_28 r d) 18956 19806 (by decide +kernel)
theorem j7418 (r : Rules) (d : Data r) : r.good 19111 19806 619 702 485 :=
  r.join (j7416 r d) (j7417 r d) 19111 19806 (by decide +kernel)
theorem j7419 (r : Rules) (d : Data r) : r.good 19127 19475 521 702 1032 :=
  r.join (j7415 r d) (j7418 r d) 19127 19475 (by decide +kernel)
theorem j7420 (r : Rules) (d : Data r) : r.good 19209 19475 317 702 2029 :=
  r.join (j7411 r d) (j7419 r d) 19209 19475 (by decide +kernel)
theorem j7421 (r : Rules) (d : Data r) : r.good 19209 19475 307 702 2128 :=
  r.join (j7392 r d) (j7420 r d) 19209 19475 (by decide +kernel)
theorem j7422 (r : Rules) (d : Data r) : r.good 19128 19993 743 798 305 :=
  r.join (g130_134_25_26 r d) (g134_138_24_25 r d) 19128 19993 (by decide +kernel)
theorem j7423 (r : Rules) (d : Data r) : r.good 19214 19851 709 798 495 :=
  r.join (g125_130_26_27 r d) (j7422 r d) 19214 19851 (by decide +kernel)
theorem j7424 (r : Rules) (d : Data r) : r.good 18940 19710 857 948 548 :=
  r.join (g146_153_21_22 r d) (g153_160_20_21 r d) 18940 19710 (by decide +kernel)
theorem j7425 (r : Rules) (d : Data r) : r.good 18940 19710 827 948 703 :=
  r.join (g142_146_22_23 r d) (j7424 r d) 18940 19710 (by decide +kernel)
theorem j7426 (r : Rules) (d : Data r) : r.good 18940 19710 809 948 857 :=
  r.join (g138_142_23_24 r d) (j7425 r d) 18940 19710 (by decide +kernel)
theorem j7427 (r : Rules) (d : Data r) : r.good 19214 19710 709 948 1352 :=
  r.join (j7423 r d) (j7426 r d) 19214 19710 (by decide +kernel)
theorem j7428 (r : Rules) (d : Data r) : r.good 19193 19939 997 1130 804 :=
  r.join (g166_178_18_19 r d) (g178_188_17_18 r d) 19193 19939 (by decide +kernel)
theorem j7429 (r : Rules) (d : Data r) : r.good 19193 19939 953 1130 1042 :=
  r.join (g160_166_19_20 r d) (j7428 r d) 19193 19939 (by decide +kernel)
theorem j7430 (r : Rules) (d : Data r) : r.good 19155 19566 1151 1368 1234 :=
  r.join (g188_205_15_16 r d) (g205_218_14_15 r d) 19155 19566 (by decide +kernel)
theorem j7431 (r : Rules) (d : Data r) : r.good 18516 20136 1451 1622 1185 :=
  r.join (g228_242_12_13 r d) (g242_256_11_12 r d) 18516 20136 (by decide +kernel)
theorem j7432 (r : Rules) (d : Data r) : r.good 18811 20136 1373 1622 1603 :=
  r.join (g218_228_13_14 r d) (j7431 r d) 18811 20136 (by decide +kernel)
theorem j7433 (r : Rules) (d : Data r) : r.good 19155 19566 1151 1622 2837 :=
  r.join (j7430 r d) (j7432 r d) 19155 19566 (by decide +kernel)
theorem j7434 (r : Rules) (d : Data r) : r.good 19193 19566 953 1622 3879 :=
  r.join (j7429 r d) (j7433 r d) 19193 19566 (by decide +kernel)
theorem j7435 (r : Rules) (d : Data r) : r.good 19214 19566 709 1622 5231 :=
  r.join (j7427 r d) (j7434 r d) 19214 19566 (by decide +kernel)
theorem j7436 (r : Rules) (d : Data r) : r.good 19214 19475 307 1622 7359 :=
  r.join (j7421 r d) (j7435 r d) 19214 19475 (by decide +kernel)
theorem j7437 (r : Rules) (d : Data r) : r.good 19014 21303 2663 3674 5948 :=
  r.join (g384_448_6_7 r d) (g448_512_5_6 r d) 19014 21303 (by decide +kernel)
theorem j7438 (r : Rules) (d : Data r) : r.good 19014 19523 1627 3674 11560 :=
  r.join (j7383 r d) (j7437 r d) 19014 19523 (by decide +kernel)
theorem j7439 (r : Rules) (d : Data r) : r.good 19214 19475 307 3674 18919 :=
  r.join (j7436 r d) (j7438 r d) 19214 19475 (by decide +kernel)
theorem j7440 (r : Rules) (d : Data r) : r.good 19036 22061 3677 5852 12497 :=
  r.join (g512_640_4_5 r d) (g640_768_3_4 r d) 19036 22061 (by decide +kernel)
theorem j7441 (r : Rules) (d : Data r) : r.good 19036 22061 3677 8168 25570 :=
  r.join (j7440 r d) (g768_1024_2_3 r d) 19036 22061 (by decide +kernel)
theorem j7442 (r : Rules) (d : Data r) : r.good 19214 19475 307 8168 44489 :=
  r.join (j7439 r d) (j7441 r d) 19214 19475 (by decide +kernel)
theorem j7443 (r : Rules) (d : Data r) : r.good 19214 19475 307 17882 100292 :=
  r.join (j7442 r d) (j7267 r d) 19214 19475 (by decide +kernel)
theorem j7444 (r : Rules) (d : Data r) : r.good 19219 19475 307 19220 107720 :=
  r.join (j7443 r d) (g2048_2179_1_1 r d) 19219 19475 (by decide +kernel)
theorem block173 (r : Rules) (d : Data r) : r.cover 19220 19463 :=
  r.finish (j7444 r d) 19220 19463 47 (by decide +kernel)
theorem j7445 (r : Rules) (d : Data r) : r.good 19432 19859 331 360 167 :=
  r.join (g65_68_56_59 r d) (g68_71_54_56 r d) 19432 19859 (by decide +kernel)
theorem j7446 (r : Rules) (d : Data r) : r.good 19432 19859 307 360 233 :=
  r.join (g61_65_61_64 r d) (j7445 r d) 19432 19859 (by decide +kernel)
theorem j7447 (r : Rules) (d : Data r) : r.good 19453 19915 383 420 207 :=
  r.join (g74_77_49_51 r d) (g77_80_46_49 r d) 19453 19915 (by decide +kernel)
theorem j7448 (r : Rules) (d : Data r) : r.good 19453 19817 367 420 309 :=
  r.join (g71_74_51_53 r d) (j7447 r d) 19453 19817 (by decide +kernel)
theorem j7449 (r : Rules) (d : Data r) : r.good 19453 19817 307 420 542 :=
  r.join (j7446 r d) (j7448 r d) 19453 19817 (by decide +kernel)
theorem j7450 (r : Rules) (d : Data r) : r.good 19446 20080 457 488 212 :=
  r.join (g86_89_42_43 r d) (g89_92_39_42 r d) 19446 20080 (by decide +kernel)
theorem j7451 (r : Rules) (d : Data r) : r.good 19446 19786 421 488 387 :=
  r.join (g80_86_43_46 r d) (j7450 r d) 19446 19786 (by decide +kernel)
theorem j7452 (r : Rules) (d : Data r) : r.good 19351 20016 491 570 253 :=
  r.join (g92_98_37_40 r d) (g98_103_34_36 r d) 19351 20016 (by decide +kernel)
theorem j7453 (r : Rules) (d : Data r) : r.good 19189 19984 571 678 667 :=
  r.join (g103_113_31_34 r d) (g113_122_28_31 r d) 19189 19984 (by decide +kernel)
theorem j7454 (r : Rules) (d : Data r) : r.good 19351 19984 491 678 920 :=
  r.join (j7452 r d) (j7453 r d) 19351 19984 (by decide +kernel)
theorem j7455 (r : Rules) (d : Data r) : r.good 19446 19786 421 678 1307 :=
  r.join (j7451 r d) (j7454 r d) 19446 19786 (by decide +kernel)
theorem j7456 (r : Rules) (d : Data r) : r.good 19453 19786 307 678 1849 :=
  r.join (j7449 r d) (j7455 r d) 19453 19786 (by decide +kernel)
theorem j7457 (r : Rules) (d : Data r) : r.good 19416 20274 751 908 891 :=
  r.join (g131_139_24_26 r d) (g139_154_21_24 r d) 19416 20274 (by decide +kernel)
theorem j7458 (r : Rules) (d : Data r) : r.good 19416 19806 683 908 1232 :=
  r.join (g122_131_26_28 r d) (j7457 r d) 19416 19806 (by decide +kernel)
theorem j7459 (r : Rules) (d : Data r) : r.good 18943 20041 911 1154 1319 :=
  r.join (g154_167_19_21 r d) (g167_190_16_19 r d) 18943 20041 (by decide +kernel)
theorem j7460 (r : Rules) (d : Data r) : r.good 19452 19770 1163 1622 2757 :=
  r.join (g190_223_13_16 r d) (g223_256_12_13 r d) 19452 19770 (by decide +kernel)
theorem j7461 (r : Rules) (d : Data r) : r.good 19452 19770 911 1622 4076 :=
  r.join (j7459 r d) (j7460 r d) 19452 19770 (by decide +kernel)
theorem j7462 (r : Rules) (d : Data r) : r.good 19452 19770 683 1622 5308 :=
  r.join (j7458 r d) (j7461 r d) 19452 19770 (by decide +kernel)
theorem j7463 (r : Rules) (d : Data r) : r.good 19453 19770 307 1622 7157 :=
  r.join (j7456 r d) (j7462 r d) 19453 19770 (by decide +kernel)
theorem j7464 (r : Rules) (d : Data r) : r.good 18365 20208 2137 3674 8820 :=
  r.join (g320_416_6_9 r d) (g416_512_5_6 r d) 18365 20208 (by decide +kernel)
theorem j7465 (r : Rules) (d : Data r) : r.good 19179 20208 1627 3674 11473 :=
  r.join (g256_320_9_12 r d) (j7464 r d) 19179 20208 (by decide +kernel)
theorem j7466 (r : Rules) (d : Data r) : r.good 19453 19770 307 3674 18630 :=
  r.join (j7463 r d) (j7465 r d) 19453 19770 (by decide +kernel)
theorem j7467 (r : Rules) (d : Data r) : r.good 19453 19770 307 8168 44201 :=
  r.join (j7466 r d) (j7289 r d) 19453 19770 (by decide +kernel)
theorem j7468 (r : Rules) (d : Data r) : r.good 19453 19770 307 17882 100004 :=
  r.join (j7467 r d) (j7267 r d) 19453 19770 (by decide +kernel)
theorem j7469 (r : Rules) (d : Data r) : r.good 19463 19770 307 19464 108970 :=
  r.join (j7468 r d) (g2048_2206_1_1 r d) 19463 19770 (by decide +kernel)
theorem block174 (r : Rules) (d : Data r) : r.cover 19464 19707 :=
  r.finish (j7469 r d) 19464 19707 47 (by decide +kernel)
theorem j7470 (r : Rules) (d : Data r) : r.good 19546 20190 331 338 66 :=
  r.join (g65_66_59_60 r d) (g66_67_58_59 r d) 19546 20190 (by decide +kernel)
theorem j7471 (r : Rules) (d : Data r) : r.good 19654 20031 313 338 132 :=
  r.join (g63_65_62_63 r d) (j7470 r d) 19654 20031 (by decide +kernel)
theorem j7472 (r : Rules) (d : Data r) : r.good 19544 20120 347 354 66 :=
  r.join (g67_69_56_57 r d) (g69_70_55_56 r d) 19544 20120 (by decide +kernel)
theorem j7473 (r : Rules) (d : Data r) : r.good 19451 20103 359 368 67 :=
  r.join (g70_71_54_55 r d) (g71_72_53_54 r d) 19451 20103 (by decide +kernel)
theorem j7474 (r : Rules) (d : Data r) : r.good 19544 20103 347 368 133 :=
  r.join (j7472 r d) (j7473 r d) 19544 20103 (by decide +kernel)
theorem j7475 (r : Rules) (d : Data r) : r.good 19654 20031 313 368 265 :=
  r.join (j7471 r d) (j7474 r d) 19654 20031 (by decide +kernel)
theorem j7476 (r : Rules) (d : Data r) : r.good 19533 20227 383 390 68 :=
  r.join (g74_75_51_52 r d) (g75_76_50_51 r d) 19533 20227 (by decide +kernel)
theorem j7477 (r : Rules) (d : Data r) : r.good 19708 20141 373 390 136 :=
  r.join (g72_74_52_53 r d) (j7476 r d) 19708 20141 (by decide +kernel)
theorem j7478 (r : Rules) (d : Data r) : r.good 19693 20040 397 420 138 :=
  r.join (g76_78_49_50 r d) (g78_80_47_48 r d) 19693 20040 (by decide +kernel)
theorem j7479 (r : Rules) (d : Data r) : r.good 19708 20040 373 420 274 :=
  r.join (j7477 r d) (j7478 r d) 19708 20040 (by decide +kernel)
theorem j7480 (r : Rules) (d : Data r) : r.good 19485 20207 421 434 70 :=
  r.join (g80_81_46_47 r d) (g81_83_45_46 r d) 19485 20207 (by decide +kernel)
theorem j7481 (r : Rules) (d : Data r) : r.good 19708 20040 373 434 344 :=
  r.join (j7479 r d) (j7480 r d) 19708 20040 (by decide +kernel)
theorem j7482 (r : Rules) (d : Data r) : r.good 19708 20031 313 434 609 :=
  r.join (j7475 r d) (j7481 r d) 19708 20031 (by decide +kernel)
theorem j7483 (r : Rules) (d : Data r) : r.good 19651 20193 439 458 105 :=
  r.join (g83_85_44_45 r d) (g85_87_43_44 r d) 19651 20193 (by decide +kernel)
theorem j7484 (r : Rules) (d : Data r) : r.good 19640 19959 479 510 142 :=
  r.join (g90_93_40_41 r d) (g93_96_38_39 r d) 19640 19959 (by decide +kernel)
theorem j7485 (r : Rules) (d : Data r) : r.good 19640 19959 461 510 248 :=
  r.join (g87_90_42_43 r d) (j7484 r d) 19640 19959 (by decide +kernel)
theorem j7486 (r : Rules) (d : Data r) : r.good 19651 19959 439 510 353 :=
  r.join (j7483 r d) (j7485 r d) 19651 19959 (by decide +kernel)
theorem j7487 (r : Rules) (d : Data r) : r.good 19495 20016 541 572 218 :=
  r.join (g98_101_35_36 r d) (g101_104_34_35 r d) 19495 20016 (by decide +kernel)
theorem j7488 (r : Rules) (d : Data r) : r.good 19495 20016 521 572 290 :=
  r.join (g96_98_37_38 r d) (j7487 r d) 19495 20016 (by decide +kernel)
theorem j7489 (r : Rules) (d : Data r) : r.good 19569 20194 577 608 220 :=
  r.join (g104_107_33_34 r d) (g107_110_32_33 r d) 19569 20194 (by decide +kernel)
theorem j7490 (r : Rules) (d : Data r) : r.good 19569 20016 521 608 510 :=
  r.join (j7488 r d) (j7489 r d) 19569 20016 (by decide +kernel)
theorem j7491 (r : Rules) (d : Data r) : r.good 19590 20191 613 654 260 :=
  r.join (g110_113_31_32 r d) (g113_118_30_31 r d) 19590 20191 (by decide +kernel)
theorem j7492 (r : Rules) (d : Data r) : r.good 19413 20309 677 720 226 :=
  r.join (g121_124_28_29 r d) (g124_127_27_28 r d) 19413 20309 (by decide +kernel)
theorem j7493 (r : Rules) (d : Data r) : r.good 19517 20309 659 720 338 :=
  r.join (g118_121_29_30 r d) (j7492 r d) 19517 20309 (by decide +kernel)
theorem j7494 (r : Rules) (d : Data r) : r.good 19590 20191 613 720 598 :=
  r.join (j7491 r d) (j7493 r d) 19590 20191 (by decide +kernel)
theorem j7495 (r : Rules) (d : Data r) : r.good 19590 20016 521 720 1108 :=
  r.join (j7490 r d) (j7494 r d) 19590 20016 (by decide +kernel)
theorem j7496 (r : Rules) (d : Data r) : r.good 19651 19959 439 720 1461 :=
  r.join (j7486 r d) (j7495 r d) 19651 19959 (by decide +kernel)
theorem j7497 (r : Rules) (d : Data r) : r.good 19708 19959 313 720 2070 :=
  r.join (j7482 r d) (j7496 r d) 19708 19959 (by decide +kernel)
theorem j7498 (r : Rules) (d : Data r) : r.good 19708 19954 307 720 2103 :=
  r.join (g61_63_63_64 r d) (j7497 r d) 19708 19954 (by decide +kernel)
theorem j7499 (r : Rules) (d : Data r) : r.good 19464 20438 757 812 307 :=
  r.join (g132_136_25_26 r d) (g136_140_24_25 r d) 19464 20438 (by decide +kernel)
theorem j7500 (r : Rules) (d : Data r) : r.good 19526 20355 727 812 497 :=
  r.join (g127_132_26_27 r d) (j7499 r d) 19526 20355 (by decide +kernel)
theorem j7501 (r : Rules) (d : Data r) : r.good 19677 20135 839 938 548 :=
  r.join (g144_151_22_23 r d) (g151_158_21_22 r d) 19677 20135 (by decide +kernel)
theorem j7502 (r : Rules) (d : Data r) : r.good 19677 20135 821 938 703 :=
  r.join (g140_144_23_24 r d) (j7501 r d) 19677 20135 (by decide +kernel)
theorem j7503 (r : Rules) (d : Data r) : r.good 19677 20135 821 984 980 :=
  r.join (j7502 r d) (g158_165_20_21 r d) 19677 20135 (by decide +kernel)
theorem j7504 (r : Rules) (d : Data r) : r.good 19677 20135 727 984 1477 :=
  r.join (j7500 r d) (j7503 r d) 19677 20135 (by decide +kernel)
theorem j7505 (r : Rules) (d : Data r) : r.good 19674 20619 1031 1124 604 :=
  r.join (g171_182_18_19 r d) (g182_187_17_18 r d) 19674 20619 (by decide +kernel)
theorem j7506 (r : Rules) (d : Data r) : r.good 19674 20619 991 1124 803 :=
  r.join (g165_171_19_20 r d) (j7505 r d) 19674 20619 (by decide +kernel)
theorem j7507 (r : Rules) (d : Data r) : r.good 19515 20321 1129 1302 983 :=
  r.join (g187_196_16_17 r d) (g196_211_15_16 r d) 19515 20321 (by decide +kernel)
theorem j7508 (r : Rules) (d : Data r) : r.good 19452 20504 1367 1622 1645 :=
  r.join (g217_237_13_14 r d) (g237_256_12_13 r d) 19452 20504 (by decide +kernel)
theorem j7509 (r : Rules) (d : Data r) : r.good 19452 20504 1303 1622 1893 :=
  r.join (g211_217_14_15 r d) (j7508 r d) 19452 20504 (by decide +kernel)
theorem j7510 (r : Rules) (d : Data r) : r.good 19515 20321 1129 1622 2876 :=
  r.join (j7507 r d) (j7509 r d) 19515 20321 (by decide +kernel)
theorem j7511 (r : Rules) (d : Data r) : r.good 19674 20321 991 1622 3679 :=
  r.join (j7506 r d) (j7510 r d) 19674 20321 (by decide +kernel)
theorem j7512 (r : Rules) (d : Data r) : r.good 19677 20135 727 1622 5156 :=
  r.join (j7504 r d) (j7511 r d) 19677 20135 (by decide +kernel)
theorem j7513 (r : Rules) (d : Data r) : r.good 19708 19954 307 1622 7259 :=
  r.join (j7498 r d) (j7512 r d) 19708 19954 (by decide +kernel)
theorem j7514 (r : Rules) (d : Data r) : r.good 19283 21107 1627 1878 1335 :=
  r.join (g256_272_11_12 r d) (g272_287_10_11 r d) 19283 21107 (by decide +kernel)
theorem j7515 (r : Rules) (d : Data r) : r.good 19283 20668 1627 2100 2562 :=
  r.join (j7514 r d) (g287_316_9_10 r d) 19283 20668 (by decide +kernel)
theorem j7516 (r : Rules) (d : Data r) : r.good 19283 20668 1627 2660 5610 :=
  r.join (j7515 r d) (j7382 r d) 19283 20668 (by decide +kernel)
theorem j7517 (r : Rules) (d : Data r) : r.good 19283 20668 1627 3674 11558 :=
  r.join (j7516 r d) (j7437 r d) 19283 20668 (by decide +kernel)
theorem j7518 (r : Rules) (d : Data r) : r.good 19708 19954 307 3674 18817 :=
  r.join (j7513 r d) (j7517 r d) 19708 19954 (by decide +kernel)
theorem j7519 (r : Rules) (d : Data r) : r.good 19708 19954 307 8168 44387 :=
  r.join (j7518 r d) (j7441 r d) 19708 19954 (by decide +kernel)
theorem j7520 (r : Rules) (d : Data r) : r.good 19708 19954 307 17882 100190 :=
  r.join (j7519 r d) (j7267 r d) 19708 19954 (by decide +kernel)
theorem j7521 (r : Rules) (d : Data r) : r.good 19708 19954 307 19700 110467 :=
  r.join (j7520 r d) (g2048_2229_1_1 r d) 19708 19954 (by decide +kernel)
theorem block175 (r : Rules) (d : Data r) : r.cover 19708 19950 :=
  r.finish (j7521 r d) 19708 19950 47 (by decide +kernel)
theorem j7522 (r : Rules) (d : Data r) : r.good 19893 20219 337 368 168 :=
  r.join (g66_69_57_59 r d) (g69_72_54_57 r d) 19893 20219 (by decide +kernel)
theorem j7523 (r : Rules) (d : Data r) : r.good 19893 20219 317 368 234 :=
  r.join (g64_66_60_63 r d) (j7522 r d) 19893 20219 (by decide +kernel)
theorem j7524 (r : Rules) (d : Data r) : r.good 19916 20227 373 402 205 :=
  r.join (g72_75_52_54 r d) (g75_78_49_51 r d) 19916 20227 (by decide +kernel)
theorem j7525 (r : Rules) (d : Data r) : r.good 19916 20219 317 402 439 :=
  r.join (j7523 r d) (j7524 r d) 19916 20219 (by decide +kernel)
theorem j7526 (r : Rules) (d : Data r) : r.good 19787 20256 409 458 209 :=
  r.join (g78_81_47_49 r d) (g81_87_43_46 r d) 19787 20256 (by decide +kernel)
theorem j7527 (r : Rules) (d : Data r) : r.good 19851 20283 461 510 212 :=
  r.join (g87_93_40_43 r d) (g93_96_39_40 r d) 19851 20283 (by decide +kernel)
theorem j7528 (r : Rules) (d : Data r) : r.good 19851 20256 409 510 421 :=
  r.join (j7526 r d) (j7527 r d) 19851 20256 (by decide +kernel)
theorem j7529 (r : Rules) (d : Data r) : r.good 19916 20219 317 510 860 :=
  r.join (j7525 r d) (j7528 r d) 19916 20219 (by decide +kernel)
theorem j7530 (r : Rules) (d : Data r) : r.good 19616 20267 521 614 512 :=
  r.join (g96_101_35_38 r d) (g101_111_32_35 r d) 19616 20267 (by decide +kernel)
theorem j7531 (r : Rules) (d : Data r) : r.good 19616 20267 521 674 847 :=
  r.join (j7530 r d) (g111_121_29_32 r d) 19616 20267 (by decide +kernel)
theorem j7532 (r : Rules) (d : Data r) : r.good 19916 20219 317 674 1707 :=
  r.join (j7529 r d) (j7531 r d) 19916 20219 (by decide +kernel)
theorem j7533 (r : Rules) (d : Data r) : r.good 19916 20214 311 674 1740 :=
  r.join (g62_64_63_64 r d) (j7532 r d) 19916 20214 (by decide +kernel)
theorem j7534 (r : Rules) (d : Data r) : r.good 19925 20224 743 888 889 :=
  r.join (g130_138_25_27 r d) (g138_153_22_24 r d) 19925 20224 (by decide +kernel)
theorem j7535 (r : Rules) (d : Data r) : r.good 19925 20224 677 888 1229 :=
  r.join (g121_130_26_29 r d) (j7534 r d) 19925 20224 (by decide +kernel)
theorem j7536 (r : Rules) (d : Data r) : r.good 19820 20860 907 1152 1359 :=
  r.join (g153_166_20_22 r d) (g166_189_17_20 r d) 19820 20860 (by decide +kernel)
theorem j7537 (r : Rules) (d : Data r) : r.good 19922 20753 1153 1622 2797 :=
  r.join (g189_223_14_17 r d) (g223_256_12_14 r d) 19922 20753 (by decide +kernel)
theorem j7538 (r : Rules) (d : Data r) : r.good 19922 20753 907 1622 4156 :=
  r.join (j7536 r d) (j7537 r d) 19922 20753 (by decide +kernel)
theorem j7539 (r : Rules) (d : Data r) : r.good 19925 20224 677 1622 5385 :=
  r.join (j7535 r d) (j7538 r d) 19925 20224 (by decide +kernel)
theorem j7540 (r : Rules) (d : Data r) : r.good 19925 20214 311 1622 7125 :=
  r.join (j7533 r d) (j7539 r d) 19925 20214 (by decide +kernel)
theorem j7541 (r : Rules) (d : Data r) : r.good 19925 20208 311 3674 18598 :=
  r.join (j7540 r d) (j7465 r d) 19925 20208 (by decide +kernel)
theorem j7542 (r : Rules) (d : Data r) : r.good 19925 20208 311 8168 44169 :=
  r.join (j7541 r d) (j7289 r d) 19925 20208 (by decide +kernel)
theorem j7543 (r : Rules) (d : Data r) : r.good 19925 20208 311 17882 99972 :=
  r.join (j7542 r d) (j7267 r d) 19925 20208 (by decide +kernel)
theorem j7544 (r : Rules) (d : Data r) : r.good 19949 20208 311 19950 111677 :=
  r.join (j7543 r d) (g2048_2254_1_1 r d) 19949 20208 (by decide +kernel)
theorem block176 (r : Rules) (d : Data r) : r.cover 19951 20194 :=
  r.finish (j7544 r d) 19951 20194 47 (by decide +kernel)
theorem j7545 (r : Rules) (d : Data r) : r.good 20185 20473 337 368 168 :=
  r.join (g66_69_57_60 r d) (g69_72_55_57 r d) 20185 20473 (by decide +kernel)
theorem j7546 (r : Rules) (d : Data r) : r.good 20191 20473 317 368 168 :=
  r.join (g64_66_61_64 r d) (j7545 r d) 20191 20473 (by decide +kernel)
theorem j7547 (r : Rules) (d : Data r) : r.good 20050 20514 373 402 205 :=
  r.join (g72_75_52_54 r d) (g75_78_50_52 r d) 20050 20514 (by decide +kernel)
theorem j7548 (r : Rules) (d : Data r) : r.good 20191 20473 317 402 373 :=
  r.join (j7546 r d) (j7547 r d) 20191 20473 (by decide +kernel)
theorem j7549 (r : Rules) (d : Data r) : r.good 20081 20596 443 510 248 :=
  r.join (g84_90_43_46 r d) (g90_96_39_42 r d) 20081 20596 (by decide +kernel)
theorem j7550 (r : Rules) (d : Data r) : r.good 20194 20449 409 510 352 :=
  r.join (g78_84_46_49 r d) (j7549 r d) 20194 20449 (by decide +kernel)
theorem j7551 (r : Rules) (d : Data r) : r.good 20194 20449 317 510 725 :=
  r.join (j7548 r d) (j7550 r d) 20194 20449 (by decide +kernel)
theorem j7552 (r : Rules) (d : Data r) : r.good 20052 20830 521 588 364 :=
  r.join (g96_101_36_39 r d) (g101_106_34_36 r d) 20052 20830 (by decide +kernel)
theorem j7553 (r : Rules) (d : Data r) : r.good 19933 20703 593 702 671 :=
  r.join (g106_116_31_34 r d) (g116_125_28_31 r d) 19933 20703 (by decide +kernel)
theorem j7554 (r : Rules) (d : Data r) : r.good 20052 20703 521 702 1035 :=
  r.join (j7552 r d) (j7553 r d) 20052 20703 (by decide +kernel)
theorem j7555 (r : Rules) (d : Data r) : r.good 20194 20449 317 702 1760 :=
  r.join (j7551 r d) (j7554 r d) 20194 20449 (by decide +kernel)
theorem j7556 (r : Rules) (d : Data r) : r.good 20171 20762 769 978 1171 :=
  r.join (g134_150_23_26 r d) (g150_164_20_23 r d) 20171 20762 (by decide +kernel)
theorem j7557 (r : Rules) (d : Data r) : r.good 20171 20560 709 978 1513 :=
  r.join (g125_134_26_28 r d) (j7556 r d) 20171 20560 (by decide +kernel)
theorem j7558 (r : Rules) (d : Data r) : r.good 19452 20463 1129 1622 2837 :=
  r.join (g187_205_15_18 r d) (g205_256_12_15 r d) 19452 20463 (by decide +kernel)
theorem j7559 (r : Rules) (d : Data r) : r.good 19452 20463 983 1622 3680 :=
  r.join (g164_187_17_20 r d) (j7558 r d) 19452 20463 (by decide +kernel)
theorem j7560 (r : Rules) (d : Data r) : r.good 20171 20463 709 1622 5193 :=
  r.join (j7557 r d) (j7559 r d) 20171 20463 (by decide +kernel)
theorem j7561 (r : Rules) (d : Data r) : r.good 20194 20449 317 1622 6953 :=
  r.join (j7555 r d) (j7560 r d) 20194 20449 (by decide +kernel)
theorem j7562 (r : Rules) (d : Data r) : r.good 20153 21369 2137 3674 8820 :=
  r.join (g320_416_7_9 r d) (g416_512_5_7 r d) 20153 21369 (by decide +kernel)
theorem j7563 (r : Rules) (d : Data r) : r.good 20153 21150 1627 3674 11473 :=
  r.join (g256_320_9_12 r d) (j7562 r d) 20153 21150 (by decide +kernel)
theorem j7564 (r : Rules) (d : Data r) : r.good 20194 20449 317 3674 18426 :=
  r.join (j7561 r d) (j7563 r d) 20194 20449 (by decide +kernel)
theorem j7565 (r : Rules) (d : Data r) : r.good 20194 20449 317 8168 43997 :=
  r.join (j7564 r d) (j7289 r d) 20194 20449 (by decide +kernel)
theorem j7566 (r : Rules) (d : Data r) : r.good 20194 20449 317 17882 99800 :=
  r.join (j7565 r d) (j7267 r d) 20194 20449 (by decide +kernel)
theorem j7567 (r : Rules) (d : Data r) : r.good 20194 20449 317 20184 113163 :=
  r.join (j7566 r d) (g2048_2283_1_1 r d) 20194 20449 (by decide +kernel)
theorem block177 (r : Rules) (d : Data r) : r.cover 20195 20438 :=
  r.finish (j7567 r d) 20195 20438 47 (by decide +kernel)
theorem j7568 (r : Rules) (d : Data r) : r.good 20220 20819 331 354 134 :=
  r.join (g65_67_60_62 r d) (g67_70_57_59 r d) 20220 20819 (by decide +kernel)
theorem j7569 (r : Rules) (d : Data r) : r.good 20228 20844 379 410 206 :=
  r.join (g73_76_52_54 r d) (g76_79_49_52 r d) 20228 20844 (by decide +kernel)
theorem j7570 (r : Rules) (d : Data r) : r.good 20228 20821 359 410 308 :=
  r.join (g70_73_54_57 r d) (j7569 r d) 20228 20821 (by decide +kernel)
theorem j7571 (r : Rules) (d : Data r) : r.good 20228 20819 331 410 442 :=
  r.join (j7568 r d) (j7570 r d) 20228 20819 (by decide +kernel)
theorem j7572 (r : Rules) (d : Data r) : r.good 20284 20834 449 480 176 :=
  r.join (g85_88_44_46 r d) (g88_91_42_44 r d) 20284 20834 (by decide +kernel)
theorem j7573 (r : Rules) (d : Data r) : r.good 20378 20834 419 480 281 :=
  r.join (g79_85_46_49 r d) (j7572 r d) 20378 20834 (by decide +kernel)
theorem j7574 (r : Rules) (d : Data r) : r.good 20378 20819 331 480 723 :=
  r.join (j7571 r d) (j7573 r d) 20378 20819 (by decide +kernel)
theorem j7575 (r : Rules) (d : Data r) : r.good 20319 20919 487 564 288 :=
  r.join (g91_97_39_42 r d) (g97_102_36_39 r d) 20319 20919 (by decide +kernel)
theorem j7576 (r : Rules) (d : Data r) : r.good 20361 21045 569 674 629 :=
  r.join (g102_112_33_36 r d) (g112_121_30_33 r d) 20361 21045 (by decide +kernel)
theorem j7577 (r : Rules) (d : Data r) : r.good 20361 20919 487 674 917 :=
  r.join (j7575 r d) (j7576 r d) 20361 20919 (by decide +kernel)
theorem j7578 (r : Rules) (d : Data r) : r.good 20378 20819 331 674 1640 :=
  r.join (j7574 r d) (j7577 r d) 20378 20819 (by decide +kernel)
theorem j7579 (r : Rules) (d : Data r) : r.good 20401 20803 743 888 889 :=
  r.join (g130_138_25_27 r d) (g138_153_23_25 r d) 20401 20803 (by decide +kernel)
theorem j7580 (r : Rules) (d : Data r) : r.good 20401 20803 677 888 1229 :=
  r.join (g121_130_27_30 r d) (j7579 r d) 20401 20803 (by decide +kernel)
theorem j7581 (r : Rules) (d : Data r) : r.good 20258 20892 1229 1622 2389 :=
  r.join (g199_228_14_16 r d) (g228_256_12_14 r d) 20258 20892 (by decide +kernel)
theorem j7582 (r : Rules) (d : Data r) : r.good 20258 20892 1087 1622 3161 :=
  r.join (g179_199_16_19 r d) (j7581 r d) 20258 20892 (by decide +kernel)
theorem j7583 (r : Rules) (d : Data r) : r.good 20311 20860 907 1622 4035 :=
  r.join (g153_179_19_22 r d) (j7582 r d) 20311 20860 (by decide +kernel)
theorem j7584 (r : Rules) (d : Data r) : r.good 20401 20803 677 1622 5264 :=
  r.join (j7580 r d) (j7583 r d) 20401 20803 (by decide +kernel)
theorem j7585 (r : Rules) (d : Data r) : r.good 20401 20803 331 1622 6904 :=
  r.join (j7578 r d) (j7584 r d) 20401 20803 (by decide +kernel)
theorem j7586 (r : Rules) (d : Data r) : r.good 20401 20803 331 3674 18377 :=
  r.join (j7585 r d) (j7563 r d) 20401 20803 (by decide +kernel)
theorem j7587 (r : Rules) (d : Data r) : r.good 20401 20803 331 8168 43948 :=
  r.join (j7586 r d) (j7289 r d) 20401 20803 (by decide +kernel)
theorem j7588 (r : Rules) (d : Data r) : r.good 20401 20803 331 17882 99751 :=
  r.join (j7587 r d) (j7267 r d) 20401 20803 (by decide +kernel)
theorem j7589 (r : Rules) (d : Data r) : r.good 20431 35781 17891 20432 14736 :=
  r.join (g2048_2304_1_1 r d) (g2304_2307_1_1 r d) 20431 35781 (by decide +kernel)
theorem j7590 (r : Rules) (d : Data r) : r.good 20431 20803 331 20432 114487 :=
  r.join (j7588 r d) (j7589 r d) 20431 20803 (by decide +kernel)
theorem block178 (r : Rules) (d : Data r) : r.cover 20439 20682 :=
  r.finish (j7590 r d) 20439 20682 48 (by decide +kernel)
theorem j7591 (r : Rules) (d : Data r) : r.good 20557 21166 331 354 134 :=
  r.join (g65_67_61_63 r d) (g67_70_58_60 r d) 20557 21166 (by decide +kernel)
theorem j7592 (r : Rules) (d : Data r) : r.good 20617 21040 379 410 206 :=
  r.join (g73_76_53_55 r d) (g76_79_50_52 r d) 20617 21040 (by decide +kernel)
theorem j7593 (r : Rules) (d : Data r) : r.good 20617 21040 359 410 308 :=
  r.join (g70_73_55_58 r d) (j7592 r d) 20617 21040 (by decide +kernel)
theorem j7594 (r : Rules) (d : Data r) : r.good 20617 21040 331 410 442 :=
  r.join (j7591 r d) (j7593 r d) 20617 21040 (by decide +kernel)
theorem j7595 (r : Rules) (d : Data r) : r.good 20597 20949 419 480 211 :=
  r.join (g79_85_46_49 r d) (g85_91_43_46 r d) 20597 20949 (by decide +kernel)
theorem j7596 (r : Rules) (d : Data r) : r.good 20617 20949 331 480 653 :=
  r.join (j7594 r d) (j7595 r d) 20617 20949 (by decide +kernel)
theorem j7597 (r : Rules) (d : Data r) : r.good 20319 20940 487 548 215 :=
  r.join (g91_97_39_42 r d) (g97_100_37_40 r d) 20319 20940 (by decide +kernel)
theorem j7598 (r : Rules) (d : Data r) : r.good 20638 21165 557 662 629 :=
  r.join (g100_110_34_37 r d) (g110_120_31_34 r d) 20638 21165 (by decide +kernel)
theorem j7599 (r : Rules) (d : Data r) : r.good 20638 20940 487 662 844 :=
  r.join (j7597 r d) (j7598 r d) 20638 20940 (by decide +kernel)
theorem j7600 (r : Rules) (d : Data r) : r.good 20638 20940 331 662 1497 :=
  r.join (j7596 r d) (j7599 r d) 20638 20940 (by decide +kernel)
theorem j7601 (r : Rules) (d : Data r) : r.good 20524 21430 673 788 646 :=
  r.join (g120_129_28_31 r d) (g129_137_26_28 r d) 20524 21430 (by decide +kernel)
theorem j7602 (r : Rules) (d : Data r) : r.good 20643 21287 797 984 1096 :=
  r.join (g137_152_23_26 r d) (g152_165_21_23 r d) 20643 21287 (by decide +kernel)
theorem j7603 (r : Rules) (d : Data r) : r.good 20643 21287 673 984 1742 :=
  r.join (j7601 r d) (j7602 r d) 20643 21287 (by decide +kernel)
theorem j7604 (r : Rules) (d : Data r) : r.good 20426 21742 1279 1622 2142 :=
  r.join (g205_231_14_16 r d) (g231_256_12_14 r d) 20426 21742 (by decide +kernel)
theorem j7605 (r : Rules) (d : Data r) : r.good 20432 21742 1151 1622 2838 :=
  r.join (g188_205_16_18 r d) (j7604 r d) 20432 21742 (by decide +kernel)
theorem j7606 (r : Rules) (d : Data r) : r.good 20432 21742 991 1622 3642 :=
  r.join (g165_188_18_21 r d) (j7605 r d) 20432 21742 (by decide +kernel)
theorem j7607 (r : Rules) (d : Data r) : r.good 20643 21287 673 1622 5384 :=
  r.join (j7603 r d) (j7606 r d) 20643 21287 (by decide +kernel)
theorem j7608 (r : Rules) (d : Data r) : r.good 20643 20940 331 1622 6881 :=
  r.join (j7600 r d) (j7607 r d) 20643 20940 (by decide +kernel)
theorem j7609 (r : Rules) (d : Data r) : r.good 20643 20940 331 3674 18354 :=
  r.join (j7608 r d) (j7563 r d) 20643 20940 (by decide +kernel)
theorem j7610 (r : Rules) (d : Data r) : r.good 20643 20940 331 8168 43925 :=
  r.join (j7609 r d) (j7289 r d) 20643 20940 (by decide +kernel)
theorem j7611 (r : Rules) (d : Data r) : r.good 20643 20940 331 17882 99728 :=
  r.join (j7610 r d) (j7267 r d) 20643 20940 (by decide +kernel)
theorem j7612 (r : Rules) (d : Data r) : r.good 20681 35781 17891 20682 15940 :=
  r.join (g2048_2304_1_1 r d) (g2304_2328_1_1 r d) 20681 35781 (by decide +kernel)
theorem j7613 (r : Rules) (d : Data r) : r.good 20681 20940 331 20682 115668 :=
  r.join (j7611 r d) (j7612 r d) 20681 20940 (by decide +kernel)
theorem block179 (r : Rules) (d : Data r) : r.cover 20683 20925 :=
  r.finish (j7613 r d) 20683 20925 48 (by decide +kernel)
theorem j7614 (r : Rules) (d : Data r) : r.good 20822 21183 331 360 167 :=
  r.join (g65_68_60_63 r d) (g68_71_58_60 r d) 20822 21183 (by decide +kernel)
theorem j7615 (r : Rules) (d : Data r) : r.good 20644 21252 383 420 207 :=
  r.join (g74_77_52_55 r d) (g77_80_49_52 r d) 20644 21252 (by decide +kernel)
theorem j7616 (r : Rules) (d : Data r) : r.good 20845 21252 367 420 309 :=
  r.join (g71_74_55_57 r d) (j7615 r d) 20845 21252 (by decide +kernel)
theorem j7617 (r : Rules) (d : Data r) : r.good 20845 21183 331 420 476 :=
  r.join (j7614 r d) (j7616 r d) 20845 21183 (by decide +kernel)
theorem j7618 (r : Rules) (d : Data r) : r.good 20835 21481 439 488 247 :=
  r.join (g83_89_45_48 r d) (g89_92_42_45 r d) 20835 21481 (by decide +kernel)
theorem j7619 (r : Rules) (d : Data r) : r.good 20835 21470 421 488 282 :=
  r.join (g80_83_48_50 r d) (j7618 r d) 20835 21470 (by decide +kernel)
theorem j7620 (r : Rules) (d : Data r) : r.good 20845 21183 331 488 758 :=
  r.join (j7617 r d) (j7619 r d) 20845 21183 (by decide +kernel)
end PiIntegral.Bulk

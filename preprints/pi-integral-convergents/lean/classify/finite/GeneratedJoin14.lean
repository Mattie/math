module

public import classify.finite.GeneratedJoin13

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j8200 (r : Rules) (d : Data r) : r.good 26281 26971 613 654 259 :=
  r.join (g110_113_42_43 r d) (j8199 r d) 26281 26971 (by decide +kernel)
theorem j8201 (r : Rules) (d : Data r) : r.good 26258 27018 659 692 187 :=
  r.join (g118_121_39_40 r d) (g121_124_38_39 r d) 26258 27018 (by decide +kernel)
theorem j8202 (r : Rules) (d : Data r) : r.good 26233 27321 701 728 112 :=
  r.join (g124_126_37_38 r d) (g126_128_36_37 r d) 26233 27321 (by decide +kernel)
theorem j8203 (r : Rules) (d : Data r) : r.good 26258 27018 659 728 299 :=
  r.join (j8201 r d) (j8202 r d) 26258 27018 (by decide +kernel)
theorem j8204 (r : Rules) (d : Data r) : r.good 26281 26971 613 728 558 :=
  r.join (j8200 r d) (j8203 r d) 26281 26971 (by decide +kernel)
theorem j8205 (r : Rules) (d : Data r) : r.good 26281 26954 521 728 1066 :=
  r.join (j8198 r d) (j8204 r d) 26281 26954 (by decide +kernel)
theorem j8206 (r : Rules) (d : Data r) : r.good 26281 26778 419 728 1591 :=
  r.join (j8192 r d) (j8205 r d) 26281 26778 (by decide +kernel)
theorem j8207 (r : Rules) (d : Data r) : r.good 26285 27120 733 774 266 :=
  r.join (g128_132_35_36 r d) (g132_136_34_35 r d) 26285 27120 (by decide +kernel)
theorem j8208 (r : Rules) (d : Data r) : r.good 26272 27097 787 822 192 :=
  r.join (g136_137_33_34 r d) (g137_141_32_33 r d) 26272 27097 (by decide +kernel)
theorem j8209 (r : Rules) (d : Data r) : r.good 26285 27097 733 822 458 :=
  r.join (j8207 r d) (j8208 r d) 26285 27097 (by decide +kernel)
theorem j8210 (r : Rules) (d : Data r) : r.good 26009 27158 823 864 310 :=
  r.join (g141_145_31_32 r d) (g145_149_30_31 r d) 26009 27158 (by decide +kernel)
theorem j8211 (r : Rules) (d : Data r) : r.good 26012 27186 877 930 274 :=
  r.join (g149_153_29_30 r d) (g153_157_28_29 r d) 26012 27186 (by decide +kernel)
theorem j8212 (r : Rules) (d : Data r) : r.good 26012 27158 823 930 584 :=
  r.join (j8210 r d) (j8211 r d) 26012 27158 (by decide +kernel)
theorem j8213 (r : Rules) (d : Data r) : r.good 26285 27097 733 930 1042 :=
  r.join (j8209 r d) (j8212 r d) 26285 27097 (by decide +kernel)
theorem j8214 (r : Rules) (d : Data r) : r.good 25922 27075 967 1034 477 :=
  r.join (g161_167_26_27 r d) (g167_173_25_26 r d) 25922 27075 (by decide +kernel)
theorem j8215 (r : Rules) (d : Data r) : r.good 25922 27075 937 1034 635 :=
  r.join (g157_161_27_28 r d) (j8214 r d) 25922 27075 (by decide +kernel)
theorem j8216 (r : Rules) (d : Data r) : r.good 25656 27013 1039 1104 402 :=
  r.join (g173_179_24_25 r d) (g179_184_23_24 r d) 25656 27013 (by decide +kernel)
theorem j8217 (r : Rules) (d : Data r) : r.good 25829 27095 1109 1172 283 :=
  r.join (g184_187_23_24 r d) (g187_192_22_23 r d) 25829 27095 (by decide +kernel)
theorem j8218 (r : Rules) (d : Data r) : r.good 25829 27013 1039 1172 685 :=
  r.join (j8216 r d) (j8217 r d) 25829 27013 (by decide +kernel)
theorem j8219 (r : Rules) (d : Data r) : r.good 25922 27013 937 1172 1320 :=
  r.join (j8215 r d) (j8218 r d) 25922 27013 (by decide +kernel)
theorem j8220 (r : Rules) (d : Data r) : r.good 26285 27013 733 1172 2362 :=
  r.join (j8213 r d) (j8219 r d) 26285 27013 (by decide +kernel)
theorem j8221 (r : Rules) (d : Data r) : r.good 25809 27081 1181 1284 574 :=
  r.join (g192_200_21_22 r d) (g200_207_20_21 r d) 25809 27081 (by decide +kernel)
theorem j8222 (r : Rules) (d : Data r) : r.good 26239 27068 1181 1382 1113 :=
  r.join (j8221 r d) (g207_220_19_20 r d) 26239 27068 (by decide +kernel)
theorem j8223 (r : Rules) (d : Data r) : r.good 25936 26873 1453 1622 1143 :=
  r.join (g229_236_17_18 r d) (g236_256_16_17 r d) 25936 26873 (by decide +kernel)
theorem j8224 (r : Rules) (d : Data r) : r.good 26118 26873 1399 1622 1478 :=
  r.join (g220_229_18_19 r d) (j8223 r d) 26118 26873 (by decide +kernel)
theorem j8225 (r : Rules) (d : Data r) : r.good 26239 26873 1181 1622 2591 :=
  r.join (j8222 r d) (j8224 r d) 26239 26873 (by decide +kernel)
theorem j8226 (r : Rules) (d : Data r) : r.good 26285 26873 733 1622 4953 :=
  r.join (j8220 r d) (j8225 r d) 26285 26873 (by decide +kernel)
theorem j8227 (r : Rules) (d : Data r) : r.good 26285 26778 419 1622 6544 :=
  r.join (j8206 r d) (j8226 r d) 26285 26778 (by decide +kernel)
theorem j8228 (r : Rules) (d : Data r) : r.good 25522 27183 1627 1824 1031 :=
  r.join (g256_264_15_16 r d) (g264_280_14_15 r d) 25522 27183 (by decide +kernel)
theorem j8229 (r : Rules) (d : Data r) : r.good 25522 27183 1627 1950 1683 :=
  r.join (j8228 r d) (g280_295_13_14 r d) 25522 27183 (by decide +kernel)
theorem j8230 (r : Rules) (d : Data r) : r.good 25817 27988 2153 2522 2013 :=
  r.join (g323_347_11_12 r d) (g347_368_10_11 r d) 25817 27988 (by decide +kernel)
theorem j8231 (r : Rules) (d : Data r) : r.good 25817 27313 1951 2522 3245 :=
  r.join (g295_323_12_13 r d) (j8230 r d) 25817 27313 (by decide +kernel)
theorem j8232 (r : Rules) (d : Data r) : r.good 25817 27183 1627 2522 4928 :=
  r.join (j8229 r d) (j8231 r d) 25817 27183 (by decide +kernel)
theorem j8233 (r : Rules) (d : Data r) : r.good 26024 27909 2791 3674 5036 :=
  r.join (g404_458_8_9 r d) (g458_512_7_8 r d) 26024 27909 (by decide +kernel)
theorem j8234 (r : Rules) (d : Data r) : r.good 26024 27840 2531 3674 6674 :=
  r.join (g368_404_9_10 r d) (j8233 r d) 26024 27840 (by decide +kernel)
theorem j8235 (r : Rules) (d : Data r) : r.good 26024 27183 1627 3674 11602 :=
  r.join (j8232 r d) (j8234 r d) 26024 27183 (by decide +kernel)
theorem j8236 (r : Rules) (d : Data r) : r.good 26285 26778 419 3674 18146 :=
  r.join (j8227 r d) (j8235 r d) 26285 26778 (by decide +kernel)
theorem j8237 (r : Rules) (d : Data r) : r.good 25105 29532 4219 5852 9440 :=
  r.join (g576_672_5_6 r d) (g672_768_4_5 r d) 25105 29532 (by decide +kernel)
theorem j8238 (r : Rules) (d : Data r) : r.good 25302 29415 3677 5852 12497 :=
  r.join (g512_576_6_7 r d) (j8237 r d) 25302 29415 (by decide +kernel)
theorem j8239 (r : Rules) (d : Data r) : r.good 25302 29284 3677 8168 25570 :=
  r.join (j8238 r d) (g768_1024_3_4 r d) 25302 29284 (by decide +kernel)
theorem j8240 (r : Rules) (d : Data r) : r.good 26285 26778 419 8168 43716 :=
  r.join (j8236 r d) (j8239 r d) 26285 26778 (by decide +kernel)
theorem j8241 (r : Rules) (d : Data r) : r.good 26285 26778 419 17882 99519 :=
  r.join (j8240 r d) (j8178 r d) 26285 26778 (by decide +kernel)
theorem j8242 (r : Rules) (d : Data r) : r.good 26267 45925 22963 26268 19077 :=
  r.join (g2560_2816_1_1 r d) (g2816_2887_1_1 r d) 26267 45925 (by decide +kernel)
theorem j8243 (r : Rules) (d : Data r) : r.good 26267 35781 17891 26268 48391 :=
  r.join (j7854 r d) (j8242 r d) 26267 35781 (by decide +kernel)
theorem j8244 (r : Rules) (d : Data r) : r.good 26285 26778 419 26268 147910 :=
  r.join (j8241 r d) (j8243 r d) 26285 26778 (by decide +kernel)
theorem block201 (r : Rules) (d : Data r) : r.cover 26289 26775 :=
  r.finish (j8244 r d) 26289 26775 49 (by decide +kernel)
theorem j8245 (r : Rules) (d : Data r) : r.good 26491 27364 421 450 174 :=
  r.join (g80_83_61_64 r d) (g83_86_59_62 r d) 26491 27364 (by decide +kernel)
theorem j8246 (r : Rules) (d : Data r) : r.good 26447 27271 467 500 142 :=
  r.join (g89_91_55_58 r d) (g91_94_53_55 r d) 26447 27271 (by decide +kernel)
theorem j8247 (r : Rules) (d : Data r) : r.good 26447 27271 457 500 212 :=
  r.join (g86_89_57_59 r d) (j8246 r d) 26447 27271 (by decide +kernel)
theorem j8248 (r : Rules) (d : Data r) : r.good 26491 27271 421 500 386 :=
  r.join (j8245 r d) (j8247 r d) 26491 27271 (by decide +kernel)
theorem j8249 (r : Rules) (d : Data r) : r.good 26509 27349 523 572 254 :=
  r.join (g97_99_49_52 r d) (g99_104_46_49 r d) 26509 27349 (by decide +kernel)
theorem j8250 (r : Rules) (d : Data r) : r.good 26571 27349 503 572 361 :=
  r.join (g94_97_51_54 r d) (j8249 r d) 26571 27349 (by decide +kernel)
theorem j8251 (r : Rules) (d : Data r) : r.good 26637 27562 641 728 413 :=
  r.join (g114_123_39_42 r d) (g123_128_36_39 r d) 26637 27562 (by decide +kernel)
theorem j8252 (r : Rules) (d : Data r) : r.good 26637 27314 607 728 598 :=
  r.join (g109_114_42_44 r d) (j8251 r d) 26637 27314 (by decide +kernel)
theorem j8253 (r : Rules) (d : Data r) : r.good 26637 27314 577 728 782 :=
  r.join (g104_109_44_47 r d) (j8252 r d) 26637 27314 (by decide +kernel)
theorem j8254 (r : Rules) (d : Data r) : r.good 26637 27314 503 728 1143 :=
  r.join (j8250 r d) (j8253 r d) 26637 27314 (by decide +kernel)
theorem j8255 (r : Rules) (d : Data r) : r.good 26637 27271 421 728 1529 :=
  r.join (j8248 r d) (j8254 r d) 26637 27271 (by decide +kernel)
theorem j8256 (r : Rules) (d : Data r) : r.good 26528 27544 733 830 576 :=
  r.join (g128_136_34_37 r d) (g136_144_32_34 r d) 26528 27544 (by decide +kernel)
theorem j8257 (r : Rules) (d : Data r) : r.good 26528 27544 733 882 849 :=
  r.join (j8256 r d) (g144_151_30_32 r d) 26528 27544 (by decide +kernel)
theorem j8258 (r : Rules) (d : Data r) : r.good 26541 27372 883 1062 952 :=
  r.join (g151_165_27_30 r d) (g165_177_25_27 r d) 26541 27372 (by decide +kernel)
theorem j8259 (r : Rules) (d : Data r) : r.good 26541 27372 733 1062 1801 :=
  r.join (j8257 r d) (j8258 r d) 26541 27372 (by decide +kernel)
theorem j8260 (r : Rules) (d : Data r) : r.good 26686 27637 1063 1304 1306 :=
  r.join (g177_197_22_25 r d) (g197_212_20_22 r d) 26686 27637 (by decide +kernel)
theorem j8261 (r : Rules) (d : Data r) : r.good 26694 27446 1307 1622 1811 :=
  r.join (g212_234_18_20 r d) (g234_256_16_18 r d) 26694 27446 (by decide +kernel)
theorem j8262 (r : Rules) (d : Data r) : r.good 26694 27446 1063 1622 3117 :=
  r.join (j8260 r d) (j8261 r d) 26694 27446 (by decide +kernel)
theorem j8263 (r : Rules) (d : Data r) : r.good 26694 27372 733 1622 4918 :=
  r.join (j8259 r d) (j8262 r d) 26694 27372 (by decide +kernel)
theorem j8264 (r : Rules) (d : Data r) : r.good 26694 27271 421 1622 6447 :=
  r.join (j8255 r d) (j8263 r d) 26694 27271 (by decide +kernel)
theorem j8265 (r : Rules) (d : Data r) : r.good 26306 27658 1627 2334 3853 :=
  r.join (g256_288_14_16 r d) (g288_344_11_14 r d) 26306 27658 (by decide +kernel)
theorem j8266 (r : Rules) (d : Data r) : r.good 26739 28067 2339 3674 7752 :=
  r.join (g344_428_9_11 r d) (g428_512_7_9 r d) 26739 28067 (by decide +kernel)
theorem j8267 (r : Rules) (d : Data r) : r.good 26739 27658 1627 3674 11605 :=
  r.join (j8265 r d) (j8266 r d) 26739 27658 (by decide +kernel)
theorem j8268 (r : Rules) (d : Data r) : r.good 26739 27271 421 3674 18052 :=
  r.join (j8264 r d) (j8267 r d) 26739 27271 (by decide +kernel)
theorem j8269 (r : Rules) (d : Data r) : r.good 26739 27271 421 8168 43623 :=
  r.join (j8268 r d) (j8121 r d) 26739 27271 (by decide +kernel)
theorem j8270 (r : Rules) (d : Data r) : r.good 26739 27271 421 17882 99426 :=
  r.join (j8269 r d) (j8178 r d) 26739 27271 (by decide +kernel)
theorem j8271 (r : Rules) (d : Data r) : r.good 26759 45925 22963 26760 21957 :=
  r.join (g2560_2816_1_1 r d) (g2816_2936_1_1 r d) 26759 45925 (by decide +kernel)
theorem j8272 (r : Rules) (d : Data r) : r.good 26759 35781 17891 26760 51271 :=
  r.join (j7854 r d) (j8271 r d) 26759 35781 (by decide +kernel)
theorem j8273 (r : Rules) (d : Data r) : r.good 26759 27271 421 26760 150697 :=
  r.join (j8270 r d) (j8272 r d) 26759 27271 (by decide +kernel)
theorem block202 (r : Rules) (d : Data r) : r.cover 26776 27263 :=
  r.finish (j8273 r d) 26776 27263 49 (by decide +kernel)
theorem j8274 (r : Rules) (d : Data r) : r.good 27218 27908 431 458 140 :=
  r.join (g81_84_62_64 r d) (g84_87_59_62 r d) 27218 27908 (by decide +kernel)
theorem j8275 (r : Rules) (d : Data r) : r.good 27005 27781 479 510 178 :=
  r.join (g90_93_55_57 r d) (g93_96_53_55 r d) 27005 27781 (by decide +kernel)
theorem j8276 (r : Rules) (d : Data r) : r.good 27086 27781 461 510 248 :=
  r.join (g87_90_58_60 r d) (j8275 r d) 27086 27781 (by decide +kernel)
theorem j8277 (r : Rules) (d : Data r) : r.good 27218 27781 431 510 388 :=
  r.join (j8274 r d) (j8276 r d) 27218 27781 (by decide +kernel)
theorem j8278 (r : Rules) (d : Data r) : r.good 27050 27896 521 572 290 :=
  r.join (g96_99_50_53 r d) (g99_104_47_50 r d) 27050 27896 (by decide +kernel)
theorem j8279 (r : Rules) (d : Data r) : r.good 27050 27896 521 602 474 :=
  r.join (j8278 r d) (g104_109_45_48 r d) 27050 27896 (by decide +kernel)
theorem j8280 (r : Rules) (d : Data r) : r.good 27019 27761 641 692 336 :=
  r.join (g114_119_41_43 r d) (g119_124_39_41 r d) 27019 27761 (by decide +kernel)
theorem j8281 (r : Rules) (d : Data r) : r.good 27133 27761 607 692 521 :=
  r.join (g109_114_43_45 r d) (j8280 r d) 27133 27761 (by decide +kernel)
theorem j8282 (r : Rules) (d : Data r) : r.good 27133 27761 521 692 995 :=
  r.join (j8279 r d) (j8281 r d) 27133 27761 (by decide +kernel)
theorem j8283 (r : Rules) (d : Data r) : r.good 27218 27761 431 692 1383 :=
  r.join (j8277 r d) (j8282 r d) 27218 27761 (by decide +kernel)
theorem j8284 (r : Rules) (d : Data r) : r.good 27252 28039 701 822 496 :=
  r.join (g124_133_36_39 r d) (g133_141_33_36 r d) 27252 28039 (by decide +kernel)
theorem j8285 (r : Rules) (d : Data r) : r.good 27188 27981 823 972 783 :=
  r.join (g141_149_31_33 r d) (g149_163_28_31 r d) 27188 27981 (by decide +kernel)
theorem j8286 (r : Rules) (d : Data r) : r.good 27252 27981 701 972 1279 :=
  r.join (j8284 r d) (j8285 r d) 27252 27981 (by decide +kernel)
theorem j8287 (r : Rules) (d : Data r) : r.good 26808 28332 977 1118 842 :=
  r.join (g163_175_25_28 r d) (g175_186_24_26 r d) 26808 28332 (by decide +kernel)
theorem j8288 (r : Rules) (d : Data r) : r.good 26154 28093 1277 1622 2100 :=
  r.join (g204_230_18_21 r d) (g230_256_16_19 r d) 26154 28093 (by decide +kernel)
theorem j8289 (r : Rules) (d : Data r) : r.good 26439 28074 1123 1622 2795 :=
  r.join (g186_204_21_24 r d) (j8288 r d) 26439 28074 (by decide +kernel)
theorem j8290 (r : Rules) (d : Data r) : r.good 26808 28074 977 1622 3637 :=
  r.join (j8287 r d) (j8289 r d) 26808 28074 (by decide +kernel)
theorem j8291 (r : Rules) (d : Data r) : r.good 27252 27981 701 1622 4916 :=
  r.join (j8286 r d) (j8290 r d) 27252 27981 (by decide +kernel)
theorem j8292 (r : Rules) (d : Data r) : r.good 27252 27761 431 1622 6299 :=
  r.join (j8283 r d) (j8291 r d) 27252 27761 (by decide +kernel)
theorem j8293 (r : Rules) (d : Data r) : r.good 26306 28334 1627 2334 3853 :=
  r.join (g256_288_14_17 r d) (g288_344_11_14 r d) 26306 28334 (by decide +kernel)
theorem j8294 (r : Rules) (d : Data r) : r.good 26739 28067 1627 3674 11605 :=
  r.join (j8293 r d) (j8266 r d) 26739 28067 (by decide +kernel)
theorem j8295 (r : Rules) (d : Data r) : r.good 27252 27761 431 3674 17904 :=
  r.join (j8292 r d) (j8294 r d) 27252 27761 (by decide +kernel)
theorem j8296 (r : Rules) (d : Data r) : r.good 27252 27761 431 8168 43475 :=
  r.join (j8295 r d) (j8121 r d) 27252 27761 (by decide +kernel)
theorem j8297 (r : Rules) (d : Data r) : r.good 27252 27761 431 17882 99278 :=
  r.join (j8296 r d) (j8178 r d) 27252 27761 (by decide +kernel)
theorem j8298 (r : Rules) (d : Data r) : r.good 27259 45925 22963 27260 24724 :=
  r.join (g2560_2816_1_1 r d) (g2816_2983_1_1 r d) 27259 45925 (by decide +kernel)
theorem j8299 (r : Rules) (d : Data r) : r.good 27259 35781 17891 27260 54038 :=
  r.join (j7854 r d) (j8298 r d) 27259 35781 (by decide +kernel)
theorem j8300 (r : Rules) (d : Data r) : r.good 27259 27761 431 27260 153316 :=
  r.join (j8297 r d) (j8299 r d) 27259 27761 (by decide +kernel)
theorem block203 (r : Rules) (d : Data r) : r.cover 27264 27750 :=
  r.finish (j8300 r d) 27264 27750 49 (by decide +kernel)
theorem j8301 (r : Rules) (d : Data r) : r.good 27466 28286 443 450 70 :=
  r.join (g84_85_62_63 r d) (g85_86_61_62 r d) 27466 28286 (by decide +kernel)
theorem j8302 (r : Rules) (d : Data r) : r.good 27660 28286 443 462 105 :=
  r.join (j8301 r d) (g86_88_60_61 r d) 27660 28286 (by decide +kernel)
theorem j8303 (r : Rules) (d : Data r) : r.good 27660 28286 439 462 140 :=
  r.join (g83_84_63_64 r d) (j8302 r d) 27660 28286 (by decide +kernel)
theorem j8304 (r : Rules) (d : Data r) : r.good 27553 28242 463 480 70 :=
  r.join (g88_90_59_60 r d) (g90_91_57_58 r d) 27553 28242 (by decide +kernel)
theorem j8305 (r : Rules) (d : Data r) : r.good 27665 28442 499 510 106 :=
  r.join (g93_95_55_56 r d) (g95_96_54_55 r d) 27665 28442 (by decide +kernel)
theorem j8306 (r : Rules) (d : Data r) : r.good 27665 28245 487 510 177 :=
  r.join (g91_93_56_57 r d) (j8305 r d) 27665 28245 (by decide +kernel)
theorem j8307 (r : Rules) (d : Data r) : r.good 27665 28242 463 510 247 :=
  r.join (j8304 r d) (j8306 r d) 27665 28242 (by decide +kernel)
theorem j8308 (r : Rules) (d : Data r) : r.good 27665 28242 439 510 387 :=
  r.join (j8303 r d) (j8307 r d) 27665 28242 (by decide +kernel)
theorem j8309 (r : Rules) (d : Data r) : r.good 27591 28443 541 548 72 :=
  r.join (g98_99_51_52 r d) (g99_100_50_51 r d) 27591 28443 (by decide +kernel)
theorem j8310 (r : Rules) (d : Data r) : r.good 27719 28443 521 548 144 :=
  r.join (g96_98_53_54 r d) (j8309 r d) 27719 28443 (by decide +kernel)
theorem j8311 (r : Rules) (d : Data r) : r.good 27719 28406 521 564 217 :=
  r.join (j8310 r d) (g100_102_49_50 r d) 27719 28406 (by decide +kernel)
theorem j8312 (r : Rules) (d : Data r) : r.good 27696 28449 569 588 145 :=
  r.join (g102_105_48_49 r d) (g105_106_47_48 r d) 27696 28449 (by decide +kernel)
theorem j8313 (r : Rules) (d : Data r) : r.good 27646 28463 593 614 184 :=
  r.join (g106_109_46_47 r d) (g109_111_45_46 r d) 27646 28463 (by decide +kernel)
theorem j8314 (r : Rules) (d : Data r) : r.good 27696 28449 569 614 329 :=
  r.join (j8312 r d) (j8313 r d) 27696 28449 (by decide +kernel)
theorem j8315 (r : Rules) (d : Data r) : r.good 27719 28406 521 614 546 :=
  r.join (j8311 r d) (j8314 r d) 27719 28406 (by decide +kernel)
theorem j8316 (r : Rules) (d : Data r) : r.good 27678 28394 631 660 223 :=
  r.join (g113_116_43_44 r d) (g116_119_42_43 r d) 27678 28394 (by decide +kernel)
theorem j8317 (r : Rules) (d : Data r) : r.good 27678 28381 617 660 297 :=
  r.join (g111_113_44_45 r d) (j8316 r d) 27678 28381 (by decide +kernel)
theorem j8318 (r : Rules) (d : Data r) : r.good 27640 28422 661 692 188 :=
  r.join (g119_121_41_42 r d) (g121_124_40_41 r d) 27640 28422 (by decide +kernel)
theorem j8319 (r : Rules) (d : Data r) : r.good 27651 28740 701 728 150 :=
  r.join (g124_126_39_40 r d) (g126_128_38_39 r d) 27651 28740 (by decide +kernel)
theorem j8320 (r : Rules) (d : Data r) : r.good 27651 28422 661 728 338 :=
  r.join (j8318 r d) (j8319 r d) 27651 28422 (by decide +kernel)
theorem j8321 (r : Rules) (d : Data r) : r.good 27678 28381 617 728 635 :=
  r.join (j8317 r d) (j8320 r d) 27678 28381 (by decide +kernel)
theorem j8322 (r : Rules) (d : Data r) : r.good 27719 28381 521 728 1181 :=
  r.join (j8315 r d) (j8321 r d) 27719 28381 (by decide +kernel)
theorem j8323 (r : Rules) (d : Data r) : r.good 27719 28242 439 728 1568 :=
  r.join (j8308 r d) (j8322 r d) 27719 28242 (by decide +kernel)
theorem j8324 (r : Rules) (d : Data r) : r.good 27491 28586 733 744 114 :=
  r.join (g128_130_37_38 r d) (g130_131_37_38 r d) 27491 28586 (by decide +kernel)
theorem j8325 (r : Rules) (d : Data r) : r.good 27684 28537 733 770 267 :=
  r.join (j8324 r d) (g131_135_36_37 r d) 27684 28537 (by decide +kernel)
theorem j8326 (r : Rules) (d : Data r) : r.good 27506 28384 797 828 231 :=
  r.join (g137_139_34_35 r d) (g139_143_33_34 r d) 27506 28384 (by decide +kernel)
theorem j8327 (r : Rules) (d : Data r) : r.good 27545 28384 773 828 269 :=
  r.join (g135_137_35_36 r d) (j8326 r d) 27545 28384 (by decide +kernel)
theorem j8328 (r : Rules) (d : Data r) : r.good 27684 28384 733 828 536 :=
  r.join (j8325 r d) (j8327 r d) 27684 28384 (by decide +kernel)
theorem j8329 (r : Rules) (d : Data r) : r.good 27687 29001 829 864 232 :=
  r.join (g143_145_33_34 r d) (g145_149_32_33 r d) 27687 29001 (by decide +kernel)
theorem j8330 (r : Rules) (d : Data r) : r.good 27330 28488 907 942 235 :=
  r.join (g153_155_30_31 r d) (g155_159_29_30 r d) 27330 28488 (by decide +kernel)
theorem j8331 (r : Rules) (d : Data r) : r.good 27497 28488 877 942 391 :=
  r.join (g149_153_31_32 r d) (j8330 r d) 27497 28488 (by decide +kernel)
theorem j8332 (r : Rules) (d : Data r) : r.good 27687 28488 829 942 623 :=
  r.join (j8329 r d) (j8331 r d) 27687 28488 (by decide +kernel)
theorem j8333 (r : Rules) (d : Data r) : r.good 27687 28384 733 942 1159 :=
  r.join (j8328 r d) (j8332 r d) 27687 28384 (by decide +kernel)
theorem j8334 (r : Rules) (d : Data r) : r.good 27351 28531 997 1050 359 :=
  r.join (g166_169_27_28 r d) (g169_175_26_27 r d) 27351 28531 (by decide +kernel)
theorem j8335 (r : Rules) (d : Data r) : r.good 27748 28409 947 1050 636 :=
  r.join (g159_166_28_29 r d) (j8334 r d) 27748 28409 (by decide +kernel)
theorem j8336 (r : Rules) (d : Data r) : r.good 27624 28417 1093 1152 323 :=
  r.join (g181_186_24_25 r d) (g186_189_24_25 r d) 27624 28417 (by decide +kernel)
theorem j8337 (r : Rules) (d : Data r) : r.good 27624 28376 1051 1152 564 :=
  r.join (g175_181_25_26 r d) (j8336 r d) 27624 28376 (by decide +kernel)
theorem j8338 (r : Rules) (d : Data r) : r.good 27748 28376 947 1152 1200 :=
  r.join (j8335 r d) (j8337 r d) 27748 28376 (by decide +kernel)
theorem j8339 (r : Rules) (d : Data r) : r.good 27748 28376 733 1152 2359 :=
  r.join (j8333 r d) (j8338 r d) 27748 28376 (by decide +kernel)
theorem j8340 (r : Rules) (d : Data r) : r.good 27301 28631 1153 1238 491 :=
  r.join (g189_194_23_24 r d) (g194_202_22_23 r d) 27301 28631 (by decide +kernel)
theorem j8341 (r : Rules) (d : Data r) : r.good 27741 28533 1249 1322 495 :=
  r.join (g202_209_21_22 r d) (g209_215_21_21 r d) 27741 28533 (by decide +kernel)
theorem j8342 (r : Rules) (d : Data r) : r.good 27741 28533 1153 1322 986 :=
  r.join (j8340 r d) (j8341 r d) 27741 28533 (by decide +kernel)
theorem j8343 (r : Rules) (d : Data r) : r.good 27557 28290 1451 1622 1185 :=
  r.join (g228_235_18_19 r d) (g235_256_17_18 r d) 27557 28290 (by decide +kernel)
theorem j8344 (r : Rules) (d : Data r) : r.good 27557 28290 1373 1622 1603 :=
  r.join (g218_228_19_20 r d) (j8343 r d) 27557 28290 (by decide +kernel)
theorem j8345 (r : Rules) (d : Data r) : r.good 27557 28290 1327 1622 1727 :=
  r.join (g215_218_20_21 r d) (j8344 r d) 27557 28290 (by decide +kernel)
theorem j8346 (r : Rules) (d : Data r) : r.good 27741 28290 1153 1622 2713 :=
  r.join (j8342 r d) (j8345 r d) 27741 28290 (by decide +kernel)
theorem j8347 (r : Rules) (d : Data r) : r.good 27748 28290 733 1622 5072 :=
  r.join (j8339 r d) (j8346 r d) 27748 28290 (by decide +kernel)
theorem j8348 (r : Rules) (d : Data r) : r.good 27748 28242 439 1622 6640 :=
  r.join (j8323 r d) (j8347 r d) 27748 28242 (by decide +kernel)
theorem j8349 (r : Rules) (d : Data r) : r.good 27345 28882 1627 1824 1031 :=
  r.join (g256_264_16_17 r d) (g264_280_15_16 r d) 27345 28882 (by decide +kernel)
theorem j8350 (r : Rules) (d : Data r) : r.good 27286 29264 1831 2054 1266 :=
  r.join (g280_295_14_15 r d) (g295_309_13_14 r d) 27286 29264 (by decide +kernel)
theorem j8351 (r : Rules) (d : Data r) : r.good 27345 28882 1627 2054 2297 :=
  r.join (j8349 r d) (j8350 r d) 27345 28882 (by decide +kernel)
theorem j8352 (r : Rules) (d : Data r) : r.good 27204 28881 2063 2418 2180 :=
  r.join (g309_335_12_13 r d) (g335_358_11_12 r d) 27204 28881 (by decide +kernel)
theorem j8353 (r : Rules) (d : Data r) : r.good 27345 28881 1627 2418 4477 :=
  r.join (j8351 r d) (j8352 r d) 27345 28881 (by decide +kernel)
theorem j8354 (r : Rules) (d : Data r) : r.good 27290 29075 2423 2964 3100 :=
  r.join (g358_397_10_11 r d) (g397_426_9_10 r d) 27290 29075 (by decide +kernel)
theorem j8355 (r : Rules) (d : Data r) : r.good 26648 29689 2969 3674 4024 :=
  r.join (g426_469_8_9 r d) (g469_512_7_8 r d) 26648 29689 (by decide +kernel)
theorem j8356 (r : Rules) (d : Data r) : r.good 27290 29075 2423 3674 7124 :=
  r.join (j8354 r d) (j8355 r d) 27290 29075 (by decide +kernel)
theorem j8357 (r : Rules) (d : Data r) : r.good 27345 28881 1627 3674 11601 :=
  r.join (j8353 r d) (j8356 r d) 27345 28881 (by decide +kernel)
theorem j8358 (r : Rules) (d : Data r) : r.good 27748 28242 439 3674 18241 :=
  r.join (j8348 r d) (j8357 r d) 27748 28242 (by decide +kernel)
theorem j8359 (r : Rules) (d : Data r) : r.good 27748 28242 439 8168 43811 :=
  r.join (j8358 r d) (j8239 r d) 27748 28242 (by decide +kernel)
theorem j8360 (r : Rules) (d : Data r) : r.good 27748 28242 439 17882 99614 :=
  r.join (j8359 r d) (j8178 r d) 27748 28242 (by decide +kernel)
theorem j8361 (r : Rules) (d : Data r) : r.good 27751 45925 22963 27752 27320 :=
  r.join (g2560_2816_1_1 r d) (g2816_3027_1_1 r d) 27751 45925 (by decide +kernel)
theorem j8362 (r : Rules) (d : Data r) : r.good 27751 35781 17891 27752 56634 :=
  r.join (j7854 r d) (j8361 r d) 27751 35781 (by decide +kernel)
theorem j8363 (r : Rules) (d : Data r) : r.good 27751 28242 439 27752 156248 :=
  r.join (j8360 r d) (j8362 r d) 27751 28242 (by decide +kernel)
theorem block204 (r : Rules) (d : Data r) : r.cover 27751 28238 :=
  r.finish (j8363 r d) 27751 28238 49 (by decide +kernel)
theorem j8364 (r : Rules) (d : Data r) : r.good 27995 28739 479 510 214 :=
  r.join (g90_93_57_59 r d) (g93_96_55_57 r d) 27995 28739 (by decide +kernel)
theorem j8365 (r : Rules) (d : Data r) : r.good 28020 28739 461 510 320 :=
  r.join (g87_90_60_62 r d) (j8364 r d) 28020 28739 (by decide +kernel)
theorem j8366 (r : Rules) (d : Data r) : r.good 28020 28739 443 510 390 :=
  r.join (g84_87_61_64 r d) (j8365 r d) 28020 28739 (by decide +kernel)
theorem j8367 (r : Rules) (d : Data r) : r.good 28132 28990 521 572 290 :=
  r.join (g96_99_52_55 r d) (g99_104_49_52 r d) 28132 28990 (by decide +kernel)
theorem j8368 (r : Rules) (d : Data r) : r.good 28132 28849 521 602 437 :=
  r.join (j8367 r d) (g104_109_46_49 r d) 28132 28849 (by decide +kernel)
theorem j8369 (r : Rules) (d : Data r) : r.good 28003 28844 641 728 450 :=
  r.join (g114_123_41_44 r d) (g123_128_38_41 r d) 28003 28844 (by decide +kernel)
theorem j8370 (r : Rules) (d : Data r) : r.good 28003 28844 607 728 635 :=
  r.join (g109_114_44_47 r d) (j8369 r d) 28003 28844 (by decide +kernel)
theorem j8371 (r : Rules) (d : Data r) : r.good 28132 28844 521 728 1072 :=
  r.join (j8368 r d) (j8370 r d) 28132 28844 (by decide +kernel)
theorem j8372 (r : Rules) (d : Data r) : r.good 28132 28739 443 728 1462 :=
  r.join (j8366 r d) (j8371 r d) 28132 28739 (by decide +kernel)
theorem j8373 (r : Rules) (d : Data r) : r.good 28186 29118 733 830 537 :=
  r.join (g128_136_36_39 r d) (g136_144_34_36 r d) 28186 29118 (by decide +kernel)
theorem j8374 (r : Rules) (d : Data r) : r.good 28192 29138 839 938 509 :=
  r.join (g144_151_32_34 r d) (g151_158_30_32 r d) 28192 29138 (by decide +kernel)
theorem j8375 (r : Rules) (d : Data r) : r.good 28192 29118 733 938 1046 :=
  r.join (j8373 r d) (j8374 r d) 28192 29118 (by decide +kernel)
theorem j8376 (r : Rules) (d : Data r) : r.good 28104 28867 1031 1172 807 :=
  r.join (g171_182_25_27 r d) (g182_192_24_26 r d) 28104 28867 (by decide +kernel)
theorem j8377 (r : Rules) (d : Data r) : r.good 28104 28867 941 1172 1283 :=
  r.join (g158_171_27_30 r d) (j8376 r d) 28104 28867 (by decide +kernel)
theorem j8378 (r : Rules) (d : Data r) : r.good 28192 28867 733 1172 2329 :=
  r.join (j8375 r d) (j8377 r d) 28192 28867 (by decide +kernel)
theorem j8379 (r : Rules) (d : Data r) : r.good 27949 29619 1291 1622 2018 :=
  r.join (g208_232_19_22 r d) (g232_256_17_19 r d) 27949 29619 (by decide +kernel)
theorem j8380 (r : Rules) (d : Data r) : r.good 27949 29524 1181 1622 2633 :=
  r.join (g192_208_21_24 r d) (j8379 r d) 27949 29524 (by decide +kernel)
theorem j8381 (r : Rules) (d : Data r) : r.good 28192 28867 733 1622 4962 :=
  r.join (j8378 r d) (j8380 r d) 28192 28867 (by decide +kernel)
theorem j8382 (r : Rules) (d : Data r) : r.good 28192 28739 443 1622 6424 :=
  r.join (j8372 r d) (j8381 r d) 28192 28739 (by decide +kernel)
theorem j8383 (r : Rules) (d : Data r) : r.good 28185 29285 1627 2334 3853 :=
  r.join (g256_288_15_17 r d) (g288_344_12_15 r d) 28185 29285 (by decide +kernel)
theorem j8384 (r : Rules) (d : Data r) : r.good 26739 29989 2339 3674 7752 :=
  r.join (g344_428_9_12 r d) (g428_512_7_9 r d) 26739 29989 (by decide +kernel)
theorem j8385 (r : Rules) (d : Data r) : r.good 28185 29285 1627 3674 11605 :=
  r.join (j8383 r d) (j8384 r d) 28185 29285 (by decide +kernel)
theorem j8386 (r : Rules) (d : Data r) : r.good 28192 28739 443 3674 18029 :=
  r.join (j8382 r d) (j8385 r d) 28192 28739 (by decide +kernel)
theorem j8387 (r : Rules) (d : Data r) : r.good 28192 28739 443 8168 43600 :=
  r.join (j8386 r d) (j8121 r d) 28192 28739 (by decide +kernel)
theorem j8388 (r : Rules) (d : Data r) : r.good 28192 28739 443 17882 99403 :=
  r.join (j8387 r d) (j8178 r d) 28192 28739 (by decide +kernel)
theorem j8389 (r : Rules) (d : Data r) : r.good 28183 45925 22963 28184 29979 :=
  r.join (g2560_2816_1_1 r d) (g2816_3072_1_1 r d) 28183 45925 (by decide +kernel)
theorem j8390 (r : Rules) (d : Data r) : r.good 28183 35781 17891 28184 59293 :=
  r.join (j7854 r d) (j8389 r d) 28183 35781 (by decide +kernel)
theorem j8391 (r : Rules) (d : Data r) : r.good 28229 35781 17891 28230 59529 :=
  r.join (j8390 r d) (g3072_3076_1_1 r d) 28229 35781 (by decide +kernel)
theorem j8392 (r : Rules) (d : Data r) : r.good 28229 28739 443 28230 158932 :=
  r.join (j8388 r d) (j8391 r d) 28229 28739 (by decide +kernel)
theorem block205 (r : Rules) (d : Data r) : r.cover 28239 28725 :=
  r.finish (j8392 r d) 28239 28725 49 (by decide +kernel)
theorem j8393 (r : Rules) (d : Data r) : r.good 28443 29219 467 500 178 :=
  r.join (g89_91_59_62 r d) (g91_94_57_59 r d) 28443 29219 (by decide +kernel)
theorem j8394 (r : Rules) (d : Data r) : r.good 28706 29219 457 500 248 :=
  r.join (g86_89_62_63 r d) (j8393 r d) 28706 29219 (by decide +kernel)
theorem j8395 (r : Rules) (d : Data r) : r.good 28444 29287 523 578 218 :=
  r.join (g97_100_52_55 r d) (g100_105_49_52 r d) 28444 29287 (by decide +kernel)
theorem j8396 (r : Rules) (d : Data r) : r.good 28655 29287 503 578 289 :=
  r.join (g94_97_55_58 r d) (j8395 r d) 28655 29287 (by decide +kernel)
theorem j8397 (r : Rules) (d : Data r) : r.good 28423 29577 643 702 374 :=
  r.join (g115_120_43_45 r d) (g120_125_40_43 r d) 28423 29577 (by decide +kernel)
theorem j8398 (r : Rules) (d : Data r) : r.good 28423 29423 613 702 559 :=
  r.join (g110_115_44_47 r d) (j8397 r d) 28423 29423 (by decide +kernel)
theorem j8399 (r : Rules) (d : Data r) : r.good 28529 29349 587 702 706 :=
  r.join (g105_110_47_49 r d) (j8398 r d) 28529 29349 (by decide +kernel)
theorem j8400 (r : Rules) (d : Data r) : r.good 28655 29287 503 702 995 :=
  r.join (j8396 r d) (j8399 r d) 28655 29287 (by decide +kernel)
theorem j8401 (r : Rules) (d : Data r) : r.good 28706 29219 457 702 1243 :=
  r.join (j8394 r d) (j8400 r d) 28706 29219 (by decide +kernel)
theorem j8402 (r : Rules) (d : Data r) : r.good 28692 29719 709 798 420 :=
  r.join (g125_130_38_41 r d) (g130_138_36_39 r d) 28692 29719 (by decide +kernel)
theorem j8403 (r : Rules) (d : Data r) : r.good 28410 29930 857 948 548 :=
  r.join (g146_153_32_34 r d) (g153_160_30_32 r d) 28410 29930 (by decide +kernel)
theorem j8404 (r : Rules) (d : Data r) : r.good 28410 29930 809 948 819 :=
  r.join (g138_146_33_36 r d) (j8403 r d) 28410 29930 (by decide +kernel)
theorem j8405 (r : Rules) (d : Data r) : r.good 28692 29719 709 948 1239 :=
  r.join (j8402 r d) (j8404 r d) 28692 29719 (by decide +kernel)
theorem j8406 (r : Rules) (d : Data r) : r.good 28522 29542 953 1098 839 :=
  r.join (g160_172_27_30 r d) (g172_183_26_28 r d) 28522 29542 (by decide +kernel)
theorem j8407 (r : Rules) (d : Data r) : r.good 28451 29780 1103 1328 1271 :=
  r.join (g183_202_23_26 r d) (g202_216_21_23 r d) 28451 29780 (by decide +kernel)
theorem j8408 (r : Rules) (d : Data r) : r.good 28291 29859 1361 1622 1687 :=
  r.join (g216_236_19_21 r d) (g236_256_17_19 r d) 28291 29859 (by decide +kernel)
theorem j8409 (r : Rules) (d : Data r) : r.good 28451 29780 1103 1622 2958 :=
  r.join (j8407 r d) (j8408 r d) 28451 29780 (by decide +kernel)
theorem j8410 (r : Rules) (d : Data r) : r.good 28522 29542 953 1622 3797 :=
  r.join (j8406 r d) (j8409 r d) 28522 29542 (by decide +kernel)
theorem j8411 (r : Rules) (d : Data r) : r.good 28692 29542 709 1622 5036 :=
  r.join (j8405 r d) (j8410 r d) 28692 29542 (by decide +kernel)
theorem j8412 (r : Rules) (d : Data r) : r.good 28706 29219 457 1622 6279 :=
  r.join (j8401 r d) (j8411 r d) 28706 29219 (by decide +kernel)
theorem j8413 (r : Rules) (d : Data r) : r.good 28706 29219 457 3674 17884 :=
  r.join (j8412 r d) (j8385 r d) 28706 29219 (by decide +kernel)
theorem j8414 (r : Rules) (d : Data r) : r.good 28706 29219 457 8168 43455 :=
  r.join (j8413 r d) (j8121 r d) 28706 29219 (by decide +kernel)
theorem j8415 (r : Rules) (d : Data r) : r.good 28706 29219 457 17882 99258 :=
  r.join (j8414 r d) (j8178 r d) 28706 29219 (by decide +kernel)
theorem j8416 (r : Rules) (d : Data r) : r.good 28723 35781 17891 28724 62607 :=
  r.join (j8390 r d) (g3072_3128_1_1 r d) 28723 35781 (by decide +kernel)
theorem j8417 (r : Rules) (d : Data r) : r.good 28723 29219 457 28724 161865 :=
  r.join (j8415 r d) (j8416 r d) 28723 29219 (by decide +kernel)
theorem block206 (r : Rules) (d : Data r) : r.cover 28726 29213 :=
  r.finish (j8417 r d) 28726 29213 49 (by decide +kernel)
theorem j8418 (r : Rules) (d : Data r) : r.good 28942 29706 467 500 178 :=
  r.join (g89_91_60_63 r d) (g91_94_58_60 r d) 28942 29706 (by decide +kernel)
theorem j8419 (r : Rules) (d : Data r) : r.good 29169 29704 457 500 284 :=
  r.join (g86_89_63_64 r d) (j8418 r d) 29169 29704 (by decide +kernel)
theorem j8420 (r : Rules) (d : Data r) : r.good 28991 29810 523 578 218 :=
  r.join (g97_100_53_56 r d) (g100_105_50_53 r d) 28991 29810 (by decide +kernel)
theorem j8421 (r : Rules) (d : Data r) : r.good 29176 29810 503 578 289 :=
  r.join (g94_97_56_59 r d) (j8420 r d) 29176 29810 (by decide +kernel)
theorem j8422 (r : Rules) (d : Data r) : r.good 29084 30220 643 702 299 :=
  r.join (g115_120_44_46 r d) (g120_125_41_44 r d) 29084 30220 (by decide +kernel)
theorem j8423 (r : Rules) (d : Data r) : r.good 29084 30036 613 702 447 :=
  r.join (g110_115_45_48 r d) (j8422 r d) 29084 30036 (by decide +kernel)
theorem j8424 (r : Rules) (d : Data r) : r.good 29136 29936 587 702 594 :=
  r.join (g105_110_48_50 r d) (j8423 r d) 29136 29936 (by decide +kernel)
theorem j8425 (r : Rules) (d : Data r) : r.good 29176 29810 503 702 883 :=
  r.join (j8421 r d) (j8424 r d) 29176 29810 (by decide +kernel)
theorem j8426 (r : Rules) (d : Data r) : r.good 29176 29704 457 702 1167 :=
  r.join (j8419 r d) (j8425 r d) 29176 29704 (by decide +kernel)
theorem j8427 (r : Rules) (d : Data r) : r.good 28918 29777 709 824 535 :=
  r.join (g125_134_38_41 r d) (g134_142_35_38 r d) 28918 29777 (by decide +kernel)
theorem j8428 (r : Rules) (d : Data r) : r.good 28941 29771 827 930 585 :=
  r.join (g142_150_33_35 r d) (g150_157_31_33 r d) 28941 29771 (by decide +kernel)
theorem j8429 (r : Rules) (d : Data r) : r.good 28941 29771 827 1020 1061 :=
  r.join (j8428 r d) (g157_170_28_31 r d) 28941 29771 (by decide +kernel)
theorem j8430 (r : Rules) (d : Data r) : r.good 28941 29771 709 1020 1596 :=
  r.join (j8427 r d) (j8429 r d) 28941 29771 (by decide +kernel)
theorem j8431 (r : Rules) (d : Data r) : r.good 29075 30603 1021 1164 725 :=
  r.join (g170_181_26_29 r d) (g181_191_25_27 r d) 29075 30603 (by decide +kernel)
theorem j8432 (r : Rules) (d : Data r) : r.good 29178 30777 1291 1622 1977 :=
  r.join (g208_220_21_23 r d) (g220_256_18_21 r d) 29178 30777 (by decide +kernel)
theorem j8433 (r : Rules) (d : Data r) : r.good 29178 30445 1171 1622 2674 :=
  r.join (g191_208_22_25 r d) (j8432 r d) 29178 30445 (by decide +kernel)
theorem j8434 (r : Rules) (d : Data r) : r.good 29178 30445 1021 1622 3399 :=
  r.join (j8431 r d) (j8433 r d) 29178 30445 (by decide +kernel)
theorem j8435 (r : Rules) (d : Data r) : r.good 29178 29771 709 1622 4995 :=
  r.join (j8430 r d) (j8434 r d) 29178 29771 (by decide +kernel)
theorem j8436 (r : Rules) (d : Data r) : r.good 29178 29704 457 1622 6162 :=
  r.join (j8426 r d) (j8435 r d) 29178 29704 (by decide +kernel)
theorem j8437 (r : Rules) (d : Data r) : r.good 28185 30223 1627 2334 3853 :=
  r.join (g256_288_15_18 r d) (g288_344_12_15 r d) 28185 30223 (by decide +kernel)
theorem j8438 (r : Rules) (d : Data r) : r.good 28185 29989 1627 3674 11605 :=
  r.join (j8437 r d) (j8384 r d) 28185 29989 (by decide +kernel)
theorem j8439 (r : Rules) (d : Data r) : r.good 29178 29704 457 3674 17767 :=
  r.join (j8436 r d) (j8438 r d) 29178 29704 (by decide +kernel)
theorem j8440 (r : Rules) (d : Data r) : r.good 28554 33092 3677 5852 12497 :=
  r.join (g512_640_6_8 r d) (g640_768_4_6 r d) 28554 33092 (by decide +kernel)
theorem j8441 (r : Rules) (d : Data r) : r.good 28554 33092 3677 8168 25570 :=
  r.join (j8440 r d) (g768_1024_3_5 r d) 28554 33092 (by decide +kernel)
theorem j8442 (r : Rules) (d : Data r) : r.good 29178 29704 457 8168 43337 :=
  r.join (j8439 r d) (j8441 r d) 29178 29704 (by decide +kernel)
theorem j8443 (r : Rules) (d : Data r) : r.good 29178 29704 457 17882 99140 :=
  r.join (j8442 r d) (j8178 r d) 29178 29704 (by decide +kernel)
theorem j8444 (r : Rules) (d : Data r) : r.good 29209 35781 17891 29210 65394 :=
  r.join (j8390 r d) (g3072_3175_1_1 r d) 29209 35781 (by decide +kernel)
theorem j8445 (r : Rules) (d : Data r) : r.good 29209 29704 457 29210 164534 :=
  r.join (j8443 r d) (j8444 r d) 29209 29704 (by decide +kernel)
theorem block207 (r : Rules) (d : Data r) : r.cover 29214 29700 :=
  r.finish (j8445 r d) 29214 29700 49 (by decide +kernel)
theorem j8446 (r : Rules) (d : Data r) : r.good 29698 30193 467 500 142 :=
  r.join (g89_91_62_64 r d) (g91_94_59_61 r d) 29698 30193 (by decide +kernel)
theorem j8447 (r : Rules) (d : Data r) : r.good 29538 30333 523 578 182 :=
  r.join (g97_100_54_57 r d) (g100_105_51_54 r d) 29538 30333 (by decide +kernel)
theorem j8448 (r : Rules) (d : Data r) : r.good 29697 30333 503 578 289 :=
  r.join (g94_97_57_60 r d) (j8447 r d) 29697 30333 (by decide +kernel)
theorem j8449 (r : Rules) (d : Data r) : r.good 29442 30220 643 702 299 :=
  r.join (g115_120_44_46 r d) (g120_125_42_44 r d) 29442 30220 (by decide +kernel)
theorem j8450 (r : Rules) (d : Data r) : r.good 29486 30220 613 702 447 :=
  r.join (g110_115_46_49 r d) (j8449 r d) 29486 30220 (by decide +kernel)
theorem j8451 (r : Rules) (d : Data r) : r.good 29486 30220 587 702 594 :=
  r.join (g105_110_48_51 r d) (j8450 r d) 29486 30220 (by decide +kernel)
theorem j8452 (r : Rules) (d : Data r) : r.good 29697 30220 503 702 883 :=
  r.join (j8448 r d) (j8451 r d) 29697 30220 (by decide +kernel)
theorem j8453 (r : Rules) (d : Data r) : r.good 29698 30193 467 702 1025 :=
  r.join (j8446 r d) (j8452 r d) 29698 30193 (by decide +kernel)
theorem j8454 (r : Rules) (d : Data r) : r.good 29679 30486 709 824 535 :=
  r.join (g125_134_39_42 r d) (g134_142_36_39 r d) 29679 30486 (by decide +kernel)
theorem j8455 (r : Rules) (d : Data r) : r.good 28941 30598 827 930 585 :=
  r.join (g142_150_33_36 r d) (g150_157_31_34 r d) 28941 30598 (by decide +kernel)
theorem j8456 (r : Rules) (d : Data r) : r.good 29551 30598 827 1020 1061 :=
  r.join (j8455 r d) (g157_170_29_32 r d) 29551 30598 (by decide +kernel)
theorem j8457 (r : Rules) (d : Data r) : r.good 29679 30486 709 1020 1596 :=
  r.join (j8454 r d) (j8456 r d) 29679 30486 (by decide +kernel)
theorem j8458 (r : Rules) (d : Data r) : r.good 29496 30603 1093 1320 1311 :=
  r.join (g181_200_24_27 r d) (g200_214_22_24 r d) 29496 30603 (by decide +kernel)
theorem j8459 (r : Rules) (d : Data r) : r.good 29178 30382 1321 1622 1770 :=
  r.join (g214_235_19_22 r d) (g235_256_18_20 r d) 29178 30382 (by decide +kernel)
theorem j8460 (r : Rules) (d : Data r) : r.good 29496 30382 1093 1622 3081 :=
  r.join (j8458 r d) (j8459 r d) 29496 30382 (by decide +kernel)
theorem j8461 (r : Rules) (d : Data r) : r.good 29496 30382 1021 1622 3442 :=
  r.join (g170_181_27_29 r d) (j8460 r d) 29496 30382 (by decide +kernel)
theorem j8462 (r : Rules) (d : Data r) : r.good 29679 30382 709 1622 5038 :=
  r.join (j8457 r d) (j8461 r d) 29679 30382 (by decide +kernel)
theorem j8463 (r : Rules) (d : Data r) : r.good 29698 30193 467 1622 6063 :=
  r.join (j8453 r d) (j8462 r d) 29698 30193 (by decide +kernel)
theorem j8464 (r : Rules) (d : Data r) : r.good 29384 30406 2339 3674 7752 :=
  r.join (g344_428_9_12 r d) (g428_512_8_10 r d) 29384 30406 (by decide +kernel)
theorem j8465 (r : Rules) (d : Data r) : r.good 29384 30223 1627 3674 11605 :=
  r.join (j8437 r d) (j8464 r d) 29384 30223 (by decide +kernel)
theorem j8466 (r : Rules) (d : Data r) : r.good 29698 30193 467 3674 17668 :=
  r.join (j8463 r d) (j8465 r d) 29698 30193 (by decide +kernel)
theorem j8467 (r : Rules) (d : Data r) : r.good 29255 33092 3677 8168 25571 :=
  r.join (g512_768_5_8 r d) (g768_1024_3_5 r d) 29255 33092 (by decide +kernel)
theorem j8468 (r : Rules) (d : Data r) : r.good 29698 30193 467 8168 43239 :=
  r.join (j8466 r d) (j8467 r d) 29698 30193 (by decide +kernel)
theorem j8469 (r : Rules) (d : Data r) : r.good 29698 30193 467 17882 99042 :=
  r.join (j8468 r d) (j8178 r d) 29698 30193 (by decide +kernel)
theorem j8470 (r : Rules) (d : Data r) : r.good 29683 35781 17891 29684 68066 :=
  r.join (j8390 r d) (g3072_3220_1_1 r d) 29683 35781 (by decide +kernel)
theorem j8471 (r : Rules) (d : Data r) : r.good 29698 30193 467 29684 167108 :=
  r.join (j8469 r d) (j8470 r d) 29698 30193 (by decide +kernel)
theorem block208 (r : Rules) (d : Data r) : r.cover 29701 30188 :=
  r.finish (j8471 r d) 29701 30188 49 (by decide +kernel)
theorem j8472 (r : Rules) (d : Data r) : r.good 30031 30937 479 510 142 :=
  r.join (g90_93_61_64 r d) (g93_96_59_61 r d) 30031 30937 (by decide +kernel)
theorem j8473 (r : Rules) (d : Data r) : r.good 29839 30738 521 564 109 :=
  r.join (g96_99_55_58 r d) (g99_102_53_56 r d) 29839 30738 (by decide +kernel)
theorem j8474 (r : Rules) (d : Data r) : r.good 29650 30725 569 618 294 :=
  r.join (g102_107_50_53 r d) (g107_112_48_51 r d) 29650 30725 (by decide +kernel)
theorem j8475 (r : Rules) (d : Data r) : r.good 29839 30725 521 618 403 :=
  r.join (j8473 r d) (j8474 r d) 29839 30725 (by decide +kernel)
theorem j8476 (r : Rules) (d : Data r) : r.good 29788 30690 653 720 301 :=
  r.join (g117_122_44_46 r d) (g122_127_41_44 r d) 29788 30690 (by decide +kernel)
theorem j8477 (r : Rules) (d : Data r) : r.good 29788 30690 619 720 450 :=
  r.join (g112_117_46_49 r d) (j8476 r d) 29788 30690 (by decide +kernel)
theorem j8478 (r : Rules) (d : Data r) : r.good 29839 30690 521 720 853 :=
  r.join (j8475 r d) (j8477 r d) 29839 30690 (by decide +kernel)
theorem j8479 (r : Rules) (d : Data r) : r.good 30031 30690 479 720 995 :=
  r.join (j8472 r d) (j8478 r d) 30031 30690 (by decide +kernel)
theorem j8480 (r : Rules) (d : Data r) : r.good 30147 30692 727 830 537 :=
  r.join (g127_136_39_42 r d) (g136_144_36_38 r d) 30147 30692 (by decide +kernel)
theorem j8481 (r : Rules) (d : Data r) : r.good 29984 30904 839 938 508 :=
  r.join (g144_151_34_36 r d) (g151_158_32_34 r d) 29984 30904 (by decide +kernel)
theorem j8482 (r : Rules) (d : Data r) : r.good 29984 30904 839 1022 945 :=
  r.join (j8481 r d) (g158_171_29_32 r d) 29984 30904 (by decide +kernel)
theorem j8483 (r : Rules) (d : Data r) : r.good 30147 30692 727 1022 1482 :=
  r.join (j8480 r d) (j8482 r d) 30147 30692 (by decide +kernel)
theorem j8484 (r : Rules) (d : Data r) : r.good 29544 30715 1097 1322 1311 :=
  r.join (g182_201_24_27 r d) (g201_215_22_24 r d) 29544 30715 (by decide +kernel)
theorem j8485 (r : Rules) (d : Data r) : r.good 29780 31352 1327 1622 1729 :=
  r.join (g215_236_20_23 r d) (g236_256_18_20 r d) 29780 31352 (by decide +kernel)
theorem j8486 (r : Rules) (d : Data r) : r.good 29780 30715 1097 1622 3040 :=
  r.join (j8484 r d) (j8485 r d) 29780 30715 (by decide +kernel)
theorem j8487 (r : Rules) (d : Data r) : r.good 29780 30715 1031 1622 3442 :=
  r.join (g171_182_27_29 r d) (j8486 r d) 29780 30715 (by decide +kernel)
theorem j8488 (r : Rules) (d : Data r) : r.good 30147 30692 727 1622 4924 :=
  r.join (j8483 r d) (j8487 r d) 30147 30692 (by decide +kernel)
theorem j8489 (r : Rules) (d : Data r) : r.good 30147 30690 479 1622 5919 :=
  r.join (j8479 r d) (j8488 r d) 30147 30690 (by decide +kernel)
theorem j8490 (r : Rules) (d : Data r) : r.good 30064 30912 1627 2100 2608 :=
  r.join (g256_288_16_18 r d) (g288_316_14_16 r d) 30064 30912 (by decide +kernel)
theorem j8491 (r : Rules) (d : Data r) : r.good 30064 30912 1627 2474 4796 :=
  r.join (j8490 r d) (g316_365_12_14 r d) 30064 30912 (by decide +kernel)
theorem j8492 (r : Rules) (d : Data r) : r.good 29384 30829 2477 3674 6810 :=
  r.join (g365_439_9_12 r d) (g439_512_8_9 r d) 29384 30829 (by decide +kernel)
theorem j8493 (r : Rules) (d : Data r) : r.good 30064 30829 1627 3674 11606 :=
  r.join (j8491 r d) (j8492 r d) 30064 30829 (by decide +kernel)
theorem j8494 (r : Rules) (d : Data r) : r.good 30147 30690 479 3674 17525 :=
  r.join (j8489 r d) (j8493 r d) 30147 30690 (by decide +kernel)
theorem j8495 (r : Rules) (d : Data r) : r.good 30147 30690 479 8168 43096 :=
  r.join (j8494 r d) (j8467 r d) 30147 30690 (by decide +kernel)
theorem j8496 (r : Rules) (d : Data r) : r.good 30147 30690 479 17882 98899 :=
  r.join (j8495 r d) (j8178 r d) 30147 30690 (by decide +kernel)
theorem j8497 (r : Rules) (d : Data r) : r.good 30187 35781 17891 30188 70684 :=
  r.join (j8390 r d) (g3072_3264_1_1 r d) 30187 35781 (by decide +kernel)
theorem j8498 (r : Rules) (d : Data r) : r.good 30187 30690 479 30188 169583 :=
  r.join (j8496 r d) (j8497 r d) 30187 30690 (by decide +kernel)
theorem block209 (r : Rules) (d : Data r) : r.cover 30189 30675 :=
  r.finish (j8498 r d) 30189 30675 49 (by decide +kernel)
theorem j8499 (r : Rules) (d : Data r) : r.good 30632 31191 523 578 254 :=
  r.join (g97_100_56_59 r d) (g100_105_53_55 r d) 30632 31191 (by decide +kernel)
theorem j8500 (r : Rules) (d : Data r) : r.good 30632 31185 503 578 361 :=
  r.join (g94_97_58_61 r d) (j8499 r d) 30632 31185 (by decide +kernel)
theorem j8501 (r : Rules) (d : Data r) : r.good 30406 31506 643 702 299 :=
  r.join (g115_120_46_48 r d) (g120_125_43_46 r d) 30406 31506 (by decide +kernel)
theorem j8502 (r : Rules) (d : Data r) : r.good 30406 31262 613 702 447 :=
  r.join (g110_115_47_50 r d) (j8501 r d) 30406 31262 (by decide +kernel)
theorem j8503 (r : Rules) (d : Data r) : r.good 30406 31262 587 702 594 :=
  r.join (g105_110_50_53 r d) (j8502 r d) 30406 31262 (by decide +kernel)
theorem j8504 (r : Rules) (d : Data r) : r.good 30632 31185 503 702 955 :=
  r.join (j8500 r d) (j8503 r d) 30632 31185 (by decide +kernel)
theorem j8505 (r : Rules) (d : Data r) : r.good 30632 31167 487 702 1026 :=
  r.join (g91_94_61_63 r d) (j8504 r d) 30632 31167 (by decide +kernel)
theorem j8506 (r : Rules) (d : Data r) : r.good 30451 31195 709 824 612 :=
  r.join (g125_134_40_43 r d) (g134_142_37_40 r d) 30451 31195 (by decide +kernel)
theorem j8507 (r : Rules) (d : Data r) : r.good 30657 31425 827 930 585 :=
  r.join (g142_150_34_37 r d) (g150_157_33_35 r d) 30657 31425 (by decide +kernel)
theorem j8508 (r : Rules) (d : Data r) : r.good 30657 31425 827 1020 1061 :=
  r.join (j8507 r d) (g157_170_30_33 r d) 30657 31425 (by decide +kernel)
theorem j8509 (r : Rules) (d : Data r) : r.good 30657 31195 709 1020 1673 :=
  r.join (j8506 r d) (j8508 r d) 30657 31195 (by decide +kernel)
theorem j8510 (r : Rules) (d : Data r) : r.good 30548 31650 1021 1164 725 :=
  r.join (g170_181_28_30 r d) (g181_191_26_28 r d) 30548 31650 (by decide +kernel)
theorem j8511 (r : Rules) (d : Data r) : r.good 30382 31616 1171 1382 1195 :=
  r.join (g191_208_23_26 r d) (g208_220_22_24 r d) 30382 31616 (by decide +kernel)
theorem j8512 (r : Rules) (d : Data r) : r.good 29980 31730 1399 1622 1520 :=
  r.join (g220_238_20_22 r d) (g238_256_18_20 r d) 29980 31730 (by decide +kernel)
theorem j8513 (r : Rules) (d : Data r) : r.good 30382 31616 1171 1622 2715 :=
  r.join (j8511 r d) (j8512 r d) 30382 31616 (by decide +kernel)
theorem j8514 (r : Rules) (d : Data r) : r.good 30548 31616 1021 1622 3440 :=
  r.join (j8510 r d) (j8513 r d) 30548 31616 (by decide +kernel)
theorem j8515 (r : Rules) (d : Data r) : r.good 30657 31195 709 1622 5113 :=
  r.join (j8509 r d) (j8514 r d) 30657 31195 (by decide +kernel)
theorem j8516 (r : Rules) (d : Data r) : r.good 30657 31167 487 1622 6139 :=
  r.join (j8505 r d) (j8515 r d) 30657 31167 (by decide +kernel)
theorem j8517 (r : Rules) (d : Data r) : r.good 30329 32112 1627 2334 3809 :=
  r.join (g256_288_16_19 r d) (g288_344_13_16 r d) 30329 32112 (by decide +kernel)
theorem j8518 (r : Rules) (d : Data r) : r.good 29710 32745 2339 3674 7752 :=
  r.join (g344_428_10_13 r d) (g428_512_8_10 r d) 29710 32745 (by decide +kernel)
theorem j8519 (r : Rules) (d : Data r) : r.good 30329 32112 1627 3674 11561 :=
  r.join (j8517 r d) (j8518 r d) 30329 32112 (by decide +kernel)
theorem j8520 (r : Rules) (d : Data r) : r.good 30657 31167 487 3674 17700 :=
  r.join (j8516 r d) (j8519 r d) 30657 31167 (by decide +kernel)
theorem j8521 (r : Rules) (d : Data r) : r.good 30657 31167 487 8168 43271 :=
  r.join (j8520 r d) (j8467 r d) 30657 31167 (by decide +kernel)
theorem j8522 (r : Rules) (d : Data r) : r.good 17881 38750 12917 17882 28469 :=
  r.join (g1536_1792_1_2 r d) (g1792_2048_1_2 r d) 17881 38750 (by decide +kernel)
theorem j8523 (r : Rules) (d : Data r) : r.good 25822 31430 8171 17882 55803 :=
  r.join (j8177 r d) (j8522 r d) 25822 31430 (by decide +kernel)
theorem j8524 (r : Rules) (d : Data r) : r.good 30657 31167 487 17882 99074 :=
  r.join (j8521 r d) (j8523 r d) 30657 31167 (by decide +kernel)
theorem j8525 (r : Rules) (d : Data r) : r.good 30671 35781 17891 30672 73245 :=
  r.join (j8390 r d) (g3072_3307_1_1 r d) 30671 35781 (by decide +kernel)
theorem j8526 (r : Rules) (d : Data r) : r.good 30671 31167 487 30672 172319 :=
  r.join (j8524 r d) (j8525 r d) 30671 31167 (by decide +kernel)
theorem block210 (r : Rules) (d : Data r) : r.cover 30676 31163 :=
  r.finish (j8526 r d) 30676 31163 49 (by decide +kernel)
theorem j8527 (r : Rules) (d : Data r) : r.good 30837 31725 523 572 182 :=
  r.join (g97_99_57_60 r d) (g99_104_54_57 r d) 30837 31725 (by decide +kernel)
theorem j8528 (r : Rules) (d : Data r) : r.good 30837 31688 503 572 289 :=
  r.join (g94_97_59_62 r d) (j8527 r d) 30837 31688 (by decide +kernel)
theorem j8529 (r : Rules) (d : Data r) : r.good 31095 31727 641 692 336 :=
  r.join (g114_119_47_49 r d) (g119_124_45_47 r d) 31095 31727 (by decide +kernel)
theorem j8530 (r : Rules) (d : Data r) : r.good 31095 31727 607 692 447 :=
  r.join (g109_114_49_52 r d) (j8529 r d) 31095 31727 (by decide +kernel)
theorem j8531 (r : Rules) (d : Data r) : r.good 31095 31727 577 692 557 :=
  r.join (g104_109_51_54 r d) (j8530 r d) 31095 31727 (by decide +kernel)
theorem j8532 (r : Rules) (d : Data r) : r.good 31095 31688 503 692 846 :=
  r.join (j8528 r d) (j8531 r d) 31095 31688 (by decide +kernel)
theorem j8533 (r : Rules) (d : Data r) : r.good 31095 31654 487 692 917 :=
  r.join (g91_94_62_64 r d) (j8532 r d) 31095 31654 (by decide +kernel)
theorem j8534 (r : Rules) (d : Data r) : r.good 30786 31776 701 788 457 :=
  r.join (g124_129_42_45 r d) (g129_137_39_42 r d) 30786 31776 (by decide +kernel)
theorem j8535 (r : Rules) (d : Data r) : r.good 31053 31931 853 942 509 :=
  r.join (g145_152_35_37 r d) (g152_159_33_35 r d) 31053 31931 (by decide +kernel)
theorem j8536 (r : Rules) (d : Data r) : r.good 31053 31879 797 942 818 :=
  r.join (g137_145_37_39 r d) (j8535 r d) 31053 31879 (by decide +kernel)
theorem j8537 (r : Rules) (d : Data r) : r.good 31053 31776 701 942 1275 :=
  r.join (j8534 r d) (j8536 r d) 31053 31776 (by decide +kernel)
theorem j8538 (r : Rules) (d : Data r) : r.good 30930 32022 947 1098 879 :=
  r.join (g159_172_30_33 r d) (g172_183_28_30 r d) 30930 32022 (by decide +kernel)
theorem j8539 (r : Rules) (d : Data r) : r.good 30925 31986 1103 1328 1312 :=
  r.join (g183_202_25_28 r d) (g202_216_23_25 r d) 30925 31986 (by decide +kernel)
theorem j8540 (r : Rules) (d : Data r) : r.good 30799 32663 1361 1622 1687 :=
  r.join (g216_236_20_23 r d) (g236_256_19_21 r d) 30799 32663 (by decide +kernel)
theorem j8541 (r : Rules) (d : Data r) : r.good 30925 31986 1103 1622 2999 :=
  r.join (j8539 r d) (j8540 r d) 30925 31986 (by decide +kernel)
theorem j8542 (r : Rules) (d : Data r) : r.good 30930 31986 947 1622 3878 :=
  r.join (j8538 r d) (j8541 r d) 30930 31986 (by decide +kernel)
theorem j8543 (r : Rules) (d : Data r) : r.good 31053 31776 701 1622 5153 :=
  r.join (j8537 r d) (j8542 r d) 31053 31776 (by decide +kernel)
theorem j8544 (r : Rules) (d : Data r) : r.good 31095 31654 487 1622 6070 :=
  r.join (j8533 r d) (j8543 r d) 31095 31654 (by decide +kernel)
theorem j8545 (r : Rules) (d : Data r) : r.good 31095 31654 487 3674 17631 :=
  r.join (j8544 r d) (j8519 r d) 31095 31654 (by decide +kernel)
theorem j8546 (r : Rules) (d : Data r) : r.good 31095 31654 487 8168 43202 :=
  r.join (j8545 r d) (j8467 r d) 31095 31654 (by decide +kernel)
theorem j8547 (r : Rules) (d : Data r) : r.good 25822 32683 8171 12912 27334 :=
  r.join (g1024_1280_2_3 r d) (g1280_1536_2_3 r d) 25822 32683 (by decide +kernel)
theorem j8548 (r : Rules) (d : Data r) : r.good 30698 38750 12917 17882 28469 :=
  r.join (g1536_1792_2_2 r d) (g1792_2048_1_2 r d) 30698 38750 (by decide +kernel)
theorem j8549 (r : Rules) (d : Data r) : r.good 30698 32683 8171 17882 55803 :=
  r.join (j8547 r d) (j8548 r d) 30698 32683 (by decide +kernel)
theorem j8550 (r : Rules) (d : Data r) : r.good 31095 31654 487 17882 99005 :=
  r.join (j8546 r d) (j8549 r d) 31095 31654 (by decide +kernel)
theorem j8551 (r : Rules) (d : Data r) : r.good 31159 56401 28201 31160 16876 :=
  r.join (g3072_3328_1_1 r d) (g3328_3356_1_1 r d) 31159 56401 (by decide +kernel)
theorem j8552 (r : Rules) (d : Data r) : r.good 31159 35781 17891 31160 76169 :=
  r.join (j8390 r d) (j8551 r d) 31159 35781 (by decide +kernel)
theorem j8553 (r : Rules) (d : Data r) : r.good 31159 31654 487 31160 175174 :=
  r.join (j8550 r d) (j8552 r d) 31159 31654 (by decide +kernel)
theorem block211 (r : Rules) (d : Data r) : r.cover 31164 31650 :=
  r.finish (j8553 r d) 31164 31650 49 (by decide +kernel)
theorem j8554 (r : Rules) (d : Data r) : r.good 31405 32272 521 572 218 :=
  r.join (g96_99_58_61 r d) (g99_104_55_58 r d) 31405 32272 (by decide +kernel)
theorem j8555 (r : Rules) (d : Data r) : r.good 31405 32272 521 602 365 :=
  r.join (j8554 r d) (g104_109_52_55 r d) 31405 32272 (by decide +kernel)
theorem j8556 (r : Rules) (d : Data r) : r.good 31632 32388 641 692 336 :=
  r.join (g114_119_48_50 r d) (g119_124_45_48 r d) 31632 32388 (by decide +kernel)
theorem j8557 (r : Rules) (d : Data r) : r.good 31632 32170 607 692 484 :=
  r.join (g109_114_50_52 r d) (j8556 r d) 31632 32170 (by decide +kernel)
theorem j8558 (r : Rules) (d : Data r) : r.good 31632 32170 521 692 849 :=
  r.join (j8555 r d) (j8557 r d) 31632 32170 (by decide +kernel)
theorem j8559 (r : Rules) (d : Data r) : r.good 31632 32170 499 692 956 :=
  r.join (g93_96_62_64 r d) (j8558 r d) 31632 32170 (by decide +kernel)
theorem j8560 (r : Rules) (d : Data r) : r.good 31519 32245 701 788 457 :=
  r.join (g124_129_43_45 r d) (g129_137_40_43 r d) 31519 32245 (by decide +kernel)
theorem j8561 (r : Rules) (d : Data r) : r.good 31053 32413 853 942 509 :=
  r.join (g145_152_35_37 r d) (g152_159_33_36 r d) 31053 32413 (by decide +kernel)
theorem j8562 (r : Rules) (d : Data r) : r.good 31053 32413 797 942 818 :=
  r.join (g137_145_37_40 r d) (j8561 r d) 31053 32413 (by decide +kernel)
theorem j8563 (r : Rules) (d : Data r) : r.good 31519 32245 701 942 1275 :=
  r.join (j8560 r d) (j8562 r d) 31519 32245 (by decide +kernel)
theorem j8564 (r : Rules) (d : Data r) : r.good 30930 32197 947 1098 879 :=
  r.join (g159_172_30_33 r d) (g172_183_28_31 r d) 30930 32197 (by decide +kernel)
theorem j8565 (r : Rules) (d : Data r) : r.good 30984 33089 1103 1292 1022 :=
  r.join (g183_193_26_29 r d) (g193_209_24_27 r d) 30984 33089 (by decide +kernel)
theorem j8566 (r : Rules) (d : Data r) : r.good 31101 32424 1297 1622 1977 :=
  r.join (g209_233_21_24 r d) (g233_256_19_21 r d) 31101 32424 (by decide +kernel)
theorem j8567 (r : Rules) (d : Data r) : r.good 31101 32424 1103 1622 2999 :=
  r.join (j8565 r d) (j8566 r d) 31101 32424 (by decide +kernel)
theorem j8568 (r : Rules) (d : Data r) : r.good 31101 32197 947 1622 3878 :=
  r.join (j8564 r d) (j8567 r d) 31101 32197 (by decide +kernel)
theorem j8569 (r : Rules) (d : Data r) : r.good 31519 32197 701 1622 5153 :=
  r.join (j8563 r d) (j8568 r d) 31519 32197 (by decide +kernel)
theorem j8570 (r : Rules) (d : Data r) : r.good 31632 32170 499 1622 6109 :=
  r.join (j8559 r d) (j8569 r d) 31632 32170 (by decide +kernel)
theorem j8571 (r : Rules) (d : Data r) : r.good 31485 32539 1627 2100 2520 :=
  r.join (g256_288_16_19 r d) (g288_316_15_17 r d) 31485 32539 (by decide +kernel)
theorem j8572 (r : Rules) (d : Data r) : r.good 31485 32539 1627 2474 4708 :=
  r.join (j8571 r d) (g316_365_12_15 r d) 31485 32539 (by decide +kernel)
theorem j8573 (r : Rules) (d : Data r) : r.good 30790 32200 2477 3674 6810 :=
  r.join (g365_439_10_12 r d) (g439_512_8_10 r d) 30790 32200 (by decide +kernel)
theorem j8574 (r : Rules) (d : Data r) : r.good 31485 32200 1627 3674 11518 :=
  r.join (j8572 r d) (j8573 r d) 31485 32200 (by decide +kernel)
theorem j8575 (r : Rules) (d : Data r) : r.good 31632 32170 499 3674 17627 :=
  r.join (j8570 r d) (j8574 r d) 31632 32170 (by decide +kernel)
theorem j8576 (r : Rules) (d : Data r) : r.good 31632 32170 499 8168 43198 :=
  r.join (j8575 r d) (j8467 r d) 31632 32170 (by decide +kernel)
theorem j8577 (r : Rules) (d : Data r) : r.good 31389 32683 8171 12912 27334 :=
  r.join (g1024_1280_3_3 r d) (g1280_1536_2_3 r d) 31389 32683 (by decide +kernel)
theorem j8578 (r : Rules) (d : Data r) : r.good 31389 32683 8171 17882 55803 :=
  r.join (j8577 r d) (j8548 r d) 31389 32683 (by decide +kernel)
theorem j8579 (r : Rules) (d : Data r) : r.good 31632 32170 499 17882 99001 :=
  r.join (j8576 r d) (j8578 r d) 31632 32170 (by decide +kernel)
theorem j8580 (r : Rules) (d : Data r) : r.good 31649 56401 28201 31650 19684 :=
  r.join (g3072_3328_1_1 r d) (g3328_3403_1_1 r d) 31649 56401 (by decide +kernel)
theorem j8581 (r : Rules) (d : Data r) : r.good 31649 35781 17891 31650 78977 :=
  r.join (j8390 r d) (j8580 r d) 31649 35781 (by decide +kernel)
theorem j8582 (r : Rules) (d : Data r) : r.good 31649 32170 499 31650 177978 :=
  r.join (j8579 r d) (j8581 r d) 31649 32170 (by decide +kernel)
theorem block212 (r : Rules) (d : Data r) : r.cover 31651 32138 :=
  r.finish (j8582 r d) 31651 32138 49 (by decide +kernel)
theorem j8583 (r : Rules) (d : Data r) : r.good 31976 32819 523 572 182 :=
  r.join (g97_99_59_62 r d) (g99_104_56_59 r d) 31976 32819 (by decide +kernel)
theorem j8584 (r : Rules) (d : Data r) : r.good 31976 32694 503 572 289 :=
  r.join (g94_97_61_64 r d) (j8583 r d) 31976 32694 (by decide +kernel)
theorem j8585 (r : Rules) (d : Data r) : r.good 32101 32690 641 728 450 :=
  r.join (g114_123_47_50 r d) (g123_128_44_47 r d) 32101 32690 (by decide +kernel)
theorem j8586 (r : Rules) (d : Data r) : r.good 32101 32690 607 728 598 :=
  r.join (g109_114_50_53 r d) (j8585 r d) 32101 32690 (by decide +kernel)
theorem j8587 (r : Rules) (d : Data r) : r.good 32101 32690 577 728 745 :=
  r.join (g104_109_53_56 r d) (j8586 r d) 32101 32690 (by decide +kernel)
theorem j8588 (r : Rules) (d : Data r) : r.good 32101 32690 503 728 1034 :=
  r.join (j8584 r d) (j8587 r d) 32101 32690 (by decide +kernel)
theorem j8589 (r : Rules) (d : Data r) : r.good 31693 32984 733 830 614 :=
  r.join (g128_136_41_44 r d) (g136_144_38_41 r d) 31693 32984 (by decide +kernel)
theorem j8590 (r : Rules) (d : Data r) : r.good 31858 32670 839 938 430 :=
  r.join (g144_151_36_38 r d) (g151_158_34_36 r d) 31858 32670 (by decide +kernel)
theorem j8591 (r : Rules) (d : Data r) : r.good 31858 32670 733 938 1044 :=
  r.join (j8589 r d) (j8590 r d) 31858 32670 (by decide +kernel)
theorem j8592 (r : Rules) (d : Data r) : r.good 31697 32934 941 1094 919 :=
  r.join (g158_171_31_34 r d) (g171_182_29_31 r d) 31697 32934 (by decide +kernel)
theorem j8593 (r : Rules) (d : Data r) : r.good 31858 32670 733 1094 1963 :=
  r.join (j8591 r d) (j8592 r d) 31858 32670 (by decide +kernel)
theorem j8594 (r : Rules) (d : Data r) : r.good 32006 32909 1097 1322 1311 :=
  r.join (g182_201_26_29 r d) (g201_215_24_26 r d) 32006 32909 (by decide +kernel)
theorem j8595 (r : Rules) (d : Data r) : r.good 31269 32845 1327 1622 1729 :=
  r.join (g215_236_21_24 r d) (g236_256_19_21 r d) 31269 32845 (by decide +kernel)
theorem j8596 (r : Rules) (d : Data r) : r.good 32006 32845 1097 1622 3040 :=
  r.join (j8594 r d) (j8595 r d) 32006 32845 (by decide +kernel)
theorem j8597 (r : Rules) (d : Data r) : r.good 32006 32670 733 1622 5003 :=
  r.join (j8593 r d) (j8596 r d) 32006 32670 (by decide +kernel)
theorem j8598 (r : Rules) (d : Data r) : r.good 32101 32670 503 1622 6037 :=
  r.join (j8588 r d) (j8597 r d) 32101 32670 (by decide +kernel)
theorem j8599 (r : Rules) (d : Data r) : r.good 31943 34001 1627 2100 2520 :=
  r.join (g256_288_17_20 r d) (g288_316_15_17 r d) 31943 34001 (by decide +kernel)
theorem j8600 (r : Rules) (d : Data r) : r.good 31943 33775 1627 2474 4708 :=
  r.join (j8599 r d) (g316_365_12_15 r d) 31943 33775 (by decide +kernel)
theorem j8601 (r : Rules) (d : Data r) : r.good 30790 33912 2477 3674 6810 :=
  r.join (g365_439_10_13 r d) (g439_512_8_10 r d) 30790 33912 (by decide +kernel)
theorem j8602 (r : Rules) (d : Data r) : r.good 31943 33775 1627 3674 11518 :=
  r.join (j8600 r d) (j8601 r d) 31943 33775 (by decide +kernel)
theorem j8603 (r : Rules) (d : Data r) : r.good 32101 32670 503 3674 17555 :=
  r.join (j8598 r d) (j8602 r d) 32101 32670 (by decide +kernel)
theorem j8604 (r : Rules) (d : Data r) : r.good 32101 32670 503 8168 43126 :=
  r.join (j8603 r d) (j8467 r d) 32101 32670 (by decide +kernel)
theorem j8605 (r : Rules) (d : Data r) : r.good 32101 32670 503 17882 98929 :=
  r.join (j8604 r d) (j8578 r d) 32101 32670 (by decide +kernel)
theorem j8606 (r : Rules) (d : Data r) : r.good 32119 56401 28201 32120 22257 :=
  r.join (g3072_3328_1_1 r d) (g3328_3446_1_1 r d) 32119 56401 (by decide +kernel)
theorem j8607 (r : Rules) (d : Data r) : r.good 32119 35781 17891 32120 81550 :=
  r.join (j8390 r d) (j8606 r d) 32119 35781 (by decide +kernel)
theorem j8608 (r : Rules) (d : Data r) : r.good 32119 32670 503 32120 180479 :=
  r.join (j8605 r d) (j8607 r d) 32119 32670 (by decide +kernel)
theorem block213 (r : Rules) (d : Data r) : r.cover 32139 32625 :=
  r.finish (j8608 r d) 32139 32625 49 (by decide +kernel)
theorem j8609 (r : Rules) (d : Data r) : r.good 32547 33343 521 572 254 :=
  r.join (g96_99_60_63 r d) (g99_104_57_60 r d) 32547 33343 (by decide +kernel)
theorem j8610 (r : Rules) (d : Data r) : r.good 32547 33343 521 602 401 :=
  r.join (j8609 r d) (g104_109_54_57 r d) 32547 33343 (by decide +kernel)
theorem j8611 (r : Rules) (d : Data r) : r.good 32477 33331 641 692 336 :=
  r.join (g114_119_49_51 r d) (g119_124_47_50 r d) 32477 33331 (by decide +kernel)
theorem j8612 (r : Rules) (d : Data r) : r.good 32477 33331 607 692 484 :=
  r.join (g109_114_51_54 r d) (j8611 r d) 32477 33331 (by decide +kernel)
theorem j8613 (r : Rules) (d : Data r) : r.good 32547 33331 521 692 885 :=
  r.join (j8610 r d) (j8612 r d) 32547 33331 (by decide +kernel)
theorem j8614 (r : Rules) (d : Data r) : r.good 32267 33254 701 788 457 :=
  r.join (g124_129_44_47 r d) (g129_137_41_44 r d) 32267 33254 (by decide +kernel)
theorem j8615 (r : Rules) (d : Data r) : r.good 31994 33266 853 942 431 :=
  r.join (g145_152_36_38 r d) (g152_159_34_37 r d) 31994 33266 (by decide +kernel)
theorem j8616 (r : Rules) (d : Data r) : r.good 31994 33266 797 942 740 :=
  r.join (g137_145_38_41 r d) (j8615 r d) 31994 33266 (by decide +kernel)
theorem j8617 (r : Rules) (d : Data r) : r.good 32267 33254 701 942 1197 :=
  r.join (j8614 r d) (j8616 r d) 32267 33254 (by decide +kernel)
theorem j8618 (r : Rules) (d : Data r) : r.good 31961 33144 947 1098 879 :=
  r.join (g159_172_31_34 r d) (g172_183_29_32 r d) 31961 33144 (by decide +kernel)
theorem j8619 (r : Rules) (d : Data r) : r.good 32275 33235 1103 1292 1022 :=
  r.join (g183_193_27_30 r d) (g193_209_25_27 r d) 32275 33235 (by decide +kernel)
theorem j8620 (r : Rules) (d : Data r) : r.good 32582 33721 1297 1622 1935 :=
  r.join (g209_233_22_25 r d) (g233_256_20_22 r d) 32582 33721 (by decide +kernel)
theorem j8621 (r : Rules) (d : Data r) : r.good 32582 33235 1103 1622 2957 :=
  r.join (j8619 r d) (j8620 r d) 32582 33235 (by decide +kernel)
theorem j8622 (r : Rules) (d : Data r) : r.good 32582 33144 947 1622 3836 :=
  r.join (j8618 r d) (j8621 r d) 32582 33144 (by decide +kernel)
theorem j8623 (r : Rules) (d : Data r) : r.good 32582 33144 701 1622 5033 :=
  r.join (j8617 r d) (j8622 r d) 32582 33144 (by decide +kernel)
theorem j8624 (r : Rules) (d : Data r) : r.good 32582 33144 521 1622 5918 :=
  r.join (j8613 r d) (j8623 r d) 32582 33144 (by decide +kernel)
theorem j8625 (r : Rules) (d : Data r) : r.good 32149 33775 1627 2474 4708 :=
  r.join (j8599 r d) (g316_365_13_15 r d) 32149 33775 (by decide +kernel)
theorem j8626 (r : Rules) (d : Data r) : r.good 32149 33775 1627 3674 11518 :=
  r.join (j8625 r d) (j8601 r d) 32149 33775 (by decide +kernel)
theorem j8627 (r : Rules) (d : Data r) : r.good 32582 33144 521 3674 17436 :=
  r.join (j8624 r d) (j8626 r d) 32582 33144 (by decide +kernel)
theorem j8628 (r : Rules) (d : Data r) : r.good 29255 33480 3677 5852 12497 :=
  r.join (g512_640_6_9 r d) (g640_768_5_6 r d) 29255 33480 (by decide +kernel)
theorem j8629 (r : Rules) (d : Data r) : r.good 29255 33480 3677 8168 25570 :=
  r.join (j8628 r d) (g768_1024_3_5 r d) 29255 33480 (by decide +kernel)
theorem j8630 (r : Rules) (d : Data r) : r.good 32582 33144 521 8168 43006 :=
  r.join (j8627 r d) (j8629 r d) 32582 33144 (by decide +kernel)
theorem j8631 (r : Rules) (d : Data r) : r.good 31389 40854 8171 12912 27334 :=
  r.join (g1024_1280_3_4 r d) (g1280_1536_2_3 r d) 31389 40854 (by decide +kernel)
theorem j8632 (r : Rules) (d : Data r) : r.good 31389 38750 8171 17882 55803 :=
  r.join (j8631 r d) (j8548 r d) 31389 38750 (by decide +kernel)
theorem j8633 (r : Rules) (d : Data r) : r.good 32582 33144 521 17882 98809 :=
  r.join (j8630 r d) (j8632 r d) 32582 33144 (by decide +kernel)
theorem j8634 (r : Rules) (d : Data r) : r.good 32621 56401 28201 32622 25554 :=
  r.join (g3072_3328_1_1 r d) (g3328_3501_1_1 r d) 32621 56401 (by decide +kernel)
theorem j8635 (r : Rules) (d : Data r) : r.good 32621 35781 17891 32622 84847 :=
  r.join (j8390 r d) (j8634 r d) 32621 35781 (by decide +kernel)
theorem j8636 (r : Rules) (d : Data r) : r.good 32621 33144 521 32622 183656 :=
  r.join (j8633 r d) (j8635 r d) 32621 33144 (by decide +kernel)
theorem block214 (r : Rules) (d : Data r) : r.cover 32626 33113 :=
  r.finish (j8636 r d) 32626 33113 50 (by decide +kernel)
theorem j8637 (r : Rules) (d : Data r) : r.good 33001 33864 521 564 217 :=
  r.join (g96_99_61_64 r d) (g99_102_58_61 r d) 33001 33864 (by decide +kernel)
theorem j8638 (r : Rules) (d : Data r) : r.good 32889 34045 569 608 220 :=
  r.join (g102_105_57_59 r d) (g105_110_54_57 r d) 32889 34045 (by decide +kernel)
theorem j8639 (r : Rules) (d : Data r) : r.good 33001 33864 521 608 437 :=
  r.join (j8637 r d) (j8638 r d) 33001 33864 (by decide +kernel)
theorem j8640 (r : Rules) (d : Data r) : r.good 33050 33649 643 702 374 :=
  r.join (g115_120_50_52 r d) (g120_125_47_49 r d) 33050 33649 (by decide +kernel)
theorem j8641 (r : Rules) (d : Data r) : r.good 33050 33649 613 702 522 :=
  r.join (g110_115_51_54 r d) (j8640 r d) 33050 33649 (by decide +kernel)
theorem j8642 (r : Rules) (d : Data r) : r.good 33050 33649 521 702 959 :=
  r.join (j8639 r d) (j8641 r d) 33050 33649 (by decide +kernel)
theorem j8643 (r : Rules) (d : Data r) : r.good 32920 33835 743 824 460 :=
  r.join (g130_134_43_45 r d) (g134_142_40_43 r d) 32920 33835 (by decide +kernel)
theorem j8644 (r : Rules) (d : Data r) : r.good 32920 33835 709 824 650 :=
  r.join (g125_130_44_47 r d) (j8643 r d) 32920 33835 (by decide +kernel)
theorem j8645 (r : Rules) (d : Data r) : r.good 32515 33906 827 930 507 :=
  r.join (g142_150_37_40 r d) (g150_157_35_38 r d) 32515 33906 (by decide +kernel)
theorem j8646 (r : Rules) (d : Data r) : r.good 32608 33731 827 1020 904 :=
  r.join (j8645 r d) (g157_170_32_35 r d) 32608 33731 (by decide +kernel)
theorem j8647 (r : Rules) (d : Data r) : r.good 32920 33731 709 1020 1554 :=
  r.join (j8644 r d) (j8646 r d) 32920 33731 (by decide +kernel)
theorem j8648 (r : Rules) (d : Data r) : r.good 32730 33692 1021 1164 765 :=
  r.join (g170_181_30_32 r d) (g181_191_28_30 r d) 32730 33692 (by decide +kernel)
theorem j8649 (r : Rules) (d : Data r) : r.good 32225 33958 1171 1382 1195 :=
  r.join (g191_208_25_28 r d) (g208_220_23_26 r d) 32225 33958 (by decide +kernel)
theorem j8650 (r : Rules) (d : Data r) : r.good 32978 34752 1399 1622 1520 :=
  r.join (g220_238_22_24 r d) (g238_256_20_22 r d) 32978 34752 (by decide +kernel)
theorem j8651 (r : Rules) (d : Data r) : r.good 32978 33958 1171 1622 2715 :=
  r.join (j8649 r d) (j8650 r d) 32978 33958 (by decide +kernel)
theorem j8652 (r : Rules) (d : Data r) : r.good 32978 33692 1021 1622 3480 :=
  r.join (j8648 r d) (j8651 r d) 32978 33692 (by decide +kernel)
theorem j8653 (r : Rules) (d : Data r) : r.good 32978 33692 709 1622 5034 :=
  r.join (j8647 r d) (j8652 r d) 32978 33692 (by decide +kernel)
theorem j8654 (r : Rules) (d : Data r) : r.good 33050 33649 521 1622 5993 :=
  r.join (j8642 r d) (j8653 r d) 33050 33649 (by decide +kernel)
theorem j8655 (r : Rules) (d : Data r) : r.good 32662 34001 1627 2334 3765 :=
  r.join (g256_288_17_20 r d) (g288_344_14_17 r d) 32662 34001 (by decide +kernel)
theorem j8656 (r : Rules) (d : Data r) : r.good 33057 35084 2339 3674 7752 :=
  r.join (g344_428_11_14 r d) (g428_512_9_11 r d) 33057 35084 (by decide +kernel)
theorem j8657 (r : Rules) (d : Data r) : r.good 33057 34001 1627 3674 11517 :=
  r.join (j8655 r d) (j8656 r d) 33057 34001 (by decide +kernel)
theorem j8658 (r : Rules) (d : Data r) : r.good 33057 33649 521 3674 17510 :=
  r.join (j8654 r d) (j8657 r d) 33057 33649 (by decide +kernel)
theorem j8659 (r : Rules) (d : Data r) : r.good 29255 36769 3677 5852 12497 :=
  r.join (g512_640_6_9 r d) (g640_768_5_7 r d) 29255 36769 (by decide +kernel)
theorem j8660 (r : Rules) (d : Data r) : r.good 32668 35141 3677 8168 25570 :=
  r.join (j8659 r d) (g768_1024_4_5 r d) 32668 35141 (by decide +kernel)
theorem j8661 (r : Rules) (d : Data r) : r.good 33057 33649 521 8168 43080 :=
  r.join (j8658 r d) (j8660 r d) 33057 33649 (by decide +kernel)
theorem j8662 (r : Rules) (d : Data r) : r.good 33057 33649 521 17882 98883 :=
  r.join (j8661 r d) (j8632 r d) 33057 33649 (by decide +kernel)
theorem j8663 (r : Rules) (d : Data r) : r.good 33113 56401 28201 33114 28435 :=
  r.join (g3072_3328_1_1 r d) (g3328_3549_1_1 r d) 33113 56401 (by decide +kernel)
theorem j8664 (r : Rules) (d : Data r) : r.good 33113 35781 17891 33114 87728 :=
  r.join (j8390 r d) (j8663 r d) 33113 35781 (by decide +kernel)
theorem j8665 (r : Rules) (d : Data r) : r.good 33113 33649 521 33114 186611 :=
  r.join (j8662 r d) (j8664 r d) 33113 33649 (by decide +kernel)
theorem block215 (r : Rules) (d : Data r) : r.cover 33114 33600 :=
  r.finish (j8665 r d) 33114 33600 50 (by decide +kernel)
theorem j8666 (r : Rules) (d : Data r) : r.good 33459 34342 563 614 293 :=
  r.join (g101_106_57_60 r d) (g106_111_54_57 r d) 33459 34342 (by decide +kernel)
theorem j8667 (r : Rules) (d : Data r) : r.good 33459 34342 541 614 402 :=
  r.join (g98_101_60_63 r d) (j8666 r d) 33459 34342 (by decide +kernel)
theorem j8668 (r : Rules) (d : Data r) : r.good 33323 34290 647 710 375 :=
  r.join (g116_121_49_52 r d) (g121_126_47_50 r d) 33323 34290 (by decide +kernel)
theorem j8669 (r : Rules) (d : Data r) : r.good 33436 34290 617 710 560 :=
  r.join (g111_116_52_55 r d) (j8668 r d) 33436 34290 (by decide +kernel)
theorem j8670 (r : Rules) (d : Data r) : r.good 33459 34290 541 710 962 :=
  r.join (j8667 r d) (j8669 r d) 33459 34290 (by decide +kernel)
theorem j8671 (r : Rules) (d : Data r) : r.good 33169 34545 751 810 268 :=
  r.join (g131_135_43_45 r d) (g135_139_41_44 r d) 33169 34545 (by decide +kernel)
theorem j8672 (r : Rules) (d : Data r) : r.good 33435 34511 719 810 458 :=
  r.join (g126_131_45_47 r d) (j8671 r d) 33435 34511 (by decide +kernel)
theorem j8673 (r : Rules) (d : Data r) : r.good 33559 34359 811 908 505 :=
  r.join (g139_147_39_42 r d) (g147_154_37_39 r d) 33559 34359 (by decide +kernel)
theorem j8674 (r : Rules) (d : Data r) : r.good 33559 34359 811 954 702 :=
  r.join (j8673 r d) (g154_161_35_37 r d) 33559 34359 (by decide +kernel)
theorem j8675 (r : Rules) (d : Data r) : r.good 33559 34359 719 954 1160 :=
  r.join (j8672 r d) (j8674 r d) 33559 34359 (by decide +kernel)
theorem j8676 (r : Rules) (d : Data r) : r.good 33090 34286 967 1104 800 :=
  r.join (g161_173_32_35 r d) (g173_184_30_32 r d) 33090 34286 (by decide +kernel)
theorem j8677 (r : Rules) (d : Data r) : r.good 33399 34378 1109 1328 1271 :=
  r.join (g184_202_27_30 r d) (g202_216_25_27 r d) 33399 34378 (by decide +kernel)
theorem j8678 (r : Rules) (d : Data r) : r.good 32758 34338 1361 1622 1645 :=
  r.join (g216_236_22_25 r d) (g236_256_20_22 r d) 32758 34338 (by decide +kernel)
theorem j8679 (r : Rules) (d : Data r) : r.good 33399 34338 1109 1622 2916 :=
  r.join (j8677 r d) (j8678 r d) 33399 34338 (by decide +kernel)
theorem j8680 (r : Rules) (d : Data r) : r.good 33399 34286 967 1622 3716 :=
  r.join (j8676 r d) (j8679 r d) 33399 34286 (by decide +kernel)
theorem j8681 (r : Rules) (d : Data r) : r.good 33559 34286 719 1622 4876 :=
  r.join (j8675 r d) (j8680 r d) 33559 34286 (by decide +kernel)
theorem j8682 (r : Rules) (d : Data r) : r.good 33559 34286 541 1622 5838 :=
  r.join (j8670 r d) (j8681 r d) 33559 34286 (by decide +kernel)
theorem j8683 (r : Rules) (d : Data r) : r.good 33584 34166 1627 2100 2520 :=
  r.join (g256_288_17_20 r d) (g288_316_16_18 r d) 33584 34166 (by decide +kernel)
theorem j8684 (r : Rules) (d : Data r) : r.good 33584 34166 1627 2474 4708 :=
  r.join (j8683 r d) (g316_365_13_16 r d) 33584 34166 (by decide +kernel)
theorem j8685 (r : Rules) (d : Data r) : r.good 33057 34677 2477 3674 6810 :=
  r.join (g365_439_10_13 r d) (g439_512_9_11 r d) 33057 34677 (by decide +kernel)
theorem j8686 (r : Rules) (d : Data r) : r.good 33584 34166 1627 3674 11518 :=
  r.join (j8684 r d) (j8685 r d) 33584 34166 (by decide +kernel)
theorem j8687 (r : Rules) (d : Data r) : r.good 33584 34166 541 3674 17356 :=
  r.join (j8682 r d) (j8686 r d) 33584 34166 (by decide +kernel)
theorem j8688 (r : Rules) (d : Data r) : r.good 33313 36769 3677 5852 12497 :=
  r.join (g512_640_7_9 r d) (g640_768_5_7 r d) 33313 36769 (by decide +kernel)
theorem j8689 (r : Rules) (d : Data r) : r.good 33313 35141 3677 8168 25570 :=
  r.join (j8688 r d) (g768_1024_4_5 r d) 33313 35141 (by decide +kernel)
theorem j8690 (r : Rules) (d : Data r) : r.good 33584 34166 541 8168 42926 :=
  r.join (j8687 r d) (j8689 r d) 33584 34166 (by decide +kernel)
theorem j8691 (r : Rules) (d : Data r) : r.good 33584 34166 541 17882 98729 :=
  r.join (j8690 r d) (j8632 r d) 33584 34166 (by decide +kernel)
theorem j8692 (r : Rules) (d : Data r) : r.good 33487 56401 28201 33488 30538 :=
  r.join (g3072_3328_1_1 r d) (g3328_3584_1_1 r d) 33487 56401 (by decide +kernel)
theorem j8693 (r : Rules) (d : Data r) : r.good 33601 56401 28201 33602 31379 :=
  r.join (j8692 r d) (g3584_3598_1_1 r d) 33601 56401 (by decide +kernel)
theorem j8694 (r : Rules) (d : Data r) : r.good 33601 35781 17891 33602 90672 :=
  r.join (j8390 r d) (j8693 r d) 33601 35781 (by decide +kernel)
theorem j8695 (r : Rules) (d : Data r) : r.good 33601 34166 541 33602 189401 :=
  r.join (j8691 r d) (j8694 r d) 33601 34166 (by decide +kernel)
theorem block216 (r : Rules) (d : Data r) : r.cover 33601 34088 :=
  r.finish (j8695 r d) 33601 34088 50 (by decide +kernel)
theorem j8696 (r : Rules) (d : Data r) : r.good 34046 34905 563 614 330 :=
  r.join (g101_106_58_61 r d) (g106_111_55_58 r d) 34046 34905 (by decide +kernel)
theorem j8697 (r : Rules) (d : Data r) : r.good 34046 34623 541 614 439 :=
  r.join (g98_101_61_63 r d) (j8696 r d) 34046 34623 (by decide +kernel)
theorem j8698 (r : Rules) (d : Data r) : r.good 34032 34937 647 710 337 :=
  r.join (g116_121_50_53 r d) (g121_126_48_51 r d) 34032 34937 (by decide +kernel)
theorem j8699 (r : Rules) (d : Data r) : r.good 34079 34937 617 710 522 :=
  r.join (g111_116_53_56 r d) (j8698 r d) 34079 34937 (by decide +kernel)
theorem j8700 (r : Rules) (d : Data r) : r.good 34079 34623 541 710 961 :=
  r.join (j8697 r d) (j8699 r d) 34079 34623 (by decide +kernel)
theorem j8701 (r : Rules) (d : Data r) : r.good 33836 35230 719 770 343 :=
  r.join (g126_131_45_48 r d) (g131_135_44_46 r d) 33836 35230 (by decide +kernel)
theorem j8702 (r : Rules) (d : Data r) : r.good 33732 34817 829 938 508 :=
  r.join (g143_151_38_41 r d) (g151_158_36_39 r d) 33732 34817 (by decide +kernel)
theorem j8703 (r : Rules) (d : Data r) : r.good 33907 34784 773 938 778 :=
  r.join (g135_143_41_44 r d) (j8702 r d) 33907 34784 (by decide +kernel)
theorem j8704 (r : Rules) (d : Data r) : r.good 33907 34784 719 938 1121 :=
  r.join (j8701 r d) (j8703 r d) 33907 34784 (by decide +kernel)
theorem j8705 (r : Rules) (d : Data r) : r.good 33959 35053 1031 1172 767 :=
  r.join (g171_182_31_33 r d) (g182_192_29_31 r d) 33959 35053 (by decide +kernel)
theorem j8706 (r : Rules) (d : Data r) : r.good 33959 34816 941 1172 1204 :=
  r.join (g158_171_33_36 r d) (j8705 r d) 33959 34816 (by decide +kernel)
theorem j8707 (r : Rules) (d : Data r) : r.good 34041 34856 1291 1622 1934 :=
  r.join (g208_232_23_26 r d) (g232_256_21_23 r d) 34041 34856 (by decide +kernel)
theorem j8708 (r : Rules) (d : Data r) : r.good 34041 34856 1181 1622 2591 :=
  r.join (g192_208_26_29 r d) (j8707 r d) 34041 34856 (by decide +kernel)
theorem j8709 (r : Rules) (d : Data r) : r.good 34041 34816 941 1622 3795 :=
  r.join (j8706 r d) (j8708 r d) 34041 34816 (by decide +kernel)
theorem j8710 (r : Rules) (d : Data r) : r.good 34041 34784 719 1622 4916 :=
  r.join (j8704 r d) (j8709 r d) 34041 34784 (by decide +kernel)
theorem j8711 (r : Rules) (d : Data r) : r.good 34079 34623 541 1622 5877 :=
  r.join (j8700 r d) (j8710 r d) 34079 34623 (by decide +kernel)
theorem j8712 (r : Rules) (d : Data r) : r.good 33822 35793 1627 2100 2520 :=
  r.join (g256_288_18_21 r d) (g288_316_16_18 r d) 33822 35793 (by decide +kernel)
theorem j8713 (r : Rules) (d : Data r) : r.good 33822 35793 1627 2474 4708 :=
  r.join (j8712 r d) (g316_365_13_16 r d) 33822 35793 (by decide +kernel)
theorem j8714 (r : Rules) (d : Data r) : r.good 33869 34677 2477 3674 6810 :=
  r.join (g365_439_11_13 r d) (g439_512_9_11 r d) 33869 34677 (by decide +kernel)
theorem j8715 (r : Rules) (d : Data r) : r.good 33869 34677 1627 3674 11518 :=
  r.join (j8713 r d) (j8714 r d) 33869 34677 (by decide +kernel)
theorem j8716 (r : Rules) (d : Data r) : r.good 34079 34623 541 3674 17395 :=
  r.join (j8711 r d) (j8715 r d) 34079 34623 (by decide +kernel)
theorem j8717 (r : Rules) (d : Data r) : r.good 34079 34623 541 8168 42965 :=
  r.join (j8716 r d) (j8689 r d) 34079 34623 (by decide +kernel)
theorem j8718 (r : Rules) (d : Data r) : r.good 34079 34623 541 17882 98768 :=
  r.join (j8717 r d) (j8632 r d) 34079 34623 (by decide +kernel)
theorem j8719 (r : Rules) (d : Data r) : r.good 34061 56401 28201 34062 34088 :=
  r.join (j8692 r d) (g3584_3643_1_1 r d) 34061 56401 (by decide +kernel)
theorem j8720 (r : Rules) (d : Data r) : r.good 34061 35781 17891 34062 93381 :=
  r.join (j8390 r d) (j8719 r d) 34061 35781 (by decide +kernel)
theorem j8721 (r : Rules) (d : Data r) : r.good 34079 34623 541 34062 192149 :=
  r.join (j8718 r d) (j8720 r d) 34079 34623 (by decide +kernel)
theorem block217 (r : Rules) (d : Data r) : r.cover 34089 34575 :=
  r.finish (j8721 r d) 34089 34575 50 (by decide +kernel)
theorem j8722 (r : Rules) (d : Data r) : r.good 34534 35164 541 572 109 :=
  r.join (g98_101_62_64 r d) (g101_104_60_62 r d) 34534 35164 (by decide +kernel)
theorem j8723 (r : Rules) (d : Data r) : r.good 34534 35164 541 602 219 :=
  r.join (j8722 r d) (g104_109_57_60 r d) 34534 35164 (by decide +kernel)
theorem j8724 (r : Rules) (d : Data r) : r.good 34550 35254 641 692 337 :=
  r.join (g114_119_52_54 r d) (g119_124_50_53 r d) 34550 35254 (by decide +kernel)
theorem j8725 (r : Rules) (d : Data r) : r.good 34550 35205 607 692 522 :=
  r.join (g109_114_54_57 r d) (j8724 r d) 34550 35205 (by decide +kernel)
theorem j8726 (r : Rules) (d : Data r) : r.good 34550 35164 541 692 741 :=
  r.join (j8723 r d) (j8725 r d) 34550 35164 (by decide +kernel)
theorem j8727 (r : Rules) (d : Data r) : r.good 34065 35471 739 788 305 :=
  r.join (g129_133_45_47 r d) (g133_137_43_46 r d) 34065 35471 (by decide +kernel)
theorem j8728 (r : Rules) (d : Data r) : r.good 34451 35471 701 788 456 :=
  r.join (g124_129_47_50 r d) (j8727 r d) 34451 35471 (by decide +kernel)
theorem j8729 (r : Rules) (d : Data r) : r.good 34437 35479 853 942 470 :=
  r.join (g145_152_39_41 r d) (g152_159_36_39 r d) 34437 35479 (by decide +kernel)
theorem j8730 (r : Rules) (d : Data r) : r.good 34437 35067 797 942 740 :=
  r.join (g137_145_41_43 r d) (j8729 r d) 34437 35067 (by decide +kernel)
theorem j8731 (r : Rules) (d : Data r) : r.good 34451 35067 701 942 1196 :=
  r.join (j8728 r d) (j8730 r d) 34451 35067 (by decide +kernel)
theorem j8732 (r : Rules) (d : Data r) : r.good 34016 35276 997 1130 804 :=
  r.join (g166_178_32_35 r d) (g178_188_30_32 r d) 34016 35276 (by decide +kernel)
theorem j8733 (r : Rules) (d : Data r) : r.good 34016 35276 947 1130 1042 :=
  r.join (g159_166_34_37 r d) (j8732 r d) 34016 35276 (by decide +kernel)
theorem j8734 (r : Rules) (d : Data r) : r.good 34479 35680 1151 1368 1193 :=
  r.join (g188_205_27_30 r d) (g205_218_25_27 r d) 34479 35680 (by decide +kernel)
theorem j8735 (r : Rules) (d : Data r) : r.good 34339 35697 1373 1622 1519 :=
  r.join (g218_237_23_25 r d) (g237_256_21_23 r d) 34339 35697 (by decide +kernel)
theorem j8736 (r : Rules) (d : Data r) : r.good 34479 35680 1151 1622 2712 :=
  r.join (j8734 r d) (j8735 r d) 34479 35680 (by decide +kernel)
theorem j8737 (r : Rules) (d : Data r) : r.good 34479 35276 947 1622 3754 :=
  r.join (j8733 r d) (j8736 r d) 34479 35276 (by decide +kernel)
theorem j8738 (r : Rules) (d : Data r) : r.good 34479 35067 701 1622 4950 :=
  r.join (j8731 r d) (j8737 r d) 34479 35067 (by decide +kernel)
theorem j8739 (r : Rules) (d : Data r) : r.good 34550 35067 541 1622 5691 :=
  r.join (j8726 r d) (j8738 r d) 34550 35067 (by decide +kernel)
theorem j8740 (r : Rules) (d : Data r) : r.good 33869 36995 2477 3674 6810 :=
  r.join (g365_439_11_14 r d) (g439_512_9_11 r d) 33869 36995 (by decide +kernel)
theorem j8741 (r : Rules) (d : Data r) : r.good 33869 35793 1627 3674 11518 :=
  r.join (j8713 r d) (j8740 r d) 33869 35793 (by decide +kernel)
theorem j8742 (r : Rules) (d : Data r) : r.good 34550 35067 541 3674 17209 :=
  r.join (j8739 r d) (j8741 r d) 34550 35067 (by decide +kernel)
theorem j8743 (r : Rules) (d : Data r) : r.good 34550 35067 541 8168 42779 :=
  r.join (j8742 r d) (j8689 r d) 34550 35067 (by decide +kernel)
theorem j8744 (r : Rules) (d : Data r) : r.good 34550 35067 541 17882 98582 :=
  r.join (j8743 r d) (j8632 r d) 34550 35067 (by decide +kernel)
theorem j8745 (r : Rules) (d : Data r) : r.good 34549 56401 28201 34550 36981 :=
  r.join (j8692 r d) (g3584_3691_1_1 r d) 34549 56401 (by decide +kernel)
theorem j8746 (r : Rules) (d : Data r) : r.good 34549 35781 17891 34550 96274 :=
  r.join (j8390 r d) (j8745 r d) 34549 35781 (by decide +kernel)
theorem j8747 (r : Rules) (d : Data r) : r.good 34550 35067 541 34550 194856 :=
  r.join (j8744 r d) (j8746 r d) 34550 35067 (by decide +kernel)
theorem block218 (r : Rules) (d : Data r) : r.cover 34576 35063 :=
  r.finish (j8747 r d) 34576 35063 50 (by decide +kernel)
theorem j8748 (r : Rules) (d : Data r) : r.good 34858 35554 547 602 183 :=
  r.join (g99_104_61_64 r d) (g104_109_58_61 r d) 34858 35554 (by decide +kernel)
theorem j8749 (r : Rules) (d : Data r) : r.good 34927 35693 641 692 337 :=
  r.join (g114_119_53_55 r d) (g119_124_50_53 r d) 34927 35693 (by decide +kernel)
theorem j8750 (r : Rules) (d : Data r) : r.good 34927 35693 607 692 522 :=
  r.join (g109_114_55_58 r d) (j8749 r d) 34927 35693 (by decide +kernel)
theorem j8751 (r : Rules) (d : Data r) : r.good 34927 35554 547 692 705 :=
  r.join (j8748 r d) (j8750 r d) 34927 35554 (by decide +kernel)
theorem j8752 (r : Rules) (d : Data r) : r.good 34822 35766 739 788 305 :=
  r.join (g129_133_46_48 r d) (g133_137_44_46 r d) 34822 35766 (by decide +kernel)
theorem j8753 (r : Rules) (d : Data r) : r.good 34822 35750 701 788 456 :=
  r.join (g124_129_47_50 r d) (j8752 r d) 34822 35750 (by decide +kernel)
theorem j8754 (r : Rules) (d : Data r) : r.good 34817 35825 853 942 431 :=
  r.join (g145_152_39_41 r d) (g152_159_37_40 r d) 34817 35825 (by decide +kernel)
theorem j8755 (r : Rules) (d : Data r) : r.good 34817 35825 797 942 663 :=
  r.join (g137_145_41_44 r d) (j8754 r d) 34817 35825 (by decide +kernel)
theorem j8756 (r : Rules) (d : Data r) : r.good 34822 35750 701 942 1119 :=
  r.join (j8753 r d) (j8755 r d) 34822 35750 (by decide +kernel)
theorem j8757 (r : Rules) (d : Data r) : r.good 35054 35985 947 1098 839 :=
  r.join (g159_172_34_37 r d) (g172_183_31_34 r d) 35054 35985 (by decide +kernel)
theorem j8758 (r : Rules) (d : Data r) : r.good 34857 35609 1103 1292 1022 :=
  r.join (g183_193_29_32 r d) (g193_209_27_29 r d) 34857 35609 (by decide +kernel)
theorem j8759 (r : Rules) (d : Data r) : r.good 34753 36551 1409 1622 1393 :=
  r.join (g221_239_23_25 r d) (g239_256_21_23 r d) 34753 36551 (by decide +kernel)
theorem j8760 (r : Rules) (d : Data r) : r.good 34975 36315 1297 1622 1891 :=
  r.join (g209_221_25_27 r d) (j8759 r d) 34975 36315 (by decide +kernel)
theorem j8761 (r : Rules) (d : Data r) : r.good 34975 35609 1103 1622 2913 :=
  r.join (j8758 r d) (j8760 r d) 34975 35609 (by decide +kernel)
theorem j8762 (r : Rules) (d : Data r) : r.good 35054 35609 947 1622 3752 :=
  r.join (j8757 r d) (j8761 r d) 35054 35609 (by decide +kernel)
theorem j8763 (r : Rules) (d : Data r) : r.good 35054 35609 701 1622 4871 :=
  r.join (j8756 r d) (j8762 r d) 35054 35609 (by decide +kernel)
theorem j8764 (r : Rules) (d : Data r) : r.good 35054 35554 547 1622 5576 :=
  r.join (j8751 r d) (j8763 r d) 35054 35554 (by decide +kernel)
theorem j8765 (r : Rules) (d : Data r) : r.good 34995 35793 1627 2334 3765 :=
  r.join (g256_288_18_21 r d) (g288_344_15_18 r d) 34995 35793 (by decide +kernel)
theorem j8766 (r : Rules) (d : Data r) : r.good 34991 37477 2677 3674 5857 :=
  r.join (g386_449_11_13 r d) (g449_512_9_11 r d) 34991 37477 (by decide +kernel)
theorem j8767 (r : Rules) (d : Data r) : r.good 34991 37423 2339 3674 7706 :=
  r.join (g344_386_13_15 r d) (j8766 r d) 34991 37423 (by decide +kernel)
theorem j8768 (r : Rules) (d : Data r) : r.good 34995 35793 1627 3674 11471 :=
  r.join (j8765 r d) (j8767 r d) 34995 35793 (by decide +kernel)
theorem j8769 (r : Rules) (d : Data r) : r.good 35054 35554 547 3674 17047 :=
  r.join (j8764 r d) (j8768 r d) 35054 35554 (by decide +kernel)
theorem j8770 (r : Rules) (d : Data r) : r.good 33313 36769 3677 8168 25570 :=
  r.join (j8688 r d) (g768_1024_4_6 r d) 33313 36769 (by decide +kernel)
theorem j8771 (r : Rules) (d : Data r) : r.good 35054 35554 547 8168 42617 :=
  r.join (j8769 r d) (j8770 r d) 35054 35554 (by decide +kernel)
theorem j8772 (r : Rules) (d : Data r) : r.good 35054 35554 547 17882 98420 :=
  r.join (j8771 r d) (j8632 r d) 35054 35554 (by decide +kernel)
theorem j8773 (r : Rules) (d : Data r) : r.good 35059 56401 28201 35060 39696 :=
  r.join (j8692 r d) (g3584_3736_1_1 r d) 35059 56401 (by decide +kernel)
theorem j8774 (r : Rules) (d : Data r) : r.good 35059 35781 17891 35060 98989 :=
  r.join (j8390 r d) (j8773 r d) 35059 35781 (by decide +kernel)
theorem j8775 (r : Rules) (d : Data r) : r.good 35059 35554 547 35060 197409 :=
  r.join (j8772 r d) (j8774 r d) 35059 35554 (by decide +kernel)
theorem block219 (r : Rules) (d : Data r) : r.cover 35064 35550 :=
  r.finish (j8775 r d) 35064 35550 50 (by decide +kernel)
theorem j8776 (r : Rules) (d : Data r) : r.good 35206 36204 557 608 220 :=
  r.join (g100_105_61_64 r d) (g105_110_58_61 r d) 35206 36204 (by decide +kernel)
theorem j8777 (r : Rules) (d : Data r) : r.good 35050 36341 643 702 337 :=
  r.join (g115_120_53_56 r d) (g120_125_50_53 r d) 35050 36341 (by decide +kernel)
theorem j8778 (r : Rules) (d : Data r) : r.good 35255 36166 613 702 522 :=
  r.join (g110_115_55_58 r d) (j8777 r d) 35255 36166 (by decide +kernel)
theorem j8779 (r : Rules) (d : Data r) : r.good 35255 36166 557 702 742 :=
  r.join (j8776 r d) (j8778 r d) 35255 36166 (by decide +kernel)
theorem j8780 (r : Rules) (d : Data r) : r.good 35389 36142 743 824 421 :=
  r.join (g130_134_46_48 r d) (g134_142_43_46 r d) 35389 36142 (by decide +kernel)
end PiIntegral.Bulk

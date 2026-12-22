module

public import classify.finite.GeneratedGcd0
public import classify.finite.GeneratedGcd1
public import classify.finite.GeneratedGcd2
public import classify.finite.GeneratedGcd3
public import classify.finite.GeneratedGcd4
public import classify.finite.GeneratedGcd5
public import classify.finite.GeneratedGcd6
public import classify.finite.GeneratedGcd7
public import classify.finite.GeneratedGcd8
public import classify.finite.GeneratedGcd9
public import classify.finite.GeneratedGcd10
public import classify.finite.GeneratedGcd11
public import classify.finite.GeneratedGcd12
public import classify.finite.GeneratedGcd13
public import classify.finite.GeneratedGcd14
public import classify.finite.GeneratedGcd15
public import classify.finite.GeneratedGcd16
public import classify.finite.GeneratedGcd17
public import classify.finite.GeneratedGcd18
public import classify.finite.GeneratedGcd19
public import classify.finite.GeneratedGcd20
public import classify.finite.GeneratedGcd21
public import classify.finite.GeneratedGcd22
public import classify.finite.GeneratedGcd23
public import classify.finite.GeneratedGcd24
public import classify.finite.GeneratedGcd25
public import classify.finite.GeneratedGcd26

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j1 (r : Rules) (d : Data r) : r.good 6283 6362 101 104 26 :=
  r.join (g24_25_62_62 r d) (g25_26_61_61 r d) 6283 6362 (by decide +kernel)
theorem j2 (r : Rules) (d : Data r) : r.good 6213 6321 107 110 27 :=
  r.join (g26_27_58_59 r d) (g27_28_57_57 r d) 6213 6321 (by decide +kernel)
theorem j3 (r : Rules) (d : Data r) : r.good 6283 6321 101 110 53 :=
  r.join (j1 r d) (j2 r d) 6283 6321 (by decide +kernel)
theorem j4 (r : Rules) (d : Data r) : r.good 6223 6327 113 128 0 :=
  r.join (g28_29_55_55 r d) (g29_30_49_49 r d) 6223 6327 (by decide +kernel)
theorem j5 (r : Rules) (d : Data r) : r.good 6288 6418 131 138 28 :=
  r.join (g30_31_48_48 r d) (g31_32_45_46 r d) 6288 6418 (by decide +kernel)
theorem j6 (r : Rules) (d : Data r) : r.good 6288 6327 113 138 28 :=
  r.join (j4 r d) (j5 r d) 6288 6327 (by decide +kernel)
theorem j7 (r : Rules) (d : Data r) : r.good 6288 6321 101 138 81 :=
  r.join (j3 r d) (j6 r d) 6288 6321 (by decide +kernel)
theorem j8 (r : Rules) (d : Data r) : r.good 6258 6393 139 150 56 :=
  r.join (g32_33_45_45 r d) (g33_34_42_42 r d) 6258 6393 (by decide +kernel)
theorem j9 (r : Rules) (d : Data r) : r.good 6280 6341 151 158 57 :=
  r.join (g34_35_41_41 r d) (g35_36_40_40 r d) 6280 6341 (by decide +kernel)
theorem j10 (r : Rules) (d : Data r) : r.good 6280 6341 139 158 113 :=
  r.join (j8 r d) (j9 r d) 6280 6341 (by decide +kernel)
theorem j11 (r : Rules) (d : Data r) : r.good 6194 6345 163 168 0 :=
  r.join (g36_37_38_38 r d) (g37_38_37_37 r d) 6194 6345 (by decide +kernel)
theorem j12 (r : Rules) (d : Data r) : r.good 6265 6400 173 180 58 :=
  r.join (g38_39_36_36 r d) (g39_40_35_35 r d) 6265 6400 (by decide +kernel)
theorem j13 (r : Rules) (d : Data r) : r.good 6265 6345 163 180 58 :=
  r.join (j11 r d) (j12 r d) 6265 6345 (by decide +kernel)
theorem j14 (r : Rules) (d : Data r) : r.good 6280 6341 139 180 171 :=
  r.join (j10 r d) (j13 r d) 6280 6341 (by decide +kernel)
theorem j15 (r : Rules) (d : Data r) : r.good 6154 6334 181 192 59 :=
  r.join (g40_41_34_34 r d) (g41_42_32_33 r d) 6154 6334 (by decide +kernel)
theorem j16 (r : Rules) (d : Data r) : r.good 6176 6368 193 198 60 :=
  r.join (g42_43_32_32 r d) (g43_44_31_32 r d) 6176 6368 (by decide +kernel)
theorem j17 (r : Rules) (d : Data r) : r.good 6176 6334 181 198 119 :=
  r.join (j15 r d) (j16 r d) 6176 6334 (by decide +kernel)
theorem j18 (r : Rules) (d : Data r) : r.good 6169 6329 199 212 60 :=
  r.join (g44_45_31_31 r d) (g45_46_29_29 r d) 6169 6329 (by decide +kernel)
theorem j19 (r : Rules) (d : Data r) : r.good 6244 6329 199 224 91 :=
  r.join (j18 r d) (g46_47_28_28 r d) 6244 6329 (by decide +kernel)
theorem j20 (r : Rules) (d : Data r) : r.good 6244 6329 181 224 210 :=
  r.join (j17 r d) (j19 r d) 6244 6329 (by decide +kernel)
theorem j21 (r : Rules) (d : Data r) : r.good 6280 6329 139 224 381 :=
  r.join (j14 r d) (j20 r d) 6280 6329 (by decide +kernel)
theorem j22 (r : Rules) (d : Data r) : r.good 6291 6452 233 242 62 :=
  r.join (g49_50_27_27 r d) (g50_52_26_26 r d) 6291 6452 (by decide +kernel)
theorem j23 (r : Rules) (d : Data r) : r.good 6291 6355 227 242 124 :=
  r.join (g47_49_27_27 r d) (j22 r d) 6291 6355 (by decide +kernel)
theorem j24 (r : Rules) (d : Data r) : r.good 6275 6424 251 258 63 :=
  r.join (g52_53_25_25 r d) (g53_54_24_24 r d) 6275 6424 (by decide +kernel)
theorem j25 (r : Rules) (d : Data r) : r.good 6275 6424 251 264 63 :=
  r.join (j24 r d) (g54_55_23_24 r d) 6275 6424 (by decide +kernel)
theorem j26 (r : Rules) (d : Data r) : r.good 6291 6355 227 264 187 :=
  r.join (j23 r d) (j25 r d) 6291 6355 (by decide +kernel)
theorem j27 (r : Rules) (d : Data r) : r.good 6226 6370 277 284 96 :=
  r.join (g57_59_22_22 r d) (g59_60_22_22 r d) 6226 6370 (by decide +kernel)
theorem j28 (r : Rules) (d : Data r) : r.good 6233 6370 269 284 160 :=
  r.join (g55_57_23_23 r d) (j27 r d) 6233 6370 (by decide +kernel)
theorem j29 (r : Rules) (d : Data r) : r.good 6260 6446 307 314 99 :=
  r.join (g61_63_20_20 r d) (g63_64_20_20 r d) 6260 6446 (by decide +kernel)
theorem j30 (r : Rules) (d : Data r) : r.good 6260 6445 293 314 131 :=
  r.join (g60_61_21_21 r d) (j29 r d) 6260 6445 (by decide +kernel)
theorem j31 (r : Rules) (d : Data r) : r.good 6260 6370 269 314 291 :=
  r.join (j28 r d) (j30 r d) 6260 6370 (by decide +kernel)
theorem j32 (r : Rules) (d : Data r) : r.good 6291 6355 227 314 478 :=
  r.join (j26 r d) (j31 r d) 6291 6355 (by decide +kernel)
theorem j33 (r : Rules) (d : Data r) : r.good 6291 6329 139 314 859 :=
  r.join (j21 r d) (j32 r d) 6291 6329 (by decide +kernel)
theorem j34 (r : Rules) (d : Data r) : r.good 6291 6321 101 314 940 :=
  r.join (j7 r d) (j33 r d) 6291 6321 (by decide +kernel)
theorem j35 (r : Rules) (d : Data r) : r.good 6282 6353 337 368 202 :=
  r.join (g66_69_18_18 r d) (g69_72_17_17 r d) 6282 6353 (by decide +kernel)
theorem j36 (r : Rules) (d : Data r) : r.good 6289 6339 317 368 268 :=
  r.join (g64_66_19_19 r d) (j35 r d) 6289 6339 (by decide +kernel)
theorem j37 (r : Rules) (d : Data r) : r.good 6224 6340 373 390 136 :=
  r.join (g72_75_16_16 r d) (g75_76_16_16 r d) 6224 6340 (by decide +kernel)
theorem j38 (r : Rules) (d : Data r) : r.good 6285 6351 397 420 103 :=
  r.join (g76_79_15_15 r d) (g79_80_15_15 r d) 6285 6351 (by decide +kernel)
theorem j39 (r : Rules) (d : Data r) : r.good 6285 6340 373 420 239 :=
  r.join (j37 r d) (j38 r d) 6285 6340 (by decide +kernel)
theorem j40 (r : Rules) (d : Data r) : r.good 6289 6339 317 420 507 :=
  r.join (j36 r d) (j39 r d) 6289 6339 (by decide +kernel)
theorem j41 (r : Rules) (d : Data r) : r.good 6146 6464 421 440 139 :=
  r.join (g80_81_14_15 r d) (g81_84_14_14 r d) 6146 6464 (by decide +kernel)
theorem j42 (r : Rules) (d : Data r) : r.good 6286 6464 421 450 209 :=
  r.join (j41 r d) (g84_86_14_14 r d) 6286 6464 (by decide +kernel)
theorem j43 (r : Rules) (d : Data r) : r.good 6227 6397 457 480 141 :=
  r.join (g86_89_13_13 r d) (g89_91_13_13 r d) 6227 6397 (by decide +kernel)
theorem j44 (r : Rules) (d : Data r) : r.good 6286 6397 421 480 350 :=
  r.join (j42 r d) (j43 r d) 6286 6397 (by decide +kernel)
theorem j45 (r : Rules) (d : Data r) : r.good 6289 6339 317 480 857 :=
  r.join (j40 r d) (j44 r d) 6289 6339 (by decide +kernel)
theorem j46 (r : Rules) (d : Data r) : r.good 6276 6330 487 524 251 :=
  r.join (g91_97_12_12 r d) (g97_98_12_12 r d) 6276 6330 (by decide +kernel)
theorem j47 (r : Rules) (d : Data r) : r.good 6281 6491 541 572 218 :=
  r.join (g98_103_11_11 r d) (g103_104_11_11 r d) 6281 6491 (by decide +kernel)
theorem j48 (r : Rules) (d : Data r) : r.good 6281 6346 541 602 402 :=
  r.join (j47 r d) (g104_109_10_10 r d) 6281 6346 (by decide +kernel)
theorem j49 (r : Rules) (d : Data r) : r.good 6281 6330 487 602 653 :=
  r.join (j46 r d) (j48 r d) 6281 6330 (by decide +kernel)
theorem j50 (r : Rules) (d : Data r) : r.good 6190 6808 619 632 74 :=
  r.join (g112_113_10_10 r d) (g113_114_9_10 r d) 6190 6808 (by decide +kernel)
theorem j51 (r : Rules) (d : Data r) : r.good 6219 6909 691 702 74 :=
  r.join (g123_124_9_9 r d) (g124_125_8_9 r d) 6219 6909 (by decide +kernel)
theorem j52 (r : Rules) (d : Data r) : r.good 6219 6409 641 702 411 :=
  r.join (g114_123_9_9 r d) (j51 r d) 6219 6409 (by decide +kernel)
theorem j53 (r : Rules) (d : Data r) : r.good 6219 6409 619 702 485 :=
  r.join (j50 r d) (j52 r d) 6219 6409 (by decide +kernel)
theorem j54 (r : Rules) (d : Data r) : r.good 6219 6409 607 702 596 :=
  r.join (g109_112_10_10 r d) (j53 r d) 6219 6409 (by decide +kernel)
theorem j55 (r : Rules) (d : Data r) : r.good 6281 6330 487 702 1249 :=
  r.join (j49 r d) (j54 r d) 6281 6330 (by decide +kernel)
theorem j56 (r : Rules) (d : Data r) : r.good 6289 6330 317 702 2106 :=
  r.join (j45 r d) (j55 r d) 6289 6330 (by decide +kernel)
theorem j57 (r : Rules) (d : Data r) : r.good 6291 6321 101 702 3046 :=
  r.join (j34 r d) (j56 r d) 6291 6321 (by decide +kernel)
theorem j58 (r : Rules) (d : Data r) : r.good 6296 6920 769 788 114 :=
  r.join (g134_136_8_8 r d) (g136_137_8_8 r d) 6296 6920 (by decide +kernel)
theorem j59 (r : Rules) (d : Data r) : r.good 6296 6380 709 788 456 :=
  r.join (g125_134_8_8 r d) (j58 r d) 6296 6380 (by decide +kernel)
theorem j60 (r : Rules) (d : Data r) : r.good 6209 6375 797 888 622 :=
  r.join (g137_152_7_7 r d) (g152_153_7_7 r d) 6209 6375 (by decide +kernel)
theorem j61 (r : Rules) (d : Data r) : r.good 6186 6348 907 1032 753 :=
  r.join (g153_166_6_6 r d) (g166_172_6_6 r d) 6186 6348 (by decide +kernel)
theorem j62 (r : Rules) (d : Data r) : r.good 6209 6348 797 1032 1375 :=
  r.join (j60 r d) (j61 r d) 6209 6348 (by decide +kernel)
theorem j63 (r : Rules) (d : Data r) : r.good 6296 6348 709 1032 1831 :=
  r.join (j59 r d) (j62 r d) 6296 6348 (by decide +kernel)
theorem j64 (r : Rules) (d : Data r) : r.good 6294 7230 1033 1052 160 :=
  r.join (g172_175_6_6 r d) (g175_176_5_6 r d) 6294 7230 (by decide +kernel)
theorem j65 (r : Rules) (d : Data r) : r.good 6295 6384 1213 1454 1410 :=
  r.join (g196_204_5_5 r d) (g204_230_4_4 r d) 6295 6384 (by decide +kernel)
theorem j66 (r : Rules) (d : Data r) : r.good 6295 6365 1061 1454 2220 :=
  r.join (g176_196_5_5 r d) (j65 r d) 6295 6365 (by decide +kernel)
theorem j67 (r : Rules) (d : Data r) : r.good 6284 6315 1553 1622 552 :=
  r.join (g243_247_4_4 r d) (g247_256_3_3 r d) 6284 6315 (by decide +kernel)
theorem j68 (r : Rules) (d : Data r) : r.good 6284 6315 1459 1622 1100 :=
  r.join (g230_243_4_4 r d) (j67 r d) 6284 6315 (by decide +kernel)
theorem j69 (r : Rules) (d : Data r) : r.good 6295 6315 1061 1622 3320 :=
  r.join (j66 r d) (j68 r d) 6295 6315 (by decide +kernel)
theorem j70 (r : Rules) (d : Data r) : r.good 6295 6315 1033 1622 3480 :=
  r.join (j64 r d) (j69 r d) 6295 6315 (by decide +kernel)
theorem j71 (r : Rules) (d : Data r) : r.good 6296 6315 709 1622 5311 :=
  r.join (j63 r d) (j70 r d) 6296 6315 (by decide +kernel)
theorem j72 (r : Rules) (d : Data r) : r.good 6296 6315 101 1622 8357 :=
  r.join (j57 r d) (j71 r d) 6296 6315 (by decide +kernel)
theorem j73 (r : Rules) (d : Data r) : r.good 6297 6507 1627 2100 2608 :=
  r.join (g256_288_3_3 r d) (g288_316_3_3 r d) 6297 6507 (by decide +kernel)
theorem j74 (r : Rules) (d : Data r) : r.good 6158 6332 2111 3080 5573 :=
  r.join (g316_414_2_2 r d) (g414_439_2_2 r d) 6158 6332 (by decide +kernel)
theorem j75 (r : Rules) (d : Data r) : r.good 6274 9248 3083 3138 277 :=
  r.join (g439_444_2_2 r d) (g444_445_2_2 r d) 6274 9248 (by decide +kernel)
theorem j76 (r : Rules) (d : Data r) : r.good 6274 6325 3083 3674 3422 :=
  r.join (j75 r d) (g445_512_1_1 r d) 6274 6325 (by decide +kernel)
theorem j77 (r : Rules) (d : Data r) : r.good 6274 6325 2111 3674 8995 :=
  r.join (j74 r d) (j76 r d) 6274 6325 (by decide +kernel)
theorem j78 (r : Rules) (d : Data r) : r.good 6297 6325 1627 3674 11603 :=
  r.join (j73 r d) (j77 r d) 6297 6325 (by decide +kernel)
theorem j79 (r : Rules) (d : Data r) : r.good 6297 6315 101 3674 19960 :=
  r.join (j72 r d) (j78 r d) 6297 6315 (by decide +kernel)
theorem j80 (r : Rules) (d : Data r) : r.good 6299 7353 3677 6300 15012 :=
  r.join (g512_768_1_1 r d) (g768_818_1_1 r d) 6299 7353 (by decide +kernel)
theorem j81 (r : Rules) (d : Data r) : r.good 6299 6315 101 6300 34972 :=
  r.join (j79 r d) (j80 r d) 6299 6315 (by decide +kernel)
theorem block0 (r : Rules) (d : Data r) : r.cover 6300 6315 :=
  r.finish (j81 r d) 6300 6315 42 (by decide +kernel)
theorem j82 (r : Rules) (d : Data r) : r.good 6313 6419 107 110 27 :=
  r.join (g26_27_59_59 r d) (g27_28_57_58 r d) 6313 6419 (by decide +kernel)
theorem j83 (r : Rules) (d : Data r) : r.good 6313 6362 101 110 53 :=
  r.join (j1 r d) (j82 r d) 6313 6362 (by decide +kernel)
theorem j84 (r : Rules) (d : Data r) : r.good 6223 6349 113 128 0 :=
  r.join (g28_29_55_56 r d) (g29_30_49_49 r d) 6223 6349 (by decide +kernel)
theorem j85 (r : Rules) (d : Data r) : r.good 6302 6418 131 138 28 :=
  r.join (g30_31_48_48 r d) (g31_32_46_46 r d) 6302 6418 (by decide +kernel)
theorem j86 (r : Rules) (d : Data r) : r.good 6302 6349 113 138 28 :=
  r.join (j84 r d) (j85 r d) 6302 6349 (by decide +kernel)
theorem j87 (r : Rules) (d : Data r) : r.good 6313 6349 101 138 81 :=
  r.join (j83 r d) (j86 r d) 6313 6349 (by decide +kernel)
theorem j88 (r : Rules) (d : Data r) : r.good 6303 6334 181 192 59 :=
  r.join (g40_41_34_34 r d) (g41_42_33_33 r d) 6303 6334 (by decide +kernel)
theorem j89 (r : Rules) (d : Data r) : r.good 6304 6334 181 198 119 :=
  r.join (j88 r d) (g42_44_32_32 r d) 6304 6334 (by decide +kernel)
theorem j90 (r : Rules) (d : Data r) : r.good 6169 6367 199 212 60 :=
  r.join (g44_45_31_31 r d) (g45_46_29_30 r d) 6169 6367 (by decide +kernel)
theorem j91 (r : Rules) (d : Data r) : r.good 6244 6367 199 224 91 :=
  r.join (j90 r d) (g46_47_28_28 r d) 6244 6367 (by decide +kernel)
theorem j92 (r : Rules) (d : Data r) : r.good 6304 6334 181 224 210 :=
  r.join (j89 r d) (j91 r d) 6304 6334 (by decide +kernel)
theorem j93 (r : Rules) (d : Data r) : r.good 6304 6334 139 224 381 :=
  r.join (j14 r d) (j92 r d) 6304 6334 (by decide +kernel)
theorem j94 (r : Rules) (d : Data r) : r.good 6291 6355 227 234 93 :=
  r.join (g47_49_27_27 r d) (g49_50_27_27 r d) 6291 6355 (by decide +kernel)
theorem j95 (r : Rules) (d : Data r) : r.good 6312 6424 251 264 63 :=
  r.join (g52_53_25_25 r d) (g53_55_24_24 r d) 6312 6424 (by decide +kernel)
theorem j96 (r : Rules) (d : Data r) : r.good 6312 6424 239 264 94 :=
  r.join (g50_52_26_26 r d) (j95 r d) 6312 6424 (by decide +kernel)
theorem j97 (r : Rules) (d : Data r) : r.good 6312 6355 227 264 187 :=
  r.join (j94 r d) (j96 r d) 6312 6355 (by decide +kernel)
theorem j98 (r : Rules) (d : Data r) : r.good 6312 6355 227 314 478 :=
  r.join (j97 r d) (j31 r d) 6312 6355 (by decide +kernel)
theorem j99 (r : Rules) (d : Data r) : r.good 6312 6334 139 314 859 :=
  r.join (j93 r d) (j98 r d) 6312 6334 (by decide +kernel)
theorem j100 (r : Rules) (d : Data r) : r.good 6313 6334 101 314 940 :=
  r.join (j87 r d) (j99 r d) 6313 6334 (by decide +kernel)
theorem j101 (r : Rules) (d : Data r) : r.good 6224 6340 373 410 205 :=
  r.join (j37 r d) (g76_79_15_15 r d) 6224 6340 (by decide +kernel)
theorem j102 (r : Rules) (d : Data r) : r.good 6289 6339 317 410 473 :=
  r.join (j36 r d) (j101 r d) 6289 6339 (by decide +kernel)
theorem j103 (r : Rules) (d : Data r) : r.good 6315 6464 419 440 174 :=
  r.join (g79_81_15_15 r d) (g81_84_14_14 r d) 6315 6464 (by decide +kernel)
theorem j104 (r : Rules) (d : Data r) : r.good 6286 6397 443 480 211 :=
  r.join (g84_86_14_14 r d) (j43 r d) 6286 6397 (by decide +kernel)
theorem j105 (r : Rules) (d : Data r) : r.good 6315 6397 419 480 385 :=
  r.join (j103 r d) (j104 r d) 6315 6397 (by decide +kernel)
theorem j106 (r : Rules) (d : Data r) : r.good 6315 6339 317 480 858 :=
  r.join (j102 r d) (j105 r d) 6315 6339 (by decide +kernel)
theorem j107 (r : Rules) (d : Data r) : r.good 6276 6491 523 570 218 :=
  r.join (g97_98_12_12 r d) (g98_103_11_11 r d) 6276 6491 (by decide +kernel)
theorem j108 (r : Rules) (d : Data r) : r.good 6276 6330 487 570 433 :=
  r.join (g91_97_12_12 r d) (j107 r d) 6276 6330 (by decide +kernel)
theorem j109 (r : Rules) (d : Data r) : r.good 6309 6409 641 702 412 :=
  r.join (g114_123_9_9 r d) (g123_125_9_9 r d) 6309 6409 (by decide +kernel)
theorem j110 (r : Rules) (d : Data r) : r.good 6310 6346 577 702 781 :=
  r.join (g104_114_10_10 r d) (j109 r d) 6310 6346 (by decide +kernel)
theorem j111 (r : Rules) (d : Data r) : r.good 6310 6346 571 702 817 :=
  r.join (g103_104_11_11 r d) (j110 r d) 6310 6346 (by decide +kernel)
theorem j112 (r : Rules) (d : Data r) : r.good 6310 6330 487 702 1250 :=
  r.join (j108 r d) (j111 r d) 6310 6330 (by decide +kernel)
theorem j113 (r : Rules) (d : Data r) : r.good 6315 6330 317 702 2108 :=
  r.join (j106 r d) (j112 r d) 6315 6330 (by decide +kernel)
theorem j114 (r : Rules) (d : Data r) : r.good 6315 6330 101 702 3048 :=
  r.join (j100 r d) (j113 r d) 6315 6330 (by decide +kernel)
theorem j115 (r : Rules) (d : Data r) : r.good 6184 6380 709 774 418 :=
  r.join (g125_134_8_8 r d) (g134_136_8_8 r d) 6184 6380 (by decide +kernel)
theorem j116 (r : Rules) (d : Data r) : r.good 6296 6375 787 884 621 :=
  r.join (g136_137_8_8 r d) (g137_152_7_7 r d) 6296 6375 (by decide +kernel)
theorem j117 (r : Rules) (d : Data r) : r.good 6296 6375 709 884 1039 :=
  r.join (j115 r d) (j116 r d) 6296 6375 (by decide +kernel)
theorem j118 (r : Rules) (d : Data r) : r.good 6294 6978 997 1050 359 :=
  r.join (g166_172_6_6 r d) (g172_175_6_6 r d) 6294 6978 (by decide +kernel)
theorem j119 (r : Rules) (d : Data r) : r.good 6294 6348 907 1050 873 :=
  r.join (g153_166_6_6 r d) (j118 r d) 6294 6348 (by decide +kernel)
theorem j120 (r : Rules) (d : Data r) : r.good 6294 6348 887 1050 912 :=
  r.join (g152_153_7_7 r d) (j119 r d) 6294 6348 (by decide +kernel)
theorem j121 (r : Rules) (d : Data r) : r.good 6296 6348 709 1050 1951 :=
  r.join (j117 r d) (j120 r d) 6296 6348 (by decide +kernel)
theorem j122 (r : Rules) (d : Data r) : r.good 6284 7294 1459 1572 717 :=
  r.join (g230_243_4_4 r d) (g243_247_4_4 r d) 6284 7294 (by decide +kernel)
theorem j123 (r : Rules) (d : Data r) : r.good 6316 6331 1579 1622 382 :=
  r.join (g247_248_4_4 r d) (g248_256_3_3 r d) 6316 6331 (by decide +kernel)
theorem j124 (r : Rules) (d : Data r) : r.good 6316 6331 1459 1622 1099 :=
  r.join (j122 r d) (j123 r d) 6316 6331 (by decide +kernel)
theorem j125 (r : Rules) (d : Data r) : r.good 6316 6331 1061 1622 3319 :=
  r.join (j66 r d) (j124 r d) 6316 6331 (by decide +kernel)
theorem j126 (r : Rules) (d : Data r) : r.good 6316 6331 1051 1622 3359 :=
  r.join (g175_176_6_6 r d) (j125 r d) 6316 6331 (by decide +kernel)
theorem j127 (r : Rules) (d : Data r) : r.good 6316 6331 709 1622 5310 :=
  r.join (j121 r d) (j126 r d) 6316 6331 (by decide +kernel)
theorem j128 (r : Rules) (d : Data r) : r.good 6316 6330 101 1622 8358 :=
  r.join (j114 r d) (j127 r d) 6316 6330 (by decide +kernel)
theorem j129 (r : Rules) (d : Data r) : r.good 6242 8582 2861 3122 1384 :=
  r.join (g414_439_2_2 r d) (g439_444_2_2 r d) 6242 8582 (by decide +kernel)
theorem j130 (r : Rules) (d : Data r) : r.good 6242 6332 2111 3122 5804 :=
  r.join (g316_414_2_2 r d) (j129 r d) 6242 6332 (by decide +kernel)
theorem j131 (r : Rules) (d : Data r) : r.good 6274 9410 3137 3164 92 :=
  r.join (g444_445_2_2 r d) (g445_446_1_2 r d) 6274 9410 (by decide +kernel)
theorem j132 (r : Rules) (d : Data r) : r.good 6274 6333 3137 3674 3191 :=
  r.join (j131 r d) (g446_512_1_1 r d) 6274 6333 (by decide +kernel)
theorem j133 (r : Rules) (d : Data r) : r.good 6274 6332 2111 3674 8995 :=
  r.join (j130 r d) (j132 r d) 6274 6332 (by decide +kernel)
theorem j134 (r : Rules) (d : Data r) : r.good 6297 6332 1627 3674 11603 :=
  r.join (j73 r d) (j133 r d) 6297 6332 (by decide +kernel)
theorem j135 (r : Rules) (d : Data r) : r.good 6316 6330 101 3674 19961 :=
  r.join (j128 r d) (j134 r d) 6316 6330 (by decide +kernel)
theorem j136 (r : Rules) (d : Data r) : r.good 6311 7353 3677 6312 15113 :=
  r.join (g512_768_1_1 r d) (g768_820_1_1 r d) 6311 7353 (by decide +kernel)
theorem j137 (r : Rules) (d : Data r) : r.good 6316 6330 101 6312 35074 :=
  r.join (j135 r d) (j136 r d) 6316 6330 (by decide +kernel)
theorem block1 (r : Rules) (d : Data r) : r.cover 6316 6330 :=
  r.finish (j137 r d) 6316 6330 42 (by decide +kernel)
theorem j138 (r : Rules) (d : Data r) : r.good 6322 6419 107 110 27 :=
  r.join (g26_27_59_59 r d) (g27_28_58_58 r d) 6322 6419 (by decide +kernel)
theorem j139 (r : Rules) (d : Data r) : r.good 6322 6362 101 110 53 :=
  r.join (j1 r d) (j138 r d) 6322 6362 (by decide +kernel)
theorem j140 (r : Rules) (d : Data r) : r.good 6328 6440 113 128 27 :=
  r.join (g28_29_56_56 r d) (g29_30_49_50 r d) 6328 6440 (by decide +kernel)
theorem j141 (r : Rules) (d : Data r) : r.good 6328 6418 113 138 55 :=
  r.join (j140 r d) (j85 r d) 6328 6418 (by decide +kernel)
theorem j142 (r : Rules) (d : Data r) : r.good 6328 6362 101 138 108 :=
  r.join (j139 r d) (j141 r d) 6328 6362 (by decide +kernel)
theorem j143 (r : Rules) (d : Data r) : r.good 6280 6436 151 158 57 :=
  r.join (g34_35_41_42 r d) (g35_36_40_40 r d) 6280 6436 (by decide +kernel)
theorem j144 (r : Rules) (d : Data r) : r.good 6280 6393 139 158 113 :=
  r.join (j8 r d) (j143 r d) 6280 6393 (by decide +kernel)
theorem j145 (r : Rules) (d : Data r) : r.good 6194 6512 163 168 0 :=
  r.join (g36_37_38_39 r d) (g37_38_37_38 r d) 6194 6512 (by decide +kernel)
theorem j146 (r : Rules) (d : Data r) : r.good 6265 6400 163 180 58 :=
  r.join (j145 r d) (j12 r d) 6265 6400 (by decide +kernel)
theorem j147 (r : Rules) (d : Data r) : r.good 6280 6393 139 180 171 :=
  r.join (j144 r d) (j146 r d) 6280 6393 (by decide +kernel)
theorem j148 (r : Rules) (d : Data r) : r.good 6303 6493 181 192 59 :=
  r.join (g40_41_34_35 r d) (g41_42_33_33 r d) 6303 6493 (by decide +kernel)
theorem j149 (r : Rules) (d : Data r) : r.good 6304 6368 181 198 119 :=
  r.join (j148 r d) (g42_44_32_32 r d) 6304 6368 (by decide +kernel)
theorem j150 (r : Rules) (d : Data r) : r.good 6330 6367 199 212 60 :=
  r.join (g44_45_31_31 r d) (g45_46_30_30 r d) 6330 6367 (by decide +kernel)
theorem j151 (r : Rules) (d : Data r) : r.good 6244 6466 223 228 62 :=
  r.join (g46_47_28_28 r d) (g47_48_27_28 r d) 6244 6466 (by decide +kernel)
theorem j152 (r : Rules) (d : Data r) : r.good 6330 6367 199 228 122 :=
  r.join (j150 r d) (j151 r d) 6330 6367 (by decide +kernel)
theorem j153 (r : Rules) (d : Data r) : r.good 6330 6367 181 228 241 :=
  r.join (j149 r d) (j152 r d) 6330 6367 (by decide +kernel)
theorem j154 (r : Rules) (d : Data r) : r.good 6330 6367 139 228 412 :=
  r.join (j147 r d) (j153 r d) 6330 6367 (by decide +kernel)
theorem j155 (r : Rules) (d : Data r) : r.good 6291 6411 229 242 93 :=
  r.join (g48_50_27_27 r d) (g50_52_26_26 r d) 6291 6411 (by decide +kernel)
theorem j156 (r : Rules) (d : Data r) : r.good 6312 6411 229 264 156 :=
  r.join (j155 r d) (j95 r d) 6312 6411 (by decide +kernel)
theorem j157 (r : Rules) (d : Data r) : r.good 6312 6370 229 314 447 :=
  r.join (j156 r d) (j31 r d) 6312 6370 (by decide +kernel)
theorem j158 (r : Rules) (d : Data r) : r.good 6330 6367 139 314 859 :=
  r.join (j154 r d) (j157 r d) 6330 6367 (by decide +kernel)
theorem j159 (r : Rules) (d : Data r) : r.good 6330 6362 101 314 967 :=
  r.join (j142 r d) (j158 r d) 6330 6362 (by decide +kernel)
theorem j160 (r : Rules) (d : Data r) : r.good 6289 6619 317 332 66 :=
  r.join (g64_65_19_20 r d) (g65_66_19_19 r d) 6289 6619 (by decide +kernel)
theorem j161 (r : Rules) (d : Data r) : r.good 6239 6461 353 368 101 :=
  r.join (g69_70_17_18 r d) (g70_72_17_17 r d) 6239 6461 (by decide +kernel)
theorem j162 (r : Rules) (d : Data r) : r.good 6282 6402 337 368 202 :=
  r.join (g66_69_18_18 r d) (j161 r d) 6282 6402 (by decide +kernel)
theorem j163 (r : Rules) (d : Data r) : r.good 6289 6402 317 368 268 :=
  r.join (j160 r d) (j162 r d) 6289 6402 (by decide +kernel)
theorem j164 (r : Rules) (d : Data r) : r.good 6224 6442 373 390 137 :=
  r.join (g72_73_16_17 r d) (g73_76_16_16 r d) 6224 6442 (by decide +kernel)
theorem j165 (r : Rules) (d : Data r) : r.good 6285 6415 397 420 103 :=
  r.join (g76_77_15_16 r d) (g77_80_15_15 r d) 6285 6415 (by decide +kernel)
theorem j166 (r : Rules) (d : Data r) : r.good 6285 6415 373 420 240 :=
  r.join (j164 r d) (j165 r d) 6285 6415 (by decide +kernel)
theorem j167 (r : Rules) (d : Data r) : r.good 6289 6402 317 420 508 :=
  r.join (j163 r d) (j166 r d) 6289 6402 (by decide +kernel)
theorem j168 (r : Rules) (d : Data r) : r.good 6315 6464 421 440 139 :=
  r.join (g80_81_15_15 r d) (g81_84_14_14 r d) 6315 6464 (by decide +kernel)
theorem j169 (r : Rules) (d : Data r) : r.good 6315 6464 421 450 209 :=
  r.join (j168 r d) (g84_86_14_14 r d) 6315 6464 (by decide +kernel)
theorem j170 (r : Rules) (d : Data r) : r.good 6331 6397 421 488 386 :=
  r.join (j169 r d) (g86_92_13_13 r d) 6331 6397 (by decide +kernel)
theorem j171 (r : Rules) (d : Data r) : r.good 6331 6397 317 488 894 :=
  r.join (j167 r d) (j170 r d) 6331 6397 (by decide +kernel)
theorem j172 (r : Rules) (d : Data r) : r.good 6276 6382 491 570 397 :=
  r.join (g92_98_12_12 r d) (g98_103_11_11 r d) 6276 6382 (by decide +kernel)
theorem j173 (r : Rules) (d : Data r) : r.good 6281 6851 571 578 72 :=
  r.join (g103_104_11_11 r d) (g104_105_10_11 r d) 6281 6851 (by decide +kernel)
theorem j174 (r : Rules) (d : Data r) : r.good 6281 6382 491 578 469 :=
  r.join (j172 r d) (j173 r d) 6281 6382 (by decide +kernel)
theorem j175 (r : Rules) (d : Data r) : r.good 6310 6742 613 632 148 :=
  r.join (g110_113_10_10 r d) (g113_114_10_10 r d) 6310 6742 (by decide +kernel)
theorem j176 (r : Rules) (d : Data r) : r.good 6310 6409 613 702 560 :=
  r.join (j175 r d) (j109 r d) 6310 6409 (by decide +kernel)
theorem j177 (r : Rules) (d : Data r) : r.good 6310 6409 587 702 744 :=
  r.join (g105_110_10_10 r d) (j176 r d) 6310 6409 (by decide +kernel)
theorem j178 (r : Rules) (d : Data r) : r.good 6310 6382 491 702 1213 :=
  r.join (j174 r d) (j177 r d) 6310 6382 (by decide +kernel)
theorem j179 (r : Rules) (d : Data r) : r.good 6331 6382 317 702 2107 :=
  r.join (j171 r d) (j178 r d) 6331 6382 (by decide +kernel)
theorem j180 (r : Rules) (d : Data r) : r.good 6331 6362 101 702 3074 :=
  r.join (j159 r d) (j179 r d) 6331 6362 (by decide +kernel)
theorem j181 (r : Rules) (d : Data r) : r.good 6209 7095 887 908 78 :=
  r.join (g152_153_7_7 r d) (g153_154_6_7 r d) 6209 7095 (by decide +kernel)
theorem j182 (r : Rules) (d : Data r) : r.good 6198 6376 911 1034 753 :=
  r.join (g154_167_6_6 r d) (g167_173_6_6 r d) 6198 6376 (by decide +kernel)
theorem j183 (r : Rules) (d : Data r) : r.good 6209 6376 887 1034 831 :=
  r.join (j181 r d) (j182 r d) 6209 6376 (by decide +kernel)
theorem j184 (r : Rules) (d : Data r) : r.good 6296 6375 709 1034 1870 :=
  r.join (j117 r d) (j183 r d) 6296 6375 (by decide +kernel)
theorem j185 (r : Rules) (d : Data r) : r.good 6295 6365 1061 1260 1138 :=
  r.join (g176_196_5_5 r d) (g196_204_5_5 r d) 6295 6365 (by decide +kernel)
theorem j186 (r : Rules) (d : Data r) : r.good 6196 6384 1277 1550 1630 :=
  r.join (g204_230_4_4 r d) (g230_243_4_4 r d) 6196 6384 (by decide +kernel)
theorem j187 (r : Rules) (d : Data r) : r.good 6295 6365 1061 1550 2768 :=
  r.join (j185 r d) (j186 r d) 6295 6365 (by decide +kernel)
theorem j188 (r : Rules) (d : Data r) : r.good 6316 7764 1553 1580 211 :=
  r.join (g243_247_4_4 r d) (g247_248_4_4 r d) 6316 7764 (by decide +kernel)
theorem j189 (r : Rules) (d : Data r) : r.good 4863 6387 1583 1622 340 :=
  r.join (g248_249_3_4 r d) (g249_256_3_3 r d) 4863 6387 (by decide +kernel)
theorem j190 (r : Rules) (d : Data r) : r.good 6316 6387 1553 1622 551 :=
  r.join (j188 r d) (j189 r d) 6316 6387 (by decide +kernel)
theorem j191 (r : Rules) (d : Data r) : r.good 6316 6365 1061 1622 3319 :=
  r.join (j187 r d) (j190 r d) 6316 6365 (by decide +kernel)
theorem j192 (r : Rules) (d : Data r) : r.good 6316 6365 1039 1622 3439 :=
  r.join (g173_176_6_6 r d) (j191 r d) 6316 6365 (by decide +kernel)
theorem j193 (r : Rules) (d : Data r) : r.good 6316 6365 709 1622 5309 :=
  r.join (j184 r d) (j192 r d) 6316 6365 (by decide +kernel)
theorem j194 (r : Rules) (d : Data r) : r.good 6331 6362 101 1622 8383 :=
  r.join (j180 r d) (j193 r d) 6331 6362 (by decide +kernel)
theorem j195 (r : Rules) (d : Data r) : r.good 4226 8443 2111 2114 88 :=
  r.join (g316_317_2_3 r d) (g317_318_2_3 r d) 4226 8443 (by decide +kernel)
theorem j196 (r : Rules) (d : Data r) : r.good 6297 7555 1889 2114 1316 :=
  r.join (g288_316_3_3 r d) (j195 r d) 6297 7555 (by decide +kernel)
theorem j197 (r : Rules) (d : Data r) : r.good 6297 6507 1627 2114 2696 :=
  r.join (g256_288_3_3 r d) (j196 r d) 6297 6507 (by decide +kernel)
theorem j198 (r : Rules) (d : Data r) : r.good 6274 8636 2879 3138 1386 :=
  r.join (g415_440_2_2 r d) (g440_445_2_2 r d) 6274 8636 (by decide +kernel)
theorem j199 (r : Rules) (d : Data r) : r.good 6274 6386 2129 3138 5764 :=
  r.join (g318_415_2_2 r d) (j198 r d) 6274 6386 (by decide +kernel)
theorem j200 (r : Rules) (d : Data r) : r.good 3169 9500 3167 3170 92 :=
  r.join (g446_447_1_2 r d) (g447_448_1_2 r d) 3169 9500 (by decide +kernel)
theorem j201 (r : Rules) (d : Data r) : r.good 6326 9488 3163 3170 138 :=
  r.join (g445_446_2_2 r d) (j200 r d) 6326 9488 (by decide +kernel)
theorem j202 (r : Rules) (d : Data r) : r.good 6326 6361 3163 3674 3144 :=
  r.join (j201 r d) (g448_512_1_1 r d) 6326 6361 (by decide +kernel)
theorem j203 (r : Rules) (d : Data r) : r.good 6326 6361 2129 3674 8908 :=
  r.join (j199 r d) (j202 r d) 6326 6361 (by decide +kernel)
theorem j204 (r : Rules) (d : Data r) : r.good 6326 6361 1627 3674 11604 :=
  r.join (j197 r d) (j203 r d) 6326 6361 (by decide +kernel)
theorem j205 (r : Rules) (d : Data r) : r.good 6331 6361 101 3674 19987 :=
  r.join (j194 r d) (j204 r d) 6331 6361 (by decide +kernel)
theorem j206 (r : Rules) (d : Data r) : r.good 6329 7353 3677 6330 15264 :=
  r.join (g512_768_1_1 r d) (g768_823_1_1 r d) 6329 7353 (by decide +kernel)
theorem j207 (r : Rules) (d : Data r) : r.good 6331 6361 101 6330 35251 :=
  r.join (j205 r d) (j206 r d) 6331 6361 (by decide +kernel)
theorem block2 (r : Rules) (d : Data r) : r.cover 6331 6360 :=
  r.finish (j207 r d) 6331 6360 42 (by decide +kernel)
theorem j208 (r : Rules) (d : Data r) : r.good 6283 6463 101 104 26 :=
  r.join (g24_25_62_63 r d) (g25_26_61_62 r d) 6283 6463 (by decide +kernel)
theorem j209 (r : Rules) (d : Data r) : r.good 6322 6430 107 110 27 :=
  r.join (g26_27_59_60 r d) (g27_28_58_58 r d) 6322 6430 (by decide +kernel)
theorem j210 (r : Rules) (d : Data r) : r.good 6322 6430 101 110 53 :=
  r.join (j208 r d) (j209 r d) 6322 6430 (by decide +kernel)
theorem j211 (r : Rules) (d : Data r) : r.good 6350 6440 113 128 54 :=
  r.join (g28_29_56_56 r d) (g29_30_50_50 r d) 6350 6440 (by decide +kernel)
theorem j212 (r : Rules) (d : Data r) : r.good 6350 6440 113 132 54 :=
  r.join (j211 r d) (g30_31_48_49 r d) 6350 6440 (by decide +kernel)
theorem j213 (r : Rules) (d : Data r) : r.good 6350 6430 101 132 107 :=
  r.join (j210 r d) (j212 r d) 6350 6430 (by decide +kernel)
theorem j214 (r : Rules) (d : Data r) : r.good 6357 6436 149 164 115 :=
  r.join (g33_35_42_43 r d) (g35_37_39_40 r d) 6357 6436 (by decide +kernel)
theorem j215 (r : Rules) (d : Data r) : r.good 6357 6436 137 164 171 :=
  r.join (g31_33_45_46 r d) (j214 r d) 6357 6436 (by decide +kernel)
theorem j216 (r : Rules) (d : Data r) : r.good 6346 6512 167 174 58 :=
  r.join (g37_38_38_38 r d) (g38_39_36_37 r d) 6346 6512 (by decide +kernel)
theorem j217 (r : Rules) (d : Data r) : r.good 6335 6443 179 194 119 :=
  r.join (g39_41_35_35 r d) (g41_43_32_33 r d) 6335 6443 (by decide +kernel)
theorem j218 (r : Rules) (d : Data r) : r.good 6346 6443 167 194 177 :=
  r.join (j216 r d) (j217 r d) 6346 6443 (by decide +kernel)
theorem j219 (r : Rules) (d : Data r) : r.good 6357 6436 137 194 348 :=
  r.join (j215 r d) (j218 r d) 6357 6436 (by decide +kernel)
theorem j220 (r : Rules) (d : Data r) : r.good 6330 6500 197 212 91 :=
  r.join (g43_45_31_32 r d) (g45_46_30_30 r d) 6330 6500 (by decide +kernel)
theorem j221 (r : Rules) (d : Data r) : r.good 6266 6452 239 258 94 :=
  r.join (g50_52_26_26 r d) (g52_54_24_25 r d) 6266 6452 (by decide +kernel)
theorem j222 (r : Rules) (d : Data r) : r.good 6291 6452 223 258 219 :=
  r.join (g46_50_27_28 r d) (j221 r d) 6291 6452 (by decide +kernel)
theorem j223 (r : Rules) (d : Data r) : r.good 6260 6445 271 314 228 :=
  r.join (g56_60_22_23 r d) (g60_64_20_21 r d) 6260 6445 (by decide +kernel)
theorem j224 (r : Rules) (d : Data r) : r.good 6260 6445 263 314 260 :=
  r.join (g54_56_23_24 r d) (j223 r d) 6260 6445 (by decide +kernel)
theorem j225 (r : Rules) (d : Data r) : r.good 6291 6445 223 314 479 :=
  r.join (j222 r d) (j224 r d) 6291 6445 (by decide +kernel)
theorem j226 (r : Rules) (d : Data r) : r.good 6330 6445 197 314 570 :=
  r.join (j220 r d) (j225 r d) 6330 6445 (by decide +kernel)
theorem j227 (r : Rules) (d : Data r) : r.good 6357 6436 137 314 918 :=
  r.join (j219 r d) (j226 r d) 6357 6436 (by decide +kernel)
theorem j228 (r : Rules) (d : Data r) : r.good 6357 6430 101 314 1025 :=
  r.join (j213 r d) (j227 r d) 6357 6430 (by decide +kernel)
theorem j229 (r : Rules) (d : Data r) : r.good 6282 6706 337 368 202 :=
  r.join (g66_69_18_19 r d) (g69_72_17_18 r d) 6282 6706 (by decide +kernel)
theorem j230 (r : Rules) (d : Data r) : r.good 6289 6656 317 368 268 :=
  r.join (g64_66_19_20 r d) (j229 r d) 6289 6656 (by decide +kernel)
theorem j231 (r : Rules) (d : Data r) : r.good 6289 6656 317 384 370 :=
  r.join (j230 r d) (g72_75_16_17 r d) 6289 6656 (by decide +kernel)
theorem j232 (r : Rules) (d : Data r) : r.good 6331 6464 389 488 490 :=
  r.join (g75_81_15_16 r d) (g81_92_13_14 r d) 6331 6464 (by decide +kernel)
theorem j233 (r : Rules) (d : Data r) : r.good 6331 6464 317 488 860 :=
  r.join (j231 r d) (j232 r d) 6331 6464 (by decide +kernel)
theorem j234 (r : Rules) (d : Data r) : r.good 5990 6491 541 654 737 :=
  r.join (g98_108_10_11 r d) (g108_118_9_10 r d) 5990 6491 (by decide +kernel)
theorem j235 (r : Rules) (d : Data r) : r.good 6276 6491 491 654 952 :=
  r.join (g92_98_12_13 r d) (j234 r d) 6276 6491 (by decide +kernel)
theorem j236 (r : Rules) (d : Data r) : r.good 6331 6464 317 654 1812 :=
  r.join (j233 r d) (j235 r d) 6331 6464 (by decide +kernel)
theorem j237 (r : Rules) (d : Data r) : r.good 6357 6430 101 654 2837 :=
  r.join (j228 r d) (j236 r d) 6357 6430 (by decide +kernel)
theorem j238 (r : Rules) (d : Data r) : r.good 6167 7063 787 984 1134 :=
  r.join (g136_151_7_8 r d) (g151_165_6_7 r d) 6167 7063 (by decide +kernel)
theorem j239 (r : Rules) (d : Data r) : r.good 6184 6589 659 984 1817 :=
  r.join (g118_136_8_9 r d) (j238 r d) 6184 6589 (by decide +kernel)
theorem j240 (r : Rules) (d : Data r) : r.good 5636 6905 1151 1622 2838 :=
  r.join (g188_222_4_5 r d) (g222_256_3_4 r d) 5636 6905 (by decide +kernel)
theorem j241 (r : Rules) (d : Data r) : r.good 5645 6905 991 1622 3762 :=
  r.join (g165_188_5_6 r d) (j240 r d) 5645 6905 (by decide +kernel)
theorem j242 (r : Rules) (d : Data r) : r.good 6184 6589 659 1622 5579 :=
  r.join (j239 r d) (j241 r d) 6184 6589 (by decide +kernel)
theorem j243 (r : Rules) (d : Data r) : r.good 6357 6430 101 1622 8416 :=
  r.join (j237 r d) (j242 r d) 6357 6430 (by decide +kernel)
theorem j244 (r : Rules) (d : Data r) : r.good 6357 6430 101 3674 20022 :=
  r.join (j243 r d) (g256_512_1_3 r d) 6357 6430 (by decide +kernel)
theorem j245 (r : Rules) (d : Data r) : r.good 6361 7353 3677 6362 15517 :=
  r.join (g512_768_1_1 r d) (g768_828_1_1 r d) 6361 7353 (by decide +kernel)
theorem j246 (r : Rules) (d : Data r) : r.good 6361 6430 101 6362 35539 :=
  r.join (j244 r d) (j245 r d) 6361 6430 (by decide +kernel)
theorem block3 (r : Rules) (d : Data r) : r.cover 6361 6421 :=
  r.finish (j246 r d) 6361 6421 42 (by decide +kernel)
theorem j247 (r : Rules) (d : Data r) : r.good 6420 6526 107 110 27 :=
  r.join (g26_27_60_60 r d) (g27_28_58_59 r d) 6420 6526 (by decide +kernel)
theorem j248 (r : Rules) (d : Data r) : r.good 6420 6463 101 110 53 :=
  r.join (g24_26_62_63 r d) (j247 r d) 6420 6463 (by decide +kernel)
theorem j249 (r : Rules) (d : Data r) : r.good 6419 6476 113 132 28 :=
  r.join (g28_29_56_57 r d) (g29_31_49_50 r d) 6419 6476 (by decide +kernel)
theorem j250 (r : Rules) (d : Data r) : r.good 6420 6463 101 132 81 :=
  r.join (j248 r d) (j249 r d) 6420 6463 (by decide +kernel)
theorem j251 (r : Rules) (d : Data r) : r.good 6342 6555 149 158 86 :=
  r.join (g33_35_42_43 r d) (g35_36_40_41 r d) 6342 6555 (by decide +kernel)
theorem j252 (r : Rules) (d : Data r) : r.good 6394 6555 137 158 142 :=
  r.join (g31_33_46_47 r d) (j251 r d) 6394 6555 (by decide +kernel)
theorem j253 (r : Rules) (d : Data r) : r.good 6401 6519 163 174 58 :=
  r.join (g36_38_38_39 r d) (g38_39_37_37 r d) 6401 6519 (by decide +kernel)
theorem j254 (r : Rules) (d : Data r) : r.good 6368 6493 179 200 150 :=
  r.join (g39_41_35_36 r d) (g41_45_32_33 r d) 6368 6493 (by decide +kernel)
theorem j255 (r : Rules) (d : Data r) : r.good 6401 6493 163 200 208 :=
  r.join (j253 r d) (j254 r d) 6401 6493 (by decide +kernel)
theorem j256 (r : Rules) (d : Data r) : r.good 6401 6493 137 200 350 :=
  r.join (j252 r d) (j255 r d) 6401 6493 (by decide +kernel)
theorem j257 (r : Rules) (d : Data r) : r.good 6226 6462 281 294 97 :=
  r.join (g58_60_22_22 r d) (g60_61_21_22 r d) 6226 6462 (by decide +kernel)
theorem j258 (r : Rules) (d : Data r) : r.good 6371 6462 263 294 194 :=
  r.join (g54_58_23_24 r d) (j257 r d) 6371 6462 (by decide +kernel)
theorem j259 (r : Rules) (d : Data r) : r.good 6371 6452 223 294 413 :=
  r.join (j222 r d) (j258 r d) 6371 6452 (by decide +kernel)
theorem j260 (r : Rules) (d : Data r) : r.good 6371 6452 211 294 443 :=
  r.join (g45_46_30_30 r d) (j259 r d) 6371 6452 (by decide +kernel)
theorem j261 (r : Rules) (d : Data r) : r.good 6401 6452 137 294 793 :=
  r.join (j256 r d) (j260 r d) 6401 6452 (by decide +kernel)
theorem j262 (r : Rules) (d : Data r) : r.good 6420 6452 101 294 874 :=
  r.join (j250 r d) (j261 r d) 6420 6452 (by decide +kernel)
theorem j263 (r : Rules) (d : Data r) : r.good 6340 6619 307 348 199 :=
  r.join (g61_65_20_21 r d) (g65_68_18_19 r d) 6340 6619 (by decide +kernel)
theorem j264 (r : Rules) (d : Data r) : r.good 6352 6605 367 420 240 :=
  r.join (g71_77_16_17 r d) (g77_80_15_16 r d) 6352 6605 (by decide +kernel)
theorem j265 (r : Rules) (d : Data r) : r.good 6352 6605 349 420 341 :=
  r.join (g68_71_17_18 r d) (j264 r d) 6352 6605 (by decide +kernel)
theorem j266 (r : Rules) (d : Data r) : r.good 6352 6605 307 420 540 :=
  r.join (j263 r d) (j265 r d) 6352 6605 (by decide +kernel)
theorem j267 (r : Rules) (d : Data r) : r.good 6331 6735 421 488 387 :=
  r.join (g80_86_14_15 r d) (g86_92_13_14 r d) 6331 6735 (by decide +kernel)
theorem j268 (r : Rules) (d : Data r) : r.good 6331 6491 421 654 1339 :=
  r.join (j267 r d) (j235 r d) 6331 6491 (by decide +kernel)
theorem j269 (r : Rules) (d : Data r) : r.good 6352 6491 307 654 1879 :=
  r.join (j266 r d) (j268 r d) 6352 6491 (by decide +kernel)
theorem j270 (r : Rules) (d : Data r) : r.good 6420 6452 101 654 2753 :=
  r.join (j262 r d) (j269 r d) 6420 6452 (by decide +kernel)
theorem j271 (r : Rules) (d : Data r) : r.good 6378 7063 787 1064 1655 :=
  r.join (g136_151_7_8 r d) (g151_178_6_7 r d) 6378 7063 (by decide +kernel)
theorem j272 (r : Rules) (d : Data r) : r.good 6378 6589 659 1064 2338 :=
  r.join (g118_136_8_9 r d) (j271 r d) 6378 6589 (by decide +kernel)
theorem j273 (r : Rules) (d : Data r) : r.good 5756 7234 1223 1622 2430 :=
  r.join (g198_227_4_5 r d) (g227_256_3_4 r d) 5756 7234 (by decide +kernel)
theorem j274 (r : Rules) (d : Data r) : r.good 6085 7234 1069 1622 3242 :=
  r.join (g178_198_5_6 r d) (j273 r d) 6085 7234 (by decide +kernel)
theorem j275 (r : Rules) (d : Data r) : r.good 6378 6589 659 1622 5580 :=
  r.join (j272 r d) (j274 r d) 6378 6589 (by decide +kernel)
theorem j276 (r : Rules) (d : Data r) : r.good 6420 6452 101 1622 8333 :=
  r.join (j270 r d) (j275 r d) 6420 6452 (by decide +kernel)
theorem j277 (r : Rules) (d : Data r) : r.good 6420 6452 101 3674 19939 :=
  r.join (j276 r d) (g256_512_1_3 r d) 6420 6452 (by decide +kernel)
theorem j278 (r : Rules) (d : Data r) : r.good 6421 7353 3677 6422 15820 :=
  r.join (g512_768_1_1 r d) (g768_834_1_1 r d) 6421 7353 (by decide +kernel)
theorem j279 (r : Rules) (d : Data r) : r.good 6421 6452 101 6422 35759 :=
  r.join (j277 r d) (j278 r d) 6421 6452 (by decide +kernel)
theorem block4 (r : Rules) (d : Data r) : r.cover 6422 6452 :=
  r.finish (j279 r d) 6422 6452 42 (by decide +kernel)
theorem j280 (r : Rules) (d : Data r) : r.good 6386 6488 101 104 26 :=
  r.join (g24_25_63_64 r d) (g25_26_62_62 r d) 6386 6488 (by decide +kernel)
theorem j281 (r : Rules) (d : Data r) : r.good 6431 6488 101 110 53 :=
  r.join (j280 r d) (g26_28_59_60 r d) 6431 6488 (by decide +kernel)
theorem j282 (r : Rules) (d : Data r) : r.good 6441 6553 113 128 27 :=
  r.join (g28_29_57_57 r d) (g29_30_50_51 r d) 6441 6553 (by decide +kernel)
theorem j283 (r : Rules) (d : Data r) : r.good 6441 6549 113 132 55 :=
  r.join (j282 r d) (g30_31_49_49 r d) 6441 6549 (by decide +kernel)
theorem j284 (r : Rules) (d : Data r) : r.good 6441 6488 101 132 108 :=
  r.join (j281 r d) (j283 r d) 6441 6488 (by decide +kernel)
theorem j285 (r : Rules) (d : Data r) : r.good 6437 6555 149 158 86 :=
  r.join (g33_35_42_43 r d) (g35_36_41_41 r d) 6437 6555 (by decide +kernel)
theorem j286 (r : Rules) (d : Data r) : r.good 6437 6555 137 158 142 :=
  r.join (g31_33_46_47 r d) (j285 r d) 6437 6555 (by decide +kernel)
theorem j287 (r : Rules) (d : Data r) : r.good 6444 6519 163 180 58 :=
  r.join (g36_38_38_39 r d) (g38_40_36_37 r d) 6444 6519 (by decide +kernel)
theorem j288 (r : Rules) (d : Data r) : r.good 6368 6493 181 200 150 :=
  r.join (g40_41_35_35 r d) (g41_45_32_33 r d) 6368 6493 (by decide +kernel)
theorem j289 (r : Rules) (d : Data r) : r.good 6444 6493 163 200 208 :=
  r.join (j287 r d) (j288 r d) 6444 6493 (by decide +kernel)
theorem j290 (r : Rules) (d : Data r) : r.good 6444 6493 137 200 350 :=
  r.join (j286 r d) (j289 r d) 6444 6493 (by decide +kernel)
theorem j291 (r : Rules) (d : Data r) : r.good 6356 6540 211 228 92 :=
  r.join (g45_46_30_30 r d) (g46_48_28_29 r d) 6356 6540 (by decide +kernel)
theorem j292 (r : Rules) (d : Data r) : r.good 6291 6640 229 242 93 :=
  r.join (g48_50_27_28 r d) (g50_52_26_27 r d) 6291 6640 (by decide +kernel)
theorem j293 (r : Rules) (d : Data r) : r.good 6425 6525 229 258 156 :=
  r.join (j292 r d) (g52_54_25_25 r d) 6425 6525 (by decide +kernel)
theorem j294 (r : Rules) (d : Data r) : r.good 6447 6738 281 308 97 :=
  r.join (g58_60_22_23 r d) (g60_62_21_22 r d) 6447 6738 (by decide +kernel)
theorem j295 (r : Rules) (d : Data r) : r.good 6447 6574 263 308 194 :=
  r.join (g54_58_23_24 r d) (j294 r d) 6447 6574 (by decide +kernel)
theorem j296 (r : Rules) (d : Data r) : r.good 6447 6525 229 308 350 :=
  r.join (j293 r d) (j295 r d) 6447 6525 (by decide +kernel)
theorem j297 (r : Rules) (d : Data r) : r.good 6447 6525 211 308 442 :=
  r.join (j291 r d) (j296 r d) 6447 6525 (by decide +kernel)
theorem j298 (r : Rules) (d : Data r) : r.good 6447 6493 137 308 792 :=
  r.join (j290 r d) (j297 r d) 6447 6493 (by decide +kernel)
theorem j299 (r : Rules) (d : Data r) : r.good 6447 6488 101 308 900 :=
  r.join (j284 r d) (j298 r d) 6447 6488 (by decide +kernel)
theorem j300 (r : Rules) (d : Data r) : r.good 6289 6530 311 350 233 :=
  r.join (g62_66_19_20 r d) (g66_69_18_19 r d) 6289 6530 (by decide +kernel)
theorem j301 (r : Rules) (d : Data r) : r.good 6416 6706 353 402 272 :=
  r.join (g69_72_17_18 r d) (g72_78_16_17 r d) 6416 6706 (by decide +kernel)
theorem j302 (r : Rules) (d : Data r) : r.good 6416 6543 353 440 446 :=
  r.join (j301 r d) (g78_84_14_15 r d) 6416 6543 (by decide +kernel)
theorem j303 (r : Rules) (d : Data r) : r.good 6416 6530 311 440 679 :=
  r.join (j300 r d) (j302 r d) 6416 6530 (by decide +kernel)
theorem j304 (r : Rules) (d : Data r) : r.good 6108 6644 443 510 355 :=
  r.join (g84_90_13_14 r d) (g90_96_12_13 r d) 6108 6644 (by decide +kernel)
theorem j305 (r : Rules) (d : Data r) : r.good 6130 6755 521 614 548 :=
  r.join (g96_101_11_12 r d) (g101_111_10_11 r d) 6130 6755 (by decide +kernel)
theorem j306 (r : Rules) (d : Data r) : r.good 6130 6755 521 674 921 :=
  r.join (j305 r d) (g111_121_9_10 r d) 6130 6755 (by decide +kernel)
theorem j307 (r : Rules) (d : Data r) : r.good 6130 6644 443 674 1276 :=
  r.join (j304 r d) (j306 r d) 6130 6644 (by decide +kernel)
theorem j308 (r : Rules) (d : Data r) : r.good 6416 6530 311 674 1955 :=
  r.join (j303 r d) (j307 r d) 6416 6530 (by decide +kernel)
theorem j309 (r : Rules) (d : Data r) : r.good 6447 6488 101 674 2855 :=
  r.join (j299 r d) (j308 r d) 6447 6488 (by decide +kernel)
theorem j310 (r : Rules) (d : Data r) : r.good 6376 6769 677 888 1230 :=
  r.join (g121_138_8_9 r d) (g138_153_7_8 r d) 6376 6769 (by decide +kernel)
theorem j311 (r : Rules) (d : Data r) : r.good 5468 6521 1087 1622 3202 :=
  r.join (g179_218_4_5 r d) (g218_256_3_4 r d) 5468 6521 (by decide +kernel)
theorem j312 (r : Rules) (d : Data r) : r.good 6414 6521 907 1622 4237 :=
  r.join (g153_179_6_7 r d) (j311 r d) 6414 6521 (by decide +kernel)
theorem j313 (r : Rules) (d : Data r) : r.good 6414 6521 677 1622 5467 :=
  r.join (j310 r d) (j312 r d) 6414 6521 (by decide +kernel)
theorem j314 (r : Rules) (d : Data r) : r.good 6447 6488 101 1622 8322 :=
  r.join (j309 r d) (j313 r d) 6447 6488 (by decide +kernel)
theorem j315 (r : Rules) (d : Data r) : r.good 6447 6488 101 3674 19928 :=
  r.join (j314 r d) (g256_512_1_3 r d) 6447 6488 (by decide +kernel)
theorem j316 (r : Rules) (d : Data r) : r.good 6451 7353 3677 6452 15972 :=
  r.join (g512_768_1_1 r d) (g768_837_1_1 r d) 6451 7353 (by decide +kernel)
theorem j317 (r : Rules) (d : Data r) : r.good 6451 6488 101 6452 35900 :=
  r.join (j315 r d) (j316 r d) 6451 6488 (by decide +kernel)
theorem block5 (r : Rules) (d : Data r) : r.cover 6453 6482 :=
  r.finish (j317 r d) 6453 6482 42 (by decide +kernel)
theorem j318 (r : Rules) (d : Data r) : r.good 6464 6564 101 104 52 :=
  r.join (g24_25_64_64 r d) (g25_26_62_63 r d) 6464 6564 (by decide +kernel)
theorem j319 (r : Rules) (d : Data r) : r.good 6431 6526 107 110 27 :=
  r.join (g26_27_60_60 r d) (g27_28_59_59 r d) 6431 6526 (by decide +kernel)
theorem j320 (r : Rules) (d : Data r) : r.good 6464 6526 101 110 79 :=
  r.join (j318 r d) (j319 r d) 6464 6526 (by decide +kernel)
theorem j321 (r : Rules) (d : Data r) : r.good 6477 6553 113 128 27 :=
  r.join (g28_29_57_57 r d) (g29_30_51_51 r d) 6477 6553 (by decide +kernel)
theorem j322 (r : Rules) (d : Data r) : r.good 6439 6549 131 138 56 :=
  r.join (g30_31_49_49 r d) (g31_32_47_47 r d) 6439 6549 (by decide +kernel)
theorem j323 (r : Rules) (d : Data r) : r.good 6477 6549 113 138 83 :=
  r.join (j321 r d) (j322 r d) 6477 6549 (by decide +kernel)
theorem j324 (r : Rules) (d : Data r) : r.good 6477 6526 101 138 162 :=
  r.join (j320 r d) (j323 r d) 6477 6526 (by decide +kernel)
theorem j325 (r : Rules) (d : Data r) : r.good 6407 6532 139 150 56 :=
  r.join (g32_33_46_46 r d) (g33_34_43_43 r d) 6407 6532 (by decide +kernel)
theorem j326 (r : Rules) (d : Data r) : r.good 6437 6593 151 158 57 :=
  r.join (g34_35_42_43 r d) (g35_36_41_41 r d) 6437 6593 (by decide +kernel)
theorem j327 (r : Rules) (d : Data r) : r.good 6437 6532 139 158 113 :=
  r.join (j325 r d) (j326 r d) 6437 6532 (by decide +kernel)
theorem j328 (r : Rules) (d : Data r) : r.good 6357 6519 163 168 58 :=
  r.join (g36_37_39_39 r d) (g37_38_38_39 r d) 6357 6519 (by decide +kernel)
theorem j329 (r : Rules) (d : Data r) : r.good 6444 6573 173 180 29 :=
  r.join (g38_39_37_37 r d) (g39_40_36_36 r d) 6444 6573 (by decide +kernel)
theorem j330 (r : Rules) (d : Data r) : r.good 6444 6519 163 180 87 :=
  r.join (j328 r d) (j329 r d) 6444 6519 (by decide +kernel)
theorem j331 (r : Rules) (d : Data r) : r.good 6444 6519 139 180 200 :=
  r.join (j327 r d) (j330 r d) 6444 6519 (by decide +kernel)
theorem j332 (r : Rules) (d : Data r) : r.good 6335 6515 181 192 29 :=
  r.join (g40_41_35_35 r d) (g41_42_33_34 r d) 6335 6515 (by decide +kernel)
theorem j333 (r : Rules) (d : Data r) : r.good 6369 6561 193 198 60 :=
  r.join (g42_43_33_33 r d) (g43_44_32_33 r d) 6369 6561 (by decide +kernel)
theorem j334 (r : Rules) (d : Data r) : r.good 6369 6515 181 198 89 :=
  r.join (j332 r d) (j333 r d) 6369 6515 (by decide +kernel)
theorem j335 (r : Rules) (d : Data r) : r.good 6368 6540 199 212 60 :=
  r.join (g44_45_32_32 r d) (g45_46_30_30 r d) 6368 6540 (by decide +kernel)
theorem j336 (r : Rules) (d : Data r) : r.good 6467 6540 199 224 91 :=
  r.join (j335 r d) (g46_47_29_29 r d) 6467 6540 (by decide +kernel)
theorem j337 (r : Rules) (d : Data r) : r.good 6467 6515 181 224 180 :=
  r.join (j334 r d) (j336 r d) 6467 6515 (by decide +kernel)
theorem j338 (r : Rules) (d : Data r) : r.good 6467 6515 139 224 380 :=
  r.join (j331 r d) (j337 r d) 6467 6515 (by decide +kernel)
theorem j339 (r : Rules) (d : Data r) : r.good 6453 6523 227 240 93 :=
  r.join (g47_49_28_28 r d) (g49_51_27_27 r d) 6453 6523 (by decide +kernel)
theorem j340 (r : Rules) (d : Data r) : r.good 6456 6525 251 270 95 :=
  r.join (g52_54_25_25 r d) (g54_56_24_24 r d) 6456 6525 (by decide +kernel)
theorem j341 (r : Rules) (d : Data r) : r.good 6456 6525 241 270 126 :=
  r.join (g51_52_26_27 r d) (j340 r d) 6456 6525 (by decide +kernel)
theorem j342 (r : Rules) (d : Data r) : r.good 6456 6523 227 270 219 :=
  r.join (j339 r d) (j341 r d) 6456 6523 (by decide +kernel)
theorem j343 (r : Rules) (d : Data r) : r.good 6463 6647 277 284 96 :=
  r.join (g57_59_23_23 r d) (g59_60_22_23 r d) 6463 6647 (by decide +kernel)
theorem j344 (r : Rules) (d : Data r) : r.good 6463 6647 271 284 128 :=
  r.join (g56_57_23_24 r d) (j343 r d) 6463 6647 (by decide +kernel)
theorem j345 (r : Rules) (d : Data r) : r.good 6447 6738 293 308 32 :=
  r.join (g60_61_22_22 r d) (g61_62_21_21 r d) 6447 6738 (by decide +kernel)
theorem j346 (r : Rules) (d : Data r) : r.good 6447 6530 293 314 98 :=
  r.join (j345 r d) (g62_64_20_20 r d) 6447 6530 (by decide +kernel)
theorem j347 (r : Rules) (d : Data r) : r.good 6463 6530 271 314 226 :=
  r.join (j344 r d) (j346 r d) 6463 6530 (by decide +kernel)
theorem j348 (r : Rules) (d : Data r) : r.good 6463 6523 227 314 445 :=
  r.join (j342 r d) (j347 r d) 6463 6523 (by decide +kernel)
theorem j349 (r : Rules) (d : Data r) : r.good 6467 6515 139 314 825 :=
  r.join (j338 r d) (j348 r d) 6467 6515 (by decide +kernel)
theorem j350 (r : Rules) (d : Data r) : r.good 6477 6515 101 314 987 :=
  r.join (j324 r d) (j349 r d) 6477 6515 (by decide +kernel)
theorem j351 (r : Rules) (d : Data r) : r.good 6403 6619 317 338 100 :=
  r.join (g64_65_20_20 r d) (g65_67_19_19 r d) 6403 6619 (by decide +kernel)
theorem j352 (r : Rules) (d : Data r) : r.good 6462 6592 347 360 134 :=
  r.join (g67_70_18_18 r d) (g70_71_18_18 r d) 6462 6592 (by decide +kernel)
theorem j353 (r : Rules) (d : Data r) : r.good 6462 6592 317 360 234 :=
  r.join (j351 r d) (j352 r d) 6462 6592 (by decide +kernel)
theorem j354 (r : Rules) (d : Data r) : r.good 6416 6612 383 402 137 :=
  r.join (g74_75_16_17 r d) (g75_78_16_16 r d) 6416 6612 (by decide +kernel)
theorem j355 (r : Rules) (d : Data r) : r.good 6443 6605 367 402 239 :=
  r.join (g71_74_17_17 r d) (j354 r d) 6443 6605 (by decide +kernel)
theorem j356 (r : Rules) (d : Data r) : r.good 6462 6592 317 402 473 :=
  r.join (j353 r d) (j355 r d) 6462 6592 (by decide +kernel)
theorem j357 (r : Rules) (d : Data r) : r.good 6465 6895 431 434 70 :=
  r.join (g81_82_15_15 r d) (g82_83_14_15 r d) 6465 6895 (by decide +kernel)
theorem j358 (r : Rules) (d : Data r) : r.good 6465 6543 409 434 139 :=
  r.join (g78_81_15_15 r d) (j357 r d) 6465 6543 (by decide +kernel)
theorem j359 (r : Rules) (d : Data r) : r.good 6482 6537 439 488 282 :=
  r.join (g83_89_14_14 r d) (g89_92_13_13 r d) 6482 6537 (by decide +kernel)
theorem j360 (r : Rules) (d : Data r) : r.good 6383 6873 491 500 70 :=
  r.join (g92_93_13_13 r d) (g93_94_12_13 r d) 6383 6873 (by decide +kernel)
theorem j361 (r : Rules) (d : Data r) : r.good 6482 6537 439 500 352 :=
  r.join (j359 r d) (j360 r d) 6482 6537 (by decide +kernel)
theorem j362 (r : Rules) (d : Data r) : r.good 6482 6537 409 500 491 :=
  r.join (j358 r d) (j361 r d) 6482 6537 (by decide +kernel)
theorem j363 (r : Rules) (d : Data r) : r.good 6482 6537 317 500 964 :=
  r.join (j356 r d) (j362 r d) 6482 6537 (by decide +kernel)
theorem j364 (r : Rules) (d : Data r) : r.good 6276 6538 503 524 143 :=
  r.join (g94_97_12_12 r d) (g97_98_12_12 r d) 6276 6538 (by decide +kernel)
theorem j365 (r : Rules) (d : Data r) : r.good 6281 6563 541 572 218 :=
  r.join (g98_99_11_12 r d) (g99_104_11_11 r d) 6281 6563 (by decide +kernel)
theorem j366 (r : Rules) (d : Data r) : r.good 6281 6538 503 572 361 :=
  r.join (j364 r d) (j365 r d) 6281 6538 (by decide +kernel)
theorem j367 (r : Rules) (d : Data r) : r.good 6470 6522 593 648 407 :=
  r.join (g106_116_10_10 r d) (g116_117_10_10 r d) 6470 6522 (by decide +kernel)
theorem j368 (r : Rules) (d : Data r) : r.good 6471 6529 653 720 375 :=
  r.join (g117_126_9_9 r d) (g126_127_9_9 r d) 6471 6529 (by decide +kernel)
theorem j369 (r : Rules) (d : Data r) : r.good 6471 6522 593 720 782 :=
  r.join (j367 r d) (j368 r d) 6471 6522 (by decide +kernel)
theorem j370 (r : Rules) (d : Data r) : r.good 6471 6522 577 720 855 :=
  r.join (g104_106_11_11 r d) (j369 r d) 6471 6522 (by decide +kernel)
theorem j371 (r : Rules) (d : Data r) : r.good 6471 6522 503 720 1216 :=
  r.join (j366 r d) (j370 r d) 6471 6522 (by decide +kernel)
theorem j372 (r : Rules) (d : Data r) : r.good 6482 6522 317 720 2180 :=
  r.join (j363 r d) (j371 r d) 6482 6522 (by decide +kernel)
theorem j373 (r : Rules) (d : Data r) : r.good 6482 6515 101 720 3167 :=
  r.join (j350 r d) (j372 r d) 6482 6515 (by decide +kernel)
theorem j374 (r : Rules) (d : Data r) : r.good 6376 6542 727 798 420 :=
  r.join (g127_136_8_8 r d) (g136_138_8_8 r d) 6376 6542 (by decide +kernel)
theorem j375 (r : Rules) (d : Data r) : r.good 6472 7280 809 812 76 :=
  r.join (g138_139_8_8 r d) (g139_140_7_8 r d) 6472 7280 (by decide +kernel)
theorem j376 (r : Rules) (d : Data r) : r.good 6472 6567 809 912 660 :=
  r.join (j375 r d) (g140_155_7_7 r d) 6472 6567 (by decide +kernel)
theorem j377 (r : Rules) (d : Data r) : r.good 6472 6542 727 912 1080 :=
  r.join (j374 r d) (j376 r d) 6472 6542 (by decide +kernel)
theorem j378 (r : Rules) (d : Data r) : r.good 6433 7351 919 930 78 :=
  r.join (g155_156_7_7 r d) (g156_157_6_7 r d) 6433 7351 (by decide +kernel)
theorem j379 (r : Rules) (d : Data r) : r.good 6414 7146 1021 1070 360 :=
  r.join (g170_176_6_6 r d) (g176_179_6_6 r d) 6414 7146 (by decide +kernel)
theorem j380 (r : Rules) (d : Data r) : r.good 6414 6558 937 1070 876 :=
  r.join (g157_170_6_6 r d) (j379 r d) 6414 6558 (by decide +kernel)
theorem j381 (r : Rules) (d : Data r) : r.good 6433 6558 919 1070 954 :=
  r.join (j378 r d) (j380 r d) 6433 6558 (by decide +kernel)
theorem j382 (r : Rules) (d : Data r) : r.good 6472 6542 727 1070 2034 :=
  r.join (j377 r d) (j381 r d) 6472 6542 (by decide +kernel)
theorem j383 (r : Rules) (d : Data r) : r.good 6415 6521 1087 1284 1142 :=
  r.join (g179_199_5_5 r d) (g199_207_5_5 r d) 6415 6521 (by decide +kernel)
theorem j384 (r : Rules) (d : Data r) : r.good 5204 7781 1297 1302 82 :=
  r.join (g209_210_4_5 r d) (g210_211_4_5 r d) 5204 7781 (by decide +kernel)
theorem j385 (r : Rules) (d : Data r) : r.good 6455 7733 1289 1302 164 :=
  r.join (g207_209_5_5 r d) (j384 r d) 6455 7733 (by decide +kernel)
theorem j386 (r : Rules) (d : Data r) : r.good 6455 6521 1087 1302 1306 :=
  r.join (j383 r d) (j385 r d) 6455 6521 (by decide +kernel)
theorem j387 (r : Rules) (d : Data r) : r.good 6404 7434 1487 1602 720 :=
  r.join (g234_245_4_4 r d) (g245_251_4_4 r d) 6404 7434 (by decide +kernel)
theorem j388 (r : Rules) (d : Data r) : r.good 6404 6514 1303 1602 1681 :=
  r.join (g211_234_4_4 r d) (j387 r d) 6404 6514 (by decide +kernel)
theorem j389 (r : Rules) (d : Data r) : r.good 6476 8094 1619 1622 84 :=
  r.join (g254_255_4_4 r d) (g255_256_3_4 r d) 6476 8094 (by decide +kernel)
theorem j390 (r : Rules) (d : Data r) : r.good 6476 8034 1607 1622 211 :=
  r.join (g251_254_4_4 r d) (j389 r d) 6476 8034 (by decide +kernel)
theorem j391 (r : Rules) (d : Data r) : r.good 6476 6514 1303 1622 1892 :=
  r.join (j388 r d) (j390 r d) 6476 6514 (by decide +kernel)
theorem j392 (r : Rules) (d : Data r) : r.good 6476 6514 1087 1622 3198 :=
  r.join (j386 r d) (j391 r d) 6476 6514 (by decide +kernel)
theorem j393 (r : Rules) (d : Data r) : r.good 6476 6514 727 1622 5232 :=
  r.join (j382 r d) (j392 r d) 6476 6514 (by decide +kernel)
theorem j394 (r : Rules) (d : Data r) : r.good 6482 6514 101 1622 8399 :=
  r.join (j373 r d) (j393 r d) 6482 6514 (by decide +kernel)
theorem j395 (r : Rules) (d : Data r) : r.good 6483 8563 2141 2162 176 :=
  r.join (g321_324_3_3 r d) (g324_325_3_3 r d) 6483 8563 (by decide +kernel)
theorem j396 (r : Rules) (d : Data r) : r.good 6483 6547 1637 2162 2962 :=
  r.join (g257_321_3_3 r d) (j395 r d) 6483 6547 (by decide +kernel)
theorem j397 (r : Rules) (d : Data r) : r.good 6483 6547 1627 2162 3004 :=
  r.join (g256_257_3_4 r d) (j396 r d) 6483 6547 (by decide +kernel)
theorem j398 (r : Rules) (d : Data r) : r.good 6406 8726 2909 3204 1527 :=
  r.join (g419_443_2_2 r d) (g443_452_2_2 r d) 6406 8726 (by decide +kernel)
theorem j399 (r : Rules) (d : Data r) : r.good 6406 6536 2179 3204 5779 :=
  r.join (g325_419_2_2 r d) (j398 r d) 6406 6536 (by decide +kernel)
theorem j400 (r : Rules) (d : Data r) : r.good 3253 9752 3251 3254 92 :=
  r.join (g456_457_1_2 r d) (g457_458_1_2 r d) 3253 9752 (by decide +kernel)
theorem j401 (r : Rules) (d : Data r) : r.good 6458 9626 3209 3254 278 :=
  r.join (g452_456_2_2 r d) (j400 r d) 6458 9626 (by decide +kernel)
theorem j402 (r : Rules) (d : Data r) : r.good 6458 6513 3209 3674 2818 :=
  r.join (j401 r d) (g458_512_1_1 r d) 6458 6513 (by decide +kernel)
theorem j403 (r : Rules) (d : Data r) : r.good 6458 6513 2179 3674 8597 :=
  r.join (j399 r d) (j402 r d) 6458 6513 (by decide +kernel)
theorem j404 (r : Rules) (d : Data r) : r.good 6483 6513 1627 3674 11601 :=
  r.join (j397 r d) (j403 r d) 6483 6513 (by decide +kernel)
theorem j405 (r : Rules) (d : Data r) : r.good 6483 6513 101 3674 20000 :=
  r.join (j394 r d) (j404 r d) 6483 6513 (by decide +kernel)
theorem j406 (r : Rules) (d : Data r) : r.good 6481 7353 3677 6482 16124 :=
  r.join (g512_768_1_1 r d) (g768_840_1_1 r d) 6481 7353 (by decide +kernel)
theorem j407 (r : Rules) (d : Data r) : r.good 6483 6513 101 6482 36124 :=
  r.join (j405 r d) (j406 r d) 6483 6513 (by decide +kernel)
theorem block6 (r : Rules) (d : Data r) : r.cover 6483 6513 :=
  r.finish (j407 r d) 6483 6513 43 (by decide +kernel)
theorem j408 (r : Rules) (d : Data r) : r.good 6489 6564 101 104 52 :=
  r.join (g24_25_64_64 r d) (g25_26_63_63 r d) 6489 6564 (by decide +kernel)
theorem j409 (r : Rules) (d : Data r) : r.good 6431 6539 107 110 27 :=
  r.join (g26_27_60_61 r d) (g27_28_59_59 r d) 6431 6539 (by decide +kernel)
theorem j410 (r : Rules) (d : Data r) : r.good 6489 6539 101 110 79 :=
  r.join (j408 r d) (j409 r d) 6489 6539 (by decide +kernel)
theorem j411 (r : Rules) (d : Data r) : r.good 6489 6539 101 138 162 :=
  r.join (j410 r d) (j323 r d) 6489 6539 (by decide +kernel)
theorem j412 (r : Rules) (d : Data r) : r.good 6493 6555 149 158 86 :=
  r.join (g33_35_43_43 r d) (g35_36_41_41 r d) 6493 6555 (by decide +kernel)
theorem j413 (r : Rules) (d : Data r) : r.good 6493 6532 139 158 114 :=
  r.join (g32_33_46_46 r d) (j412 r d) 6493 6532 (by decide +kernel)
theorem j414 (r : Rules) (d : Data r) : r.good 6513 6679 163 168 58 :=
  r.join (g36_37_39_40 r d) (g37_38_39_39 r d) 6513 6679 (by decide +kernel)
theorem j415 (r : Rules) (d : Data r) : r.good 6513 6573 163 180 87 :=
  r.join (j414 r d) (j329 r d) 6513 6573 (by decide +kernel)
theorem j416 (r : Rules) (d : Data r) : r.good 6513 6532 139 180 201 :=
  r.join (j413 r d) (j415 r d) 6513 6532 (by decide +kernel)
theorem j417 (r : Rules) (d : Data r) : r.good 6494 6684 181 192 29 :=
  r.join (g40_41_35_36 r d) (g41_42_34_34 r d) 6494 6684 (by decide +kernel)
theorem j418 (r : Rules) (d : Data r) : r.good 6501 6561 181 198 89 :=
  r.join (j417 r d) (g42_44_33_33 r d) 6501 6561 (by decide +kernel)
theorem j419 (r : Rules) (d : Data r) : r.good 6501 6540 181 224 180 :=
  r.join (j418 r d) (j336 r d) 6501 6540 (by decide +kernel)
theorem j420 (r : Rules) (d : Data r) : r.good 6513 6532 139 224 381 :=
  r.join (j416 r d) (j419 r d) 6513 6532 (by decide +kernel)
theorem j421 (r : Rules) (d : Data r) : r.good 6507 6691 233 242 62 :=
  r.join (g49_50_27_28 r d) (g50_52_27_27 r d) 6507 6691 (by decide +kernel)
theorem j422 (r : Rules) (d : Data r) : r.good 6507 6582 227 242 124 :=
  r.join (g47_49_28_28 r d) (j421 r d) 6507 6582 (by decide +kernel)
theorem j423 (r : Rules) (d : Data r) : r.good 6425 6681 251 258 32 :=
  r.join (g52_53_25_26 r d) (g53_54_25_25 r d) 6425 6681 (by decide +kernel)
theorem j424 (r : Rules) (d : Data r) : r.good 6456 6574 251 270 64 :=
  r.join (j423 r d) (g54_56_24_24 r d) 6456 6574 (by decide +kernel)
theorem j425 (r : Rules) (d : Data r) : r.good 6507 6574 227 270 188 :=
  r.join (j422 r d) (j424 r d) 6507 6574 (by decide +kernel)
theorem j426 (r : Rules) (d : Data r) : r.good 6509 6647 277 284 96 :=
  r.join (g57_59_23_23 r d) (g59_60_23_23 r d) 6509 6647 (by decide +kernel)
theorem j427 (r : Rules) (d : Data r) : r.good 6509 6647 271 284 128 :=
  r.join (g56_57_24_24 r d) (j426 r d) 6509 6647 (by decide +kernel)
theorem j428 (r : Rules) (d : Data r) : r.good 6509 6530 271 314 226 :=
  r.join (j427 r d) (j346 r d) 6509 6530 (by decide +kernel)
theorem j429 (r : Rules) (d : Data r) : r.good 6509 6530 227 314 414 :=
  r.join (j425 r d) (j428 r d) 6509 6530 (by decide +kernel)
theorem j430 (r : Rules) (d : Data r) : r.good 6513 6530 139 314 795 :=
  r.join (j420 r d) (j429 r d) 6513 6530 (by decide +kernel)
theorem j431 (r : Rules) (d : Data r) : r.good 6513 6530 101 314 957 :=
  r.join (j411 r d) (j430 r d) 6513 6530 (by decide +kernel)
theorem j432 (r : Rules) (d : Data r) : r.good 6511 6612 383 402 137 :=
  r.join (g74_75_17_17 r d) (g75_78_16_16 r d) 6511 6612 (by decide +kernel)
theorem j433 (r : Rules) (d : Data r) : r.good 6511 6605 367 402 239 :=
  r.join (g71_74_17_17 r d) (j432 r d) 6511 6605 (by decide +kernel)
theorem j434 (r : Rules) (d : Data r) : r.good 6511 6592 317 402 473 :=
  r.join (j353 r d) (j433 r d) 6511 6592 (by decide +kernel)
theorem j435 (r : Rules) (d : Data r) : r.good 6495 6543 409 434 139 :=
  r.join (g78_81_15_15 r d) (g81_83_15_15 r d) 6495 6543 (by decide +kernel)
theorem j436 (r : Rules) (d : Data r) : r.good 6487 6537 467 500 142 :=
  r.join (g89_92_13_13 r d) (g92_94_13_13 r d) 6487 6537 (by decide +kernel)
theorem j437 (r : Rules) (d : Data r) : r.good 6487 6537 439 500 353 :=
  r.join (g83_89_14_14 r d) (j436 r d) 6487 6537 (by decide +kernel)
theorem j438 (r : Rules) (d : Data r) : r.good 6495 6537 409 500 492 :=
  r.join (j435 r d) (j437 r d) 6495 6537 (by decide +kernel)
theorem j439 (r : Rules) (d : Data r) : r.good 6511 6537 317 500 965 :=
  r.join (j434 r d) (j438 r d) 6511 6537 (by decide +kernel)
theorem j440 (r : Rules) (d : Data r) : r.good 6492 6538 503 542 179 :=
  r.join (g94_97_12_12 r d) (g97_99_12_12 r d) 6492 6538 (by decide +kernel)
theorem j441 (r : Rules) (d : Data r) : r.good 6457 6563 547 588 255 :=
  r.join (g99_104_11_11 r d) (g104_106_11_11 r d) 6457 6563 (by decide +kernel)
theorem j442 (r : Rules) (d : Data r) : r.good 6492 6538 503 588 434 :=
  r.join (j440 r d) (j441 r d) 6492 6538 (by decide +kernel)
theorem j443 (r : Rules) (d : Data r) : r.good 6471 6529 599 720 746 :=
  r.join (g107_117_10_10 r d) (j368 r d) 6471 6529 (by decide +kernel)
theorem j444 (r : Rules) (d : Data r) : r.good 6471 6529 593 720 782 :=
  r.join (g106_107_10_11 r d) (j443 r d) 6471 6529 (by decide +kernel)
theorem j445 (r : Rules) (d : Data r) : r.good 6492 6529 503 720 1216 :=
  r.join (j442 r d) (j444 r d) 6492 6529 (by decide +kernel)
theorem j446 (r : Rules) (d : Data r) : r.good 6511 6529 317 720 2181 :=
  r.join (j439 r d) (j445 r d) 6511 6529 (by decide +kernel)
theorem j447 (r : Rules) (d : Data r) : r.good 6513 6529 101 720 3138 :=
  r.join (j431 r d) (j446 r d) 6513 6529 (by decide +kernel)
theorem j448 (r : Rules) (d : Data r) : r.good 6488 6567 787 912 738 :=
  r.join (g136_140_8_8 r d) (g140_155_7_7 r d) 6488 6567 (by decide +kernel)
theorem j449 (r : Rules) (d : Data r) : r.good 6488 6542 727 912 1081 :=
  r.join (g127_136_8_8 r d) (j448 r d) 6488 6542 (by decide +kernel)
theorem j450 (r : Rules) (d : Data r) : r.good 6306 6558 937 1052 756 :=
  r.join (g157_170_6_6 r d) (g170_176_6_6 r d) 6306 6558 (by decide +kernel)
theorem j451 (r : Rules) (d : Data r) : r.good 6503 6558 919 1052 834 :=
  r.join (g155_157_7_7 r d) (j450 r d) 6503 6558 (by decide +kernel)
theorem j452 (r : Rules) (d : Data r) : r.good 6503 6542 727 1052 1915 :=
  r.join (j449 r d) (j451 r d) 6503 6542 (by decide +kernel)
theorem j453 (r : Rules) (d : Data r) : r.good 6414 7426 1061 1088 160 :=
  r.join (g176_179_6_6 r d) (g179_180_5_6 r d) 6414 7426 (by decide +kernel)
theorem j454 (r : Rules) (d : Data r) : r.good 6415 6545 1091 1284 1101 :=
  r.join (g180_199_5_5 r d) (g199_207_5_5 r d) 6415 6545 (by decide +kernel)
theorem j455 (r : Rules) (d : Data r) : r.good 6505 7733 1289 1304 206 :=
  r.join (g207_211_5_5 r d) (g211_212_4_5 r d) 6505 7733 (by decide +kernel)
theorem j456 (r : Rules) (d : Data r) : r.good 6505 6534 1289 1622 2059 :=
  r.join (j455 r d) (g212_256_4_4 r d) 6505 6534 (by decide +kernel)
theorem j457 (r : Rules) (d : Data r) : r.good 6505 6534 1091 1622 3160 :=
  r.join (j454 r d) (j456 r d) 6505 6534 (by decide +kernel)
theorem j458 (r : Rules) (d : Data r) : r.good 6505 6534 1061 1622 3320 :=
  r.join (j453 r d) (j457 r d) 6505 6534 (by decide +kernel)
theorem j459 (r : Rules) (d : Data r) : r.good 6505 6534 727 1622 5235 :=
  r.join (j452 r d) (j458 r d) 6505 6534 (by decide +kernel)
theorem j460 (r : Rules) (d : Data r) : r.good 6513 6529 101 1622 8373 :=
  r.join (j447 r d) (j459 r d) 6513 6529 (by decide +kernel)
theorem j461 (r : Rules) (d : Data r) : r.good 6508 6547 1627 2162 3004 :=
  r.join (g256_257_4_4 r d) (j396 r d) 6508 6547 (by decide +kernel)
theorem j462 (r : Rules) (d : Data r) : r.good 6238 6536 2179 3120 5361 :=
  r.join (g325_419_2_2 r d) (g419_443_2_2 r d) 6238 6536 (by decide +kernel)
theorem j463 (r : Rules) (d : Data r) : r.good 6458 9362 3121 3230 604 :=
  r.join (g443_452_2_2 r d) (g452_456_2_2 r d) 6458 9362 (by decide +kernel)
theorem j464 (r : Rules) (d : Data r) : r.good 6458 6536 2179 3230 5965 :=
  r.join (j462 r d) (j463 r d) 6458 6536 (by decide +kernel)
theorem j465 (r : Rules) (d : Data r) : r.good 6514 9770 3257 3260 92 :=
  r.join (g458_459_2_2 r d) (g459_460_1_2 r d) 6514 9770 (by decide +kernel)
theorem j466 (r : Rules) (d : Data r) : r.good 6514 9752 3251 3260 185 :=
  r.join (g456_458_2_2 r d) (j465 r d) 6514 9752 (by decide +kernel)
theorem j467 (r : Rules) (d : Data r) : r.good 6514 6541 3251 3674 2631 :=
  r.join (j466 r d) (g460_512_1_1 r d) 6514 6541 (by decide +kernel)
theorem j468 (r : Rules) (d : Data r) : r.good 6514 6536 2179 3674 8596 :=
  r.join (j464 r d) (j467 r d) 6514 6536 (by decide +kernel)
theorem j469 (r : Rules) (d : Data r) : r.good 6514 6536 1627 3674 11600 :=
  r.join (j461 r d) (j468 r d) 6514 6536 (by decide +kernel)
theorem j470 (r : Rules) (d : Data r) : r.good 6514 6529 101 3674 19973 :=
  r.join (j460 r d) (j469 r d) 6514 6529 (by decide +kernel)
theorem j471 (r : Rules) (d : Data r) : r.good 6491 7353 3677 6492 16175 :=
  r.join (g512_768_1_1 r d) (g768_841_1_1 r d) 6491 7353 (by decide +kernel)
theorem j472 (r : Rules) (d : Data r) : r.good 6514 6529 101 6492 36148 :=
  r.join (j470 r d) (j471 r d) 6514 6529 (by decide +kernel)
theorem block7 (r : Rules) (d : Data r) : r.cover 6514 6528 :=
  r.finish (j472 r d) 6514 6528 43 (by decide +kernel)
theorem j473 (r : Rules) (d : Data r) : r.good 6527 6633 107 110 27 :=
  r.join (g26_27_61_61 r d) (g27_28_59_60 r d) 6527 6633 (by decide +kernel)
theorem j474 (r : Rules) (d : Data r) : r.good 6527 6564 101 110 79 :=
  r.join (j408 r d) (j473 r d) 6527 6564 (by decide +kernel)
theorem j475 (r : Rules) (d : Data r) : r.good 6527 6549 101 138 162 :=
  r.join (j474 r d) (j323 r d) 6527 6549 (by decide +kernel)
theorem j476 (r : Rules) (d : Data r) : r.good 6493 6555 139 158 114 :=
  r.join (g32_33_46_47 r d) (j412 r d) 6493 6555 (by decide +kernel)
theorem j477 (r : Rules) (d : Data r) : r.good 6520 6679 163 168 58 :=
  r.join (g36_37_40_40 r d) (g37_38_39_39 r d) 6520 6679 (by decide +kernel)
theorem j478 (r : Rules) (d : Data r) : r.good 6520 6573 163 174 87 :=
  r.join (j477 r d) (g38_39_37_37 r d) 6520 6573 (by decide +kernel)
theorem j479 (r : Rules) (d : Data r) : r.good 6520 6555 139 174 201 :=
  r.join (j476 r d) (j478 r d) 6520 6555 (by decide +kernel)
theorem j480 (r : Rules) (d : Data r) : r.good 6501 6561 191 198 60 :=
  r.join (g41_42_34_34 r d) (g42_44_33_33 r d) 6501 6561 (by decide +kernel)
theorem j481 (r : Rules) (d : Data r) : r.good 6516 6561 179 198 89 :=
  r.join (g39_41_36_36 r d) (j480 r d) 6516 6561 (by decide +kernel)
theorem j482 (r : Rules) (d : Data r) : r.good 6368 6566 199 212 60 :=
  r.join (g44_45_32_32 r d) (g45_46_30_31 r d) 6368 6566 (by decide +kernel)
theorem j483 (r : Rules) (d : Data r) : r.good 6467 6566 199 224 91 :=
  r.join (j482 r d) (g46_47_29_29 r d) 6467 6566 (by decide +kernel)
theorem j484 (r : Rules) (d : Data r) : r.good 6516 6561 179 224 180 :=
  r.join (j481 r d) (j483 r d) 6516 6561 (by decide +kernel)
theorem j485 (r : Rules) (d : Data r) : r.good 6520 6555 139 224 381 :=
  r.join (j479 r d) (j484 r d) 6520 6555 (by decide +kernel)
theorem j486 (r : Rules) (d : Data r) : r.good 6524 6691 233 242 62 :=
  r.join (g49_50_28_28 r d) (g50_52_27_27 r d) 6524 6691 (by decide +kernel)
theorem j487 (r : Rules) (d : Data r) : r.good 6524 6582 227 242 124 :=
  r.join (g47_49_28_28 r d) (j486 r d) 6524 6582 (by decide +kernel)
theorem j488 (r : Rules) (d : Data r) : r.good 6526 6681 251 258 32 :=
  r.join (g52_53_26_26 r d) (g53_54_25_25 r d) 6526 6681 (by decide +kernel)
theorem j489 (r : Rules) (d : Data r) : r.good 6526 6574 251 270 64 :=
  r.join (j488 r d) (g54_56_24_24 r d) 6526 6574 (by decide +kernel)
theorem j490 (r : Rules) (d : Data r) : r.good 6526 6574 227 270 188 :=
  r.join (j487 r d) (j489 r d) 6526 6574 (by decide +kernel)
theorem j491 (r : Rules) (d : Data r) : r.good 6447 6738 293 312 65 :=
  r.join (j345 r d) (g62_63_20_21 r d) 6447 6738 (by decide +kernel)
theorem j492 (r : Rules) (d : Data r) : r.good 6509 6647 271 312 193 :=
  r.join (j427 r d) (j491 r d) 6509 6647 (by decide +kernel)
theorem j493 (r : Rules) (d : Data r) : r.good 6526 6574 227 312 381 :=
  r.join (j490 r d) (j492 r d) 6526 6574 (by decide +kernel)
theorem j494 (r : Rules) (d : Data r) : r.good 6526 6555 139 312 762 :=
  r.join (j485 r d) (j493 r d) 6526 6555 (by decide +kernel)
theorem j495 (r : Rules) (d : Data r) : r.good 6527 6549 101 312 924 :=
  r.join (j475 r d) (j494 r d) 6527 6549 (by decide +kernel)
theorem j496 (r : Rules) (d : Data r) : r.good 6403 6572 313 338 133 :=
  r.join (g63_65_20_20 r d) (g65_67_19_19 r d) 6403 6572 (by decide +kernel)
theorem j497 (r : Rules) (d : Data r) : r.good 6462 6592 347 380 236 :=
  r.join (j352 r d) (g71_74_17_17 r d) 6462 6592 (by decide +kernel)
theorem j498 (r : Rules) (d : Data r) : r.good 6462 6572 313 380 369 :=
  r.join (j496 r d) (j497 r d) 6462 6572 (by decide +kernel)
theorem j499 (r : Rules) (d : Data r) : r.good 6482 6584 439 468 246 :=
  r.join (g83_89_14_14 r d) (g89_90_13_14 r d) 6482 6584 (by decide +kernel)
theorem j500 (r : Rules) (d : Data r) : r.good 6495 6543 409 468 385 :=
  r.join (j435 r d) (j499 r d) 6495 6543 (by decide +kernel)
theorem j501 (r : Rules) (d : Data r) : r.good 6511 6543 383 468 522 :=
  r.join (j432 r d) (j500 r d) 6511 6543 (by decide +kernel)
theorem j502 (r : Rules) (d : Data r) : r.good 6511 6543 313 468 891 :=
  r.join (j498 r d) (j501 r d) 6511 6543 (by decide +kernel)
theorem j503 (r : Rules) (d : Data r) : r.good 6487 6985 499 504 70 :=
  r.join (g93_94_13_13 r d) (g94_95_12_13 r d) 6487 6985 (by decide +kernel)
theorem j504 (r : Rules) (d : Data r) : r.good 6487 6705 479 504 141 :=
  r.join (g90_93_13_13 r d) (j503 r d) 6487 6705 (by decide +kernel)
theorem j505 (r : Rules) (d : Data r) : r.good 6492 6616 509 542 144 :=
  r.join (g95_98_12_12 r d) (g98_99_12_12 r d) 6492 6616 (by decide +kernel)
theorem j506 (r : Rules) (d : Data r) : r.good 6523 6563 547 594 292 :=
  r.join (g99_104_11_11 r d) (g104_107_11_11 r d) 6523 6563 (by decide +kernel)
theorem j507 (r : Rules) (d : Data r) : r.good 6523 6563 509 594 436 :=
  r.join (j505 r d) (j506 r d) 6523 6563 (by decide +kernel)
theorem j508 (r : Rules) (d : Data r) : r.good 6470 6588 599 654 408 :=
  r.join (g107_117_10_10 r d) (g117_118_9_10 r d) 6470 6588 (by decide +kernel)
theorem j509 (r : Rules) (d : Data r) : r.good 6471 6589 659 728 377 :=
  r.join (g118_127_9_9 r d) (g127_128_8_9 r d) 6471 6589 (by decide +kernel)
theorem j510 (r : Rules) (d : Data r) : r.good 6471 6588 599 728 785 :=
  r.join (j508 r d) (j509 r d) 6471 6588 (by decide +kernel)
theorem j511 (r : Rules) (d : Data r) : r.good 6523 6563 509 728 1221 :=
  r.join (j507 r d) (j510 r d) 6523 6563 (by decide +kernel)
theorem j512 (r : Rules) (d : Data r) : r.good 6523 6563 479 728 1362 :=
  r.join (j504 r d) (j511 r d) 6523 6563 (by decide +kernel)
theorem j513 (r : Rules) (d : Data r) : r.good 6523 6543 313 728 2253 :=
  r.join (j502 r d) (j512 r d) 6523 6543 (by decide +kernel)
theorem j514 (r : Rules) (d : Data r) : r.good 6527 6543 101 728 3177 :=
  r.join (j495 r d) (j513 r d) 6527 6543 (by decide +kernel)
theorem j515 (r : Rules) (d : Data r) : r.good 6488 6596 733 812 459 :=
  r.join (g128_136_8_8 r d) (g136_140_8_8 r d) 6488 6596 (by decide +kernel)
theorem j516 (r : Rules) (d : Data r) : r.good 6503 6567 821 930 662 :=
  r.join (g140_155_7_7 r d) (g155_157_7_7 r d) 6503 6567 (by decide +kernel)
theorem j517 (r : Rules) (d : Data r) : r.good 6503 6567 733 930 1121 :=
  r.join (j515 r d) (j516 r d) 6503 6567 (by decide +kernel)
theorem j518 (r : Rules) (d : Data r) : r.good 6522 7426 1061 1088 160 :=
  r.join (g176_179_6_6 r d) (g179_180_6_6 r d) 6522 7426 (by decide +kernel)
theorem j519 (r : Rules) (d : Data r) : r.good 6522 6558 937 1088 916 :=
  r.join (j450 r d) (j518 r d) 6522 6558 (by decide +kernel)
theorem j520 (r : Rules) (d : Data r) : r.good 6522 6558 733 1088 2037 :=
  r.join (j517 r d) (j519 r d) 6522 6558 (by decide +kernel)
theorem j521 (r : Rules) (d : Data r) : r.good 6505 7373 1229 1302 494 :=
  r.join (g199_207_5_5 r d) (g207_211_5_5 r d) 6505 7373 (by decide +kernel)
theorem j522 (r : Rules) (d : Data r) : r.good 6505 6545 1091 1302 1266 :=
  r.join (g180_199_5_5 r d) (j521 r d) 6505 6545 (by decide +kernel)
theorem j523 (r : Rules) (d : Data r) : r.good 6515 7817 1303 1308 82 :=
  r.join (g211_212_5_5 r d) (g212_213_4_5 r d) 6515 7817 (by decide +kernel)
theorem j524 (r : Rules) (d : Data r) : r.good 6515 6594 1303 1622 1894 :=
  r.join (j523 r d) (g213_256_4_4 r d) 6515 6594 (by decide +kernel)
theorem j525 (r : Rules) (d : Data r) : r.good 6515 6545 1091 1622 3160 :=
  r.join (j522 r d) (j524 r d) 6515 6545 (by decide +kernel)
theorem j526 (r : Rules) (d : Data r) : r.good 6522 6545 733 1622 5197 :=
  r.join (j520 r d) (j525 r d) 6522 6545 (by decide +kernel)
theorem j527 (r : Rules) (d : Data r) : r.good 6527 6543 101 1622 8374 :=
  r.join (j514 r d) (j526 r d) 6527 6543 (by decide +kernel)
theorem j528 (r : Rules) (d : Data r) : r.good 6459 6547 1637 2154 2918 :=
  r.join (g257_321_3_3 r d) (g321_324_3_3 r d) 6459 6547 (by decide +kernel)
theorem j529 (r : Rules) (d : Data r) : r.good 6483 8643 2161 2180 88 :=
  r.join (g324_325_3_3 r d) (g325_326_2_3 r d) 6483 8643 (by decide +kernel)
theorem j530 (r : Rules) (d : Data r) : r.good 6483 6547 1637 2180 3006 :=
  r.join (j528 r d) (j529 r d) 6483 6547 (by decide +kernel)
theorem j531 (r : Rules) (d : Data r) : r.good 6508 6547 1627 2180 3048 :=
  r.join (g256_257_4_4 r d) (j530 r d) 6508 6547 (by decide +kernel)
theorem j532 (r : Rules) (d : Data r) : r.good 6406 6608 2203 3204 5734 :=
  r.join (g326_419_2_2 r d) (j398 r d) 6406 6608 (by decide +kernel)
theorem j533 (r : Rules) (d : Data r) : r.good 6518 9626 3209 3272 419 :=
  r.join (g452_460_2_2 r d) (g460_461_1_2 r d) 6518 9626 (by decide +kernel)
theorem j534 (r : Rules) (d : Data r) : r.good 6518 6597 3209 3674 2818 :=
  r.join (j533 r d) (g461_512_1_1 r d) 6518 6597 (by decide +kernel)
theorem j535 (r : Rules) (d : Data r) : r.good 6518 6597 2203 3674 8552 :=
  r.join (j532 r d) (j534 r d) 6518 6597 (by decide +kernel)
theorem j536 (r : Rules) (d : Data r) : r.good 6518 6547 1627 3674 11600 :=
  r.join (j531 r d) (j535 r d) 6518 6547 (by decide +kernel)
theorem j537 (r : Rules) (d : Data r) : r.good 6527 6543 101 3674 19974 :=
  r.join (j527 r d) (j536 r d) 6527 6543 (by decide +kernel)
theorem j538 (r : Rules) (d : Data r) : r.good 6529 7353 3677 6530 16276 :=
  r.join (g512_768_1_1 r d) (g768_843_1_1 r d) 6529 7353 (by decide +kernel)
theorem j539 (r : Rules) (d : Data r) : r.good 6529 6543 101 6530 36250 :=
  r.join (j537 r d) (j538 r d) 6529 6543 (by decide +kernel)
theorem block8 (r : Rules) (d : Data r) : r.cover 6529 6543 :=
  r.finish (j539 r d) 6529 6543 43 (by decide +kernel)
theorem j540 (r : Rules) (d : Data r) : r.good 6540 6633 107 110 27 :=
  r.join (g26_27_61_61 r d) (g27_28_60_60 r d) 6540 6633 (by decide +kernel)
theorem j541 (r : Rules) (d : Data r) : r.good 6540 6564 101 110 79 :=
  r.join (j408 r d) (j540 r d) 6540 6564 (by decide +kernel)
theorem j542 (r : Rules) (d : Data r) : r.good 6477 6553 113 132 55 :=
  r.join (j321 r d) (g30_31_49_50 r d) 6477 6553 (by decide +kernel)
theorem j543 (r : Rules) (d : Data r) : r.good 6540 6553 101 132 134 :=
  r.join (j541 r d) (j542 r d) 6540 6553 (by decide +kernel)
theorem j544 (r : Rules) (d : Data r) : r.good 6533 6555 137 152 113 :=
  r.join (g31_33_47_47 r d) (g33_35_43_43 r d) 6533 6555 (by decide +kernel)
theorem j545 (r : Rules) (d : Data r) : r.good 6520 6593 157 168 87 :=
  r.join (g35_36_41_41 r d) (j477 r d) 6520 6593 (by decide +kernel)
theorem j546 (r : Rules) (d : Data r) : r.good 6533 6555 137 168 200 :=
  r.join (j544 r d) (j545 r d) 6533 6555 (by decide +kernel)
theorem j547 (r : Rules) (d : Data r) : r.good 6516 6622 179 192 29 :=
  r.join (g39_41_36_36 r d) (g41_42_34_34 r d) 6516 6622 (by decide +kernel)
theorem j548 (r : Rules) (d : Data r) : r.good 6541 6566 199 212 60 :=
  r.join (g44_45_32_32 r d) (g45_46_31_31 r d) 6541 6566 (by decide +kernel)
theorem j549 (r : Rules) (d : Data r) : r.good 6541 6561 193 212 120 :=
  r.join (g42_44_33_33 r d) (j548 r d) 6541 6561 (by decide +kernel)
theorem j550 (r : Rules) (d : Data r) : r.good 6541 6561 179 212 149 :=
  r.join (j547 r d) (j549 r d) 6541 6561 (by decide +kernel)
theorem j551 (r : Rules) (d : Data r) : r.good 6541 6561 173 212 178 :=
  r.join (g38_39_37_37 r d) (j550 r d) 6541 6561 (by decide +kernel)
theorem j552 (r : Rules) (d : Data r) : r.good 6541 6555 137 212 378 :=
  r.join (j546 r d) (j551 r d) 6541 6555 (by decide +kernel)
theorem j553 (r : Rules) (d : Data r) : r.good 6524 6582 227 234 93 :=
  r.join (g47_49_28_28 r d) (g49_50_28_28 r d) 6524 6582 (by decide +kernel)
theorem j554 (r : Rules) (d : Data r) : r.good 6526 6681 239 258 63 :=
  r.join (g50_52_27_27 r d) (j488 r d) 6526 6681 (by decide +kernel)
theorem j555 (r : Rules) (d : Data r) : r.good 6526 6582 227 258 156 :=
  r.join (j553 r d) (j554 r d) 6526 6582 (by decide +kernel)
theorem j556 (r : Rules) (d : Data r) : r.good 6531 6738 293 312 65 :=
  r.join (g60_61_22_22 r d) (g61_63_21_21 r d) 6531 6738 (by decide +kernel)
theorem j557 (r : Rules) (d : Data r) : r.good 6531 6647 271 312 193 :=
  r.join (j427 r d) (j556 r d) 6531 6647 (by decide +kernel)
theorem j558 (r : Rules) (d : Data r) : r.good 6531 6574 263 312 225 :=
  r.join (g54_56_24_24 r d) (j557 r d) 6531 6574 (by decide +kernel)
theorem j559 (r : Rules) (d : Data r) : r.good 6531 6574 227 312 381 :=
  r.join (j555 r d) (j558 r d) 6531 6574 (by decide +kernel)
theorem j560 (r : Rules) (d : Data r) : r.good 6531 6574 223 312 412 :=
  r.join (g46_47_29_29 r d) (j559 r d) 6531 6574 (by decide +kernel)
theorem j561 (r : Rules) (d : Data r) : r.good 6541 6555 137 312 790 :=
  r.join (j552 r d) (j560 r d) 6541 6555 (by decide +kernel)
theorem j562 (r : Rules) (d : Data r) : r.good 6541 6553 101 312 924 :=
  r.join (j543 r d) (j561 r d) 6541 6553 (by decide +kernel)
theorem j563 (r : Rules) (d : Data r) : r.good 6544 6612 389 410 103 :=
  r.join (g75_78_16_16 r d) (g78_79_16_16 r d) 6544 6612 (by decide +kernel)
theorem j564 (r : Rules) (d : Data r) : r.good 6544 6612 383 410 137 :=
  r.join (g74_75_17_17 r d) (j563 r d) 6544 6612 (by decide +kernel)
theorem j565 (r : Rules) (d : Data r) : r.good 6495 6584 433 464 246 :=
  r.join (g82_83_15_15 r d) (g83_89_14_14 r d) 6495 6584 (by decide +kernel)
theorem j566 (r : Rules) (d : Data r) : r.good 6495 6584 419 464 350 :=
  r.join (g79_82_15_15 r d) (j565 r d) 6495 6584 (by decide +kernel)
theorem j567 (r : Rules) (d : Data r) : r.good 6544 6584 383 464 487 :=
  r.join (j564 r d) (j566 r d) 6544 6584 (by decide +kernel)
theorem j568 (r : Rules) (d : Data r) : r.good 6544 6572 313 464 856 :=
  r.join (j498 r d) (j567 r d) 6544 6572 (by decide +kernel)
theorem j569 (r : Rules) (d : Data r) : r.good 6539 6705 479 504 142 :=
  r.join (g90_93_13_13 r d) (g93_95_13_13 r d) 6539 6705 (by decide +kernel)
theorem j570 (r : Rules) (d : Data r) : r.good 6539 6705 467 504 177 :=
  r.join (g89_90_14_14 r d) (j569 r d) 6539 6705 (by decide +kernel)
theorem j571 (r : Rules) (d : Data r) : r.good 6530 6588 599 654 408 :=
  r.join (g107_117_10_10 r d) (g117_118_10_10 r d) 6530 6588 (by decide +kernel)
theorem j572 (r : Rules) (d : Data r) : r.good 6543 6589 659 728 377 :=
  r.join (g118_127_9_9 r d) (g127_128_9_9 r d) 6543 6589 (by decide +kernel)
theorem j573 (r : Rules) (d : Data r) : r.good 6543 6588 599 728 785 :=
  r.join (j571 r d) (j572 r d) 6543 6588 (by decide +kernel)
theorem j574 (r : Rules) (d : Data r) : r.good 6543 6563 509 728 1221 :=
  r.join (j507 r d) (j573 r d) 6543 6563 (by decide +kernel)
theorem j575 (r : Rules) (d : Data r) : r.good 6543 6563 467 728 1398 :=
  r.join (j570 r d) (j574 r d) 6543 6563 (by decide +kernel)
theorem j576 (r : Rules) (d : Data r) : r.good 6544 6563 313 728 2254 :=
  r.join (j568 r d) (j575 r d) 6544 6563 (by decide +kernel)
theorem j577 (r : Rules) (d : Data r) : r.good 6544 6553 101 728 3178 :=
  r.join (j562 r d) (j576 r d) 6544 6553 (by decide +kernel)
theorem j578 (r : Rules) (d : Data r) : r.good 6522 7426 1061 1092 200 :=
  r.join (j518 r d) (g180_181_5_6 r d) 6522 7426 (by decide +kernel)
theorem j579 (r : Rules) (d : Data r) : r.good 6522 6558 937 1092 956 :=
  r.join (j450 r d) (j578 r d) 6522 6558 (by decide +kernel)
theorem j580 (r : Rules) (d : Data r) : r.good 6522 6558 733 1092 2077 :=
  r.join (j517 r d) (j579 r d) 6522 6558 (by decide +kernel)
theorem j581 (r : Rules) (d : Data r) : r.good 6415 6557 1093 1284 1061 :=
  r.join (g181_200_5_5 r d) (g200_207_5_5 r d) 6415 6557 (by decide +kernel)
theorem j582 (r : Rules) (d : Data r) : r.good 6535 7733 1289 1308 247 :=
  r.join (g207_211_5_5 r d) (g211_213_5_5 r d) 6535 7733 (by decide +kernel)
theorem j583 (r : Rules) (d : Data r) : r.good 6535 6594 1289 1622 2059 :=
  r.join (j582 r d) (g213_256_4_4 r d) 6535 6594 (by decide +kernel)
theorem j584 (r : Rules) (d : Data r) : r.good 6535 6557 1093 1622 3120 :=
  r.join (j581 r d) (j583 r d) 6535 6557 (by decide +kernel)
theorem j585 (r : Rules) (d : Data r) : r.good 6535 6557 733 1622 5197 :=
  r.join (j580 r d) (j584 r d) 6535 6557 (by decide +kernel)
theorem j586 (r : Rules) (d : Data r) : r.good 6544 6553 101 1622 8375 :=
  r.join (j577 r d) (j585 r d) 6544 6553 (by decide +kernel)
theorem j587 (r : Rules) (d : Data r) : r.good 6508 8134 1627 1638 84 :=
  r.join (g256_257_4_4 r d) (g257_258_3_4 r d) 6508 8134 (by decide +kernel)
theorem j588 (r : Rules) (d : Data r) : r.good 6537 8571 2143 2180 176 :=
  r.join (g322_325_3_3 r d) (g325_326_3_3 r d) 6537 8571 (by decide +kernel)
theorem j589 (r : Rules) (d : Data r) : r.good 6537 6627 1657 2180 2964 :=
  r.join (g258_322_3_3 r d) (j588 r d) 6537 6627 (by decide +kernel)
theorem j590 (r : Rules) (d : Data r) : r.good 6537 6627 1627 2180 3048 :=
  r.join (j587 r d) (j589 r d) 6537 6627 (by decide +kernel)
theorem j591 (r : Rules) (d : Data r) : r.good 6238 6608 2203 3120 5316 :=
  r.join (g326_419_2_2 r d) (g419_443_2_2 r d) 6238 6608 (by decide +kernel)
end PiIntegral.Bulk

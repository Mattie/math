module

public import classify.finite.GeneratedJoin15

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j9362 (r : Rules) (d : Data r) : r.good 45223 46288 947 1154 1157 :=
  r.join (j9356 r d) (j9361 r d) 45223 46288 (by decide +kernel)
theorem j9363 (r : Rules) (d : Data r) : r.good 45265 46277 733 1154 2193 :=
  r.join (j9351 r d) (j9362 r d) 45265 46277 (by decide +kernel)
theorem j9364 (r : Rules) (d : Data r) : r.good 45251 46292 1187 1224 245 :=
  r.join (g193_197_37_38 r d) (g197_199_37_38 r d) 45251 46292 (by decide +kernel)
theorem j9365 (r : Rules) (d : Data r) : r.good 45251 46292 1163 1224 367 :=
  r.join (g190_193_38_39 r d) (j9364 r d) 45251 46292 (by decide +kernel)
theorem j9366 (r : Rules) (d : Data r) : r.good 44964 46582 1229 1284 329 :=
  r.join (g199_203_36_37 r d) (g203_207_35_36 r d) 44964 46582 (by decide +kernel)
theorem j9367 (r : Rules) (d : Data r) : r.good 45118 46403 1289 1328 371 :=
  r.join (g207_214_34_35 r d) (g214_216_34_35 r d) 45118 46403 (by decide +kernel)
theorem j9368 (r : Rules) (d : Data r) : r.good 45118 46403 1229 1328 700 :=
  r.join (j9366 r d) (j9367 r d) 45118 46403 (by decide +kernel)
theorem j9369 (r : Rules) (d : Data r) : r.good 45251 46292 1163 1328 1067 :=
  r.join (j9365 r d) (j9368 r d) 45251 46292 (by decide +kernel)
theorem j9370 (r : Rules) (d : Data r) : r.good 45111 46681 1361 1400 208 :=
  r.join (g216_218_33_34 r d) (g218_221_32_33 r d) 45111 46681 (by decide +kernel)
theorem j9371 (r : Rules) (d : Data r) : r.good 45043 46496 1409 1494 629 :=
  r.join (g221_230_31_32 r d) (g230_237_30_31 r d) 45043 46496 (by decide +kernel)
theorem j9372 (r : Rules) (d : Data r) : r.good 44324 46312 1549 1622 509 :=
  r.join (g242_249_28_29 r d) (g249_256_27_28 r d) 44324 46312 (by decide +kernel)
theorem j9373 (r : Rules) (d : Data r) : r.good 44747 46312 1499 1622 720 :=
  r.join (g237_242_29_30 r d) (j9372 r d) 44747 46312 (by decide +kernel)
theorem j9374 (r : Rules) (d : Data r) : r.good 45043 46312 1409 1622 1349 :=
  r.join (j9371 r d) (j9373 r d) 45043 46312 (by decide +kernel)
theorem j9375 (r : Rules) (d : Data r) : r.good 45111 46312 1361 1622 1557 :=
  r.join (j9370 r d) (j9374 r d) 45111 46312 (by decide +kernel)
theorem j9376 (r : Rules) (d : Data r) : r.good 45251 46292 1163 1622 2624 :=
  r.join (j9369 r d) (j9375 r d) 45251 46292 (by decide +kernel)
theorem j9377 (r : Rules) (d : Data r) : r.good 45265 46277 733 1622 4817 :=
  r.join (j9363 r d) (j9376 r d) 45265 46277 (by decide +kernel)
theorem j9378 (r : Rules) (d : Data r) : r.good 45297 46277 719 1622 4892 :=
  r.join (j9329 r d) (j9377 r d) 45297 46277 (by decide +kernel)
theorem j9379 (r : Rules) (d : Data r) : r.good 44901 46675 1627 1724 513 :=
  r.join (g256_260_27_28 r d) (g260_268_26_27 r d) 44901 46675 (by decide +kernel)
theorem j9380 (r : Rules) (d : Data r) : r.good 44808 46513 1733 1868 691 :=
  r.join (g268_276_25_26 r d) (g276_284_24_25 r d) 44808 46513 (by decide +kernel)
theorem j9381 (r : Rules) (d : Data r) : r.good 44901 46513 1627 1868 1204 :=
  r.join (j9379 r d) (j9380 r d) 44901 46513 (by decide +kernel)
theorem j9382 (r : Rules) (d : Data r) : r.good 44709 46343 1931 2130 1098 :=
  r.join (g292_306_22_23 r d) (g306_319_21_22 r d) 44709 46343 (by decide +kernel)
theorem j9383 (r : Rules) (d : Data r) : r.good 44709 46343 1871 2130 1446 :=
  r.join (g284_292_23_24 r d) (j9382 r d) 44709 46343 (by decide +kernel)
theorem j9384 (r : Rules) (d : Data r) : r.good 44901 46343 1627 2130 2650 :=
  r.join (j9381 r d) (j9383 r d) 44901 46343 (by decide +kernel)
theorem j9385 (r : Rules) (d : Data r) : r.good 44780 46881 2131 2334 1111 :=
  r.join (g319_332_20_21 r d) (g332_344_19_20 r d) 44780 46881 (by decide +kernel)
theorem j9386 (r : Rules) (d : Data r) : r.good 45203 46779 2339 2660 1804 :=
  r.join (g344_365_18_19 r d) (g365_384_17_18 r d) 45203 46779 (by decide +kernel)
theorem j9387 (r : Rules) (d : Data r) : r.good 45203 46779 2131 2660 2915 :=
  r.join (j9385 r d) (j9386 r d) 45203 46779 (by decide +kernel)
theorem j9388 (r : Rules) (d : Data r) : r.good 45203 46343 1627 2660 5565 :=
  r.join (j9384 r d) (j9387 r d) 45203 46343 (by decide +kernel)
theorem j9389 (r : Rules) (d : Data r) : r.good 44565 46800 2663 2972 1970 :=
  r.join (g384_400_16_17 r d) (g400_428_15_16 r d) 44565 46800 (by decide +kernel)
theorem j9390 (r : Rules) (d : Data r) : r.good 44837 47804 3187 3674 2958 :=
  r.join (g449_481_13_14 r d) (g481_512_12_13 r d) 44837 47804 (by decide +kernel)
theorem j9391 (r : Rules) (d : Data r) : r.good 44837 47804 2999 3674 3931 :=
  r.join (g428_449_14_15 r d) (j9390 r d) 44837 47804 (by decide +kernel)
theorem j9392 (r : Rules) (d : Data r) : r.good 44837 46800 2663 3674 5901 :=
  r.join (j9389 r d) (j9391 r d) 44837 46800 (by decide +kernel)
theorem j9393 (r : Rules) (d : Data r) : r.good 45203 46343 1627 3674 11466 :=
  r.join (j9388 r d) (j9392 r d) 45203 46343 (by decide +kernel)
theorem j9394 (r : Rules) (d : Data r) : r.good 45297 46277 719 3674 16358 :=
  r.join (j9378 r d) (j9393 r d) 45297 46277 (by decide +kernel)
theorem j9395 (r : Rules) (d : Data r) : r.good 44210 47171 3677 4422 4215 :=
  r.join (g512_544_11_12 r d) (g544_600_10_11 r d) 44210 47171 (by decide +kernel)
theorem j9396 (r : Rules) (d : Data r) : r.good 42664 47889 4789 5852 6237 :=
  r.join (g642_705_8_9 r d) (g705_768_7_8 r d) 42664 47889 (by decide +kernel)
theorem j9397 (r : Rules) (d : Data r) : r.good 43083 47889 4423 5852 8281 :=
  r.join (g600_642_9_10 r d) (j9396 r d) 43083 47889 (by decide +kernel)
theorem j9398 (r : Rules) (d : Data r) : r.good 44210 47171 3677 5852 12496 :=
  r.join (j9395 r d) (j9397 r d) 44210 47171 (by decide +kernel)
theorem j9399 (r : Rules) (d : Data r) : r.good 44210 46855 3677 8168 25568 :=
  r.join (j9398 r d) (j9273 r d) 44210 46855 (by decide +kernel)
theorem j9400 (r : Rules) (d : Data r) : r.good 45297 46277 719 8168 41926 :=
  r.join (j9394 r d) (j9399 r d) 45297 46277 (by decide +kernel)
theorem j9401 (r : Rules) (d : Data r) : r.good 35762 51667 12917 17882 28469 :=
  r.join (g1536_1792_2_3 r d) (g1792_2048_2_3 r d) 35762 51667 (by decide +kernel)
theorem j9402 (r : Rules) (d : Data r) : r.good 41852 49025 8171 17882 55803 :=
  r.join (j9149 r d) (j9401 r d) 41852 49025 (by decide +kernel)
theorem j9403 (r : Rules) (d : Data r) : r.good 45297 46277 719 17882 97729 :=
  r.join (j9400 r d) (j9402 r d) 45297 46277 (by decide +kernel)
theorem j9404 (r : Rules) (d : Data r) : r.good 28183 51177 22963 28184 29979 :=
  r.join (g2560_2816_1_2 r d) (g2816_3072_1_1 r d) 28183 51177 (by decide +kernel)
theorem j9405 (r : Rules) (d : Data r) : r.good 40798 51177 17891 28184 59293 :=
  r.join (j9096 r d) (j9404 r d) 40798 51177 (by decide +kernel)
theorem j9406 (r : Rules) (d : Data r) : r.good 40798 51177 17891 38892 120838 :=
  r.join (j9405 r d) (j8992 r d) 40798 51177 (by decide +kernel)
theorem j9407 (r : Rules) (d : Data r) : r.good 45297 46277 719 38892 218567 :=
  r.join (j9403 r d) (j9406 r d) 45297 46277 (by decide +kernel)
theorem j9408 (r : Rules) (d : Data r) : r.good 45293 77805 38903 45294 36983 :=
  r.join (j9306 r d) (g4608_4698_1_1 r d) 45293 77805 (by decide +kernel)
theorem j9409 (r : Rules) (d : Data r) : r.good 45297 46277 719 45294 255550 :=
  r.join (j9407 r d) (j9408 r d) 45297 46277 (by decide +kernel)
theorem block239 (r : Rules) (d : Data r) : r.cover 45302 46276 :=
  r.finish (j9409 r d) 45302 46276 51 (by decide +kernel)
theorem j9410 (r : Rules) (d : Data r) : r.good 45811 47254 727 774 267 :=
  r.join (g127_132_61_64 r d) (g132_136_59_62 r d) 45811 47254 (by decide +kernel)
theorem j9411 (r : Rules) (d : Data r) : r.good 46227 47617 787 830 270 :=
  r.join (g136_140_57_60 r d) (g140_144_55_57 r d) 46227 47617 (by decide +kernel)
theorem j9412 (r : Rules) (d : Data r) : r.good 46227 47254 727 830 537 :=
  r.join (j9410 r d) (j9411 r d) 46227 47254 (by decide +kernel)
theorem j9413 (r : Rules) (d : Data r) : r.good 45916 47464 839 884 272 :=
  r.join (g144_148_53_56 r d) (g148_152_52_54 r d) 45916 47464 (by decide +kernel)
theorem j9414 (r : Rules) (d : Data r) : r.good 45950 47464 839 920 390 :=
  r.join (j9413 r d) (g152_156_50_53 r d) 45950 47464 (by decide +kernel)
theorem j9415 (r : Rules) (d : Data r) : r.good 45950 47378 839 972 666 :=
  r.join (j9414 r d) (g156_163_47_50 r d) 45950 47378 (by decide +kernel)
theorem j9416 (r : Rules) (d : Data r) : r.good 46227 47254 727 972 1203 :=
  r.join (j9412 r d) (j9415 r d) 46227 47254 (by decide +kernel)
theorem j9417 (r : Rules) (d : Data r) : r.good 46156 47872 977 1050 479 :=
  r.join (g163_169_45_48 r d) (g169_175_44_46 r d) 46156 47872 (by decide +kernel)
theorem j9418 (r : Rules) (d : Data r) : r.good 45797 47294 1051 1164 606 :=
  r.join (g175_186_41_44 r d) (g186_191_39_42 r d) 45797 47294 (by decide +kernel)
theorem j9419 (r : Rules) (d : Data r) : r.good 46156 47294 977 1164 1085 :=
  r.join (j9417 r d) (j9418 r d) 46156 47294 (by decide +kernel)
theorem j9420 (r : Rules) (d : Data r) : r.good 46165 48008 1171 1320 863 :=
  r.join (g191_200_37_40 r d) (g200_214_35_38 r d) 46165 48008 (by decide +kernel)
theorem j9421 (r : Rules) (d : Data r) : r.good 45930 47288 1433 1622 1184 :=
  r.join (g225_241_30_32 r d) (g241_256_28_30 r d) 45930 47288 (by decide +kernel)
theorem j9422 (r : Rules) (d : Data r) : r.good 45930 47288 1321 1622 1643 :=
  r.join (g214_225_32_35 r d) (j9421 r d) 45930 47288 (by decide +kernel)
theorem j9423 (r : Rules) (d : Data r) : r.good 46165 47288 1171 1622 2506 :=
  r.join (j9420 r d) (j9422 r d) 46165 47288 (by decide +kernel)
theorem j9424 (r : Rules) (d : Data r) : r.good 46165 47288 977 1622 3591 :=
  r.join (j9419 r d) (j9423 r d) 46165 47288 (by decide +kernel)
theorem j9425 (r : Rules) (d : Data r) : r.good 46227 47254 727 1622 4794 :=
  r.join (j9416 r d) (j9424 r d) 46227 47254 (by decide +kernel)
theorem j9426 (r : Rules) (d : Data r) : r.good 45977 47492 1627 2000 1947 :=
  r.join (g256_272_26_29 r d) (g272_302_23_26 r d) 45977 47492 (by decide +kernel)
theorem j9427 (r : Rules) (d : Data r) : r.good 45239 48071 2003 2382 2219 :=
  r.join (g302_329_20_23 r d) (g329_352_19_21 r d) 45239 48071 (by decide +kernel)
theorem j9428 (r : Rules) (d : Data r) : r.good 45977 47492 1627 2382 4166 :=
  r.join (j9426 r d) (j9427 r d) 45977 47492 (by decide +kernel)
theorem j9429 (r : Rules) (d : Data r) : r.good 44842 48134 2707 3674 5583 :=
  r.join (g392_452_14_17 r d) (g452_512_12_14 r d) 44842 48134 (by decide +kernel)
theorem j9430 (r : Rules) (d : Data r) : r.good 45883 47659 2383 3674 7393 :=
  r.join (g352_392_17_19 r d) (j9429 r d) 45883 47659 (by decide +kernel)
theorem j9431 (r : Rules) (d : Data r) : r.good 45977 47492 1627 3674 11559 :=
  r.join (j9428 r d) (j9430 r d) 45977 47492 (by decide +kernel)
theorem j9432 (r : Rules) (d : Data r) : r.good 46227 47254 727 3674 16353 :=
  r.join (j9425 r d) (j9431 r d) 46227 47254 (by decide +kernel)
theorem j9433 (r : Rules) (d : Data r) : r.good 42831 47800 3677 8168 25570 :=
  r.join (j9301 r d) (g768_1024_5_8 r d) 42831 47800 (by decide +kernel)
theorem j9434 (r : Rules) (d : Data r) : r.good 46227 47254 727 8168 41923 :=
  r.join (j9432 r d) (j9433 r d) 46227 47254 (by decide +kernel)
theorem j9435 (r : Rules) (d : Data r) : r.good 46047 51667 12917 17882 28469 :=
  r.join (g1536_1792_3_3 r d) (g1792_2048_2_3 r d) 46047 51667 (by decide +kernel)
theorem j9436 (r : Rules) (d : Data r) : r.good 46047 49025 8171 17882 55803 :=
  r.join (j9149 r d) (j9435 r d) 46047 49025 (by decide +kernel)
theorem j9437 (r : Rules) (d : Data r) : r.good 46227 47254 727 17882 97726 :=
  r.join (j9434 r d) (j9436 r d) 46227 47254 (by decide +kernel)
theorem j9438 (r : Rules) (d : Data r) : r.good 45922 53672 17891 22962 29314 :=
  r.join (g2048_2304_2_2 r d) (g2304_2560_2_2 r d) 45922 53672 (by decide +kernel)
theorem j9439 (r : Rules) (d : Data r) : r.good 45922 51177 17891 28184 59293 :=
  r.join (j9438 r d) (j9404 r d) 45922 51177 (by decide +kernel)
theorem j9440 (r : Rules) (d : Data r) : r.good 45922 51177 17891 38892 120838 :=
  r.join (j9439 r d) (j8992 r d) 45922 51177 (by decide +kernel)
theorem j9441 (r : Rules) (d : Data r) : r.good 46227 47254 727 38892 218564 :=
  r.join (j9437 r d) (j9440 r d) 46227 47254 (by decide +kernel)
theorem j9442 (r : Rules) (d : Data r) : r.good 46273 77805 38903 46274 42371 :=
  r.join (j9306 r d) (g4608_4785_1_1 r d) 46273 77805 (by decide +kernel)
theorem j9443 (r : Rules) (d : Data r) : r.good 46273 47254 727 46274 260935 :=
  r.join (j9441 r d) (j9442 r d) 46273 47254 (by decide +kernel)
theorem block240 (r : Rules) (d : Data r) : r.cover 46277 47251 :=
  r.finish (j9443 r d) 46277 47251 51 (by decide +kernel)
theorem j9444 (r : Rules) (d : Data r) : r.good 47220 47942 739 788 267 :=
  r.join (g129_133_62_64 r d) (g133_137_60_62 r d) 47220 47942 (by decide +kernel)
theorem j9445 (r : Rules) (d : Data r) : r.good 47050 47767 853 942 509 :=
  r.join (g145_152_53_55 r d) (g152_159_50_53 r d) 47050 47767 (by decide +kernel)
theorem j9446 (r : Rules) (d : Data r) : r.good 47050 47767 797 942 818 :=
  r.join (g137_145_56_59 r d) (j9445 r d) 47050 47767 (by decide +kernel)
theorem j9447 (r : Rules) (d : Data r) : r.good 47220 47767 739 942 1085 :=
  r.join (j9444 r d) (j9446 r d) 47220 47767 (by decide +kernel)
theorem j9448 (r : Rules) (d : Data r) : r.good 46772 47855 997 1130 803 :=
  r.join (g166_178_44_47 r d) (g178_188_41_44 r d) 46772 47855 (by decide +kernel)
theorem j9449 (r : Rules) (d : Data r) : r.good 46772 47855 947 1130 1080 :=
  r.join (g159_166_47_50 r d) (j9448 r d) 46772 47855 (by decide +kernel)
theorem j9450 (r : Rules) (d : Data r) : r.good 47220 47767 739 1130 2165 :=
  r.join (j9447 r d) (j9449 r d) 47220 47767 (by decide +kernel)
theorem j9451 (r : Rules) (d : Data r) : r.good 46908 48341 1151 1304 861 :=
  r.join (g188_197_38_41 r d) (g197_212_36_39 r d) 46908 48341 (by decide +kernel)
theorem j9452 (r : Rules) (d : Data r) : r.good 47213 48517 1427 1622 1268 :=
  r.join (g223_240_31_33 r d) (g240_256_29_31 r d) 47213 48517 (by decide +kernel)
theorem j9453 (r : Rules) (d : Data r) : r.good 47213 48358 1307 1622 1726 :=
  r.join (g212_223_33_36 r d) (j9452 r d) 47213 48358 (by decide +kernel)
theorem j9454 (r : Rules) (d : Data r) : r.good 47213 48341 1151 1622 2587 :=
  r.join (j9451 r d) (j9453 r d) 47213 48341 (by decide +kernel)
theorem j9455 (r : Rules) (d : Data r) : r.good 47220 47767 739 1622 4752 :=
  r.join (j9450 r d) (j9454 r d) 47220 47767 (by decide +kernel)
theorem j9456 (r : Rules) (d : Data r) : r.good 46925 48809 1627 1878 1335 :=
  r.join (g256_272_26_29 r d) (g272_287_25_27 r d) 46925 48809 (by decide +kernel)
theorem j9457 (r : Rules) (d : Data r) : r.good 46925 48809 1627 2100 2474 :=
  r.join (j9456 r d) (g287_316_22_25 r d) 46925 48809 (by decide +kernel)
theorem j9458 (r : Rules) (d : Data r) : r.good 46987 48552 1627 2474 4662 :=
  r.join (j9457 r d) (g316_365_19_22 r d) 46987 48552 (by decide +kernel)
theorem j9459 (r : Rules) (d : Data r) : r.good 45514 48794 2777 3674 5127 :=
  r.join (g402_457_14_17 r d) (g457_512_12_14 r d) 45514 48794 (by decide +kernel)
theorem j9460 (r : Rules) (d : Data r) : r.good 47039 48794 2477 3674 6809 :=
  r.join (g365_402_17_19 r d) (j9459 r d) 47039 48794 (by decide +kernel)
theorem j9461 (r : Rules) (d : Data r) : r.good 47039 48552 1627 3674 11471 :=
  r.join (j9458 r d) (j9460 r d) 47039 48552 (by decide +kernel)
theorem j9462 (r : Rules) (d : Data r) : r.good 47220 47767 739 3674 16223 :=
  r.join (j9455 r d) (j9461 r d) 47220 47767 (by decide +kernel)
theorem j9463 (r : Rules) (d : Data r) : r.good 46808 47800 3677 5852 12497 :=
  r.join (g512_640_9_12 r d) (g640_768_8_9 r d) 46808 47800 (by decide +kernel)
theorem j9464 (r : Rules) (d : Data r) : r.good 46808 47800 3677 8168 25570 :=
  r.join (j9463 r d) (g768_1024_5_8 r d) 46808 47800 (by decide +kernel)
theorem j9465 (r : Rules) (d : Data r) : r.good 47220 47767 739 8168 41793 :=
  r.join (j9462 r d) (j9464 r d) 47220 47767 (by decide +kernel)
theorem j9466 (r : Rules) (d : Data r) : r.good 47220 47767 739 17882 97596 :=
  r.join (j9465 r d) (j9436 r d) 47220 47767 (by decide +kernel)
theorem j9467 (r : Rules) (d : Data r) : r.good 47220 47767 739 38892 218434 :=
  r.join (j9466 r d) (j9440 r d) 47220 47767 (by decide +kernel)
theorem j9468 (r : Rules) (d : Data r) : r.good 47251 88557 44279 47252 16285 :=
  r.join (g4608_4864_1_1 r d) (g4864_4871_1_1 r d) 47251 88557 (by decide +kernel)
theorem j9469 (r : Rules) (d : Data r) : r.good 47251 77805 38903 47252 47706 :=
  r.join (j9306 r d) (j9468 r d) 47251 77805 (by decide +kernel)
theorem j9470 (r : Rules) (d : Data r) : r.good 47251 47767 739 47252 266140 :=
  r.join (j9467 r d) (j9469 r d) 47251 47767 (by decide +kernel)
theorem block241 (r : Rules) (d : Data r) : r.cover 47252 47739 :=
  r.finish (j9470 r d) 47252 47739 51 (by decide +kernel)
theorem j9471 (r : Rules) (d : Data r) : r.good 47734 48446 769 824 307 :=
  r.join (g134_138_59_62 r d) (g138_142_58_59 r d) 47734 48446 (by decide +kernel)
theorem j9472 (r : Rules) (d : Data r) : r.good 47734 48294 743 824 421 :=
  r.join (g130_134_62_64 r d) (j9471 r d) 47734 48294 (by decide +kernel)
theorem j9473 (r : Rules) (d : Data r) : r.good 47350 48848 857 948 509 :=
  r.join (g146_153_53_56 r d) (g153_160_50_53 r d) 47350 48848 (by decide +kernel)
theorem j9474 (r : Rules) (d : Data r) : r.good 47350 48792 827 948 664 :=
  r.join (g142_146_55_58 r d) (j9473 r d) 47350 48792 (by decide +kernel)
theorem j9475 (r : Rules) (d : Data r) : r.good 47734 48294 743 948 1085 :=
  r.join (j9472 r d) (j9474 r d) 47734 48294 (by decide +kernel)
theorem j9476 (r : Rules) (d : Data r) : r.good 47568 48602 953 1032 477 :=
  r.join (g160_166_48_50 r d) (g166_172_46_48 r d) 47568 48602 (by decide +kernel)
theorem j9477 (r : Rules) (d : Data r) : r.good 47568 48550 953 1098 919 :=
  r.join (j9476 r d) (g172_183_43_46 r d) 47568 48550 (by decide +kernel)
theorem j9478 (r : Rules) (d : Data r) : r.good 47734 48294 743 1098 2004 :=
  r.join (j9475 r d) (j9477 r d) 47734 48294 (by decide +kernel)
theorem j9479 (r : Rules) (d : Data r) : r.good 47556 48242 1187 1322 864 :=
  r.join (g193_201_38_40 r d) (g201_215_36_38 r d) 47556 48242 (by decide +kernel)
theorem j9480 (r : Rules) (d : Data r) : r.good 47556 48242 1103 1322 1229 :=
  r.join (g183_193_40_43 r d) (j9479 r d) 47556 48242 (by decide +kernel)
theorem j9481 (r : Rules) (d : Data r) : r.good 47461 48925 1439 1622 1141 :=
  r.join (g226_241_31_33 r d) (g241_256_29_31 r d) 47461 48925 (by decide +kernel)
theorem j9482 (r : Rules) (d : Data r) : r.good 47461 48925 1327 1622 1600 :=
  r.join (g215_226_33_36 r d) (j9481 r d) 47461 48925 (by decide +kernel)
theorem j9483 (r : Rules) (d : Data r) : r.good 47556 48242 1103 1622 2829 :=
  r.join (j9480 r d) (j9482 r d) 47556 48242 (by decide +kernel)
theorem j9484 (r : Rules) (d : Data r) : r.good 47734 48242 743 1622 4833 :=
  r.join (j9478 r d) (j9483 r d) 47734 48242 (by decide +kernel)
theorem j9485 (r : Rules) (d : Data r) : r.good 47331 48809 1627 1878 1335 :=
  r.join (g256_272_27_29 r d) (g272_287_25_27 r d) 47331 48809 (by decide +kernel)
theorem j9486 (r : Rules) (d : Data r) : r.good 47331 48809 1627 2100 2474 :=
  r.join (j9485 r d) (g287_316_22_25 r d) 47331 48809 (by decide +kernel)
theorem j9487 (r : Rules) (d : Data r) : r.good 47331 48552 1627 2474 4662 :=
  r.join (j9486 r d) (g316_365_19_22 r d) 47331 48552 (by decide +kernel)
theorem j9488 (r : Rules) (d : Data r) : r.good 47331 48552 1627 3674 11471 :=
  r.join (j9487 r d) (j9460 r d) 47331 48552 (by decide +kernel)
theorem j9489 (r : Rules) (d : Data r) : r.good 47734 48242 743 3674 16304 :=
  r.join (j9484 r d) (j9488 r d) 47734 48242 (by decide +kernel)
theorem j9490 (r : Rules) (d : Data r) : r.good 47590 51477 3677 5852 12497 :=
  r.join (g512_640_10_13 r d) (g640_768_8_10 r d) 47590 51477 (by decide +kernel)
theorem j9491 (r : Rules) (d : Data r) : r.good 47590 51477 3677 8168 25570 :=
  r.join (j9490 r d) (g768_1024_5_8 r d) 47590 51477 (by decide +kernel)
theorem j9492 (r : Rules) (d : Data r) : r.good 47734 48242 743 8168 41874 :=
  r.join (j9489 r d) (j9491 r d) 47734 48242 (by decide +kernel)
theorem j9493 (r : Rules) (d : Data r) : r.good 47734 48242 743 17882 97677 :=
  r.join (j9492 r d) (j9436 r d) 47734 48242 (by decide +kernel)
theorem j9494 (r : Rules) (d : Data r) : r.good 47734 48242 743 38892 218515 :=
  r.join (j9493 r d) (j9440 r d) 47734 48242 (by decide +kernel)
theorem j9495 (r : Rules) (d : Data r) : r.good 47737 88557 44279 47738 19330 :=
  r.join (g4608_4864_1_1 r d) (g4864_4920_1_1 r d) 47737 88557 (by decide +kernel)
theorem j9496 (r : Rules) (d : Data r) : r.good 47737 77805 38903 47738 50751 :=
  r.join (j9306 r d) (j9495 r d) 47737 77805 (by decide +kernel)
theorem j9497 (r : Rules) (d : Data r) : r.good 47737 48242 743 47738 269266 :=
  r.join (j9494 r d) (j9496 r d) 47737 48242 (by decide +kernel)
theorem block242 (r : Rules) (d : Data r) : r.cover 47740 48226 :=
  r.finish (j9497 r d) 47740 48226 51 (by decide +kernel)
theorem j9498 (r : Rules) (d : Data r) : r.good 47926 49204 757 812 307 :=
  r.join (g132_136_62_64 r d) (g136_140_59_62 r d) 47926 49204 (by decide +kernel)
theorem j9499 (r : Rules) (d : Data r) : r.good 47788 49671 863 920 274 :=
  r.join (g148_152_54_57 r d) (g152_156_52_55 r d) 47788 49671 (by decide +kernel)
theorem j9500 (r : Rules) (d : Data r) : r.good 48104 49259 821 920 584 :=
  r.join (g140_148_56_59 r d) (j9499 r d) 48104 49259 (by decide +kernel)
theorem j9501 (r : Rules) (d : Data r) : r.good 48104 49204 757 920 891 :=
  r.join (j9498 r d) (j9500 r d) 48104 49204 (by decide +kernel)
theorem j9502 (r : Rules) (d : Data r) : r.good 47611 49236 929 1014 476 :=
  r.join (g156_163_49_52 r d) (g163_169_47_50 r d) 47611 49236 (by decide +kernel)
theorem j9503 (r : Rules) (d : Data r) : r.good 48031 49396 1019 1118 683 :=
  r.join (g169_175_45_48 r d) (g175_186_43_46 r d) 48031 49396 (by decide +kernel)
theorem j9504 (r : Rules) (d : Data r) : r.good 48031 49236 929 1118 1159 :=
  r.join (j9502 r d) (j9503 r d) 48031 49236 (by decide +kernel)
theorem j9505 (r : Rules) (d : Data r) : r.good 48104 49204 757 1118 2050 :=
  r.join (j9501 r d) (j9504 r d) 48104 49204 (by decide +kernel)
theorem j9506 (r : Rules) (d : Data r) : r.good 48137 49240 1123 1302 942 :=
  r.join (g186_195_40_43 r d) (g195_211_37_40 r d) 48137 49240 (by decide +kernel)
theorem j9507 (r : Rules) (d : Data r) : r.good 47776 49211 1367 1622 1561 :=
  r.join (g217_237_32_35 r d) (g237_256_29_32 r d) 47776 49211 (by decide +kernel)
theorem j9508 (r : Rules) (d : Data r) : r.good 47776 49211 1303 1622 1809 :=
  r.join (g211_217_35_37 r d) (j9507 r d) 47776 49211 (by decide +kernel)
theorem j9509 (r : Rules) (d : Data r) : r.good 48137 49211 1123 1622 2751 :=
  r.join (j9506 r d) (j9508 r d) 48137 49211 (by decide +kernel)
theorem j9510 (r : Rules) (d : Data r) : r.good 48137 49204 757 1622 4801 :=
  r.join (j9505 r d) (j9509 r d) 48137 49204 (by decide +kernel)
theorem j9511 (r : Rules) (d : Data r) : r.good 47976 49251 1627 2000 1947 :=
  r.join (g256_272_27_30 r d) (g272_302_24_27 r d) 47976 49251 (by decide +kernel)
theorem j9512 (r : Rules) (d : Data r) : r.good 47620 50074 2003 2382 2219 :=
  r.join (g302_329_21_24 r d) (g329_352_20_22 r d) 47620 50074 (by decide +kernel)
theorem j9513 (r : Rules) (d : Data r) : r.good 47976 49251 1627 2382 4166 :=
  r.join (j9511 r d) (j9512 r d) 47976 49251 (by decide +kernel)
theorem j9514 (r : Rules) (d : Data r) : r.good 48045 51343 2707 3674 5583 :=
  r.join (g392_452_15_18 r d) (g452_512_13_15 r d) 48045 51343 (by decide +kernel)
theorem j9515 (r : Rules) (d : Data r) : r.good 48045 50042 2383 3674 7393 :=
  r.join (g352_392_17_20 r d) (j9514 r d) 48045 50042 (by decide +kernel)
theorem j9516 (r : Rules) (d : Data r) : r.good 48045 49251 1627 3674 11559 :=
  r.join (j9513 r d) (j9515 r d) 48045 49251 (by decide +kernel)
theorem j9517 (r : Rules) (d : Data r) : r.good 48137 49204 757 3674 16360 :=
  r.join (j9510 r d) (j9516 r d) 48137 49204 (by decide +kernel)
theorem j9518 (r : Rules) (d : Data r) : r.good 48137 49204 757 8168 41930 :=
  r.join (j9517 r d) (j9491 r d) 48137 49204 (by decide +kernel)
theorem j9519 (r : Rules) (d : Data r) : r.good 41852 52384 8171 12912 27334 :=
  r.join (g1024_1280_4_6 r d) (g1280_1536_3_4 r d) 41852 52384 (by decide +kernel)
theorem j9520 (r : Rules) (d : Data r) : r.good 46047 51667 8171 17882 55803 :=
  r.join (j9519 r d) (j9435 r d) 46047 51667 (by decide +kernel)
theorem j9521 (r : Rules) (d : Data r) : r.good 48137 49204 757 17882 97733 :=
  r.join (j9518 r d) (j9520 r d) 48137 49204 (by decide +kernel)
theorem j9522 (r : Rules) (d : Data r) : r.good 48137 49204 757 38892 218571 :=
  r.join (j9521 r d) (j9440 r d) 48137 49204 (by decide +kernel)
theorem j9523 (r : Rules) (d : Data r) : r.good 48221 88557 44279 48222 22005 :=
  r.join (g4608_4864_1_1 r d) (g4864_4963_1_1 r d) 48221 88557 (by decide +kernel)
theorem j9524 (r : Rules) (d : Data r) : r.good 48221 77805 38903 48222 53426 :=
  r.join (j9306 r d) (j9523 r d) 48221 77805 (by decide +kernel)
theorem j9525 (r : Rules) (d : Data r) : r.good 48221 49204 757 48222 271997 :=
  r.join (j9522 r d) (j9524 r d) 48221 49204 (by decide +kernel)
theorem block243 (r : Rules) (d : Data r) : r.cover 48227 49201 :=
  r.finish (j9525 r d) 48227 49201 51 (by decide +kernel)
theorem j9526 (r : Rules) (d : Data r) : r.good 48794 50210 773 822 230 :=
  r.join (g135_137_62_64 r d) (g137_141_59_62 r d) 48794 50210 (by decide +kernel)
theorem j9527 (r : Rules) (d : Data r) : r.good 48785 50791 877 930 313 :=
  r.join (g149_153_55_57 r d) (g153_157_52_55 r d) 48785 50791 (by decide +kernel)
theorem j9528 (r : Rules) (d : Data r) : r.good 49191 50202 823 930 624 :=
  r.join (g141_149_57_60 r d) (j9527 r d) 49191 50202 (by decide +kernel)
theorem j9529 (r : Rules) (d : Data r) : r.good 49191 50202 773 930 854 :=
  r.join (j9526 r d) (j9528 r d) 49191 50202 (by decide +kernel)
theorem j9530 (r : Rules) (d : Data r) : r.good 48912 50597 937 1020 476 :=
  r.join (g157_164_50_53 r d) (g164_170_48_51 r d) 48912 50597 (by decide +kernel)
theorem j9531 (r : Rules) (d : Data r) : r.good 49148 50927 1021 1118 643 :=
  r.join (g170_176_46_49 r d) (g176_186_44_47 r d) 49148 50927 (by decide +kernel)
theorem j9532 (r : Rules) (d : Data r) : r.good 49148 50597 937 1118 1119 :=
  r.join (j9530 r d) (j9531 r d) 49148 50597 (by decide +kernel)
theorem j9533 (r : Rules) (d : Data r) : r.good 49191 50202 773 1118 1973 :=
  r.join (j9529 r d) (j9532 r d) 49191 50202 (by decide +kernel)
theorem j9534 (r : Rules) (d : Data r) : r.good 48996 50359 1201 1362 824 :=
  r.join (g195_203_39_41 r d) (g203_217_36_39 r d) 48996 50359 (by decide +kernel)
theorem j9535 (r : Rules) (d : Data r) : r.good 48996 50359 1123 1362 1149 :=
  r.join (g186_195_41_44 r d) (j9534 r d) 48996 50359 (by decide +kernel)
theorem j9536 (r : Rules) (d : Data r) : r.good 48630 50644 1447 1622 1100 :=
  r.join (g227_242_31_34 r d) (g242_256_30_32 r d) 48630 50644 (by decide +kernel)
theorem j9537 (r : Rules) (d : Data r) : r.good 48926 50578 1367 1622 1518 :=
  r.join (g217_227_34_36 r d) (j9536 r d) 48926 50578 (by decide +kernel)
theorem j9538 (r : Rules) (d : Data r) : r.good 48996 50359 1123 1622 2667 :=
  r.join (j9535 r d) (j9537 r d) 48996 50359 (by decide +kernel)
theorem j9539 (r : Rules) (d : Data r) : r.good 49191 50202 773 1622 4640 :=
  r.join (j9533 r d) (j9538 r d) 49191 50202 (by decide +kernel)
theorem j9540 (r : Rules) (d : Data r) : r.good 49084 50436 1627 1878 1335 :=
  r.join (g256_272_28_30 r d) (g272_287_26_28 r d) 49084 50436 (by decide +kernel)
theorem j9541 (r : Rules) (d : Data r) : r.good 49084 50436 1627 2100 2518 :=
  r.join (j9540 r d) (g287_316_23_26 r d) 49084 50436 (by decide +kernel)
theorem j9542 (r : Rules) (d : Data r) : r.good 48237 50663 2111 2660 3048 :=
  r.join (g316_341_21_23 r d) (g341_384_18_21 r d) 48237 50663 (by decide +kernel)
theorem j9543 (r : Rules) (d : Data r) : r.good 49084 50436 1627 2660 5566 :=
  r.join (j9541 r d) (j9542 r d) 49084 50436 (by decide +kernel)
theorem j9544 (r : Rules) (d : Data r) : r.good 47749 50596 2663 3674 5903 :=
  r.join (g384_448_15_18 r d) (g448_512_13_15 r d) 47749 50596 (by decide +kernel)
theorem j9545 (r : Rules) (d : Data r) : r.good 49084 50436 1627 3674 11469 :=
  r.join (j9543 r d) (j9544 r d) 49084 50436 (by decide +kernel)
theorem j9546 (r : Rules) (d : Data r) : r.good 49191 50202 773 3674 16109 :=
  r.join (j9539 r d) (j9545 r d) 49191 50202 (by decide +kernel)
theorem j9547 (r : Rules) (d : Data r) : r.good 49002 51477 3677 8168 25570 :=
  r.join (j9490 r d) (g768_1024_6_8 r d) 49002 51477 (by decide +kernel)
theorem j9548 (r : Rules) (d : Data r) : r.good 49191 50202 773 8168 41679 :=
  r.join (j9546 r d) (j9547 r d) 49191 50202 (by decide +kernel)
theorem j9549 (r : Rules) (d : Data r) : r.good 49191 50202 773 17882 97482 :=
  r.join (j9548 r d) (j9520 r d) 49191 50202 (by decide +kernel)
theorem j9550 (r : Rules) (d : Data r) : r.good 49191 50202 773 38892 218320 :=
  r.join (j9549 r d) (j9440 r d) 49191 50202 (by decide +kernel)
theorem j9551 (r : Rules) (d : Data r) : r.good 49201 88557 44279 49202 27860 :=
  r.join (g4608_4864_1_1 r d) (g4864_5057_1_1 r d) 49201 88557 (by decide +kernel)
theorem j9552 (r : Rules) (d : Data r) : r.good 49201 77805 38903 49202 59281 :=
  r.join (j9306 r d) (j9551 r d) 49201 77805 (by decide +kernel)
theorem j9553 (r : Rules) (d : Data r) : r.good 49201 50202 773 49202 277601 :=
  r.join (j9550 r d) (j9552 r d) 49201 50202 (by decide +kernel)
theorem block244 (r : Rules) (d : Data r) : r.cover 49202 50176 :=
  r.finish (j9553 r d) 49202 50176 51 (by decide +kernel)
theorem j9554 (r : Rules) (d : Data r) : r.good 49740 51154 787 830 270 :=
  r.join (g136_140_61_64 r d) (g140_144_60_62 r d) 49740 51154 (by decide +kernel)
theorem j9555 (r : Rules) (d : Data r) : r.good 49822 51178 839 884 311 :=
  r.join (g144_148_58_60 r d) (g148_152_56_59 r d) 49822 51178 (by decide +kernel)
theorem j9556 (r : Rules) (d : Data r) : r.good 49626 51445 887 948 235 :=
  r.join (g152_156_54_57 r d) (g156_160_52_55 r d) 49626 51445 (by decide +kernel)
theorem j9557 (r : Rules) (d : Data r) : r.good 49822 51178 839 948 546 :=
  r.join (j9555 r d) (j9556 r d) 49822 51178 (by decide +kernel)
theorem j9558 (r : Rules) (d : Data r) : r.good 49822 51154 787 948 816 :=
  r.join (j9554 r d) (j9557 r d) 49822 51154 (by decide +kernel)
theorem j9559 (r : Rules) (d : Data r) : r.good 49550 51461 953 1032 437 :=
  r.join (g160_166_50_53 r d) (g166_172_48_51 r d) 49550 51461 (by decide +kernel)
theorem j9560 (r : Rules) (d : Data r) : r.good 49961 51311 1033 1130 644 :=
  r.join (g172_178_47_49 r d) (g178_188_44_47 r d) 49961 51311 (by decide +kernel)
theorem j9561 (r : Rules) (d : Data r) : r.good 49961 51311 953 1130 1081 :=
  r.join (j9559 r d) (j9560 r d) 49961 51311 (by decide +kernel)
theorem j9562 (r : Rules) (d : Data r) : r.good 49961 51154 787 1130 1897 :=
  r.join (j9558 r d) (j9561 r d) 49961 51154 (by decide +kernel)
theorem j9563 (r : Rules) (d : Data r) : r.good 49803 51159 1217 1368 783 :=
  r.join (g197_205_39_42 r d) (g205_218_36_39 r d) 49803 51159 (by decide +kernel)
theorem j9564 (r : Rules) (d : Data r) : r.good 49803 51159 1151 1368 1109 :=
  r.join (g188_197_41_44 r d) (j9563 r d) 49803 51159 (by decide +kernel)
theorem j9565 (r : Rules) (d : Data r) : r.good 49376 52235 1451 1622 1100 :=
  r.join (g228_242_32_35 r d) (g242_256_30_33 r d) 49376 52235 (by decide +kernel)
theorem j9566 (r : Rules) (d : Data r) : r.good 49376 52173 1373 1622 1518 :=
  r.join (g218_228_34_37 r d) (j9565 r d) 49376 52173 (by decide +kernel)
theorem j9567 (r : Rules) (d : Data r) : r.good 49803 51159 1151 1622 2627 :=
  r.join (j9564 r d) (j9566 r d) 49803 51159 (by decide +kernel)
theorem j9568 (r : Rules) (d : Data r) : r.good 49961 51154 787 1622 4524 :=
  r.join (j9562 r d) (j9567 r d) 49961 51154 (by decide +kernel)
theorem j9569 (r : Rules) (d : Data r) : r.good 49084 52063 1627 1878 1335 :=
  r.join (g256_272_28_31 r d) (g272_287_26_29 r d) 49084 52063 (by decide +kernel)
theorem j9570 (r : Rules) (d : Data r) : r.good 49975 52063 1627 2000 1990 :=
  r.join (j9569 r d) (g287_302_25_27 r d) 49975 52063 (by decide +kernel)
theorem j9571 (r : Rules) (d : Data r) : r.good 50001 52077 2003 2382 2174 :=
  r.join (g302_329_22_25 r d) (g329_352_21_23 r d) 50001 52077 (by decide +kernel)
theorem j9572 (r : Rules) (d : Data r) : r.good 50001 52063 1627 2382 4164 :=
  r.join (j9570 r d) (j9571 r d) 50001 52063 (by decide +kernel)
theorem j9573 (r : Rules) (d : Data r) : r.good 48582 51343 2383 3674 7393 :=
  r.join (g352_392_18_21 r d) (j9514 r d) 48582 51343 (by decide +kernel)
theorem j9574 (r : Rules) (d : Data r) : r.good 50001 51343 1627 3674 11557 :=
  r.join (j9572 r d) (j9573 r d) 50001 51343 (by decide +kernel)
theorem j9575 (r : Rules) (d : Data r) : r.good 50001 51154 787 3674 16081 :=
  r.join (j9568 r d) (j9574 r d) 50001 51154 (by decide +kernel)
theorem j9576 (r : Rules) (d : Data r) : r.good 50001 51154 787 8168 41651 :=
  r.join (j9575 r d) (j9547 r d) 50001 51154 (by decide +kernel)
theorem j9577 (r : Rules) (d : Data r) : r.good 50001 51154 787 17882 97454 :=
  r.join (j9576 r d) (j9520 r d) 50001 51154 (by decide +kernel)
theorem j9578 (r : Rules) (d : Data r) : r.good 50001 51154 787 38892 218292 :=
  r.join (j9577 r d) (j9440 r d) 50001 51154 (by decide +kernel)
theorem j9579 (r : Rules) (d : Data r) : r.good 49871 88557 44279 49872 31790 :=
  r.join (g4608_4864_1_1 r d) (g4864_5120_1_1 r d) 49871 88557 (by decide +kernel)
theorem j9580 (r : Rules) (d : Data r) : r.good 49871 77805 38903 49872 63211 :=
  r.join (j9306 r d) (j9579 r d) 49871 77805 (by decide +kernel)
theorem j9581 (r : Rules) (d : Data r) : r.good 50177 77805 38903 50178 65209 :=
  r.join (j9580 r d) (g5120_5152_1_1 r d) 50177 77805 (by decide +kernel)
theorem j9582 (r : Rules) (d : Data r) : r.good 50177 51154 787 50178 283501 :=
  r.join (j9578 r d) (j9581 r d) 50177 51154 (by decide +kernel)
theorem block245 (r : Rules) (d : Data r) : r.cover 50177 51151 :=
  r.finish (j9582 r d) 50177 51151 51 (by decide +kernel)
theorem j9583 (r : Rules) (d : Data r) : r.good 51026 52584 809 830 231 :=
  r.join (g138_142_62_64 r d) (g142_144_61_63 r d) 51026 52584 (by decide +kernel)
theorem j9584 (r : Rules) (d : Data r) : r.good 50681 52642 839 884 311 :=
  r.join (g144_148_59_62 r d) (g148_152_57_60 r d) 50681 52642 (by decide +kernel)
theorem j9585 (r : Rules) (d : Data r) : r.good 51138 52332 887 948 274 :=
  r.join (g152_156_55_58 r d) (g156_160_54_56 r d) 51138 52332 (by decide +kernel)
theorem j9586 (r : Rules) (d : Data r) : r.good 51138 52332 839 948 585 :=
  r.join (j9584 r d) (j9585 r d) 51138 52332 (by decide +kernel)
theorem j9587 (r : Rules) (d : Data r) : r.good 51138 52332 809 948 816 :=
  r.join (j9583 r d) (j9586 r d) 51138 52332 (by decide +kernel)
theorem j9588 (r : Rules) (d : Data r) : r.good 50541 52414 953 1032 437 :=
  r.join (g160_166_51_54 r d) (g166_172_49_52 r d) 50541 52414 (by decide +kernel)
theorem j9589 (r : Rules) (d : Data r) : r.good 51024 52380 1033 1130 644 :=
  r.join (g172_178_48_50 r d) (g178_188_45_48 r d) 51024 52380 (by decide +kernel)
theorem j9590 (r : Rules) (d : Data r) : r.good 51024 52380 953 1130 1081 :=
  r.join (j9588 r d) (j9589 r d) 51024 52380 (by decide +kernel)
theorem j9591 (r : Rules) (d : Data r) : r.good 51138 52332 809 1130 1897 :=
  r.join (j9587 r d) (j9590 r d) 51138 52332 (by decide +kernel)
theorem j9592 (r : Rules) (d : Data r) : r.good 50946 52330 1151 1304 943 :=
  r.join (g188_197_42_45 r d) (g197_212_39_42 r d) 50946 52330 (by decide +kernel)
theorem j9593 (r : Rules) (d : Data r) : r.good 50762 52173 1373 1622 1519 :=
  r.join (g218_237_34_37 r d) (g237_256_31_34 r d) 50762 52173 (by decide +kernel)
theorem j9594 (r : Rules) (d : Data r) : r.good 50762 52173 1307 1622 1768 :=
  r.join (g212_218_37_39 r d) (j9593 r d) 50762 52173 (by decide +kernel)
theorem j9595 (r : Rules) (d : Data r) : r.good 50946 52173 1151 1622 2711 :=
  r.join (j9592 r d) (j9594 r d) 50946 52173 (by decide +kernel)
theorem j9596 (r : Rules) (d : Data r) : r.good 51138 52173 809 1622 4608 :=
  r.join (j9591 r d) (j9595 r d) 51138 52173 (by decide +kernel)
theorem j9597 (r : Rules) (d : Data r) : r.good 50837 52769 1627 1878 1335 :=
  r.join (g256_272_29_32 r d) (g272_287_27_29 r d) 50837 52769 (by decide +kernel)
theorem j9598 (r : Rules) (d : Data r) : r.good 50837 52611 1627 2100 2518 :=
  r.join (j9597 r d) (g287_316_24_27 r d) 50837 52611 (by decide +kernel)
theorem j9599 (r : Rules) (d : Data r) : r.good 50534 52774 2111 2660 3048 :=
  r.join (g316_341_22_24 r d) (g341_384_19_22 r d) 50534 52774 (by decide +kernel)
theorem j9600 (r : Rules) (d : Data r) : r.good 50837 52611 1627 2660 5566 :=
  r.join (j9598 r d) (j9599 r d) 50837 52611 (by decide +kernel)
theorem j9601 (r : Rules) (d : Data r) : r.good 50704 53259 2663 3674 5903 :=
  r.join (g384_448_16_19 r d) (g448_512_13_16 r d) 50704 53259 (by decide +kernel)
theorem j9602 (r : Rules) (d : Data r) : r.good 50837 52611 1627 3674 11469 :=
  r.join (j9600 r d) (j9601 r d) 50837 52611 (by decide +kernel)
theorem j9603 (r : Rules) (d : Data r) : r.good 51138 52173 809 3674 16077 :=
  r.join (j9596 r d) (j9602 r d) 51138 52173 (by decide +kernel)
theorem j9604 (r : Rules) (d : Data r) : r.good 50210 54846 4219 5852 9440 :=
  r.join (g576_672_10_12 r d) (g672_768_8_10 r d) 50210 54846 (by decide +kernel)
theorem j9605 (r : Rules) (d : Data r) : r.good 50604 54846 3677 5852 12497 :=
  r.join (g512_576_12_14 r d) (j9604 r d) 50604 54846 (by decide +kernel)
theorem j9606 (r : Rules) (d : Data r) : r.good 50604 52712 3677 8168 25570 :=
  r.join (j9605 r d) (g768_1024_6_8 r d) 50604 52712 (by decide +kernel)
theorem j9607 (r : Rules) (d : Data r) : r.good 51138 52173 809 8168 41647 :=
  r.join (j9603 r d) (j9606 r d) 51138 52173 (by decide +kernel)
theorem j9608 (r : Rules) (d : Data r) : r.good 46047 61435 12917 17882 28469 :=
  r.join (g1536_1792_3_4 r d) (g1792_2048_2_3 r d) 46047 61435 (by decide +kernel)
theorem j9609 (r : Rules) (d : Data r) : r.good 46047 52384 8171 17882 55803 :=
  r.join (j9519 r d) (j9608 r d) 46047 52384 (by decide +kernel)
theorem j9610 (r : Rules) (d : Data r) : r.good 51138 52173 809 17882 97450 :=
  r.join (j9607 r d) (j9609 r d) 51138 52173 (by decide +kernel)
theorem j9611 (r : Rules) (d : Data r) : r.good 28183 68888 22963 28184 29979 :=
  r.join (g2560_2816_1_2 r d) (g2816_3072_1_2 r d) 28183 68888 (by decide +kernel)
theorem j9612 (r : Rules) (d : Data r) : r.good 45922 53672 17891 28184 59293 :=
  r.join (j9438 r d) (j9611 r d) 45922 53672 (by decide +kernel)
theorem j9613 (r : Rules) (d : Data r) : r.good 45922 53672 17891 38892 120838 :=
  r.join (j9612 r d) (j8992 r d) 45922 53672 (by decide +kernel)
theorem j9614 (r : Rules) (d : Data r) : r.good 51138 52173 809 38892 218288 :=
  r.join (j9610 r d) (j9613 r d) 51138 52173 (by decide +kernel)
theorem j9615 (r : Rules) (d : Data r) : r.good 51151 77805 38903 51152 70272 :=
  r.join (j9580 r d) (g5120_5233_1_1 r d) 51151 77805 (by decide +kernel)
theorem j9616 (r : Rules) (d : Data r) : r.good 51151 52173 809 51152 288560 :=
  r.join (j9614 r d) (j9615 r d) 51151 52173 (by decide +kernel)
theorem block246 (r : Rules) (d : Data r) : r.cover 51152 52126 :=
  r.finish (j9616 r d) 51152 52126 52 (by decide +kernel)
theorem j9617 (r : Rules) (d : Data r) : r.good 52097 53505 839 884 272 :=
  r.join (g144_148_60_63 r d) (g148_152_59_61 r d) 52097 53505 (by decide +kernel)
theorem j9618 (r : Rules) (d : Data r) : r.good 52085 53219 887 948 235 :=
  r.join (g152_156_56_59 r d) (g156_160_55_57 r d) 52085 53219 (by decide +kernel)
theorem j9619 (r : Rules) (d : Data r) : r.good 52097 53219 839 948 507 :=
  r.join (j9617 r d) (j9618 r d) 52097 53219 (by decide +kernel)
theorem j9620 (r : Rules) (d : Data r) : r.good 52097 53219 821 948 662 :=
  r.join (g140_144_62_64 r d) (j9619 r d) 52097 53219 (by decide +kernel)
theorem j9621 (r : Rules) (d : Data r) : r.good 51550 53367 953 1032 397 :=
  r.join (g160_166_52_55 r d) (g166_172_50_53 r d) 51550 53367 (by decide +kernel)
theorem j9622 (r : Rules) (d : Data r) : r.good 52087 53449 1033 1130 603 :=
  r.join (g172_178_49_51 r d) (g178_188_46_49 r d) 52087 53449 (by decide +kernel)
theorem j9623 (r : Rules) (d : Data r) : r.good 52087 53367 953 1130 1000 :=
  r.join (j9621 r d) (j9622 r d) 52087 53367 (by decide +kernel)
theorem j9624 (r : Rules) (d : Data r) : r.good 52097 53219 821 1130 1662 :=
  r.join (j9620 r d) (j9623 r d) 52097 53219 (by decide +kernel)
theorem j9625 (r : Rules) (d : Data r) : r.good 51702 53190 1187 1322 823 :=
  r.join (g193_201_42_44 r d) (g201_215_39_42 r d) 51702 53190 (by decide +kernel)
theorem j9626 (r : Rules) (d : Data r) : r.good 51964 53190 1151 1322 1026 :=
  r.join (g188_193_44_46 r d) (j9625 r d) 51964 53190 (by decide +kernel)
theorem j9627 (r : Rules) (d : Data r) : r.good 51872 53304 1409 1622 1393 :=
  r.join (g221_239_34_37 r d) (g239_256_32_34 r d) 51872 53304 (by decide +kernel)
theorem j9628 (r : Rules) (d : Data r) : r.good 51872 53304 1327 1622 1643 :=
  r.join (g215_221_37_40 r d) (j9627 r d) 51872 53304 (by decide +kernel)
theorem j9629 (r : Rules) (d : Data r) : r.good 51964 53190 1151 1622 2669 :=
  r.join (j9626 r d) (j9628 r d) 51964 53190 (by decide +kernel)
theorem j9630 (r : Rules) (d : Data r) : r.good 52097 53190 821 1622 4331 :=
  r.join (j9624 r d) (j9629 r d) 52097 53190 (by decide +kernel)
theorem j9631 (r : Rules) (d : Data r) : r.good 50837 53690 1627 1878 1335 :=
  r.join (g256_272_29_32 r d) (g272_287_27_30 r d) 50837 53690 (by decide +kernel)
theorem j9632 (r : Rules) (d : Data r) : r.good 51974 53690 1627 2000 1990 :=
  r.join (j9631 r d) (g287_302_26_28 r d) 51974 53690 (by decide +kernel)
theorem j9633 (r : Rules) (d : Data r) : r.good 51580 53303 2003 2580 3211 :=
  r.join (g302_329_23_26 r d) (g329_375_20_23 r d) 51580 53303 (by decide +kernel)
theorem j9634 (r : Rules) (d : Data r) : r.good 51974 53303 1627 2580 5201 :=
  r.join (j9632 r d) (j9633 r d) 51974 53303 (by decide +kernel)
theorem j9635 (r : Rules) (d : Data r) : r.good 51422 53902 2837 3674 4760 :=
  r.join (g410_461_15_18 r d) (g461_512_14_16 r d) 51422 53902 (by decide +kernel)
theorem j9636 (r : Rules) (d : Data r) : r.good 51422 53902 2591 3674 6356 :=
  r.join (g375_410_18_20 r d) (j9635 r d) 51422 53902 (by decide +kernel)
theorem j9637 (r : Rules) (d : Data r) : r.good 51974 53303 1627 3674 11557 :=
  r.join (j9634 r d) (j9636 r d) 51974 53303 (by decide +kernel)
theorem j9638 (r : Rules) (d : Data r) : r.good 52097 53190 821 3674 15888 :=
  r.join (j9630 r d) (j9637 r d) 52097 53190 (by decide +kernel)
theorem j9639 (r : Rules) (d : Data r) : r.good 50604 54846 3677 8168 25518 :=
  r.join (j9605 r d) (g768_1024_6_9 r d) 50604 54846 (by decide +kernel)
theorem j9640 (r : Rules) (d : Data r) : r.good 52097 53190 821 8168 41406 :=
  r.join (j9638 r d) (j9639 r d) 52097 53190 (by decide +kernel)
theorem j9641 (r : Rules) (d : Data r) : r.good 51644 57196 8171 12912 27334 :=
  r.join (g1024_1280_4_6 r d) (g1280_1536_4_5 r d) 51644 57196 (by decide +kernel)
theorem j9642 (r : Rules) (d : Data r) : r.good 51644 57196 8171 17882 55803 :=
  r.join (j9641 r d) (j9608 r d) 51644 57196 (by decide +kernel)
theorem j9643 (r : Rules) (d : Data r) : r.good 52097 53190 821 17882 97209 :=
  r.join (j9640 r d) (j9642 r d) 52097 53190 (by decide +kernel)
theorem j9644 (r : Rules) (d : Data r) : r.good 51166 68888 22963 28184 29979 :=
  r.join (g2560_2816_2_2 r d) (g2816_3072_1_2 r d) 51166 68888 (by decide +kernel)
theorem j9645 (r : Rules) (d : Data r) : r.good 51166 53672 17891 28184 59293 :=
  r.join (j9438 r d) (j9644 r d) 51166 53672 (by decide +kernel)
theorem j9646 (r : Rules) (d : Data r) : r.good 51166 53672 17891 38892 120838 :=
  r.join (j9645 r d) (j8992 r d) 51166 53672 (by decide +kernel)
theorem j9647 (r : Rules) (d : Data r) : r.good 52097 53190 821 38892 218047 :=
  r.join (j9643 r d) (j9646 r d) 52097 53190 (by decide +kernel)
theorem j9648 (r : Rules) (d : Data r) : r.good 52127 77805 38903 52128 76284 :=
  r.join (j9580 r d) (g5120_5329_1_1 r d) 52127 77805 (by decide +kernel)
theorem j9649 (r : Rules) (d : Data r) : r.good 52127 53190 821 52128 294331 :=
  r.join (j9647 r d) (j9648 r d) 52127 53190 (by decide +kernel)
theorem block247 (r : Rules) (d : Data r) : r.cover 52127 53101 :=
  r.finish (j9649 r d) 52127 53101 52 (by decide +kernel)
theorem j9650 (r : Rules) (d : Data r) : r.good 52980 54368 839 884 233 :=
  r.join (g144_148_61_64 r d) (g148_152_60_62 r d) 52980 54368 (by decide +kernel)
theorem j9651 (r : Rules) (d : Data r) : r.good 53032 54106 887 948 235 :=
  r.join (g152_156_57_60 r d) (g156_160_56_58 r d) 53032 54106 (by decide +kernel)
theorem j9652 (r : Rules) (d : Data r) : r.good 53032 54106 839 948 468 :=
  r.join (j9650 r d) (j9651 r d) 53032 54106 (by decide +kernel)
theorem j9653 (r : Rules) (d : Data r) : r.good 52581 54320 953 1032 437 :=
  r.join (g160_166_53_56 r d) (g166_172_51_54 r d) 52581 54320 (by decide +kernel)
theorem j9654 (r : Rules) (d : Data r) : r.good 53063 54518 1033 1130 603 :=
  r.join (g172_178_49_52 r d) (g178_188_47_50 r d) 53063 54518 (by decide +kernel)
theorem j9655 (r : Rules) (d : Data r) : r.good 53063 54320 953 1130 1040 :=
  r.join (j9653 r d) (j9654 r d) 53063 54320 (by decide +kernel)
theorem j9656 (r : Rules) (d : Data r) : r.good 53063 54106 839 1130 1508 :=
  r.join (j9652 r d) (j9655 r d) 53063 54106 (by decide +kernel)
theorem j9657 (r : Rules) (d : Data r) : r.good 52357 54764 1217 1304 576 :=
  r.join (g197_205_41_44 r d) (g205_212_40_42 r d) 52357 54764 (by decide +kernel)
theorem j9658 (r : Rules) (d : Data r) : r.good 52357 54096 1151 1304 943 :=
  r.join (g188_197_43_46 r d) (j9657 r d) 52357 54096 (by decide +kernel)
theorem j9659 (r : Rules) (d : Data r) : r.good 52462 54214 1451 1622 1100 :=
  r.join (g228_242_34_37 r d) (g242_256_32_34 r d) 52462 54214 (by decide +kernel)
theorem j9660 (r : Rules) (d : Data r) : r.good 52462 54214 1373 1622 1476 :=
  r.join (g218_228_36_39 r d) (j9659 r d) 52462 54214 (by decide +kernel)
theorem j9661 (r : Rules) (d : Data r) : r.good 52462 54214 1307 1622 1725 :=
  r.join (g212_218_38_41 r d) (j9660 r d) 52462 54214 (by decide +kernel)
theorem j9662 (r : Rules) (d : Data r) : r.good 52462 54096 1151 1622 2668 :=
  r.join (j9658 r d) (j9661 r d) 52462 54096 (by decide +kernel)
theorem j9663 (r : Rules) (d : Data r) : r.good 53063 54096 839 1622 4176 :=
  r.join (j9656 r d) (j9662 r d) 53063 54096 (by decide +kernel)
theorem j9664 (r : Rules) (d : Data r) : r.good 52590 54528 1627 1878 1335 :=
  r.join (g256_272_30_33 r d) (g272_287_28_30 r d) 52590 54528 (by decide +kernel)
theorem j9665 (r : Rules) (d : Data r) : r.good 52590 54490 1627 2100 2562 :=
  r.join (j9664 r d) (g287_316_25_28 r d) 52590 54490 (by decide +kernel)
theorem j9666 (r : Rules) (d : Data r) : r.good 52831 54885 2111 2460 2097 :=
  r.join (g316_341_23_25 r d) (g341_363_21_23 r d) 52831 54885 (by decide +kernel)
theorem j9667 (r : Rules) (d : Data r) : r.good 52831 54490 1627 2460 4659 :=
  r.join (j9665 r d) (j9666 r d) 52831 54490 (by decide +kernel)
theorem j9668 (r : Rules) (d : Data r) : r.good 52016 55300 2767 3674 5172 :=
  r.join (g401_457_16_19 r d) (g457_512_14_16 r d) 52016 55300 (by decide +kernel)
theorem j9669 (r : Rules) (d : Data r) : r.good 52307 54273 2467 3674 6898 :=
  r.join (g363_401_19_21 r d) (j9668 r d) 52307 54273 (by decide +kernel)
theorem j9670 (r : Rules) (d : Data r) : r.good 52831 54273 1627 3674 11557 :=
  r.join (j9667 r d) (j9669 r d) 52831 54273 (by decide +kernel)
theorem j9671 (r : Rules) (d : Data r) : r.good 53063 54096 839 3674 15733 :=
  r.join (j9663 r d) (j9670 r d) 53063 54096 (by decide +kernel)
theorem j9672 (r : Rules) (d : Data r) : r.good 52659 55154 3677 5852 12398 :=
  r.join (g512_640_11_14 r d) (g640_768_9_11 r d) 52659 55154 (by decide +kernel)
theorem j9673 (r : Rules) (d : Data r) : r.good 52659 55154 3677 8168 25419 :=
  r.join (j9672 r d) (g768_1024_6_9 r d) 52659 55154 (by decide +kernel)
theorem j9674 (r : Rules) (d : Data r) : r.good 53063 54096 839 8168 41152 :=
  r.join (j9671 r d) (j9673 r d) 53063 54096 (by decide +kernel)
theorem j9675 (r : Rules) (d : Data r) : r.good 52315 57196 8171 12912 27334 :=
  r.join (g1024_1280_5_6 r d) (g1280_1536_4_5 r d) 52315 57196 (by decide +kernel)
theorem j9676 (r : Rules) (d : Data r) : r.good 52315 57196 8171 17882 55803 :=
  r.join (j9675 r d) (j9608 r d) 52315 57196 (by decide +kernel)
theorem j9677 (r : Rules) (d : Data r) : r.good 53063 54096 839 17882 96955 :=
  r.join (j9674 r d) (j9676 r d) 53063 54096 (by decide +kernel)
theorem j9678 (r : Rules) (d : Data r) : r.good 45922 61220 17891 22962 29314 :=
  r.join (g2048_2304_2_3 r d) (g2304_2560_2_2 r d) 45922 61220 (by decide +kernel)
theorem j9679 (r : Rules) (d : Data r) : r.good 51166 61220 17891 28184 59293 :=
  r.join (j9678 r d) (j9644 r d) 51166 61220 (by decide +kernel)
theorem j9680 (r : Rules) (d : Data r) : r.good 51166 56401 17891 38892 120838 :=
  r.join (j9679 r d) (j8992 r d) 51166 56401 (by decide +kernel)
theorem j9681 (r : Rules) (d : Data r) : r.good 53063 54096 839 38892 217793 :=
  r.join (j9677 r d) (j9680 r d) 53063 54096 (by decide +kernel)
theorem j9682 (r : Rules) (d : Data r) : r.good 53101 99753 49877 53102 18594 :=
  r.join (g5120_5376_1_1 r d) (g5376_5417_1_1 r d) 53101 99753 (by decide +kernel)
theorem j9683 (r : Rules) (d : Data r) : r.good 53101 77805 38903 53102 81805 :=
  r.join (j9580 r d) (j9682 r d) 53101 77805 (by decide +kernel)
theorem j9684 (r : Rules) (d : Data r) : r.good 53101 54096 839 53102 299598 :=
  r.join (j9681 r d) (j9683 r d) 53101 54096 (by decide +kernel)
theorem block248 (r : Rules) (d : Data r) : r.cover 53102 54076 :=
  r.finish (j9684 r d) 53102 54076 52 (by decide +kernel)
theorem j9685 (r : Rules) (d : Data r) : r.good 53513 55570 887 938 157 :=
  r.join (g152_154_59_62 r d) (g154_158_57_60 r d) 53513 55570 (by decide +kernel)
theorem j9686 (r : Rules) (d : Data r) : r.good 53863 55444 853 938 313 :=
  r.join (g145_152_61_64 r d) (j9685 r d) 53863 55444 (by decide +kernel)
theorem j9687 (r : Rules) (d : Data r) : r.good 54065 55495 941 1022 436 :=
  r.join (g158_165_55_58 r d) (g165_171_52_55 r d) 54065 55495 (by decide +kernel)
theorem j9688 (r : Rules) (d : Data r) : r.good 53904 55275 1031 1124 563 :=
  r.join (g171_177_50_53 r d) (g177_187_48_51 r d) 53904 55275 (by decide +kernel)
theorem j9689 (r : Rules) (d : Data r) : r.good 54065 55275 941 1124 999 :=
  r.join (j9687 r d) (j9688 r d) 54065 55275 (by decide +kernel)
theorem j9690 (r : Rules) (d : Data r) : r.good 54065 55275 853 1124 1312 :=
  r.join (j9686 r d) (j9689 r d) 54065 55275 (by decide +kernel)
theorem j9691 (r : Rules) (d : Data r) : r.good 53341 55797 1213 1302 534 :=
  r.join (g196_204_42_45 r d) (g204_211_41_43 r d) 53341 55797 (by decide +kernel)
theorem j9692 (r : Rules) (d : Data r) : r.good 54045 55320 1129 1302 900 :=
  r.join (g187_196_45_48 r d) (j9691 r d) 54045 55320 (by decide +kernel)
theorem j9693 (r : Rules) (d : Data r) : r.good 54005 55763 1447 1622 1185 :=
  r.join (g227_242_35_38 r d) (g242_256_33_35 r d) 54005 55763 (by decide +kernel)
theorem j9694 (r : Rules) (d : Data r) : r.good 54005 55763 1367 1622 1561 :=
  r.join (g217_227_37_40 r d) (j9693 r d) 54005 55763 (by decide +kernel)
theorem j9695 (r : Rules) (d : Data r) : r.good 54005 55763 1303 1622 1768 :=
  r.join (g211_217_39_42 r d) (j9694 r d) 54005 55763 (by decide +kernel)
theorem j9696 (r : Rules) (d : Data r) : r.good 54045 55320 1129 1622 2668 :=
  r.join (j9692 r d) (j9695 r d) 54045 55320 (by decide +kernel)
theorem j9697 (r : Rules) (d : Data r) : r.good 54065 55275 853 1622 3980 :=
  r.join (j9690 r d) (j9696 r d) 54065 55275 (by decide +kernel)
theorem j9698 (r : Rules) (d : Data r) : r.good 52590 55317 1627 1878 1292 :=
  r.join (g256_272_30_33 r d) (g272_287_28_31 r d) 52590 55317 (by decide +kernel)
theorem j9699 (r : Rules) (d : Data r) : r.good 53973 55317 1627 2000 1947 :=
  r.join (j9698 r d) (g287_302_27_29 r d) 53973 55317 (by decide +kernel)
theorem j9700 (r : Rules) (d : Data r) : r.good 53112 55524 2003 2382 2174 :=
  r.join (g302_329_24_27 r d) (g329_352_22_24 r d) 53112 55524 (by decide +kernel)
theorem j9701 (r : Rules) (d : Data r) : r.good 53973 55317 1627 2382 4121 :=
  r.join (j9699 r d) (j9700 r d) 53973 55317 (by decide +kernel)
theorem j9702 (r : Rules) (d : Data r) : r.good 53980 56846 2383 2928 3138 :=
  r.join (g352_392_20_23 r d) (g392_422_18_20 r d) 53980 56846 (by decide +kernel)
theorem j9703 (r : Rules) (d : Data r) : r.good 53168 55840 2939 3674 4209 :=
  r.join (g422_467_16_18 r d) (g467_512_14_16 r d) 53168 55840 (by decide +kernel)
theorem j9704 (r : Rules) (d : Data r) : r.good 53980 55840 2383 3674 7347 :=
  r.join (j9702 r d) (j9703 r d) 53980 55840 (by decide +kernel)
theorem j9705 (r : Rules) (d : Data r) : r.good 53980 55317 1627 3674 11468 :=
  r.join (j9701 r d) (j9704 r d) 53980 55317 (by decide +kernel)
theorem j9706 (r : Rules) (d : Data r) : r.good 54065 55275 853 3674 15448 :=
  r.join (j9697 r d) (j9705 r d) 54065 55275 (by decide +kernel)
theorem j9707 (r : Rules) (d : Data r) : r.good 54065 55154 853 8168 40867 :=
  r.join (j9706 r d) (j9673 r d) 54065 55154 (by decide +kernel)
theorem j9708 (r : Rules) (d : Data r) : r.good 53643 61435 12917 17882 28469 :=
  r.join (g1536_1792_3_4 r d) (g1792_2048_3_3 r d) 53643 61435 (by decide +kernel)
theorem j9709 (r : Rules) (d : Data r) : r.good 53643 57196 8171 17882 55803 :=
  r.join (j9675 r d) (j9708 r d) 53643 57196 (by decide +kernel)
theorem j9710 (r : Rules) (d : Data r) : r.good 54065 55154 853 17882 96670 :=
  r.join (j9707 r d) (j9709 r d) 54065 55154 (by decide +kernel)
theorem j9711 (r : Rules) (d : Data r) : r.good 54065 55154 853 38892 217508 :=
  r.join (j9710 r d) (j9680 r d) 54065 55154 (by decide +kernel)
theorem j9712 (r : Rules) (d : Data r) : r.good 54059 99753 49877 54060 24124 :=
  r.join (g5120_5376_1_1 r d) (g5376_5505_1_1 r d) 54059 99753 (by decide +kernel)
theorem j9713 (r : Rules) (d : Data r) : r.good 54059 77805 38903 54060 87335 :=
  r.join (j9580 r d) (j9712 r d) 54059 77805 (by decide +kernel)
theorem j9714 (r : Rules) (d : Data r) : r.good 54065 55154 853 54060 304843 :=
  r.join (j9711 r d) (j9713 r d) 54065 55154 (by decide +kernel)
theorem block249 (r : Rules) (d : Data r) : r.cover 54077 55051 :=
  r.finish (j9714 r d) 54077 55051 52 (by decide +kernel)
theorem j9715 (r : Rules) (d : Data r) : r.good 54420 56481 887 938 157 :=
  r.join (g152_154_60_63 r d) (g154_158_58_61 r d) 54420 56481 (by decide +kernel)
theorem j9716 (r : Rules) (d : Data r) : r.good 54746 56094 863 938 235 :=
  r.join (g148_152_62_64 r d) (j9715 r d) 54746 56094 (by decide +kernel)
theorem j9717 (r : Rules) (d : Data r) : r.good 55048 56459 941 1022 436 :=
  r.join (g158_165_56_59 r d) (g165_171_53_56 r d) 55048 56459 (by decide +kernel)
theorem j9718 (r : Rules) (d : Data r) : r.good 55037 56338 1063 1172 566 :=
  r.join (g177_187_49_52 r d) (g187_192_47_49 r d) 55037 56338 (by decide +kernel)
theorem j9719 (r : Rules) (d : Data r) : r.good 55037 56338 1031 1172 766 :=
  r.join (g171_177_51_54 r d) (j9718 r d) 55037 56338 (by decide +kernel)
theorem j9720 (r : Rules) (d : Data r) : r.good 55048 56338 941 1172 1202 :=
  r.join (j9717 r d) (j9719 r d) 55048 56338 (by decide +kernel)
theorem j9721 (r : Rules) (d : Data r) : r.good 55048 56094 863 1172 1437 :=
  r.join (j9716 r d) (j9720 r d) 55048 56094 (by decide +kernel)
theorem j9722 (r : Rules) (d : Data r) : r.good 54076 56625 1181 1284 574 :=
  r.join (g192_200_44_47 r d) (g200_207_42_45 r d) 54076 56625 (by decide +kernel)
theorem j9723 (r : Rules) (d : Data r) : r.good 54079 56715 1289 1382 455 :=
  r.join (g207_214_41_43 r d) (g214_220_39_42 r d) 54079 56715 (by decide +kernel)
theorem j9724 (r : Rules) (d : Data r) : r.good 54079 56625 1181 1382 1029 :=
  r.join (j9722 r d) (j9723 r d) 54079 56625 (by decide +kernel)
theorem j9725 (r : Rules) (d : Data r) : r.good 54215 56666 1453 1622 1101 :=
  r.join (g229_243_35_38 r d) (g243_256_33_36 r d) 54215 56666 (by decide +kernel)
theorem j9726 (r : Rules) (d : Data r) : r.good 54215 56666 1399 1622 1436 :=
  r.join (g220_229_37_40 r d) (j9725 r d) 54215 56666 (by decide +kernel)
theorem j9727 (r : Rules) (d : Data r) : r.good 54215 56625 1181 1622 2465 :=
  r.join (j9724 r d) (j9726 r d) 54215 56625 (by decide +kernel)
theorem j9728 (r : Rules) (d : Data r) : r.good 55048 56094 863 1622 3902 :=
  r.join (j9721 r d) (j9727 r d) 55048 56094 (by decide +kernel)
theorem j9729 (r : Rules) (d : Data r) : r.good 54433 56287 1627 1878 1292 :=
  r.join (g256_272_31_34 r d) (g272_287_29_31 r d) 54433 56287 (by decide +kernel)
theorem j9730 (r : Rules) (d : Data r) : r.good 54574 56287 1627 2100 2519 :=
  r.join (j9729 r d) (g287_316_26_29 r d) 54574 56287 (by decide +kernel)
theorem j9731 (r : Rules) (d : Data r) : r.good 54098 56996 2111 2460 2097 :=
  r.join (g316_341_23_26 r d) (g341_363_22_24 r d) 54098 56996 (by decide +kernel)
theorem j9732 (r : Rules) (d : Data r) : r.good 54574 56287 1627 2460 4616 :=
  r.join (j9730 r d) (j9731 r d) 54574 56287 (by decide +kernel)
theorem j9733 (r : Rules) (d : Data r) : r.good 53982 56740 2467 3000 2966 :=
  r.join (g363_401_19_22 r d) (g401_429_18_20 r d) 53982 56740 (by decide +kernel)
theorem j9734 (r : Rules) (d : Data r) : r.good 53552 57018 3001 3674 3886 :=
  r.join (g429_471_16_18 r d) (g471_512_14_16 r d) 53552 57018 (by decide +kernel)
theorem j9735 (r : Rules) (d : Data r) : r.good 53982 56740 2467 3674 6852 :=
  r.join (j9733 r d) (j9734 r d) 53982 56740 (by decide +kernel)
theorem j9736 (r : Rules) (d : Data r) : r.good 54574 56287 1627 3674 11468 :=
  r.join (j9732 r d) (j9735 r d) 54574 56287 (by decide +kernel)
theorem j9737 (r : Rules) (d : Data r) : r.good 55048 56094 863 3674 15370 :=
  r.join (j9728 r d) (j9736 r d) 55048 56094 (by decide +kernel)
theorem j9738 (r : Rules) (d : Data r) : r.good 52659 59065 4219 5852 9341 :=
  r.join (g576_672_10_13 r d) (g672_768_9_11 r d) 52659 59065 (by decide +kernel)
theorem j9739 (r : Rules) (d : Data r) : r.good 54821 58831 3677 5852 12398 :=
  r.join (g512_576_13_15 r d) (j9738 r d) 54821 58831 (by decide +kernel)
theorem j9740 (r : Rules) (d : Data r) : r.good 54821 58569 3677 8168 25419 :=
  r.join (j9739 r d) (g768_1024_6_9 r d) 54821 58569 (by decide +kernel)
theorem j9741 (r : Rules) (d : Data r) : r.good 55048 56094 863 8168 40789 :=
  r.join (j9737 r d) (j9740 r d) 55048 56094 (by decide +kernel)
theorem j9742 (r : Rules) (d : Data r) : r.good 55048 56094 863 17882 96592 :=
  r.join (j9741 r d) (j9709 r d) 55048 56094 (by decide +kernel)
theorem j9743 (r : Rules) (d : Data r) : r.good 55048 56094 863 38892 217430 :=
  r.join (j9742 r d) (j9680 r d) 55048 56094 (by decide +kernel)
theorem j9744 (r : Rules) (d : Data r) : r.good 55051 99753 49877 55052 29725 :=
  r.join (g5120_5376_1_1 r d) (g5376_5594_1_1 r d) 55051 99753 (by decide +kernel)
theorem j9745 (r : Rules) (d : Data r) : r.good 55051 77805 38903 55052 92936 :=
  r.join (j9580 r d) (j9744 r d) 55051 77805 (by decide +kernel)
theorem j9746 (r : Rules) (d : Data r) : r.good 55051 56094 863 55052 310366 :=
  r.join (j9743 r d) (j9745 r d) 55051 56094 (by decide +kernel)
theorem block250 (r : Rules) (d : Data r) : r.cover 55052 56026 :=
  r.finish (j9746 r d) 55052 56026 52 (by decide +kernel)
theorem j9747 (r : Rules) (d : Data r) : r.good 55881 57004 877 948 353 :=
  r.join (g149_153_63_64 r d) (g153_160_59_62 r d) 55881 57004 (by decide +kernel)
theorem j9748 (r : Rules) (d : Data r) : r.good 55674 57179 953 1032 357 :=
  r.join (g160_166_56_59 r d) (g166_172_54_57 r d) 55674 57179 (by decide +kernel)
theorem j9749 (r : Rules) (d : Data r) : r.good 55947 57355 1069 1130 362 :=
  r.join (g178_183_51_53 r d) (g183_188_49_51 r d) 55947 57355 (by decide +kernel)
theorem j9750 (r : Rules) (d : Data r) : r.good 55947 57355 1033 1130 522 :=
  r.join (g172_178_52_55 r d) (j9749 r d) 55947 57355 (by decide +kernel)
theorem j9751 (r : Rules) (d : Data r) : r.good 55947 57179 953 1130 879 :=
  r.join (j9748 r d) (j9750 r d) 55947 57179 (by decide +kernel)
theorem j9752 (r : Rules) (d : Data r) : r.good 55947 57004 877 1130 1232 :=
  r.join (j9747 r d) (j9751 r d) 55947 57004 (by decide +kernel)
theorem j9753 (r : Rules) (d : Data r) : r.good 54911 57198 1217 1304 535 :=
  r.join (g197_205_43_46 r d) (g205_212_42_44 r d) 54911 57198 (by decide +kernel)
theorem j9754 (r : Rules) (d : Data r) : r.good 55798 57198 1151 1304 902 :=
  r.join (g188_197_46_49 r d) (j9753 r d) 55798 57198 (by decide +kernel)
theorem j9755 (r : Rules) (d : Data r) : r.good 55548 57312 1451 1622 1143 :=
  r.join (g228_242_36_39 r d) (g242_256_34_36 r d) 55548 57312 (by decide +kernel)
theorem j9756 (r : Rules) (d : Data r) : r.good 55548 57312 1373 1622 1519 :=
  r.join (g218_228_38_41 r d) (j9755 r d) 55548 57312 (by decide +kernel)
theorem j9757 (r : Rules) (d : Data r) : r.good 55548 57312 1307 1622 1726 :=
  r.join (g212_218_40_43 r d) (j9756 r d) 55548 57312 (by decide +kernel)
theorem j9758 (r : Rules) (d : Data r) : r.good 55798 57198 1151 1622 2628 :=
  r.join (j9754 r d) (j9757 r d) 55798 57198 (by decide +kernel)
theorem j9759 (r : Rules) (d : Data r) : r.good 55947 57004 877 1622 3860 :=
  r.join (j9752 r d) (j9758 r d) 55947 57004 (by decide +kernel)
theorem j9760 (r : Rules) (d : Data r) : r.good 56001 57765 1627 1824 1031 :=
  r.join (g256_264_33_35 r d) (g264_280_30_33 r d) 56001 57765 (by decide +kernel)
theorem j9761 (r : Rules) (d : Data r) : r.good 56001 57765 1627 1950 1640 :=
  r.join (j9760 r d) (g280_295_28_31 r d) 56001 57765 (by decide +kernel)
theorem j9762 (r : Rules) (d : Data r) : r.good 55462 58130 2153 2522 2013 :=
  r.join (g323_347_23_26 r d) (g347_368_22_24 r d) 55462 58130 (by decide +kernel)
theorem j9763 (r : Rules) (d : Data r) : r.good 55718 58130 1951 2522 3201 :=
  r.join (g295_323_26_29 r d) (j9762 r d) 55718 58130 (by decide +kernel)
theorem j9764 (r : Rules) (d : Data r) : r.good 56001 57765 1627 2522 4841 :=
  r.join (j9761 r d) (j9763 r d) 56001 57765 (by decide +kernel)
theorem j9765 (r : Rules) (d : Data r) : r.good 55301 58610 2791 3674 4990 :=
  r.join (g404_458_17_20 r d) (g458_512_15_17 r d) 55301 58610 (by decide +kernel)
theorem j9766 (r : Rules) (d : Data r) : r.good 55780 58212 2531 3674 6628 :=
  r.join (g368_404_20_22 r d) (j9765 r d) 55780 58212 (by decide +kernel)
theorem j9767 (r : Rules) (d : Data r) : r.good 56001 57765 1627 3674 11469 :=
  r.join (j9764 r d) (j9766 r d) 56001 57765 (by decide +kernel)
theorem j9768 (r : Rules) (d : Data r) : r.good 56001 57004 877 3674 15329 :=
  r.join (j9759 r d) (j9767 r d) 56001 57004 (by decide +kernel)
theorem j9769 (r : Rules) (d : Data r) : r.good 55231 59065 4219 5852 9341 :=
  r.join (g576_672_11_13 r d) (g672_768_9_11 r d) 55231 59065 (by decide +kernel)
theorem j9770 (r : Rules) (d : Data r) : r.good 55231 58831 3677 5852 12398 :=
  r.join (g512_576_13_15 r d) (j9769 r d) 55231 58831 (by decide +kernel)
theorem j9771 (r : Rules) (d : Data r) : r.good 55231 58569 3677 8168 25419 :=
  r.join (j9770 r d) (g768_1024_6_9 r d) 55231 58569 (by decide +kernel)
theorem j9772 (r : Rules) (d : Data r) : r.good 56001 57004 877 8168 40748 :=
  r.join (j9768 r d) (j9771 r d) 56001 57004 (by decide +kernel)
theorem j9773 (r : Rules) (d : Data r) : r.good 56001 57004 877 17882 96551 :=
  r.join (j9772 r d) (j9709 r d) 56001 57004 (by decide +kernel)
theorem j9774 (r : Rules) (d : Data r) : r.good 33487 61741 28201 33488 30538 :=
  r.join (g3072_3328_1_2 r d) (g3328_3584_1_1 r d) 33487 61741 (by decide +kernel)
theorem j9775 (r : Rules) (d : Data r) : r.good 38891 61741 28201 38892 61545 :=
  r.join (j9774 r d) (j8991 r d) 38891 61741 (by decide +kernel)
theorem j9776 (r : Rules) (d : Data r) : r.good 51166 61220 17891 38892 120838 :=
  r.join (j9679 r d) (j9775 r d) 51166 61220 (by decide +kernel)
theorem j9777 (r : Rules) (d : Data r) : r.good 56001 57004 877 38892 217389 :=
  r.join (j9773 r d) (j9776 r d) 56001 57004 (by decide +kernel)
theorem j9778 (r : Rules) (d : Data r) : r.good 55501 99753 49877 55502 32120 :=
  r.join (g5120_5376_1_1 r d) (g5376_5632_1_1 r d) 55501 99753 (by decide +kernel)
theorem j9779 (r : Rules) (d : Data r) : r.good 56009 99753 49877 56010 35399 :=
  r.join (j9778 r d) (g5632_5684_1_1 r d) 56009 99753 (by decide +kernel)
theorem j9780 (r : Rules) (d : Data r) : r.good 56009 77805 38903 56010 98610 :=
  r.join (j9580 r d) (j9779 r d) 56009 77805 (by decide +kernel)
theorem j9781 (r : Rules) (d : Data r) : r.good 56009 57004 877 56010 315999 :=
  r.join (j9777 r d) (j9780 r d) 56009 57004 (by decide +kernel)
theorem block251 (r : Rules) (d : Data r) : r.cover 56027 57001 :=
  r.finish (j9781 r d) 56027 57001 52 (by decide +kernel)
theorem j9782 (r : Rules) (d : Data r) : r.good 56705 58132 953 1032 397 :=
  r.join (g160_166_57_60 r d) (g166_172_55_58 r d) 56705 58132 (by decide +kernel)
theorem j9783 (r : Rules) (d : Data r) : r.good 56450 58458 1069 1130 403 :=
  r.join (g178_183_51_54 r d) (g183_188_50_52 r d) 56450 58458 (by decide +kernel)
theorem j9784 (r : Rules) (d : Data r) : r.good 56450 58458 1033 1130 563 :=
  r.join (g172_178_53_56 r d) (j9783 r d) 56450 58458 (by decide +kernel)
theorem j9785 (r : Rules) (d : Data r) : r.good 56705 58132 953 1130 960 :=
  r.join (j9782 r d) (j9784 r d) 56705 58132 (by decide +kernel)
theorem j9786 (r : Rules) (d : Data r) : r.good 56820 58047 907 1130 1196 :=
  r.join (g153_160_60_63 r d) (j9785 r d) 56820 58047 (by decide +kernel)
theorem j9787 (r : Rules) (d : Data r) : r.good 56803 58138 1187 1322 822 :=
  r.join (g193_201_46_48 r d) (g201_215_43_46 r d) 56803 58138 (by decide +kernel)
theorem j9788 (r : Rules) (d : Data r) : r.good 56803 58138 1151 1322 1025 :=
  r.join (g188_193_48_50 r d) (j9787 r d) 56803 58138 (by decide +kernel)
theorem j9789 (r : Rules) (d : Data r) : r.good 56735 58359 1459 1622 1059 :=
  r.join (g230_243_36_39 r d) (g243_256_35_37 r d) 56735 58359 (by decide +kernel)
theorem j9790 (r : Rules) (d : Data r) : r.good 56735 58359 1409 1622 1352 :=
  r.join (g221_230_39_41 r d) (j9789 r d) 56735 58359 (by decide +kernel)
theorem j9791 (r : Rules) (d : Data r) : r.good 56735 58359 1327 1622 1560 :=
  r.join (g215_221_40_43 r d) (j9790 r d) 56735 58359 (by decide +kernel)
theorem j9792 (r : Rules) (d : Data r) : r.good 56803 58138 1151 1622 2585 :=
  r.join (j9788 r d) (j9791 r d) 56803 58138 (by decide +kernel)
theorem j9793 (r : Rules) (d : Data r) : r.good 56820 58047 907 1622 3781 :=
  r.join (j9786 r d) (j9792 r d) 56820 58047 (by decide +kernel)
theorem j9794 (r : Rules) (d : Data r) : r.good 56310 58046 1627 1878 1292 :=
  r.join (g256_272_32_35 r d) (g272_287_30_32 r d) 56310 58046 (by decide +kernel)
theorem j9795 (r : Rules) (d : Data r) : r.good 56673 58046 1627 2100 2563 :=
  r.join (j9794 r d) (g287_316_27_30 r d) 56673 58046 (by decide +kernel)
theorem j9796 (r : Rules) (d : Data r) : r.good 56557 59107 2111 2460 2097 :=
  r.join (g316_341_24_27 r d) (g341_363_23_25 r d) 56557 59107 (by decide +kernel)
theorem j9797 (r : Rules) (d : Data r) : r.good 56673 58046 1627 2460 4660 :=
  r.join (j9795 r d) (j9796 r d) 56673 58046 (by decide +kernel)
theorem j9798 (r : Rules) (d : Data r) : r.good 55267 58106 2767 3674 5126 :=
  r.join (g401_457_17_20 r d) (g457_512_15_17 r d) 55267 58106 (by decide +kernel)
theorem j9799 (r : Rules) (d : Data r) : r.good 55267 58106 2467 3674 6852 :=
  r.join (g363_401_20_23 r d) (j9798 r d) 55267 58106 (by decide +kernel)
theorem j9800 (r : Rules) (d : Data r) : r.good 56673 58046 1627 3674 11512 :=
  r.join (j9797 r d) (j9799 r d) 56673 58046 (by decide +kernel)
theorem j9801 (r : Rules) (d : Data r) : r.good 56820 58046 907 3674 15293 :=
  r.join (j9793 r d) (j9800 r d) 56820 58046 (by decide +kernel)
theorem j9802 (r : Rules) (d : Data r) : r.good 56820 58046 907 8168 40712 :=
  r.join (j9801 r d) (j9771 r d) 56820 58046 (by decide +kernel)
theorem j9803 (r : Rules) (d : Data r) : r.good 52315 62861 8171 12912 27334 :=
  r.join (g1024_1280_5_7 r d) (g1280_1536_4_5 r d) 52315 62861 (by decide +kernel)
theorem j9804 (r : Rules) (d : Data r) : r.good 53643 61435 8171 17882 55803 :=
  r.join (j9803 r d) (j9708 r d) 53643 61435 (by decide +kernel)
theorem j9805 (r : Rules) (d : Data r) : r.good 56820 58046 907 17882 96515 :=
  r.join (j9802 r d) (j9804 r d) 56820 58046 (by decide +kernel)
theorem j9806 (r : Rules) (d : Data r) : r.good 56366 68888 22963 28184 29979 :=
  r.join (g2560_2816_2_2 r d) (g2816_3072_2_2 r d) 56366 68888 (by decide +kernel)
theorem j9807 (r : Rules) (d : Data r) : r.good 56366 61220 17891 28184 59293 :=
  r.join (j9678 r d) (j9806 r d) 56366 61220 (by decide +kernel)
theorem j9808 (r : Rules) (d : Data r) : r.good 56366 61220 17891 38892 120838 :=
  r.join (j9807 r d) (j9775 r d) 56366 61220 (by decide +kernel)
theorem j9809 (r : Rules) (d : Data r) : r.good 56820 58046 907 38892 217353 :=
  r.join (j9805 r d) (j9808 r d) 56820 58046 (by decide +kernel)
theorem j9810 (r : Rules) (d : Data r) : r.good 56999 99753 49877 57000 41524 :=
  r.join (j9778 r d) (g5632_5781_1_1 r d) 56999 99753 (by decide +kernel)
theorem j9811 (r : Rules) (d : Data r) : r.good 56999 77805 38903 57000 104735 :=
  r.join (j9580 r d) (j9810 r d) 56999 77805 (by decide +kernel)
theorem j9812 (r : Rules) (d : Data r) : r.good 56999 58046 907 57000 322088 :=
  r.join (j9809 r d) (j9811 r d) 56999 58046 (by decide +kernel)
theorem block252 (r : Rules) (d : Data r) : r.cover 57002 57976 :=
  r.finish (j9812 r d) 57002 57976 52 (by decide +kernel)
theorem j9813 (r : Rules) (d : Data r) : r.good 57736 59085 953 1032 437 :=
  r.join (g160_166_58_61 r d) (g166_172_56_59 r d) 57736 59085 (by decide +kernel)
theorem j9814 (r : Rules) (d : Data r) : r.good 57579 59561 1069 1130 363 :=
  r.join (g178_183_52_55 r d) (g183_188_51_53 r d) 57579 59561 (by decide +kernel)
theorem j9815 (r : Rules) (d : Data r) : r.good 57579 59561 1033 1130 563 :=
  r.join (g172_178_54_57 r d) (j9814 r d) 57579 59561 (by decide +kernel)
theorem j9816 (r : Rules) (d : Data r) : r.good 57736 59085 953 1130 1000 :=
  r.join (j9813 r d) (j9815 r d) 57736 59085 (by decide +kernel)
theorem j9817 (r : Rules) (d : Data r) : r.good 57767 58954 907 1130 1236 :=
  r.join (g153_160_61_64 r d) (j9816 r d) 57767 58954 (by decide +kernel)
theorem j9818 (r : Rules) (d : Data r) : r.good 57869 59349 1151 1232 489 :=
  r.join (g188_193_49_51 r d) (g193_201_47_49 r d) 57869 59349 (by decide +kernel)
theorem j9819 (r : Rules) (d : Data r) : r.good 56717 59375 1237 1320 453 :=
  r.join (g201_208_44_47 r d) (g208_214_43_45 r d) 56717 59375 (by decide +kernel)
theorem j9820 (r : Rules) (d : Data r) : r.good 57869 59349 1151 1320 942 :=
  r.join (j9818 r d) (j9819 r d) 57869 59349 (by decide +kernel)
theorem j9821 (r : Rules) (d : Data r) : r.good 57313 59013 1453 1622 1059 :=
  r.join (g229_243_37_40 r d) (g243_256_35_37 r d) 57313 59013 (by decide +kernel)
theorem j9822 (r : Rules) (d : Data r) : r.good 57313 59013 1399 1622 1352 :=
  r.join (g220_229_39_42 r d) (j9821 r d) 57313 59013 (by decide +kernel)
theorem j9823 (r : Rules) (d : Data r) : r.good 57313 59013 1321 1622 1559 :=
  r.join (g214_220_41_44 r d) (j9822 r d) 57313 59013 (by decide +kernel)
theorem j9824 (r : Rules) (d : Data r) : r.good 57869 59013 1151 1622 2501 :=
  r.join (j9820 r d) (j9823 r d) 57869 59013 (by decide +kernel)
theorem j9825 (r : Rules) (d : Data r) : r.good 57869 58954 907 1622 3737 :=
  r.join (j9817 r d) (j9824 r d) 57869 58954 (by decide +kernel)
theorem j9826 (r : Rules) (d : Data r) : r.good 57849 59805 1627 1878 1249 :=
  r.join (g256_272_33_36 r d) (g272_287_30_33 r d) 57849 59805 (by decide +kernel)
theorem j9827 (r : Rules) (d : Data r) : r.good 57971 59805 1627 2000 1904 :=
  r.join (j9826 r d) (g287_302_29_31 r d) 57971 59805 (by decide +kernel)
theorem j9828 (r : Rules) (d : Data r) : r.good 57538 59966 2003 2382 2174 :=
  r.join (g302_329_26_29 r d) (g329_352_24_26 r d) 57538 59966 (by decide +kernel)
theorem j9829 (r : Rules) (d : Data r) : r.good 57971 59805 1627 2382 4078 :=
  r.join (j9827 r d) (j9828 r d) 57971 59805 (by decide +kernel)
theorem j9830 (r : Rules) (d : Data r) : r.good 57654 59553 2707 3674 5537 :=
  r.join (g392_452_18_21 r d) (g452_512_15_18 r d) 57654 59553 (by decide +kernel)
theorem j9831 (r : Rules) (d : Data r) : r.good 57654 59553 2383 3674 7347 :=
  r.join (g352_392_21_24 r d) (j9830 r d) 57654 59553 (by decide +kernel)
theorem j9832 (r : Rules) (d : Data r) : r.good 57971 59553 1627 3674 11425 :=
  r.join (j9829 r d) (j9831 r d) 57971 59553 (by decide +kernel)
theorem j9833 (r : Rules) (d : Data r) : r.good 57971 58954 907 3674 15162 :=
  r.join (j9825 r d) (j9832 r d) 57971 58954 (by decide +kernel)
theorem j9834 (r : Rules) (d : Data r) : r.good 55231 59065 3677 5852 12398 :=
  r.join (g512_576_13_16 r d) (j9769 r d) 55231 59065 (by decide +kernel)
theorem j9835 (r : Rules) (d : Data r) : r.good 57169 59065 3677 8168 25367 :=
  r.join (j9834 r d) (g768_1024_7_10 r d) 57169 59065 (by decide +kernel)
theorem j9836 (r : Rules) (d : Data r) : r.good 57971 58954 907 8168 40529 :=
  r.join (j9833 r d) (j9835 r d) 57971 58954 (by decide +kernel)
theorem j9837 (r : Rules) (d : Data r) : r.good 57971 58954 907 17882 96332 :=
  r.join (j9836 r d) (j9804 r d) 57971 58954 (by decide +kernel)
theorem j9838 (r : Rules) (d : Data r) : r.good 57971 58954 907 38892 217170 :=
  r.join (j9837 r d) (j9808 r d) 57971 58954 (by decide +kernel)
theorem j9839 (r : Rules) (d : Data r) : r.good 57977 99753 49877 57978 47216 :=
  r.join (j9778 r d) (g5632_5871_1_1 r d) 57977 99753 (by decide +kernel)
theorem j9840 (r : Rules) (d : Data r) : r.good 57977 77805 38903 57978 110427 :=
  r.join (j9580 r d) (j9839 r d) 57977 77805 (by decide +kernel)
theorem j9841 (r : Rules) (d : Data r) : r.good 57977 58954 907 57978 327597 :=
  r.join (j9838 r d) (j9840 r d) 57977 58954 (by decide +kernel)
theorem block253 (r : Rules) (d : Data r) : r.cover 57977 58951 :=
  r.finish (j9841 r d) 57977 58951 52 (by decide +kernel)
theorem j9842 (r : Rules) (d : Data r) : r.good 58767 60038 953 1032 397 :=
  r.join (g160_166_59_62 r d) (g166_172_57_60 r d) 58767 60038 (by decide +kernel)
theorem j9843 (r : Rules) (d : Data r) : r.good 58708 60664 1069 1130 363 :=
  r.join (g178_183_53_56 r d) (g183_188_52_54 r d) 58708 60664 (by decide +kernel)
theorem j9844 (r : Rules) (d : Data r) : r.good 58708 60664 1033 1130 563 :=
  r.join (g172_178_55_58 r d) (j9843 r d) 58708 60664 (by decide +kernel)
theorem j9845 (r : Rules) (d : Data r) : r.good 58767 60038 953 1130 960 :=
  r.join (j9842 r d) (j9844 r d) 58767 60038 (by decide +kernel)
theorem j9846 (r : Rules) (d : Data r) : r.good 58767 60038 929 1130 1117 :=
  r.join (g156_160_62_64 r d) (j9845 r d) 58767 60038 (by decide +kernel)
theorem j9847 (r : Rules) (d : Data r) : r.good 58005 60536 1187 1290 574 :=
  r.join (g193_201_47_50 r d) (g201_208_45_48 r d) 58005 60536 (by decide +kernel)
theorem j9848 (r : Rules) (d : Data r) : r.good 58005 60536 1151 1290 736 :=
  r.join (g188_193_49_52 r d) (j9847 r d) 58005 60536 (by decide +kernel)
theorem j9849 (r : Rules) (d : Data r) : r.good 58036 60676 1291 1382 372 :=
  r.join (g208_214_44_46 r d) (g214_220_42_45 r d) 58036 60676 (by decide +kernel)
theorem j9850 (r : Rules) (d : Data r) : r.good 58461 60156 1399 1622 1352 :=
  r.join (g220_238_39_42 r d) (g238_256_36_39 r d) 58461 60156 (by decide +kernel)
theorem j9851 (r : Rules) (d : Data r) : r.good 58461 60156 1291 1622 1724 :=
  r.join (j9849 r d) (j9850 r d) 58461 60156 (by decide +kernel)
theorem j9852 (r : Rules) (d : Data r) : r.good 58461 60156 1151 1622 2460 :=
  r.join (j9848 r d) (j9851 r d) 58461 60156 (by decide +kernel)
theorem j9853 (r : Rules) (d : Data r) : r.good 58767 60038 929 1622 3577 :=
  r.join (j9846 r d) (j9852 r d) 58767 60038 (by decide +kernel)
theorem j9854 (r : Rules) (d : Data r) : r.good 58187 60198 1627 1878 1249 :=
  r.join (g256_272_33_36 r d) (g272_287_31_34 r d) 58187 60198 (by decide +kernel)
theorem j9855 (r : Rules) (d : Data r) : r.good 58772 60127 1627 2100 2520 :=
  r.join (j9854 r d) (g287_316_28_31 r d) 58772 60127 (by decide +kernel)
theorem j9856 (r : Rules) (d : Data r) : r.good 58498 60033 2111 2660 3048 :=
  r.join (g316_341_25_28 r d) (g341_384_22_25 r d) 58498 60033 (by decide +kernel)
theorem j9857 (r : Rules) (d : Data r) : r.good 58772 60033 1627 2660 5568 :=
  r.join (j9855 r d) (j9856 r d) 58772 60033 (by decide +kernel)
theorem j9858 (r : Rules) (d : Data r) : r.good 58768 60626 2887 3674 4485 :=
  r.join (g416_464_17_20 r d) (g464_512_16_18 r d) 58768 60626 (by decide +kernel)
theorem j9859 (r : Rules) (d : Data r) : r.good 58768 60626 2663 3674 5902 :=
  r.join (g384_416_20_22 r d) (j9858 r d) 58768 60626 (by decide +kernel)
theorem j9860 (r : Rules) (d : Data r) : r.good 58772 60033 1627 3674 11470 :=
  r.join (j9857 r d) (j9859 r d) 58772 60033 (by decide +kernel)
theorem j9861 (r : Rules) (d : Data r) : r.good 58772 60033 929 3674 15047 :=
  r.join (j9853 r d) (j9860 r d) 58772 60033 (by decide +kernel)
theorem j9862 (r : Rules) (d : Data r) : r.good 58510 60275 4219 5852 9341 :=
  r.join (g576_672_11_14 r d) (g672_768_10_11 r d) 58510 60275 (by decide +kernel)
theorem j9863 (r : Rules) (d : Data r) : r.good 58510 60275 3677 5852 12398 :=
  r.join (g512_576_13_16 r d) (j9862 r d) 58510 60275 (by decide +kernel)
theorem j9864 (r : Rules) (d : Data r) : r.good 58510 60275 3677 8168 25367 :=
  r.join (j9863 r d) (g768_1024_7_10 r d) 58510 60275 (by decide +kernel)
theorem j9865 (r : Rules) (d : Data r) : r.good 58772 60033 929 8168 40414 :=
  r.join (j9861 r d) (j9864 r d) 58772 60033 (by decide +kernel)
theorem j9866 (r : Rules) (d : Data r) : r.good 58772 60033 929 17882 96217 :=
  r.join (j9865 r d) (j9804 r d) 58772 60033 (by decide +kernel)
theorem j9867 (r : Rules) (d : Data r) : r.good 58772 60033 929 38892 217055 :=
  r.join (j9866 r d) (j9808 r d) 58772 60033 (by decide +kernel)
theorem j9868 (r : Rules) (d : Data r) : r.good 58943 111021 55511 58944 20544 :=
  r.join (g5632_5888_1_1 r d) (g5888_5957_1_1 r d) 58943 111021 (by decide +kernel)
theorem j9869 (r : Rules) (d : Data r) : r.good 58943 99753 49877 58944 52664 :=
  r.join (j9778 r d) (j9868 r d) 58943 99753 (by decide +kernel)
theorem j9870 (r : Rules) (d : Data r) : r.good 58943 77805 38903 58944 115875 :=
  r.join (j9580 r d) (j9869 r d) 58943 77805 (by decide +kernel)
theorem j9871 (r : Rules) (d : Data r) : r.good 58943 60033 929 58944 332930 :=
  r.join (j9867 r d) (j9870 r d) 58943 60033 (by decide +kernel)
theorem block254 (r : Rules) (d : Data r) : r.cover 58952 59926 :=
  r.finish (j9871 r d) 58952 59926 52 (by decide +kernel)
theorem j9872 (r : Rules) (d : Data r) : r.good 59907 60945 983 1052 479 :=
  r.join (g164_170_58_61 r d) (g170_176_57_59 r d) 59907 60945 (by decide +kernel)
theorem j9873 (r : Rules) (d : Data r) : r.good 59907 60904 937 1052 756 :=
  r.join (g157_164_61_64 r d) (j9872 r d) 59907 60904 (by decide +kernel)
theorem j9874 (r : Rules) (d : Data r) : r.good 59313 61207 1093 1164 405 :=
  r.join (g181_186_53_55 r d) (g186_191_51_54 r d) 59313 61207 (by decide +kernel)
theorem j9875 (r : Rules) (d : Data r) : r.good 59313 61207 1061 1164 566 :=
  r.join (g176_181_54_57 r d) (j9874 r d) 59313 61207 (by decide +kernel)
theorem j9876 (r : Rules) (d : Data r) : r.good 59907 60904 937 1164 1322 :=
  r.join (j9873 r d) (j9875 r d) 59907 60904 (by decide +kernel)
theorem j9877 (r : Rules) (d : Data r) : r.good 59884 61295 1213 1362 701 :=
  r.join (g196_204_47_50 r d) (g204_217_44_47 r d) 59884 61295 (by decide +kernel)
theorem j9878 (r : Rules) (d : Data r) : r.good 59884 61295 1171 1362 823 :=
  r.join (g191_196_49_52 r d) (j9877 r d) 59884 61295 (by decide +kernel)
theorem j9879 (r : Rules) (d : Data r) : r.good 59480 61514 1367 1488 586 :=
  r.join (g217_227_41_44 r d) (g227_235_40_42 r d) 59480 61514 (by decide +kernel)
theorem j9880 (r : Rules) (d : Data r) : r.good 59546 61048 1489 1622 848 :=
  r.join (g235_246_38_40 r d) (g246_256_36_38 r d) 59546 61048 (by decide +kernel)
theorem j9881 (r : Rules) (d : Data r) : r.good 59546 61048 1367 1622 1434 :=
  r.join (j9879 r d) (j9880 r d) 59546 61048 (by decide +kernel)
theorem j9882 (r : Rules) (d : Data r) : r.good 59884 61048 1171 1622 2257 :=
  r.join (j9878 r d) (j9881 r d) 59884 61048 (by decide +kernel)
theorem j9883 (r : Rules) (d : Data r) : r.good 59907 60904 937 1622 3579 :=
  r.join (j9876 r d) (j9882 r d) 59907 60904 (by decide +kernel)
theorem j9884 (r : Rules) (d : Data r) : r.good 59602 61564 1627 1878 1249 :=
  r.join (g256_272_34_37 r d) (g272_287_31_34 r d) 59602 61564 (by decide +kernel)
theorem j9885 (r : Rules) (d : Data r) : r.good 59602 61564 1627 2000 1904 :=
  r.join (j9884 r d) (g287_302_29_32 r d) 59602 61564 (by decide +kernel)
theorem j9886 (r : Rules) (d : Data r) : r.good 59751 62092 2003 2382 2219 :=
  r.join (g302_329_27_30 r d) (g329_352_25_27 r d) 59751 62092 (by decide +kernel)
theorem j9887 (r : Rules) (d : Data r) : r.good 59751 61564 1627 2382 4123 :=
  r.join (j9885 r d) (j9886 r d) 59751 61564 (by decide +kernel)
theorem j9888 (r : Rules) (d : Data r) : r.good 59378 61957 2383 2928 3138 :=
  r.join (g352_392_22_25 r d) (g392_422_20_22 r d) 59378 61957 (by decide +kernel)
theorem j9889 (r : Rules) (d : Data r) : r.good 59814 61718 2939 3674 4209 :=
  r.join (g422_467_18_20 r d) (g467_512_16_18 r d) 59814 61718 (by decide +kernel)
theorem j9890 (r : Rules) (d : Data r) : r.good 59814 61718 2383 3674 7347 :=
  r.join (j9888 r d) (j9889 r d) 59814 61718 (by decide +kernel)
theorem j9891 (r : Rules) (d : Data r) : r.good 59814 61564 1627 3674 11470 :=
  r.join (j9887 r d) (j9890 r d) 59814 61564 (by decide +kernel)
theorem j9892 (r : Rules) (d : Data r) : r.good 59907 60904 937 3674 15049 :=
  r.join (j9883 r d) (j9891 r d) 59907 60904 (by decide +kernel)
theorem j9893 (r : Rules) (d : Data r) : r.good 58510 63284 4219 5852 9341 :=
  r.join (g576_672_11_14 r d) (g672_768_10_12 r d) 58510 63284 (by decide +kernel)
theorem j9894 (r : Rules) (d : Data r) : r.good 59038 62508 3677 5852 12398 :=
  r.join (g512_576_14_16 r d) (j9893 r d) 59038 62508 (by decide +kernel)
theorem j9895 (r : Rules) (d : Data r) : r.good 59038 62508 3677 8168 25367 :=
  r.join (j9894 r d) (g768_1024_7_10 r d) 59038 62508 (by decide +kernel)
theorem j9896 (r : Rules) (d : Data r) : r.good 59907 60904 937 8168 40416 :=
  r.join (j9892 r d) (j9895 r d) 59907 60904 (by decide +kernel)
theorem j9897 (r : Rules) (d : Data r) : r.good 59907 60904 937 17882 96219 :=
  r.join (j9896 r d) (j9804 r d) 59907 60904 (by decide +kernel)
theorem j9898 (r : Rules) (d : Data r) : r.good 59907 60904 937 38892 217057 :=
  r.join (j9897 r d) (j9808 r d) 59907 60904 (by decide +kernel)
theorem j9899 (r : Rules) (d : Data r) : r.good 59921 111021 55511 59922 26443 :=
  r.join (g5632_5888_1_1 r d) (g5888_6050_1_1 r d) 59921 111021 (by decide +kernel)
theorem j9900 (r : Rules) (d : Data r) : r.good 59921 99753 49877 59922 58563 :=
  r.join (j9778 r d) (j9899 r d) 59921 99753 (by decide +kernel)
theorem j9901 (r : Rules) (d : Data r) : r.good 59921 77805 38903 59922 121774 :=
  r.join (j9580 r d) (j9900 r d) 59921 77805 (by decide +kernel)
theorem j9902 (r : Rules) (d : Data r) : r.good 59921 60904 937 59922 338831 :=
  r.join (j9898 r d) (j9901 r d) 59921 60904 (by decide +kernel)
theorem block255 (r : Rules) (d : Data r) : r.cover 59927 60901 :=
  r.finish (j9902 r d) 59927 60901 52 (by decide +kernel)
theorem j9903 (r : Rules) (d : Data r) : r.good 60829 61944 953 1032 437 :=
  r.join (g160_166_61_64 r d) (g166_172_59_62 r d) 60829 61944 (by decide +kernel)
theorem j9904 (r : Rules) (d : Data r) : r.good 60335 62001 1069 1130 363 :=
  r.join (g178_183_55_57 r d) (g183_188_53_56 r d) 60335 62001 (by decide +kernel)
theorem j9905 (r : Rules) (d : Data r) : r.good 60591 61979 1033 1130 603 :=
  r.join (g172_178_57_59 r d) (j9904 r d) 60591 61979 (by decide +kernel)
theorem j9906 (r : Rules) (d : Data r) : r.good 60829 61944 953 1130 1040 :=
  r.join (j9903 r d) (j9905 r d) 60829 61944 (by decide +kernel)
theorem j9907 (r : Rules) (d : Data r) : r.good 60019 62066 1217 1304 535 :=
  r.join (g197_205_47_50 r d) (g205_212_46_48 r d) 60019 62066 (by decide +kernel)
theorem j9908 (r : Rules) (d : Data r) : r.good 60650 62066 1151 1304 820 :=
  r.join (g188_197_50_53 r d) (j9907 r d) 60650 62066 (by decide +kernel)
theorem j9909 (r : Rules) (d : Data r) : r.good 60177 61959 1451 1622 1101 :=
  r.join (g228_242_39_42 r d) (g242_256_37_39 r d) 60177 61959 (by decide +kernel)
theorem j9910 (r : Rules) (d : Data r) : r.good 60774 61959 1373 1622 1436 :=
  r.join (g218_228_42_45 r d) (j9909 r d) 60774 61959 (by decide +kernel)
theorem j9911 (r : Rules) (d : Data r) : r.good 60774 61959 1307 1622 1643 :=
  r.join (g212_218_44_47 r d) (j9910 r d) 60774 61959 (by decide +kernel)
theorem j9912 (r : Rules) (d : Data r) : r.good 60774 61959 1151 1622 2463 :=
  r.join (j9908 r d) (j9911 r d) 60774 61959 (by decide +kernel)
theorem j9913 (r : Rules) (d : Data r) : r.good 60829 61944 953 1622 3503 :=
  r.join (j9906 r d) (j9912 r d) 60829 61944 (by decide +kernel)
theorem j9914 (r : Rules) (d : Data r) : r.good 60159 62862 1627 1824 902 :=
  r.join (g256_264_35_38 r d) (g264_280_33_36 r d) 60159 62862 (by decide +kernel)
theorem j9915 (r : Rules) (d : Data r) : r.good 60419 62253 1627 1950 1511 :=
  r.join (j9914 r d) (g280_295_31_33 r d) 60419 62253 (by decide +kernel)
theorem j9916 (r : Rules) (d : Data r) : r.good 60504 62436 2153 2522 2013 :=
  r.join (g323_347_25_28 r d) (g347_368_24_26 r d) 60504 62436 (by decide +kernel)
theorem j9917 (r : Rules) (d : Data r) : r.good 60504 62431 1951 2522 3245 :=
  r.join (g295_323_28_31 r d) (j9916 r d) 60504 62431 (by decide +kernel)
theorem j9918 (r : Rules) (d : Data r) : r.good 60504 62253 1627 2522 4756 :=
  r.join (j9915 r d) (j9917 r d) 60504 62253 (by decide +kernel)
theorem j9919 (r : Rules) (d : Data r) : r.good 60220 63274 2531 3012 2833 :=
  r.join (g368_404_21_24 r d) (g404_431_20_22 r d) 60220 63274 (by decide +kernel)
theorem j9920 (r : Rules) (d : Data r) : r.good 60462 63398 3019 3674 3794 :=
  r.join (g431_472_18_20 r d) (g472_512_16_18 r d) 60462 63398 (by decide +kernel)
theorem j9921 (r : Rules) (d : Data r) : r.good 60462 63274 2531 3674 6627 :=
  r.join (j9919 r d) (j9920 r d) 60462 63274 (by decide +kernel)
theorem j9922 (r : Rules) (d : Data r) : r.good 60504 62253 1627 3674 11383 :=
  r.join (j9918 r d) (j9921 r d) 60504 62253 (by decide +kernel)
theorem j9923 (r : Rules) (d : Data r) : r.good 60829 61944 953 3674 14886 :=
  r.join (j9913 r d) (j9922 r d) 60829 61944 (by decide +kernel)
theorem j9924 (r : Rules) (d : Data r) : r.good 60252 63284 4219 5852 9341 :=
  r.join (g576_672_12_14 r d) (g672_768_10_12 r d) 60252 63284 (by decide +kernel)
theorem j9925 (r : Rules) (d : Data r) : r.good 60252 62508 3677 5852 12398 :=
  r.join (g512_576_14_16 r d) (j9924 r d) 60252 62508 (by decide +kernel)
theorem j9926 (r : Rules) (d : Data r) : r.good 60252 62508 3677 8168 25367 :=
  r.join (j9925 r d) (g768_1024_7_10 r d) 60252 62508 (by decide +kernel)
theorem j9927 (r : Rules) (d : Data r) : r.good 60829 61944 953 8168 40253 :=
  r.join (j9923 r d) (j9926 r d) 60829 61944 (by decide +kernel)
theorem j9928 (r : Rules) (d : Data r) : r.good 53643 64584 12917 17882 28469 :=
  r.join (g1536_1792_3_4 r d) (g1792_2048_3_4 r d) 53643 64584 (by decide +kernel)
theorem j9929 (r : Rules) (d : Data r) : r.good 53643 62861 8171 17882 55803 :=
  r.join (j9803 r d) (j9928 r d) 53643 62861 (by decide +kernel)
theorem j9930 (r : Rules) (d : Data r) : r.good 60829 61944 953 17882 96056 :=
  r.join (j9927 r d) (j9929 r d) 60829 61944 (by decide +kernel)
theorem j9931 (r : Rules) (d : Data r) : r.good 45922 71563 17891 22962 29314 :=
  r.join (g2048_2304_2_3 r d) (g2304_2560_2_3 r d) 45922 71563 (by decide +kernel)
theorem j9932 (r : Rules) (d : Data r) : r.good 56366 68888 17891 28184 59293 :=
  r.join (j9931 r d) (j9806 r d) 56366 68888 (by decide +kernel)
theorem j9933 (r : Rules) (d : Data r) : r.good 33487 84602 28201 33488 30538 :=
  r.join (g3072_3328_1_2 r d) (g3328_3584_1_2 r d) 33487 84602 (by decide +kernel)
theorem j9934 (r : Rules) (d : Data r) : r.good 38891 66985 28201 38892 61545 :=
  r.join (j9933 r d) (j8991 r d) 38891 66985 (by decide +kernel)
theorem j9935 (r : Rules) (d : Data r) : r.good 56366 66985 17891 38892 120838 :=
  r.join (j9932 r d) (j9934 r d) 56366 66985 (by decide +kernel)
theorem j9936 (r : Rules) (d : Data r) : r.good 60829 61944 953 38892 216894 :=
  r.join (j9930 r d) (j9935 r d) 60829 61944 (by decide +kernel)
theorem j9937 (r : Rules) (d : Data r) : r.good 60901 111021 55511 60902 31906 :=
  r.join (g5632_5888_1_1 r d) (g5888_6136_1_1 r d) 60901 111021 (by decide +kernel)
theorem j9938 (r : Rules) (d : Data r) : r.good 60901 99753 49877 60902 64026 :=
  r.join (j9778 r d) (j9937 r d) 60901 99753 (by decide +kernel)
theorem j9939 (r : Rules) (d : Data r) : r.good 60901 77805 38903 60902 127237 :=
  r.join (j9580 r d) (j9938 r d) 60901 77805 (by decide +kernel)
theorem j9940 (r : Rules) (d : Data r) : r.good 60901 61944 953 60902 344131 :=
  r.join (j9936 r d) (j9939 r d) 60901 61944 (by decide +kernel)
theorem block256 (r : Rules) (d : Data r) : r.cover 60902 61876 :=
  r.finish (j9940 r d) 60902 61876 52 (by decide +kernel)
theorem j9941 (r : Rules) (d : Data r) : r.good 61814 62854 967 1034 437 :=
  r.join (g161_167_62_64 r d) (g167_173_59_62 r d) 61814 62854 (by decide +kernel)
theorem j9942 (r : Rules) (d : Data r) : r.good 61768 63045 1087 1152 403 :=
  r.join (g179_184_56_57 r d) (g184_189_53_56 r d) 61768 63045 (by decide +kernel)
theorem j9943 (r : Rules) (d : Data r) : r.good 61768 63045 1039 1152 644 :=
  r.join (g173_179_57_60 r d) (j9942 r d) 61768 63045 (by decide +kernel)
end PiIntegral.Bulk

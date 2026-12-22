module

public import classify.finite.GeneratedJoin8

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j5282 (r : Rules) (d : Data r) : r.good 11428 12665 1627 3674 11605 :=
  r.join (j5192 r d) (j5281 r d) 11428 12665 (by decide +kernel)
theorem j5283 (r : Rules) (d : Data r) : r.good 11542 11665 181 3674 19582 :=
  r.join (j5280 r d) (j5282 r d) 11542 11665 (by decide +kernel)
theorem j5284 (r : Rules) (d : Data r) : r.good 11542 11665 181 8168 45153 :=
  r.join (j5283 r d) (j5062 r d) 11542 11665 (by decide +kernel)
theorem j5285 (r : Rules) (d : Data r) : r.good 11527 16341 8171 11528 19350 :=
  r.join (g1024_1280_1_1 r d) (g1280_1389_1_1 r d) 11527 16341 (by decide +kernel)
theorem j5286 (r : Rules) (d : Data r) : r.good 11542 11665 181 11528 64503 :=
  r.join (j5284 r d) (j5285 r d) 11542 11665 (by decide +kernel)
theorem block119 (r : Rules) (d : Data r) : r.cover 11542 11663 :=
  r.finish (j5286 r d) 11542 11663 45 (by decide +kernel)
theorem j5287 (r : Rules) (d : Data r) : r.good 11651 11764 181 198 90 :=
  r.join (g40_42_61_64 r d) (g42_44_59_60 r d) 11651 11764 (by decide +kernel)
theorem j5288 (r : Rules) (d : Data r) : r.good 11651 11740 181 212 120 :=
  r.join (j5287 r d) (g44_46_55_58 r d) 11651 11740 (by decide +kernel)
theorem j5289 (r : Rules) (d : Data r) : r.good 11650 11818 223 242 124 :=
  r.join (g46_50_50_52 r d) (g50_52_48_49 r d) 11650 11818 (by decide +kernel)
theorem j5290 (r : Rules) (d : Data r) : r.good 11603 11923 271 314 197 :=
  r.join (g56_60_41_43 r d) (g60_64_37_40 r d) 11603 11923 (by decide +kernel)
theorem j5291 (r : Rules) (d : Data r) : r.good 11603 11796 251 314 260 :=
  r.join (g52_56_43_46 r d) (j5290 r d) 11603 11796 (by decide +kernel)
theorem j5292 (r : Rules) (d : Data r) : r.good 11650 11796 223 314 384 :=
  r.join (j5289 r d) (j5291 r d) 11650 11796 (by decide +kernel)
theorem j5293 (r : Rules) (d : Data r) : r.good 11651 11740 181 314 504 :=
  r.join (j5288 r d) (j5292 r d) 11651 11740 (by decide +kernel)
theorem j5294 (r : Rules) (d : Data r) : r.good 11649 11728 317 390 305 :=
  r.join (g64_70_33_36 r d) (g70_76_29_32 r d) 11649 11728 (by decide +kernel)
theorem j5295 (r : Rules) (d : Data r) : r.good 11525 12037 433 500 389 :=
  r.join (g82_88_25_27 r d) (g88_94_23_25 r d) 11525 12037 (by decide +kernel)
theorem j5296 (r : Rules) (d : Data r) : r.good 11637 11909 397 500 597 :=
  r.join (g76_82_27_29 r d) (j5295 r d) 11637 11909 (by decide +kernel)
theorem j5297 (r : Rules) (d : Data r) : r.good 11649 11728 317 500 902 :=
  r.join (j5294 r d) (j5296 r d) 11649 11728 (by decide +kernel)
theorem j5298 (r : Rules) (d : Data r) : r.good 11540 11739 503 692 1069 :=
  r.join (g94_105_20_23 r d) (g105_124_16_19 r d) 11540 11739 (by decide +kernel)
theorem j5299 (r : Rules) (d : Data r) : r.good 11649 11728 317 692 1971 :=
  r.join (j5297 r d) (j5298 r d) 11649 11728 (by decide +kernel)
theorem j5300 (r : Rules) (d : Data r) : r.good 11651 11728 181 692 2475 :=
  r.join (j5293 r d) (j5299 r d) 11651 11728 (by decide +kernel)
theorem j5301 (r : Rules) (d : Data r) : r.good 11494 11916 701 1020 1791 :=
  r.join (g124_141_14_16 r d) (g141_170_11_14 r d) 11494 11916 (by decide +kernel)
theorem j5302 (r : Rules) (d : Data r) : r.good 11347 11870 1021 1622 3480 :=
  r.join (g170_213_8_11 r d) (g213_256_7_8 r d) 11347 11870 (by decide +kernel)
theorem j5303 (r : Rules) (d : Data r) : r.good 11494 11870 701 1622 5271 :=
  r.join (j5301 r d) (j5302 r d) 11494 11870 (by decide +kernel)
theorem j5304 (r : Rules) (d : Data r) : r.good 11651 11728 181 1622 7746 :=
  r.join (j5300 r d) (j5303 r d) 11651 11728 (by decide +kernel)
theorem j5305 (r : Rules) (d : Data r) : r.good 11019 13015 1627 3674 11605 :=
  r.join (g256_384_4_7 r d) (g384_512_3_4 r d) 11019 13015 (by decide +kernel)
theorem j5306 (r : Rules) (d : Data r) : r.good 11651 11728 181 3674 19351 :=
  r.join (j5304 r d) (j5305 r d) 11651 11728 (by decide +kernel)
theorem j5307 (r : Rules) (d : Data r) : r.good 8167 14707 3677 8168 25571 :=
  r.join (g512_768_1_3 r d) (g768_1024_1_2 r d) 8167 14707 (by decide +kernel)
theorem j5308 (r : Rules) (d : Data r) : r.good 11651 11728 181 8168 44922 :=
  r.join (j5306 r d) (j5307 r d) 11651 11728 (by decide +kernel)
theorem j5309 (r : Rules) (d : Data r) : r.good 11657 16341 8171 11658 19890 :=
  r.join (g1024_1280_1_1 r d) (g1280_1399_1_1 r d) 11657 16341 (by decide +kernel)
theorem j5310 (r : Rules) (d : Data r) : r.good 11657 11728 181 11658 64812 :=
  r.join (j5308 r d) (j5309 r d) 11657 11728 (by decide +kernel)
theorem block120 (r : Rules) (d : Data r) : r.cover 11664 11724 :=
  r.finish (j5310 r d) 11664 11724 45 (by decide +kernel)
theorem j5311 (r : Rules) (d : Data r) : r.good 11605 11815 211 228 92 :=
  r.join (g45_46_55_55 r d) (g46_48_51_52 r d) 11605 11815 (by decide +kernel)
theorem j5312 (r : Rules) (d : Data r) : r.good 11605 11815 197 228 122 :=
  r.join (g43_45_58_59 r d) (j5311 r d) 11605 11815 (by decide +kernel)
theorem j5313 (r : Rules) (d : Data r) : r.good 11605 11815 191 228 122 :=
  r.join (g41_43_60_61 r d) (j5312 r d) 11605 11815 (by decide +kernel)
theorem j5314 (r : Rules) (d : Data r) : r.good 11650 11907 229 242 93 :=
  r.join (g48_50_50_51 r d) (g50_52_48_49 r d) 11650 11907 (by decide +kernel)
theorem j5315 (r : Rules) (d : Data r) : r.good 11567 11796 251 270 127 :=
  r.join (g52_54_45_46 r d) (g54_56_43_44 r d) 11567 11796 (by decide +kernel)
theorem j5316 (r : Rules) (d : Data r) : r.good 11650 11796 229 270 220 :=
  r.join (j5314 r d) (j5315 r d) 11650 11796 (by decide +kernel)
theorem j5317 (r : Rules) (d : Data r) : r.good 11634 11801 271 284 97 :=
  r.join (g56_58_42_43 r d) (g58_60_41_41 r d) 11634 11801 (by decide +kernel)
theorem j5318 (r : Rules) (d : Data r) : r.good 11720 11972 293 312 98 :=
  r.join (g60_61_40_40 r d) (g61_63_37_38 r d) 11720 11972 (by decide +kernel)
theorem j5319 (r : Rules) (d : Data r) : r.good 11720 11801 271 312 195 :=
  r.join (j5317 r d) (j5318 r d) 11720 11801 (by decide +kernel)
theorem j5320 (r : Rules) (d : Data r) : r.good 11720 11796 229 312 415 :=
  r.join (j5316 r d) (j5319 r d) 11720 11796 (by decide +kernel)
theorem j5321 (r : Rules) (d : Data r) : r.good 11720 11796 191 312 537 :=
  r.join (j5313 r d) (j5320 r d) 11720 11796 (by decide +kernel)
theorem j5322 (r : Rules) (d : Data r) : r.good 11458 11893 313 338 133 :=
  r.join (g63_65_36_37 r d) (g65_67_34_35 r d) 11458 11893 (by decide +kernel)
theorem j5323 (r : Rules) (d : Data r) : r.good 11649 11797 347 374 169 :=
  r.join (g67_70_33_33 r d) (g70_73_31_32 r d) 11649 11797 (by decide +kernel)
theorem j5324 (r : Rules) (d : Data r) : r.good 11649 11797 313 374 302 :=
  r.join (j5322 r d) (j5323 r d) 11649 11797 (by decide +kernel)
theorem j5325 (r : Rules) (d : Data r) : r.good 11670 11909 379 410 206 :=
  r.join (g73_76_30_31 r d) (g76_79_28_29 r d) 11670 11909 (by decide +kernel)
theorem j5326 (r : Rules) (d : Data r) : r.good 11525 12122 433 462 210 :=
  r.join (g82_85_26_27 r d) (g85_88_25_26 r d) 11525 12122 (by decide +kernel)
theorem j5327 (r : Rules) (d : Data r) : r.good 11637 12122 419 462 314 :=
  r.join (g79_82_27_28 r d) (j5326 r d) 11637 12122 (by decide +kernel)
theorem j5328 (r : Rules) (d : Data r) : r.good 11670 11909 379 462 520 :=
  r.join (j5325 r d) (j5327 r d) 11670 11909 (by decide +kernel)
theorem j5329 (r : Rules) (d : Data r) : r.good 11670 11797 313 462 822 :=
  r.join (j5324 r d) (j5328 r d) 11670 11797 (by decide +kernel)
theorem j5330 (r : Rules) (d : Data r) : r.good 11496 12037 463 500 177 :=
  r.join (g88_91_24_25 r d) (g91_94_23_24 r d) 11496 12037 (by decide +kernel)
theorem j5331 (r : Rules) (d : Data r) : r.good 11540 12028 523 578 290 :=
  r.join (g97_100_21_22 r d) (g100_105_20_21 r d) 11540 12028 (by decide +kernel)
theorem j5332 (r : Rules) (d : Data r) : r.good 11540 12028 503 578 397 :=
  r.join (g94_97_22_23 r d) (j5331 r d) 11540 12028 (by decide +kernel)
theorem j5333 (r : Rules) (d : Data r) : r.good 11237 12113 643 702 337 :=
  r.join (g115_120_17_18 r d) (g120_125_16_17 r d) 11237 12113 (by decide +kernel)
theorem j5334 (r : Rules) (d : Data r) : r.good 11538 12113 613 702 522 :=
  r.join (g110_115_18_19 r d) (j5333 r d) 11538 12113 (by decide +kernel)
theorem j5335 (r : Rules) (d : Data r) : r.good 11538 12113 587 702 706 :=
  r.join (g105_110_19_20 r d) (j5334 r d) 11538 12113 (by decide +kernel)
theorem j5336 (r : Rules) (d : Data r) : r.good 11540 12028 503 702 1103 :=
  r.join (j5332 r d) (j5335 r d) 11540 12028 (by decide +kernel)
theorem j5337 (r : Rules) (d : Data r) : r.good 11540 12028 463 702 1280 :=
  r.join (j5330 r d) (j5336 r d) 11540 12028 (by decide +kernel)
theorem j5338 (r : Rules) (d : Data r) : r.good 11670 11797 313 702 2102 :=
  r.join (j5329 r d) (j5337 r d) 11670 11797 (by decide +kernel)
theorem j5339 (r : Rules) (d : Data r) : r.good 11720 11796 191 702 2639 :=
  r.join (j5321 r d) (j5338 r d) 11720 11796 (by decide +kernel)
theorem j5340 (r : Rules) (d : Data r) : r.good 11522 12052 709 824 650 :=
  r.join (g125_134_15_16 r d) (g134_142_14_15 r d) 11522 12052 (by decide +kernel)
theorem j5341 (r : Rules) (d : Data r) : r.good 11724 12333 827 978 863 :=
  r.join (g142_150_13_14 r d) (g150_164_12_13 r d) 11724 12333 (by decide +kernel)
theorem j5342 (r : Rules) (d : Data r) : r.good 11724 12052 709 978 1513 :=
  r.join (j5340 r d) (j5341 r d) 11724 12052 (by decide +kernel)
theorem j5343 (r : Rules) (d : Data r) : r.good 11672 12789 1279 1622 2100 :=
  r.join (g205_231_8_9 r d) (g231_256_7_8 r d) 11672 12789 (by decide +kernel)
theorem j5344 (r : Rules) (d : Data r) : r.good 11672 12418 1129 1622 2836 :=
  r.join (g187_205_9_10 r d) (j5343 r d) 11672 12418 (by decide +kernel)
theorem j5345 (r : Rules) (d : Data r) : r.good 11672 11795 983 1622 3759 :=
  r.join (g164_187_10_11 r d) (j5344 r d) 11672 11795 (by decide +kernel)
theorem j5346 (r : Rules) (d : Data r) : r.good 11724 11795 709 1622 5272 :=
  r.join (j5342 r d) (j5345 r d) 11724 11795 (by decide +kernel)
theorem j5347 (r : Rules) (d : Data r) : r.good 11724 11795 191 1622 7911 :=
  r.join (j5339 r d) (j5346 r d) 11724 11795 (by decide +kernel)
theorem j5348 (r : Rules) (d : Data r) : r.good 11665 13015 1627 2334 3853 :=
  r.join (g256_288_6_7 r d) (g288_344_5_6 r d) 11665 13015 (by decide +kernel)
theorem j5349 (r : Rules) (d : Data r) : r.good 11019 13384 2339 3674 7752 :=
  r.join (g344_386_4_5 r d) (g386_512_3_4 r d) 11019 13384 (by decide +kernel)
theorem j5350 (r : Rules) (d : Data r) : r.good 11665 13015 1627 3674 11605 :=
  r.join (j5348 r d) (j5349 r d) 11665 13015 (by decide +kernel)
theorem j5351 (r : Rules) (d : Data r) : r.good 11724 11795 191 3674 19516 :=
  r.join (j5347 r d) (j5350 r d) 11724 11795 (by decide +kernel)
theorem j5352 (r : Rules) (d : Data r) : r.good 11702 14707 3677 8168 25571 :=
  r.join (g512_768_2_3 r d) (g768_1024_1_2 r d) 11702 14707 (by decide +kernel)
theorem j5353 (r : Rules) (d : Data r) : r.good 11724 11795 191 8168 45087 :=
  r.join (j5351 r d) (j5352 r d) 11724 11795 (by decide +kernel)
theorem j5354 (r : Rules) (d : Data r) : r.good 11719 16341 8171 11720 20269 :=
  r.join (g1024_1280_1_1 r d) (g1280_1406_1_1 r d) 11719 16341 (by decide +kernel)
theorem j5355 (r : Rules) (d : Data r) : r.good 11724 11795 191 11720 65356 :=
  r.join (j5353 r d) (j5354 r d) 11724 11795 (by decide +kernel)
theorem block121 (r : Rules) (d : Data r) : r.cover 11725 11785 :=
  r.finish (j5355 r d) 11725 11785 45 (by decide +kernel)
theorem j5356 (r : Rules) (d : Data r) : r.good 11605 12026 211 224 61 :=
  r.join (g45_46_55_56 r d) (g46_47_52_53 r d) 11605 12026 (by decide +kernel)
theorem j5357 (r : Rules) (d : Data r) : r.good 11741 12016 197 224 91 :=
  r.join (g43_45_59_60 r d) (j5356 r d) 11741 12016 (by decide +kernel)
theorem j5358 (r : Rules) (d : Data r) : r.good 11773 12016 191 224 121 :=
  r.join (g41_43_61_62 r d) (j5357 r d) 11773 12016 (by decide +kernel)
theorem j5359 (r : Rules) (d : Data r) : r.good 11711 11882 227 240 94 :=
  r.join (g47_49_51_52 r d) (g49_51_49_50 r d) 11711 11882 (by decide +kernel)
theorem j5360 (r : Rules) (d : Data r) : r.good 11568 12047 241 252 31 :=
  r.join (g51_52_48_49 r d) (g52_53_46_47 r d) 11568 12047 (by decide +kernel)
theorem j5361 (r : Rules) (d : Data r) : r.good 11711 11882 227 252 125 :=
  r.join (j5359 r d) (j5360 r d) 11711 11882 (by decide +kernel)
theorem j5362 (r : Rules) (d : Data r) : r.good 11572 12078 257 264 32 :=
  r.join (g53_54_45_46 r d) (g54_55_44_45 r d) 11572 12078 (by decide +kernel)
theorem j5363 (r : Rules) (d : Data r) : r.good 11720 11885 277 294 97 :=
  r.join (g57_59_41_42 r d) (g59_61_40_41 r d) 11720 11885 (by decide +kernel)
theorem j5364 (r : Rules) (d : Data r) : r.good 11720 11885 269 294 129 :=
  r.join (g55_57_43_44 r d) (j5363 r d) 11720 11885 (by decide +kernel)
theorem j5365 (r : Rules) (d : Data r) : r.good 11720 11885 257 294 161 :=
  r.join (j5362 r d) (j5364 r d) 11720 11885 (by decide +kernel)
theorem j5366 (r : Rules) (d : Data r) : r.good 11720 11882 227 294 286 :=
  r.join (j5361 r d) (j5365 r d) 11720 11882 (by decide +kernel)
theorem j5367 (r : Rules) (d : Data r) : r.good 11773 11882 191 294 407 :=
  r.join (j5358 r d) (j5366 r d) 11773 11882 (by decide +kernel)
theorem j5368 (r : Rules) (d : Data r) : r.good 11729 11915 307 338 199 :=
  r.join (g61_65_37_38 r d) (g65_67_34_35 r d) 11729 11915 (by decide +kernel)
theorem j5369 (r : Rules) (d : Data r) : r.good 11649 11846 347 374 169 :=
  r.join (g67_70_33_34 r d) (g70_73_31_32 r d) 11649 11846 (by decide +kernel)
theorem j5370 (r : Rules) (d : Data r) : r.good 11729 11846 307 374 368 :=
  r.join (j5368 r d) (j5369 r d) 11729 11846 (by decide +kernel)
theorem j5371 (r : Rules) (d : Data r) : r.good 11637 12123 419 444 209 :=
  r.join (g79_82_27_28 r d) (g82_85_26_27 r d) 11637 12123 (by decide +kernel)
theorem j5372 (r : Rules) (d : Data r) : r.good 11670 11909 379 444 415 :=
  r.join (j5325 r d) (j5371 r d) 11670 11909 (by decide +kernel)
theorem j5373 (r : Rules) (d : Data r) : r.good 11729 11846 307 444 783 :=
  r.join (j5370 r d) (j5372 r d) 11729 11846 (by decide +kernel)
theorem j5374 (r : Rules) (d : Data r) : r.good 11525 12037 449 500 282 :=
  r.join (g85_88_25_26 r d) (j5330 r d) 11525 12037 (by decide +kernel)
theorem j5375 (r : Rules) (d : Data r) : r.good 11747 12216 613 692 485 :=
  r.join (g110_115_18_19 r d) (g115_124_17_18 r d) 11747 12216 (by decide +kernel)
theorem j5376 (r : Rules) (d : Data r) : r.good 11747 12216 587 692 669 :=
  r.join (g105_110_19_20 r d) (j5375 r d) 11747 12216 (by decide +kernel)
theorem j5377 (r : Rules) (d : Data r) : r.good 11747 12028 503 692 1066 :=
  r.join (j5332 r d) (j5376 r d) 11747 12028 (by decide +kernel)
theorem j5378 (r : Rules) (d : Data r) : r.good 11747 12028 449 692 1348 :=
  r.join (j5374 r d) (j5377 r d) 11747 12028 (by decide +kernel)
theorem j5379 (r : Rules) (d : Data r) : r.good 11747 11846 307 692 2131 :=
  r.join (j5373 r d) (j5378 r d) 11747 11846 (by decide +kernel)
theorem j5380 (r : Rules) (d : Data r) : r.good 11773 11846 191 692 2538 :=
  r.join (j5367 r d) (j5379 r d) 11773 11846 (by decide +kernel)
theorem j5381 (r : Rules) (d : Data r) : r.good 11652 12277 823 972 862 :=
  r.join (g141_149_13_14 r d) (g149_163_12_13 r d) 11652 12277 (by decide +kernel)
theorem j5382 (r : Rules) (d : Data r) : r.good 11652 11916 701 972 1512 :=
  r.join (j5273 r d) (j5381 r d) 11652 11916 (by decide +kernel)
theorem j5383 (r : Rules) (d : Data r) : r.good 11539 12611 977 1118 922 :=
  r.join (g163_175_11_12 r d) (g175_186_10_11 r d) 11539 12611 (by decide +kernel)
theorem j5384 (r : Rules) (d : Data r) : r.good 11624 12769 1277 1622 2142 :=
  r.join (g204_230_8_9 r d) (g230_256_7_8 r d) 11624 12769 (by decide +kernel)
theorem j5385 (r : Rules) (d : Data r) : r.good 11624 12352 1123 1622 2877 :=
  r.join (g186_204_9_10 r d) (j5384 r d) 11624 12352 (by decide +kernel)
theorem j5386 (r : Rules) (d : Data r) : r.good 11624 12352 977 1622 3799 :=
  r.join (j5383 r d) (j5385 r d) 11624 12352 (by decide +kernel)
theorem j5387 (r : Rules) (d : Data r) : r.good 11652 11916 701 1622 5311 :=
  r.join (j5382 r d) (j5386 r d) 11652 11916 (by decide +kernel)
theorem j5388 (r : Rules) (d : Data r) : r.good 11773 11846 191 1622 7849 :=
  r.join (j5380 r d) (j5387 r d) 11773 11846 (by decide +kernel)
theorem j5389 (r : Rules) (d : Data r) : r.good 11773 11846 191 3674 19454 :=
  r.join (j5388 r d) (j5350 r d) 11773 11846 (by decide +kernel)
theorem j5390 (r : Rules) (d : Data r) : r.good 11773 11846 191 8168 45025 :=
  r.join (j5389 r d) (j5352 r d) 11773 11846 (by decide +kernel)
theorem j5391 (r : Rules) (d : Data r) : r.good 11783 16341 8171 11784 20539 :=
  r.join (g1024_1280_1_1 r d) (g1280_1411_1_1 r d) 11783 16341 (by decide +kernel)
theorem j5392 (r : Rules) (d : Data r) : r.good 11783 11846 191 11784 65564 :=
  r.join (j5390 r d) (j5391 r d) 11783 11846 (by decide +kernel)
theorem block122 (r : Rules) (d : Data r) : r.cover 11786 11846 :=
  r.finish (j5392 r d) 11786 11846 45 (by decide +kernel)
theorem j5393 (r : Rules) (d : Data r) : r.good 11816 12026 211 228 92 :=
  r.join (g45_46_56_56 r d) (g46_48_52_53 r d) 11816 12026 (by decide +kernel)
theorem j5394 (r : Rules) (d : Data r) : r.good 11816 12016 197 228 122 :=
  r.join (g43_45_59_60 r d) (j5393 r d) 11816 12016 (by decide +kernel)
theorem j5395 (r : Rules) (d : Data r) : r.good 11816 12016 191 228 152 :=
  r.join (g41_43_61_62 r d) (j5394 r d) 11816 12016 (by decide +kernel)
theorem j5396 (r : Rules) (d : Data r) : r.good 11809 11907 229 242 93 :=
  r.join (g48_50_50_51 r d) (g50_52_49_49 r d) 11809 11907 (by decide +kernel)
theorem j5397 (r : Rules) (d : Data r) : r.good 11836 12047 251 270 95 :=
  r.join (g52_54_46_47 r d) (g54_56_44_45 r d) 11836 12047 (by decide +kernel)
theorem j5398 (r : Rules) (d : Data r) : r.good 11836 11907 229 270 188 :=
  r.join (j5396 r d) (j5397 r d) 11836 11907 (by decide +kernel)
theorem j5399 (r : Rules) (d : Data r) : r.good 11634 11923 271 284 97 :=
  r.join (g56_58_42_43 r d) (g58_60_41_42 r d) 11634 11923 (by decide +kernel)
theorem j5400 (r : Rules) (d : Data r) : r.good 11720 11923 271 294 129 :=
  r.join (j5399 r d) (g60_61_40_40 r d) 11720 11923 (by decide +kernel)
theorem j5401 (r : Rules) (d : Data r) : r.good 11836 11907 229 294 317 :=
  r.join (j5398 r d) (j5400 r d) 11836 11907 (by decide +kernel)
theorem j5402 (r : Rules) (d : Data r) : r.good 11836 11907 191 294 469 :=
  r.join (j5395 r d) (j5401 r d) 11836 11907 (by decide +kernel)
theorem j5403 (r : Rules) (d : Data r) : r.good 11798 11915 307 348 232 :=
  r.join (g61_65_37_38 r d) (g65_68_34_35 r d) 11798 11915 (by decide +kernel)
theorem j5404 (r : Rules) (d : Data r) : r.good 11847 12110 349 380 169 :=
  r.join (g68_71_33_34 r d) (g71_74_31_32 r d) 11847 12110 (by decide +kernel)
theorem j5405 (r : Rules) (d : Data r) : r.good 11847 11915 307 380 401 :=
  r.join (j5403 r d) (j5404 r d) 11847 11915 (by decide +kernel)
theorem j5406 (r : Rules) (d : Data r) : r.good 11670 11909 383 410 171 :=
  r.join (g74_76_30_31 r d) (g76_79_28_29 r d) 11670 11909 (by decide +kernel)
theorem j5407 (r : Rules) (d : Data r) : r.good 11670 11909 383 444 380 :=
  r.join (j5406 r d) (j5371 r d) 11670 11909 (by decide +kernel)
theorem j5408 (r : Rules) (d : Data r) : r.good 11847 11909 307 444 781 :=
  r.join (j5405 r d) (j5407 r d) 11847 11909 (by decide +kernel)
theorem j5409 (r : Rules) (d : Data r) : r.good 11823 11948 523 618 549 :=
  r.join (g97_102_21_22 r d) (g102_112_19_20 r d) 11823 11948 (by decide +kernel)
theorem j5410 (r : Rules) (d : Data r) : r.good 11823 11948 503 618 656 :=
  r.join (g94_97_22_23 r d) (j5409 r d) 11823 11948 (by decide +kernel)
theorem j5411 (r : Rules) (d : Data r) : r.good 11509 12293 653 720 338 :=
  r.join (g117_122_17_18 r d) (g122_127_16_17 r d) 11509 12293 (by decide +kernel)
theorem j5412 (r : Rules) (d : Data r) : r.good 11646 12293 619 720 486 :=
  r.join (g112_117_18_19 r d) (j5411 r d) 11646 12293 (by decide +kernel)
theorem j5413 (r : Rules) (d : Data r) : r.good 11823 11948 503 720 1142 :=
  r.join (j5410 r d) (j5412 r d) 11823 11948 (by decide +kernel)
theorem j5414 (r : Rules) (d : Data r) : r.good 11823 11948 449 720 1424 :=
  r.join (j5374 r d) (j5413 r d) 11823 11948 (by decide +kernel)
theorem j5415 (r : Rules) (d : Data r) : r.good 11847 11909 307 720 2205 :=
  r.join (j5408 r d) (j5414 r d) 11847 11909 (by decide +kernel)
theorem j5416 (r : Rules) (d : Data r) : r.good 11847 11907 191 720 2674 :=
  r.join (j5402 r d) (j5415 r d) 11847 11907 (by decide +kernel)
theorem j5417 (r : Rules) (d : Data r) : r.good 11606 12358 727 830 652 :=
  r.join (g127_136_15_16 r d) (g136_144_14_15 r d) 11606 12358 (by decide +kernel)
theorem j5418 (r : Rules) (d : Data r) : r.good 11796 12361 839 984 825 :=
  r.join (g144_151_13_14 r d) (g151_165_12_13 r d) 11796 12361 (by decide +kernel)
theorem j5419 (r : Rules) (d : Data r) : r.good 11796 12358 727 984 1477 :=
  r.join (j5417 r d) (j5418 r d) 11796 12358 (by decide +kernel)
theorem j5420 (r : Rules) (d : Data r) : r.good 11671 12755 991 1124 883 :=
  r.join (g165_177_11_12 r d) (g177_187_10_11 r d) 11671 12755 (by decide +kernel)
theorem j5421 (r : Rules) (d : Data r) : r.good 11672 12418 991 1622 3719 :=
  r.join (j5420 r d) (j5344 r d) 11672 12418 (by decide +kernel)
theorem j5422 (r : Rules) (d : Data r) : r.good 11796 12358 727 1622 5196 :=
  r.join (j5419 r d) (j5421 r d) 11796 12358 (by decide +kernel)
theorem j5423 (r : Rules) (d : Data r) : r.good 11847 11907 191 1622 7870 :=
  r.join (j5416 r d) (j5422 r d) 11847 11907 (by decide +kernel)
theorem j5424 (r : Rules) (d : Data r) : r.good 11847 11907 191 3674 19475 :=
  r.join (j5423 r d) (j5350 r d) 11847 11907 (by decide +kernel)
theorem j5425 (r : Rules) (d : Data r) : r.good 11847 11907 191 8168 45046 :=
  r.join (j5424 r d) (j5352 r d) 11847 11907 (by decide +kernel)
theorem j5426 (r : Rules) (d : Data r) : r.good 11839 16341 8171 11840 21026 :=
  r.join (g1024_1280_1_1 r d) (g1280_1420_1_1 r d) 11839 16341 (by decide +kernel)
theorem j5427 (r : Rules) (d : Data r) : r.good 11847 11907 191 11840 66072 :=
  r.join (j5425 r d) (j5426 r d) 11847 11907 (by decide +kernel)
theorem block123 (r : Rules) (d : Data r) : r.cover 11847 11907 :=
  r.finish (j5427 r d) 11847 11907 45 (by decide +kernel)
theorem j5428 (r : Rules) (d : Data r) : r.good 11883 12136 229 242 62 :=
  r.join (g48_50_51_52 r d) (g50_52_49_50 r d) 11883 12136 (by decide +kernel)
theorem j5429 (r : Rules) (d : Data r) : r.good 11883 12047 229 270 157 :=
  r.join (j5428 r d) (j5397 r d) 11883 12047 (by decide +kernel)
theorem j5430 (r : Rules) (d : Data r) : r.good 11886 12168 277 284 96 :=
  r.join (g57_59_42_43 r d) (g59_60_42_42 r d) 11886 12168 (by decide +kernel)
theorem j5431 (r : Rules) (d : Data r) : r.good 11886 12168 271 284 96 :=
  r.join (g56_57_43_44 r d) (j5430 r d) 11886 12168 (by decide +kernel)
theorem j5432 (r : Rules) (d : Data r) : r.good 11886 12012 271 294 128 :=
  r.join (j5431 r d) (g60_61_40_40 r d) 11886 12012 (by decide +kernel)
theorem j5433 (r : Rules) (d : Data r) : r.good 11886 12012 229 294 285 :=
  r.join (j5429 r d) (j5432 r d) 11886 12012 (by decide +kernel)
theorem j5434 (r : Rules) (d : Data r) : r.good 11886 12012 191 294 437 :=
  r.join (j5395 r d) (j5433 r d) 11886 12012 (by decide +kernel)
theorem j5435 (r : Rules) (d : Data r) : r.good 11795 12144 331 354 134 :=
  r.join (g65_67_35_36 r d) (g67_70_33_34 r d) 11795 12144 (by decide +kernel)
theorem j5436 (r : Rules) (d : Data r) : r.good 11795 11972 307 354 266 :=
  r.join (g61_65_37_38 r d) (j5435 r d) 11795 11972 (by decide +kernel)
theorem j5437 (r : Rules) (d : Data r) : r.good 11873 12058 373 402 171 :=
  r.join (g72_75_31_32 r d) (g75_78_29_30 r d) 11873 12058 (by decide +kernel)
theorem j5438 (r : Rules) (d : Data r) : r.good 11873 12058 359 402 239 :=
  r.join (g70_72_32_33 r d) (j5437 r d) 11873 12058 (by decide +kernel)
theorem j5439 (r : Rules) (d : Data r) : r.good 11873 12058 359 422 343 :=
  r.join (j5438 r d) (g78_81_28_29 r d) 11873 12058 (by decide +kernel)
theorem j5440 (r : Rules) (d : Data r) : r.good 11873 11972 307 422 609 :=
  r.join (j5436 r d) (j5439 r d) 11873 11972 (by decide +kernel)
theorem j5441 (r : Rules) (d : Data r) : r.good 11882 11985 431 492 387 :=
  r.join (g81_87_26_27 r d) (g87_93_24_25 r d) 11882 11985 (by decide +kernel)
theorem j5442 (r : Rules) (d : Data r) : r.good 11902 11975 499 572 398 :=
  r.join (g93_99_22_23 r d) (g99_104_20_21 r d) 11902 11975 (by decide +kernel)
theorem j5443 (r : Rules) (d : Data r) : r.good 11862 12139 607 692 522 :=
  r.join (g109_119_18_19 r d) (g119_124_17_18 r d) 11862 12139 (by decide +kernel)
theorem j5444 (r : Rules) (d : Data r) : r.good 11862 12116 577 692 706 :=
  r.join (g104_109_19_20 r d) (j5443 r d) 11862 12116 (by decide +kernel)
theorem j5445 (r : Rules) (d : Data r) : r.good 11902 11975 499 692 1104 :=
  r.join (j5442 r d) (j5444 r d) 11902 11975 (by decide +kernel)
theorem j5446 (r : Rules) (d : Data r) : r.good 11902 11975 431 692 1491 :=
  r.join (j5441 r d) (j5445 r d) 11902 11975 (by decide +kernel)
theorem j5447 (r : Rules) (d : Data r) : r.good 11902 11972 307 692 2100 :=
  r.join (j5440 r d) (j5446 r d) 11902 11972 (by decide +kernel)
theorem j5448 (r : Rules) (d : Data r) : r.good 11902 11972 191 692 2537 :=
  r.join (j5434 r d) (j5447 r d) 11902 11972 (by decide +kernel)
theorem j5449 (r : Rules) (d : Data r) : r.good 11805 12562 701 788 457 :=
  r.join (g124_129_16_17 r d) (g129_137_15_16 r d) 11805 12562 (by decide +kernel)
theorem j5450 (r : Rules) (d : Data r) : r.good 11746 12751 797 884 582 :=
  r.join (g137_145_14_15 r d) (g145_152_13_14 r d) 11746 12751 (by decide +kernel)
theorem j5451 (r : Rules) (d : Data r) : r.good 11796 12417 797 984 1095 :=
  r.join (j5450 r d) (g152_165_12_13 r d) 11796 12417 (by decide +kernel)
theorem j5452 (r : Rules) (d : Data r) : r.good 11805 12417 701 984 1552 :=
  r.join (j5449 r d) (j5451 r d) 11805 12417 (by decide +kernel)
theorem j5453 (r : Rules) (d : Data r) : r.good 11805 12417 701 1622 5271 :=
  r.join (j5452 r d) (j5421 r d) 11805 12417 (by decide +kernel)
theorem j5454 (r : Rules) (d : Data r) : r.good 11902 11972 191 1622 7808 :=
  r.join (j5448 r d) (j5453 r d) 11902 11972 (by decide +kernel)
theorem j5455 (r : Rules) (d : Data r) : r.good 11884 11995 2339 3674 7752 :=
  r.join (g344_428_4_5 r d) (g428_512_3_3 r d) 11884 11995 (by decide +kernel)
theorem j5456 (r : Rules) (d : Data r) : r.good 11884 11995 1627 3674 11605 :=
  r.join (j5348 r d) (j5455 r d) 11884 11995 (by decide +kernel)
theorem j5457 (r : Rules) (d : Data r) : r.good 11902 11972 191 3674 19413 :=
  r.join (j5454 r d) (j5456 r d) 11902 11972 (by decide +kernel)
theorem j5458 (r : Rules) (d : Data r) : r.good 11902 11972 191 8168 44984 :=
  r.join (j5457 r d) (j5352 r d) 11902 11972 (by decide +kernel)
theorem j5459 (r : Rules) (d : Data r) : r.good 11903 16341 8171 11904 21297 :=
  r.join (g1024_1280_1_1 r d) (g1280_1425_1_1 r d) 11903 16341 (by decide +kernel)
theorem j5460 (r : Rules) (d : Data r) : r.good 11903 11972 191 11904 66281 :=
  r.join (j5458 r d) (j5459 r d) 11903 11972 (by decide +kernel)
theorem block124 (r : Rules) (d : Data r) : r.cover 11908 11968 :=
  r.finish (j5460 r d) 11908 11968 45 (by decide +kernel)
theorem j5461 (r : Rules) (d : Data r) : r.good 11940 12032 191 212 60 :=
  r.join (g41_45_60_62 r d) (g45_46_56_57 r d) 11940 12032 (by decide +kernel)
theorem j5462 (r : Rules) (d : Data r) : r.good 11883 12041 223 242 124 :=
  r.join (g46_50_51_53 r d) (g50_52_49_50 r d) 11883 12041 (by decide +kernel)
theorem j5463 (r : Rules) (d : Data r) : r.good 11894 12194 271 314 197 :=
  r.join (g56_60_42_44 r d) (g60_64_38_41 r d) 11894 12194 (by decide +kernel)
theorem j5464 (r : Rules) (d : Data r) : r.good 11894 12047 251 314 260 :=
  r.join (g52_56_44_47 r d) (j5463 r d) 11894 12047 (by decide +kernel)
theorem j5465 (r : Rules) (d : Data r) : r.good 11894 12041 223 314 384 :=
  r.join (j5462 r d) (j5464 r d) 11894 12041 (by decide +kernel)
theorem j5466 (r : Rules) (d : Data r) : r.good 11940 12032 191 314 444 :=
  r.join (j5461 r d) (j5465 r d) 11940 12032 (by decide +kernel)
theorem j5467 (r : Rules) (d : Data r) : r.good 11936 12127 347 410 375 :=
  r.join (g67_73_32_34 r d) (g73_79_29_31 r d) 11936 12127 (by decide +kernel)
theorem j5468 (r : Rules) (d : Data r) : r.good 11936 12045 317 410 441 :=
  r.join (g64_67_35_37 r d) (j5467 r d) 11936 12045 (by decide +kernel)
theorem j5469 (r : Rules) (d : Data r) : r.good 11961 12122 419 510 529 :=
  r.join (g79_85_27_28 r d) (g85_96_23_26 r d) 11961 12122 (by decide +kernel)
theorem j5470 (r : Rules) (d : Data r) : r.good 11961 12045 317 510 970 :=
  r.join (j5468 r d) (j5469 r d) 11961 12045 (by decide +kernel)
theorem j5471 (r : Rules) (d : Data r) : r.good 11917 12452 521 702 1035 :=
  r.join (g96_106_20_23 r d) (g106_125_17_20 r d) 11917 12452 (by decide +kernel)
theorem j5472 (r : Rules) (d : Data r) : r.good 11961 12045 317 702 2005 :=
  r.join (j5470 r d) (j5471 r d) 11961 12045 (by decide +kernel)
theorem j5473 (r : Rules) (d : Data r) : r.good 11961 12032 191 702 2449 :=
  r.join (j5466 r d) (j5472 r d) 11961 12032 (by decide +kernel)
theorem j5474 (r : Rules) (d : Data r) : r.good 11522 12052 709 1022 1793 :=
  r.join (g125_142_14_16 r d) (g142_171_11_14 r d) 11522 12052 (by decide +kernel)
theorem j5475 (r : Rules) (d : Data r) : r.good 11871 12371 1031 1622 3441 :=
  r.join (g171_214_9_11 r d) (g214_256_7_9 r d) 11871 12371 (by decide +kernel)
theorem j5476 (r : Rules) (d : Data r) : r.good 11871 12052 709 1622 5234 :=
  r.join (j5474 r d) (j5475 r d) 11871 12052 (by decide +kernel)
theorem j5477 (r : Rules) (d : Data r) : r.good 11961 12032 191 1622 7683 :=
  r.join (j5473 r d) (j5476 r d) 11961 12032 (by decide +kernel)
theorem j5478 (r : Rules) (d : Data r) : r.good 11961 12032 191 3674 19288 :=
  r.join (j5477 r d) (j5305 r d) 11961 12032 (by decide +kernel)
theorem j5479 (r : Rules) (d : Data r) : r.good 11961 12032 191 8168 44859 :=
  r.join (j5478 r d) (j5352 r d) 11961 12032 (by decide +kernel)
theorem j5480 (r : Rules) (d : Data r) : r.good 11969 16341 8171 11970 21784 :=
  r.join (g1024_1280_1_1 r d) (g1280_1434_1_1 r d) 11969 16341 (by decide +kernel)
theorem j5481 (r : Rules) (d : Data r) : r.good 11969 12032 191 11970 66643 :=
  r.join (j5479 r d) (j5480 r d) 11969 12032 (by decide +kernel)
theorem block125 (r : Rules) (d : Data r) : r.cover 11969 12029 :=
  r.finish (j5481 r d) 11969 12029 45 (by decide +kernel)
theorem j5482 (r : Rules) (d : Data r) : r.good 12027 12223 191 212 30 :=
  r.join (g41_45_60_63 r d) (g45_46_57_57 r d) 12027 12223 (by decide +kernel)
theorem j5483 (r : Rules) (d : Data r) : r.good 11822 12188 239 258 94 :=
  r.join (g50_52_49_50 r d) (g52_54_46_48 r d) 11822 12188 (by decide +kernel)
theorem j5484 (r : Rules) (d : Data r) : r.good 11883 12188 223 258 187 :=
  r.join (g46_50_51_54 r d) (j5483 r d) 11883 12188 (by decide +kernel)
theorem j5485 (r : Rules) (d : Data r) : r.good 11894 12305 281 314 197 :=
  r.join (g58_60_42_43 r d) (g60_64_38_41 r d) 11894 12305 (by decide +kernel)
theorem j5486 (r : Rules) (d : Data r) : r.good 11911 12097 263 314 229 :=
  r.join (g54_58_43_45 r d) (j5485 r d) 11911 12097 (by decide +kernel)
theorem j5487 (r : Rules) (d : Data r) : r.good 11911 12097 223 314 416 :=
  r.join (j5484 r d) (j5486 r d) 11911 12097 (by decide +kernel)
theorem j5488 (r : Rules) (d : Data r) : r.good 12027 12097 191 314 446 :=
  r.join (j5482 r d) (j5487 r d) 12027 12097 (by decide +kernel)
theorem j5489 (r : Rules) (d : Data r) : r.good 11936 12127 317 410 441 :=
  r.join (g64_67_35_38 r d) (j5467 r d) 11936 12127 (by decide +kernel)
theorem j5490 (r : Rules) (d : Data r) : r.good 11975 12127 317 480 863 :=
  r.join (j5489 r d) (g79_91_25_28 r d) 11975 12127 (by decide +kernel)
theorem j5491 (r : Rules) (d : Data r) : r.good 11823 12174 487 618 693 :=
  r.join (g91_102_21_24 r d) (g102_112_19_21 r d) 11823 12174 (by decide +kernel)
theorem j5492 (r : Rules) (d : Data r) : r.good 11975 12127 317 618 1556 :=
  r.join (j5490 r d) (j5491 r d) 11975 12127 (by decide +kernel)
theorem j5493 (r : Rules) (d : Data r) : r.good 12027 12097 191 618 2002 :=
  r.join (j5488 r d) (j5492 r d) 12027 12097 (by decide +kernel)
theorem j5494 (r : Rules) (d : Data r) : r.good 11942 12379 619 854 1217 :=
  r.join (g112_130_16_19 r d) (g130_146_14_16 r d) 11942 12379 (by decide +kernel)
theorem j5495 (r : Rules) (d : Data r) : r.good 11889 12587 1049 1622 3321 :=
  r.join (g174_215_9_11 r d) (g215_256_7_9 r d) 11889 12587 (by decide +kernel)
theorem j5496 (r : Rules) (d : Data r) : r.good 11889 12587 857 1622 4428 :=
  r.join (g146_174_11_14 r d) (j5495 r d) 11889 12587 (by decide +kernel)
theorem j5497 (r : Rules) (d : Data r) : r.good 11942 12379 619 1622 5645 :=
  r.join (j5494 r d) (j5496 r d) 11942 12379 (by decide +kernel)
theorem j5498 (r : Rules) (d : Data r) : r.good 12027 12097 191 1622 7647 :=
  r.join (j5493 r d) (j5497 r d) 12027 12097 (by decide +kernel)
theorem j5499 (r : Rules) (d : Data r) : r.good 12027 12097 191 3674 19252 :=
  r.join (j5498 r d) (j5305 r d) 12027 12097 (by decide +kernel)
theorem j5500 (r : Rules) (d : Data r) : r.good 12027 12097 191 8168 44823 :=
  r.join (j5499 r d) (j5352 r d) 12027 12097 (by decide +kernel)
theorem j5501 (r : Rules) (d : Data r) : r.good 12011 16341 8171 12012 22055 :=
  r.join (g1024_1280_1_1 r d) (g1280_1439_1_1 r d) 12011 16341 (by decide +kernel)
theorem j5502 (r : Rules) (d : Data r) : r.good 12027 12097 191 12012 66878 :=
  r.join (j5500 r d) (j5501 r d) 12027 12097 (by decide +kernel)
theorem block126 (r : Rules) (d : Data r) : r.cover 12030 12090 :=
  r.finish (j5502 r d) 12030 12090 45 (by decide +kernel)
theorem j5503 (r : Rules) (d : Data r) : r.good 12031 12237 211 228 92 :=
  r.join (g45_46_57_57 r d) (g46_48_53_54 r d) 12031 12237 (by decide +kernel)
theorem j5504 (r : Rules) (d : Data r) : r.good 12031 12213 197 228 122 :=
  r.join (g43_45_60_61 r d) (j5503 r d) 12031 12213 (by decide +kernel)
theorem j5505 (r : Rules) (d : Data r) : r.good 12031 12213 191 228 152 :=
  r.join (g41_43_62_63 r d) (j5504 r d) 12031 12213 (by decide +kernel)
theorem j5506 (r : Rules) (d : Data r) : r.good 11908 12348 229 234 31 :=
  r.join (g48_49_52_53 r d) (g49_50_51_52 r d) 11908 12348 (by decide +kernel)
theorem j5507 (r : Rules) (d : Data r) : r.good 12050 12188 229 242 94 :=
  r.join (j5506 r d) (g50_52_50_50 r d) 12050 12188 (by decide +kernel)
theorem j5508 (r : Rules) (d : Data r) : r.good 12079 12298 251 264 63 :=
  r.join (g52_54_47_48 r d) (g54_55_45_46 r d) 12079 12298 (by decide +kernel)
theorem j5509 (r : Rules) (d : Data r) : r.good 12079 12188 229 264 157 :=
  r.join (j5507 r d) (j5508 r d) 12079 12188 (by decide +kernel)
theorem j5510 (r : Rules) (d : Data r) : r.good 12083 12168 277 294 129 :=
  r.join (g57_59_43_43 r d) (g59_61_41_42 r d) 12083 12168 (by decide +kernel)
theorem j5511 (r : Rules) (d : Data r) : r.good 12083 12168 269 294 161 :=
  r.join (g55_57_44_45 r d) (j5510 r d) 12083 12168 (by decide +kernel)
theorem j5512 (r : Rules) (d : Data r) : r.good 12083 12168 229 294 318 :=
  r.join (j5509 r d) (j5511 r d) 12083 12168 (by decide +kernel)
theorem j5513 (r : Rules) (d : Data r) : r.good 12083 12168 191 294 470 :=
  r.join (j5505 r d) (j5512 r d) 12083 12168 (by decide +kernel)
theorem j5514 (r : Rules) (d : Data r) : r.good 12002 12246 331 354 100 :=
  r.join (g65_67_35_36 r d) (g67_70_34_35 r d) 12002 12246 (by decide +kernel)
theorem j5515 (r : Rules) (d : Data r) : r.good 12046 12246 307 354 232 :=
  r.join (g61_65_38_39 r d) (j5514 r d) 12046 12246 (by decide +kernel)
theorem j5516 (r : Rules) (d : Data r) : r.good 12059 12306 379 410 206 :=
  r.join (g73_76_31_32 r d) (g76_79_29_30 r d) 12059 12306 (by decide +kernel)
theorem j5517 (r : Rules) (d : Data r) : r.good 12059 12205 359 410 274 :=
  r.join (g70_73_32_33 r d) (j5516 r d) 12059 12205 (by decide +kernel)
theorem j5518 (r : Rules) (d : Data r) : r.good 12059 12150 359 444 484 :=
  r.join (j5517 r d) (g79_85_27_28 r d) 12059 12150 (by decide +kernel)
theorem j5519 (r : Rules) (d : Data r) : r.good 12059 12150 307 444 716 :=
  r.join (j5515 r d) (j5518 r d) 12059 12150 (by decide +kernel)
theorem j5520 (r : Rules) (d : Data r) : r.good 11986 12500 449 480 211 :=
  r.join (g85_88_26_27 r d) (g88_91_25_26 r d) 11986 12500 (by decide +kernel)
theorem j5521 (r : Rules) (d : Data r) : r.good 12034 12253 523 578 290 :=
  r.join (g97_100_22_23 r d) (g100_105_20_21 r d) 12034 12253 (by decide +kernel)
theorem j5522 (r : Rules) (d : Data r) : r.good 12034 12174 487 578 433 :=
  r.join (g91_97_23_24 r d) (j5521 r d) 12034 12174 (by decide +kernel)
theorem j5523 (r : Rules) (d : Data r) : r.good 11917 12259 613 702 523 :=
  r.join (g110_120_18_19 r d) (g120_125_17_18 r d) 11917 12259 (by decide +kernel)
theorem j5524 (r : Rules) (d : Data r) : r.good 11917 12259 587 702 707 :=
  r.join (g105_110_19_20 r d) (j5523 r d) 11917 12259 (by decide +kernel)
theorem j5525 (r : Rules) (d : Data r) : r.good 12034 12174 487 702 1140 :=
  r.join (j5522 r d) (j5524 r d) 12034 12174 (by decide +kernel)
theorem j5526 (r : Rules) (d : Data r) : r.good 12034 12174 449 702 1351 :=
  r.join (j5520 r d) (j5525 r d) 12034 12174 (by decide +kernel)
theorem j5527 (r : Rules) (d : Data r) : r.good 12059 12150 307 702 2067 :=
  r.join (j5519 r d) (j5526 r d) 12059 12150 (by decide +kernel)
theorem j5528 (r : Rules) (d : Data r) : r.good 12083 12150 191 702 2537 :=
  r.join (j5513 r d) (j5527 r d) 12083 12150 (by decide +kernel)
theorem j5529 (r : Rules) (d : Data r) : r.good 11955 12630 709 798 458 :=
  r.join (g125_130_16_17 r d) (g130_138_15_16 r d) 11955 12630 (by decide +kernel)
theorem j5530 (r : Rules) (d : Data r) : r.good 11942 12854 809 888 583 :=
  r.join (g138_146_14_15 r d) (g146_153_13_14 r d) 11942 12854 (by decide +kernel)
theorem j5531 (r : Rules) (d : Data r) : r.good 11942 12697 809 992 1097 :=
  r.join (j5530 r d) (g153_166_12_13 r d) 11942 12697 (by decide +kernel)
theorem j5532 (r : Rules) (d : Data r) : r.good 11955 12630 709 992 1555 :=
  r.join (j5529 r d) (j5531 r d) 11955 12630 (by decide +kernel)
theorem j5533 (r : Rules) (d : Data r) : r.good 11693 12827 997 1130 884 :=
  r.join (g166_178_11_12 r d) (g178_188_10_11 r d) 11693 12827 (by decide +kernel)
theorem j5534 (r : Rules) (d : Data r) : r.good 11672 12660 1151 1622 2796 :=
  r.join (g188_205_9_10 r d) (j5343 r d) 11672 12660 (by decide +kernel)
theorem j5535 (r : Rules) (d : Data r) : r.good 11693 12660 997 1622 3680 :=
  r.join (j5533 r d) (j5534 r d) 11693 12660 (by decide +kernel)
theorem j5536 (r : Rules) (d : Data r) : r.good 11955 12630 709 1622 5235 :=
  r.join (j5532 r d) (j5535 r d) 11955 12630 (by decide +kernel)
theorem j5537 (r : Rules) (d : Data r) : r.good 12083 12150 191 1622 7772 :=
  r.join (j5528 r d) (j5536 r d) 12083 12150 (by decide +kernel)
theorem j5538 (r : Rules) (d : Data r) : r.good 11884 14033 2339 3674 7752 :=
  r.join (g344_428_4_5 r d) (g428_512_3_4 r d) 11884 14033 (by decide +kernel)
theorem j5539 (r : Rules) (d : Data r) : r.good 11884 13015 1627 3674 11605 :=
  r.join (j5348 r d) (j5538 r d) 11884 13015 (by decide +kernel)
theorem j5540 (r : Rules) (d : Data r) : r.good 12083 12150 191 3674 19377 :=
  r.join (j5537 r d) (j5539 r d) 12083 12150 (by decide +kernel)
theorem j5541 (r : Rules) (d : Data r) : r.good 12083 12150 191 8168 44948 :=
  r.join (j5540 r d) (j5352 r d) 12083 12150 (by decide +kernel)
theorem j5542 (r : Rules) (d : Data r) : r.good 12073 16341 8171 12074 22381 :=
  r.join (g1024_1280_1_1 r d) (g1280_1445_1_1 r d) 12073 16341 (by decide +kernel)
theorem j5543 (r : Rules) (d : Data r) : r.good 12083 12150 191 12074 67329 :=
  r.join (j5541 r d) (j5542 r d) 12083 12150 (by decide +kernel)
theorem block127 (r : Rules) (d : Data r) : r.cover 12091 12150 :=
  r.finish (j5543 r d) 12091 12150 45 (by decide +kernel)
theorem j5544 (r : Rules) (d : Data r) : r.good 12139 12223 191 224 92 :=
  r.join (g41_45_61_63 r d) (g45_47_54_57 r d) 12139 12223 (by decide +kernel)
theorem j5545 (r : Rules) (d : Data r) : r.good 12048 12257 227 252 125 :=
  r.join (g47_51_50_53 r d) (g51_53_48_50 r d) 12048 12257 (by decide +kernel)
theorem j5546 (r : Rules) (d : Data r) : r.good 12013 12335 257 294 129 :=
  r.join (g53_57_44_47 r d) (g57_61_41_44 r d) 12013 12335 (by decide +kernel)
theorem j5547 (r : Rules) (d : Data r) : r.good 12048 12257 227 294 254 :=
  r.join (j5545 r d) (j5546 r d) 12048 12257 (by decide +kernel)
theorem j5548 (r : Rules) (d : Data r) : r.good 12139 12223 191 294 346 :=
  r.join (j5544 r d) (j5547 r d) 12139 12223 (by decide +kernel)
theorem j5549 (r : Rules) (d : Data r) : r.good 11910 12246 331 398 272 :=
  r.join (g65_71_33_36 r d) (g71_77_30_33 r d) 11910 12246 (by decide +kernel)
theorem j5550 (r : Rules) (d : Data r) : r.good 12046 12246 307 398 404 :=
  r.join (g61_65_38_39 r d) (j5549 r d) 12046 12246 (by decide +kernel)
theorem j5551 (r : Rules) (d : Data r) : r.good 12124 12291 401 500 563 :=
  r.join (g77_83_28_30 r d) (g83_94_24_27 r d) 12124 12291 (by decide +kernel)
theorem j5552 (r : Rules) (d : Data r) : r.good 12117 12326 503 692 1033 :=
  r.join (g94_105_21_24 r d) (g105_124_17_20 r d) 12117 12326 (by decide +kernel)
theorem j5553 (r : Rules) (d : Data r) : r.good 12124 12291 401 692 1596 :=
  r.join (j5551 r d) (j5552 r d) 12124 12291 (by decide +kernel)
theorem j5554 (r : Rules) (d : Data r) : r.good 12124 12246 307 692 2000 :=
  r.join (j5550 r d) (j5553 r d) 12124 12246 (by decide +kernel)
theorem j5555 (r : Rules) (d : Data r) : r.good 12139 12223 191 692 2346 :=
  r.join (j5548 r d) (j5554 r d) 12139 12223 (by decide +kernel)
theorem j5556 (r : Rules) (d : Data r) : r.good 11494 12344 701 1020 1753 :=
  r.join (g124_141_14_17 r d) (g141_170_11_14 r d) 11494 12344 (by decide +kernel)
theorem j5557 (r : Rules) (d : Data r) : r.good 11763 12251 1021 1622 3480 :=
  r.join (g170_213_9_11 r d) (g213_256_7_9 r d) 11763 12251 (by decide +kernel)
theorem j5558 (r : Rules) (d : Data r) : r.good 11763 12251 701 1622 5233 :=
  r.join (j5556 r d) (j5557 r d) 11763 12251 (by decide +kernel)
theorem j5559 (r : Rules) (d : Data r) : r.good 12139 12223 191 1622 7579 :=
  r.join (j5555 r d) (j5558 r d) 12139 12223 (by decide +kernel)
theorem j5560 (r : Rules) (d : Data r) : r.good 12139 12223 191 3674 19184 :=
  r.join (j5559 r d) (j5305 r d) 12139 12223 (by decide +kernel)
theorem j5561 (r : Rules) (d : Data r) : r.good 12139 12223 191 8168 44755 :=
  r.join (j5560 r d) (j5352 r d) 12139 12223 (by decide +kernel)
theorem j5562 (r : Rules) (d : Data r) : r.good 12149 16341 8171 12150 22815 :=
  r.join (g1024_1280_1_1 r d) (g1280_1453_1_1 r d) 12149 16341 (by decide +kernel)
theorem j5563 (r : Rules) (d : Data r) : r.good 12149 12223 191 12150 67570 :=
  r.join (j5561 r d) (j5562 r d) 12149 12223 (by decide +kernel)
theorem block128 (r : Rules) (d : Data r) : r.cover 12151 12211 :=
  r.finish (j5563 r d) 12151 12211 45 (by decide +kernel)
theorem j5564 (r : Rules) (d : Data r) : r.good 12139 12414 191 212 60 :=
  r.join (g41_45_61_64 r d) (g45_46_57_58 r d) 12139 12414 (by decide +kernel)
theorem j5565 (r : Rules) (d : Data r) : r.good 12116 12427 223 242 156 :=
  r.join (g46_50_52_55 r d) (g50_52_50_51 r d) 12116 12427 (by decide +kernel)
theorem j5566 (r : Rules) (d : Data r) : r.good 12207 12305 271 314 197 :=
  r.join (g56_60_43_45 r d) (g60_64_39_41 r d) 12207 12305 (by decide +kernel)
theorem j5567 (r : Rules) (d : Data r) : r.good 12207 12298 251 314 260 :=
  r.join (g52_56_45_48 r d) (j5566 r d) 12207 12298 (by decide +kernel)
theorem j5568 (r : Rules) (d : Data r) : r.good 12207 12298 223 314 416 :=
  r.join (j5565 r d) (j5567 r d) 12207 12298 (by decide +kernel)
theorem j5569 (r : Rules) (d : Data r) : r.good 12207 12298 191 314 476 :=
  r.join (j5564 r d) (j5568 r d) 12207 12298 (by decide +kernel)
theorem j5570 (r : Rules) (d : Data r) : r.good 11936 12491 347 410 307 :=
  r.join (g67_73_32_35 r d) (g73_79_29_32 r d) 11936 12491 (by decide +kernel)
theorem j5571 (r : Rules) (d : Data r) : r.good 12132 12362 317 410 373 :=
  r.join (g64_67_36_38 r d) (j5570 r d) 12132 12362 (by decide +kernel)
theorem j5572 (r : Rules) (d : Data r) : r.good 11975 12569 419 480 422 :=
  r.join (g79_85_27_29 r d) (g85_91_25_27 r d) 11975 12569 (by decide +kernel)
theorem j5573 (r : Rules) (d : Data r) : r.good 12132 12362 317 480 795 :=
  r.join (j5571 r d) (j5572 r d) 12132 12362 (by decide +kernel)
theorem j5574 (r : Rules) (d : Data r) : r.good 12053 12551 523 710 999 :=
  r.join (g97_107_20_23 r d) (g107_126_17_20 r d) 12053 12551 (by decide +kernel)
theorem j5575 (r : Rules) (d : Data r) : r.good 12053 12551 487 710 1142 :=
  r.join (g91_97_23_25 r d) (j5574 r d) 12053 12551 (by decide +kernel)
theorem j5576 (r : Rules) (d : Data r) : r.good 12132 12362 317 710 1937 :=
  r.join (j5573 r d) (j5575 r d) 12132 12362 (by decide +kernel)
theorem j5577 (r : Rules) (d : Data r) : r.good 12207 12298 191 710 2413 :=
  r.join (j5569 r d) (j5576 r d) 12207 12298 (by decide +kernel)
theorem j5578 (r : Rules) (d : Data r) : r.good 11578 12434 719 1032 1796 :=
  r.join (g126_143_14_17 r d) (g143_172_11_14 r d) 11578 12434 (by decide +kernel)
theorem j5579 (r : Rules) (d : Data r) : r.good 11871 12395 1033 1622 3401 :=
  r.join (g172_214_9_11 r d) (g214_256_7_9 r d) 11871 12395 (by decide +kernel)
theorem j5580 (r : Rules) (d : Data r) : r.good 11871 12395 719 1622 5197 :=
  r.join (j5578 r d) (j5579 r d) 11871 12395 (by decide +kernel)
theorem j5581 (r : Rules) (d : Data r) : r.good 12207 12298 191 1622 7610 :=
  r.join (j5577 r d) (j5580 r d) 12207 12298 (by decide +kernel)
theorem j5582 (r : Rules) (d : Data r) : r.good 12207 12298 191 3674 19215 :=
  r.join (j5581 r d) (j5305 r d) 12207 12298 (by decide +kernel)
theorem j5583 (r : Rules) (d : Data r) : r.good 12207 12298 191 8168 44786 :=
  r.join (j5582 r d) (j5352 r d) 12207 12298 (by decide +kernel)
theorem j5584 (r : Rules) (d : Data r) : r.good 12211 16341 8171 12212 23141 :=
  r.join (g1024_1280_1_1 r d) (g1280_1459_1_1 r d) 12211 16341 (by decide +kernel)
theorem j5585 (r : Rules) (d : Data r) : r.good 12211 12298 191 12212 67927 :=
  r.join (j5583 r d) (j5584 r d) 12211 12298 (by decide +kernel)
theorem block129 (r : Rules) (d : Data r) : r.cover 12212 12272 :=
  r.finish (j5585 r d) 12212 12272 45 (by decide +kernel)
theorem j5586 (r : Rules) (d : Data r) : r.good 12214 12410 193 198 30 :=
  r.join (g42_43_63_64 r d) (g43_44_62_62 r d) 12214 12410 (by decide +kernel)
theorem j5587 (r : Rules) (d : Data r) : r.good 12224 12410 191 198 60 :=
  r.join (g41_42_64_64 r d) (j5586 r d) 12224 12410 (by decide +kernel)
theorem j5588 (r : Rules) (d : Data r) : r.good 12238 12448 199 212 60 :=
  r.join (g44_45_61_62 r d) (g45_46_58_58 r d) 12238 12448 (by decide +kernel)
theorem j5589 (r : Rules) (d : Data r) : r.good 12265 12484 223 228 62 :=
  r.join (g46_47_55_55 r d) (g47_48_54_54 r d) 12265 12484 (by decide +kernel)
theorem j5590 (r : Rules) (d : Data r) : r.good 12265 12448 199 228 122 :=
  r.join (j5588 r d) (j5589 r d) 12265 12448 (by decide +kernel)
theorem j5591 (r : Rules) (d : Data r) : r.good 12265 12410 191 228 182 :=
  r.join (j5587 r d) (j5590 r d) 12265 12410 (by decide +kernel)
theorem j5592 (r : Rules) (d : Data r) : r.good 12137 12581 229 234 62 :=
  r.join (g48_49_53_54 r d) (g49_50_52_53 r d) 12137 12581 (by decide +kernel)
theorem j5593 (r : Rules) (d : Data r) : r.good 12189 12427 239 242 62 :=
  r.join (g50_51_51_51 r d) (g51_52_50_51 r d) 12189 12427 (by decide +kernel)
theorem j5594 (r : Rules) (d : Data r) : r.good 12189 12427 229 242 124 :=
  r.join (j5592 r d) (j5593 r d) 12189 12427 (by decide +kernel)
theorem j5595 (r : Rules) (d : Data r) : r.good 12079 12549 251 258 63 :=
  r.join (g52_53_48_49 r d) (g53_54_47_48 r d) 12079 12549 (by decide +kernel)
theorem j5596 (r : Rules) (d : Data r) : r.good 12105 12623 263 270 0 :=
  r.join (g54_55_46_47 r d) (g55_56_45_46 r d) 12105 12623 (by decide +kernel)
theorem j5597 (r : Rules) (d : Data r) : r.good 12105 12549 251 270 63 :=
  r.join (j5595 r d) (j5596 r d) 12105 12549 (by decide +kernel)
theorem j5598 (r : Rules) (d : Data r) : r.good 12189 12427 229 270 187 :=
  r.join (j5594 r d) (j5597 r d) 12189 12427 (by decide +kernel)
theorem j5599 (r : Rules) (d : Data r) : r.good 12195 12464 271 278 32 :=
  r.join (g56_57_45_45 r d) (g57_58_44_44 r d) 12195 12464 (by decide +kernel)
theorem j5600 (r : Rules) (d : Data r) : r.good 12169 12451 281 284 64 :=
  r.join (g58_59_43_44 r d) (g59_60_43_43 r d) 12169 12451 (by decide +kernel)
theorem j5601 (r : Rules) (d : Data r) : r.good 12195 12451 271 284 96 :=
  r.join (j5599 r d) (j5600 r d) 12195 12451 (by decide +kernel)
theorem j5602 (r : Rules) (d : Data r) : r.good 12013 12586 293 308 65 :=
  r.join (g60_61_41_42 r d) (g61_62_39_40 r d) 12013 12586 (by decide +kernel)
theorem j5603 (r : Rules) (d : Data r) : r.good 12207 12439 293 314 131 :=
  r.join (j5602 r d) (g62_64_39_39 r d) 12207 12439 (by decide +kernel)
theorem j5604 (r : Rules) (d : Data r) : r.good 12207 12439 271 314 227 :=
  r.join (j5601 r d) (j5603 r d) 12207 12439 (by decide +kernel)
theorem j5605 (r : Rules) (d : Data r) : r.good 12207 12427 229 314 414 :=
  r.join (j5598 r d) (j5604 r d) 12207 12427 (by decide +kernel)
theorem j5606 (r : Rules) (d : Data r) : r.good 12265 12410 191 314 596 :=
  r.join (j5591 r d) (j5605 r d) 12265 12410 (by decide +kernel)
theorem j5607 (r : Rules) (d : Data r) : r.good 12247 12577 317 332 66 :=
  r.join (g64_65_38_39 r d) (g65_66_37_37 r d) 12247 12577 (by decide +kernel)
theorem j5608 (r : Rules) (d : Data r) : r.good 12247 12468 317 338 99 :=
  r.join (j5607 r d) (g66_67_36_36 r d) 12247 12468 (by decide +kernel)
theorem j5609 (r : Rules) (d : Data r) : r.good 12215 12491 347 354 67 :=
  r.join (g67_69_35_35 r d) (g69_70_34_35 r d) 12215 12491 (by decide +kernel)
theorem j5610 (r : Rules) (d : Data r) : r.good 12206 12477 359 368 67 :=
  r.join (g70_71_34_34 r d) (g71_72_33_33 r d) 12206 12477 (by decide +kernel)
theorem j5611 (r : Rules) (d : Data r) : r.good 12215 12477 347 368 134 :=
  r.join (j5609 r d) (j5610 r d) 12215 12477 (by decide +kernel)
theorem j5612 (r : Rules) (d : Data r) : r.good 12247 12468 317 368 233 :=
  r.join (j5608 r d) (j5611 r d) 12247 12468 (by decide +kernel)
theorem j5613 (r : Rules) (d : Data r) : r.good 12256 12447 379 390 102 :=
  r.join (g73_75_32_32 r d) (g75_76_31_31 r d) 12256 12447 (by decide +kernel)
theorem j5614 (r : Rules) (d : Data r) : r.good 12256 12447 373 390 102 :=
  r.join (g72_73_32_33 r d) (j5613 r d) 12256 12447 (by decide +kernel)
theorem j5615 (r : Rules) (d : Data r) : r.good 12270 12430 397 410 103 :=
  r.join (g76_77_30_31 r d) (g77_79_30_30 r d) 12270 12430 (by decide +kernel)
theorem j5616 (r : Rules) (d : Data r) : r.good 12270 12430 373 410 205 :=
  r.join (j5614 r d) (j5615 r d) 12270 12430 (by decide +kernel)
theorem j5617 (r : Rules) (d : Data r) : r.good 12270 12430 317 410 438 :=
  r.join (j5612 r d) (j5616 r d) 12270 12430 (by decide +kernel)
theorem j5618 (r : Rules) (d : Data r) : r.good 12209 12498 419 434 139 :=
  r.join (g79_81_29_29 r d) (g81_83_28_28 r d) 12209 12498 (by decide +kernel)
theorem j5619 (r : Rules) (d : Data r) : r.good 12123 12403 439 450 105 :=
  r.join (g83_84_27_28 r d) (g84_86_27_27 r d) 12123 12403 (by decide +kernel)
theorem j5620 (r : Rules) (d : Data r) : r.good 12209 12403 419 450 244 :=
  r.join (j5618 r d) (j5619 r d) 12209 12403 (by decide +kernel)
theorem j5621 (r : Rules) (d : Data r) : r.good 12175 12446 461 488 177 :=
  r.join (g87_90_26_26 r d) (g90_92_25_25 r d) 12175 12446 (by decide +kernel)
theorem j5622 (r : Rules) (d : Data r) : r.good 12216 12474 491 510 106 :=
  r.join (g92_93_24_25 r d) (g93_96_24_24 r d) 12216 12474 (by decide +kernel)
theorem j5623 (r : Rules) (d : Data r) : r.good 12216 12446 461 510 283 :=
  r.join (j5621 r d) (j5622 r d) 12216 12446 (by decide +kernel)
theorem j5624 (r : Rules) (d : Data r) : r.good 12216 12446 457 510 318 :=
  r.join (g86_87_26_27 r d) (j5623 r d) 12216 12446 (by decide +kernel)
theorem j5625 (r : Rules) (d : Data r) : r.good 12216 12403 419 510 562 :=
  r.join (j5620 r d) (j5624 r d) 12216 12403 (by decide +kernel)
theorem j5626 (r : Rules) (d : Data r) : r.good 12270 12403 317 510 1000 :=
  r.join (j5617 r d) (j5625 r d) 12270 12403 (by decide +kernel)
theorem j5627 (r : Rules) (d : Data r) : r.good 12254 12442 541 564 145 :=
  r.join (g98_101_22_22 r d) (g101_102_21_22 r d) 12254 12442 (by decide +kernel)
theorem j5628 (r : Rules) (d : Data r) : r.good 12254 12442 521 564 217 :=
  r.join (g96_98_23_23 r d) (j5627 r d) 12254 12442 (by decide +kernel)
theorem j5629 (r : Rules) (d : Data r) : r.good 12117 12517 569 588 145 :=
  r.join (g102_105_21_21 r d) (g105_106_20_21 r d) 12117 12517 (by decide +kernel)
theorem j5630 (r : Rules) (d : Data r) : r.good 12260 12452 593 618 221 :=
  r.join (g106_111_20_20 r d) (g111_112_19_20 r d) 12260 12452 (by decide +kernel)
theorem j5631 (r : Rules) (d : Data r) : r.good 12260 12452 569 618 366 :=
  r.join (j5629 r d) (j5630 r d) 12260 12452 (by decide +kernel)
theorem j5632 (r : Rules) (d : Data r) : r.good 12260 12442 521 618 583 :=
  r.join (j5628 r d) (j5631 r d) 12260 12442 (by decide +kernel)
theorem j5633 (r : Rules) (d : Data r) : r.good 12217 12619 619 644 111 :=
  r.join (g112_113_19_20 r d) (g113_116_19_19 r d) 12217 12619 (by decide +kernel)
theorem j5634 (r : Rules) (d : Data r) : r.good 12217 12619 619 648 148 :=
  r.join (j5633 r d) (g116_117_18_19 r d) 12217 12619 (by decide +kernel)
theorem j5635 (r : Rules) (d : Data r) : r.good 12186 12406 653 684 224 :=
  r.join (g117_122_18_18 r d) (g122_123_17_18 r d) 12186 12406 (by decide +kernel)
theorem j5636 (r : Rules) (d : Data r) : r.good 12223 12941 719 728 75 :=
  r.join (g126_127_17_17 r d) (g127_128_16_17 r d) 12223 12941 (by decide +kernel)
theorem j5637 (r : Rules) (d : Data r) : r.good 12223 12437 691 728 150 :=
  r.join (g123_126_17_17 r d) (j5636 r d) 12223 12437 (by decide +kernel)
theorem j5638 (r : Rules) (d : Data r) : r.good 12223 12406 653 728 374 :=
  r.join (j5635 r d) (j5637 r d) 12223 12406 (by decide +kernel)
theorem j5639 (r : Rules) (d : Data r) : r.good 12223 12406 619 728 522 :=
  r.join (j5634 r d) (j5638 r d) 12223 12406 (by decide +kernel)
theorem j5640 (r : Rules) (d : Data r) : r.good 12260 12406 521 728 1105 :=
  r.join (j5632 r d) (j5639 r d) 12260 12406 (by decide +kernel)
theorem j5641 (r : Rules) (d : Data r) : r.good 12270 12403 317 728 2105 :=
  r.join (j5626 r d) (j5640 r d) 12270 12403 (by decide +kernel)
theorem j5642 (r : Rules) (d : Data r) : r.good 12270 12403 191 728 2701 :=
  r.join (j5606 r d) (j5641 r d) 12270 12403 (by decide +kernel)
theorem j5643 (r : Rules) (d : Data r) : r.good 11595 13072 769 774 76 :=
  r.join (g134_135_15_16 r d) (g135_136_15_16 r d) 11595 13072 (by decide +kernel)
theorem j5644 (r : Rules) (d : Data r) : r.good 12176 12868 757 774 152 :=
  r.join (g132_134_16_16 r d) (j5643 r d) 12176 12868 (by decide +kernel)
theorem j5645 (r : Rules) (d : Data r) : r.good 12176 12460 733 774 304 :=
  r.join (g128_132_16_16 r d) (j5644 r d) 12176 12460 (by decide +kernel)
theorem j5646 (r : Rules) (d : Data r) : r.good 11522 13135 821 824 76 :=
  r.join (g140_141_14_15 r d) (g141_142_14_15 r d) 11522 13135 (by decide +kernel)
theorem j5647 (r : Rules) (d : Data r) : r.good 12165 12591 787 824 230 :=
  r.join (g136_140_15_15 r d) (j5646 r d) 12165 12591 (by decide +kernel)
theorem j5648 (r : Rules) (d : Data r) : r.good 12176 12460 733 824 534 :=
  r.join (j5645 r d) (j5647 r d) 12176 12460 (by decide +kernel)
theorem j5649 (r : Rules) (d : Data r) : r.good 12026 12404 827 860 232 :=
  r.join (g142_146_14_14 r d) (g146_148_14_14 r d) 12026 12404 (by decide +kernel)
theorem j5650 (r : Rules) (d : Data r) : r.good 12082 12944 863 878 78 :=
  r.join (g148_149_14_14 r d) (g149_150_13_14 r d) 12082 12944 (by decide +kernel)
theorem j5651 (r : Rules) (d : Data r) : r.good 12082 12404 827 878 310 :=
  r.join (j5649 r d) (j5650 r d) 12082 12404 (by decide +kernel)
theorem j5652 (r : Rules) (d : Data r) : r.good 11479 13214 881 884 78 :=
  r.join (g150_151_13_14 r d) (g151_152_13_14 r d) 11479 13214 (by decide +kernel)
theorem j5653 (r : Rules) (d : Data r) : r.good 12233 12417 887 948 314 :=
  r.join (g152_159_13_13 r d) (g159_160_12_13 r d) 12233 12417 (by decide +kernel)
theorem j5654 (r : Rules) (d : Data r) : r.good 12233 12417 881 948 392 :=
  r.join (j5652 r d) (j5653 r d) 12233 12417 (by decide +kernel)
theorem j5655 (r : Rules) (d : Data r) : r.good 12233 12404 827 948 702 :=
  r.join (j5651 r d) (j5654 r d) 12233 12404 (by decide +kernel)
theorem j5656 (r : Rules) (d : Data r) : r.good 12233 12404 733 948 1236 :=
  r.join (j5648 r d) (j5655 r d) 12233 12404 (by decide +kernel)
theorem j5657 (r : Rules) (d : Data r) : r.good 11964 12570 953 998 277 :=
  r.join (g160_161_12_13 r d) (g161_167_12_12 r d) 11964 12570 (by decide +kernel)
theorem j5658 (r : Rules) (d : Data r) : r.good 12252 13272 1021 1032 79 :=
  r.join (g170_171_12_12 r d) (g171_172_11_12 r d) 12252 13272 (by decide +kernel)
theorem j5659 (r : Rules) (d : Data r) : r.good 12252 13116 1009 1032 198 :=
  r.join (g167_170_12_12 r d) (j5658 r d) 12252 13116 (by decide +kernel)
theorem j5660 (r : Rules) (d : Data r) : r.good 12252 12570 953 1032 475 :=
  r.join (j5657 r d) (j5659 r d) 12252 12570 (by decide +kernel)
theorem j5661 (r : Rules) (d : Data r) : r.good 12199 12395 1033 1110 522 :=
  r.join (g172_183_11_11 r d) (g183_185_11_11 r d) 12199 12395 (by decide +kernel)
theorem j5662 (r : Rules) (d : Data r) : r.good 11230 13403 1117 1124 80 :=
  r.join (g185_186_10_11 r d) (g186_187_10_11 r d) 11230 13403 (by decide +kernel)
theorem j5663 (r : Rules) (d : Data r) : r.good 12199 12395 1033 1124 602 :=
  r.join (j5661 r d) (j5662 r d) 12199 12395 (by decide +kernel)
theorem j5664 (r : Rules) (d : Data r) : r.good 12252 12395 953 1124 1077 :=
  r.join (j5660 r d) (j5663 r d) 12252 12395 (by decide +kernel)
theorem j5665 (r : Rules) (d : Data r) : r.good 12252 12395 733 1124 2313 :=
  r.join (j5656 r d) (j5664 r d) 12252 12395 (by decide +kernel)
theorem j5666 (r : Rules) (d : Data r) : r.good 12230 13342 1213 1224 122 :=
  r.join (g196_198_10_10 r d) (g198_199_10_10 r d) 12230 13342 (by decide +kernel)
theorem j5667 (r : Rules) (d : Data r) : r.good 12230 12418 1129 1224 488 :=
  r.join (g187_196_10_10 r d) (j5666 r d) 12230 12418 (by decide +kernel)
theorem j5668 (r : Rules) (d : Data r) : r.good 11133 13540 1231 1238 82 :=
  r.join (g200_201_9_10 r d) (g201_202_9_10 r d) 11133 13540 (by decide +kernel)
theorem j5669 (r : Rules) (d : Data r) : r.good 11133 13518 1229 1238 123 :=
  r.join (g199_200_9_10 r d) (j5668 r d) 11133 13518 (by decide +kernel)
theorem j5670 (r : Rules) (d : Data r) : r.good 11943 12489 1229 1328 660 :=
  r.join (j5669 r d) (g202_216_9_9 r d) 11943 12489 (by decide +kernel)
theorem j5671 (r : Rules) (d : Data r) : r.good 12230 12418 1129 1328 1148 :=
  r.join (j5667 r d) (j5670 r d) 12230 12418 (by decide +kernel)
theorem j5672 (r : Rules) (d : Data r) : r.good 12249 13609 1361 1368 82 :=
  r.join (g216_217_9_9 r d) (g217_218_8_9 r d) 12249 13609 (by decide +kernel)
theorem j5673 (r : Rules) (d : Data r) : r.good 12249 13609 1361 1374 123 :=
  r.join (j5672 r d) (g218_219_8_9 r d) 12249 13609 (by decide +kernel)
theorem j5674 (r : Rules) (d : Data r) : r.good 12248 12428 1381 1532 924 :=
  r.join (g219_238_8_8 r d) (g238_241_8_8 r d) 12248 12428 (by decide +kernel)
theorem j5675 (r : Rules) (d : Data r) : r.good 10843 13886 1543 1550 84 :=
  r.join (g241_242_7_8 r d) (g242_243_7_8 r d) 10843 13886 (by decide +kernel)
theorem j5676 (r : Rules) (d : Data r) : r.good 11347 12423 1543 1622 637 :=
  r.join (j5675 r d) (g243_256_7_7 r d) 11347 12423 (by decide +kernel)
theorem j5677 (r : Rules) (d : Data r) : r.good 12248 12423 1381 1622 1561 :=
  r.join (j5674 r d) (j5676 r d) 12248 12423 (by decide +kernel)
theorem j5678 (r : Rules) (d : Data r) : r.good 12249 12423 1361 1622 1684 :=
  r.join (j5673 r d) (j5677 r d) 12249 12423 (by decide +kernel)
theorem j5679 (r : Rules) (d : Data r) : r.good 12249 12418 1129 1622 2832 :=
  r.join (j5671 r d) (j5678 r d) 12249 12418 (by decide +kernel)
theorem j5680 (r : Rules) (d : Data r) : r.good 12252 12395 733 1622 5145 :=
  r.join (j5665 r d) (j5679 r d) 12252 12395 (by decide +kernel)
theorem j5681 (r : Rules) (d : Data r) : r.good 12270 12395 191 1622 7846 :=
  r.join (j5642 r d) (j5680 r d) 12270 12395 (by decide +kernel)
theorem j5682 (r : Rules) (d : Data r) : r.good 12271 13015 1627 1760 729 :=
  r.join (g256_272_7_7 r d) (g272_273_6_7 r d) 12271 13015 (by decide +kernel)
theorem j5683 (r : Rules) (d : Data r) : r.good 12174 12438 1777 2030 1481 :=
  r.join (g273_303_6_6 r d) (g303_307_6_6 r d) 12174 12438 (by decide +kernel)
theorem j5684 (r : Rules) (d : Data r) : r.good 10315 14370 2053 2064 88 :=
  r.join (g308_309_5_6 r d) (g309_310_5_6 r d) 10315 14370 (by decide +kernel)
theorem j5685 (r : Rules) (d : Data r) : r.good 12234 14272 2039 2064 131 :=
  r.join (g307_308_6_6 r d) (j5684 r d) 12234 14272 (by decide +kernel)
theorem j5686 (r : Rules) (d : Data r) : r.good 12234 12438 1777 2064 1612 :=
  r.join (j5683 r d) (j5685 r d) 12234 12438 (by decide +kernel)
theorem j5687 (r : Rules) (d : Data r) : r.good 12271 12438 1627 2064 2341 :=
  r.join (j5682 r d) (j5686 r d) 12271 12438 (by decide +kernel)
theorem j5688 (r : Rules) (d : Data r) : r.good 12235 14681 2447 2460 90 :=
  r.join (g361_362_5_5 r d) (g362_363_4_5 r d) 12235 14681 (by decide +kernel)
theorem j5689 (r : Rules) (d : Data r) : r.good 12235 12413 2069 2460 2362 :=
  r.join (g310_361_5_5 r d) (j5688 r d) 12235 12413 (by decide +kernel)
theorem j5690 (r : Rules) (d : Data r) : r.good 9908 14837 2473 2478 90 :=
  r.join (g364_365_4_5 r d) (g365_366_4_5 r d) 9908 14837 (by decide +kernel)
theorem j5691 (r : Rules) (d : Data r) : r.good 9908 14801 2467 2478 135 :=
  r.join (g363_364_4_5 r d) (j5690 r d) 9908 14801 (by decide +kernel)
theorem j5692 (r : Rules) (d : Data r) : r.good 12235 12413 2069 2478 2497 :=
  r.join (j5689 r d) (j5691 r d) 12235 12413 (by decide +kernel)
theorem j5693 (r : Rules) (d : Data r) : r.good 12271 12413 1627 2478 4838 :=
  r.join (j5687 r d) (j5692 r d) 12271 12413 (by decide +kernel)
theorem j5694 (r : Rules) (d : Data r) : r.good 12044 12514 2503 3012 2969 :=
  r.join (g366_403_4_4 r d) (g403_431_4_4 r d) 12044 12514 (by decide +kernel)
theorem j5695 (r : Rules) (d : Data r) : r.good 12268 15094 3019 3068 323 :=
  r.join (g431_437_4_4 r d) (g437_438_4_4 r d) 12268 15094 (by decide +kernel)
theorem j5696 (r : Rules) (d : Data r) : r.good 12268 12514 2503 3068 3292 :=
  r.join (j5694 r d) (j5695 r d) 12268 12514 (by decide +kernel)
theorem j5697 (r : Rules) (d : Data r) : r.good 9249 15394 3079 3084 92 :=
  r.join (g438_439_3_4 r d) (g439_440_3_4 r d) 9249 15394 (by decide +kernel)
theorem j5698 (r : Rules) (d : Data r) : r.good 9267 15394 3079 3090 138 :=
  r.join (j5697 r d) (g440_441_3_4 r d) 9267 15394 (by decide +kernel)
theorem j5699 (r : Rules) (d : Data r) : r.good 11019 12435 3079 3674 3469 :=
  r.join (j5698 r d) (g441_512_3_3 r d) 11019 12435 (by decide +kernel)
theorem j5700 (r : Rules) (d : Data r) : r.good 12268 12435 2503 3674 6761 :=
  r.join (j5696 r d) (j5699 r d) 12268 12435 (by decide +kernel)
theorem j5701 (r : Rules) (d : Data r) : r.good 12271 12413 1627 3674 11599 :=
  r.join (j5693 r d) (j5700 r d) 12271 12413 (by decide +kernel)
theorem j5702 (r : Rules) (d : Data r) : r.good 12271 12395 191 3674 19445 :=
  r.join (j5681 r d) (j5701 r d) 12271 12395 (by decide +kernel)
theorem j5703 (r : Rules) (d : Data r) : r.good 8198 16371 4093 4100 95 :=
  r.join (g562_563_2_3 r d) (g563_564_2_3 r d) 8198 16371 (by decide +kernel)
theorem j5704 (r : Rules) (d : Data r) : r.good 12273 16227 4057 4100 286 :=
  r.join (g558_562_3_3 r d) (j5703 r d) 12273 16227 (by decide +kernel)
theorem j5705 (r : Rules) (d : Data r) : r.good 8254 16443 4111 4128 96 :=
  r.join (g564_565_2_3 r d) (g565_566_2_3 r d) 8254 16443 (by decide +kernel)
theorem j5706 (r : Rules) (d : Data r) : r.good 8258 16443 4111 4130 144 :=
  r.join (j5705 r d) (g566_567_2_3 r d) 8258 16443 (by decide +kernel)
theorem j5707 (r : Rules) (d : Data r) : r.good 12273 16227 4057 4130 430 :=
  r.join (j5704 r d) (j5706 r d) 12273 16227 (by decide +kernel)
theorem j5708 (r : Rules) (d : Data r) : r.good 12273 15723 3931 4130 1100 :=
  r.join (g544_558_3_3 r d) (j5707 r d) 12273 15723 (by decide +kernel)
theorem j5709 (r : Rules) (d : Data r) : r.good 12273 14707 3677 4130 2622 :=
  r.join (g512_544_3_3 r d) (j5708 r d) 12273 14707 (by decide +kernel)
theorem j5710 (r : Rules) (d : Data r) : r.good 12273 12398 3677 5852 12495 :=
  r.join (j5709 r d) (g567_768_2_2 r d) 12273 12398 (by decide +kernel)
theorem j5711 (r : Rules) (d : Data r) : r.good 12266 18086 6029 6144 804 :=
  r.join (g784_799_2_2 r d) (g799_800_1_2 r d) 12266 18086 (by decide +kernel)
theorem j5712 (r : Rules) (d : Data r) : r.good 12266 17570 5857 6144 1606 :=
  r.join (g768_784_2_2 r d) (j5711 r d) 12266 17570 (by decide +kernel)
theorem j5713 (r : Rules) (d : Data r) : r.good 6163 18452 6151 6164 100 :=
  r.join (g800_801_1_2 r d) (g801_802_1_2 r d) 6163 18452 (by decide +kernel)
theorem j5714 (r : Rules) (d : Data r) : r.good 6197 18518 6173 6198 100 :=
  r.join (g802_803_1_2 r d) (g803_804_1_2 r d) 6197 18518 (by decide +kernel)
theorem j5715 (r : Rules) (d : Data r) : r.good 6197 18452 6151 6198 200 :=
  r.join (j5713 r d) (j5714 r d) 6197 18452 (by decide +kernel)
theorem j5716 (r : Rules) (d : Data r) : r.good 12266 17570 5857 6198 1806 :=
  r.join (j5712 r d) (j5715 r d) 12266 17570 (by decide +kernel)
theorem j5717 (r : Rules) (d : Data r) : r.good 12266 12397 5857 8168 13071 :=
  r.join (j5716 r d) (g804_1024_1_1 r d) 12266 12397 (by decide +kernel)
theorem j5718 (r : Rules) (d : Data r) : r.good 12273 12397 3677 8168 25566 :=
  r.join (j5710 r d) (j5717 r d) 12273 12397 (by decide +kernel)
theorem j5719 (r : Rules) (d : Data r) : r.good 12273 12395 191 8168 45011 :=
  r.join (j5702 r d) (j5718 r d) 12273 12395 (by decide +kernel)
theorem j5720 (r : Rules) (d : Data r) : r.good 12269 16341 8171 12270 23521 :=
  r.join (g1024_1280_1_1 r d) (g1280_1466_1_1 r d) 12269 16341 (by decide +kernel)
theorem j5721 (r : Rules) (d : Data r) : r.good 12273 12395 191 12270 68532 :=
  r.join (j5719 r d) (j5720 r d) 12273 12395 (by decide +kernel)
theorem block130 (r : Rules) (d : Data r) : r.cover 12273 12394 :=
  r.finish (j5721 r d) 12273 12394 45 (by decide +kernel)
theorem j5722 (r : Rules) (d : Data r) : r.good 12352 12544 193 198 30 :=
  r.join (g42_43_64_64 r d) (g43_44_62_63 r d) 12352 12544 (by decide +kernel)
theorem j5723 (r : Rules) (d : Data r) : r.good 12338 12536 199 212 30 :=
  r.join (g44_45_62_62 r d) (g45_46_58_59 r d) 12338 12536 (by decide +kernel)
theorem j5724 (r : Rules) (d : Data r) : r.good 12265 12710 223 228 62 :=
  r.join (g46_47_55_56 r d) (g47_48_54_55 r d) 12265 12710 (by decide +kernel)
theorem j5725 (r : Rules) (d : Data r) : r.good 12338 12536 199 228 92 :=
  r.join (j5723 r d) (j5724 r d) 12338 12536 (by decide +kernel)
theorem j5726 (r : Rules) (d : Data r) : r.good 12352 12536 193 228 122 :=
  r.join (j5722 r d) (j5725 r d) 12352 12536 (by decide +kernel)
theorem j5727 (r : Rules) (d : Data r) : r.good 12366 12581 229 234 62 :=
  r.join (g48_49_54_54 r d) (g49_50_53_53 r d) 12366 12581 (by decide +kernel)
theorem j5728 (r : Rules) (d : Data r) : r.good 12291 12531 239 242 62 :=
  r.join (g50_51_51_52 r d) (g51_52_51_51 r d) 12291 12531 (by decide +kernel)
theorem j5729 (r : Rules) (d : Data r) : r.good 12366 12531 229 242 124 :=
  r.join (j5727 r d) (j5728 r d) 12366 12531 (by decide +kernel)
theorem j5730 (r : Rules) (d : Data r) : r.good 12336 12549 251 258 63 :=
  r.join (g52_53_49_49 r d) (g53_54_48_48 r d) 12336 12549 (by decide +kernel)
theorem j5731 (r : Rules) (d : Data r) : r.good 12374 12623 263 270 32 :=
  r.join (g54_55_47_47 r d) (g55_56_46_46 r d) 12374 12623 (by decide +kernel)
theorem j5732 (r : Rules) (d : Data r) : r.good 12374 12549 251 270 95 :=
  r.join (j5730 r d) (j5731 r d) 12374 12549 (by decide +kernel)
theorem j5733 (r : Rules) (d : Data r) : r.good 12374 12531 229 270 219 :=
  r.join (j5729 r d) (j5732 r d) 12374 12531 (by decide +kernel)
theorem j5734 (r : Rules) (d : Data r) : r.good 12195 12736 271 278 32 :=
  r.join (g56_57_45_46 r d) (g57_58_44_45 r d) 12195 12736 (by decide +kernel)
theorem j5735 (r : Rules) (d : Data r) : r.good 12364 12644 281 284 64 :=
  r.join (g58_59_44_44 r d) (g59_60_43_44 r d) 12364 12644 (by decide +kernel)
theorem j5736 (r : Rules) (d : Data r) : r.good 12364 12644 271 284 96 :=
  r.join (j5734 r d) (j5735 r d) 12364 12644 (by decide +kernel)
theorem j5737 (r : Rules) (d : Data r) : r.good 12306 12586 293 308 65 :=
  r.join (g60_61_42_42 r d) (g61_62_40_40 r d) 12306 12586 (by decide +kernel)
theorem j5738 (r : Rules) (d : Data r) : r.good 12306 12586 293 312 98 :=
  r.join (j5737 r d) (g62_63_39_40 r d) 12306 12586 (by decide +kernel)
theorem j5739 (r : Rules) (d : Data r) : r.good 12364 12586 271 312 194 :=
  r.join (j5736 r d) (j5738 r d) 12364 12586 (by decide +kernel)
theorem j5740 (r : Rules) (d : Data r) : r.good 12374 12531 229 312 413 :=
  r.join (j5733 r d) (j5739 r d) 12374 12531 (by decide +kernel)
theorem j5741 (r : Rules) (d : Data r) : r.good 12374 12531 193 312 535 :=
  r.join (j5726 r d) (j5740 r d) 12374 12531 (by decide +kernel)
theorem j5742 (r : Rules) (d : Data r) : r.good 12363 12519 313 332 99 :=
  r.join (g63_65_39_39 r d) (g65_66_37_37 r d) 12363 12519 (by decide +kernel)
theorem j5743 (r : Rules) (d : Data r) : r.good 12145 12805 337 348 66 :=
  r.join (g66_67_36_37 r d) (g67_68_35_36 r d) 12145 12805 (by decide +kernel)
theorem j5744 (r : Rules) (d : Data r) : r.good 12355 12563 337 354 99 :=
  r.join (j5743 r d) (g68_70_35_35 r d) 12355 12563 (by decide +kernel)
theorem j5745 (r : Rules) (d : Data r) : r.good 12363 12519 313 354 198 :=
  r.join (j5742 r d) (j5744 r d) 12363 12519 (by decide +kernel)
theorem j5746 (r : Rules) (d : Data r) : r.good 12206 12564 359 368 67 :=
  r.join (g70_71_34_34 r d) (g71_72_33_34 r d) 12206 12564 (by decide +kernel)
theorem j5747 (r : Rules) (d : Data r) : r.good 12309 12681 373 380 68 :=
  r.join (g72_73_33_33 r d) (g73_74_32_33 r d) 12309 12681 (by decide +kernel)
theorem j5748 (r : Rules) (d : Data r) : r.good 12309 12638 373 384 102 :=
  r.join (j5747 r d) (g74_75_32_32 r d) 12309 12638 (by decide +kernel)
theorem j5749 (r : Rules) (d : Data r) : r.good 12309 12564 359 384 169 :=
  r.join (j5746 r d) (j5748 r d) 12309 12564 (by decide +kernel)
theorem j5750 (r : Rules) (d : Data r) : r.good 12363 12519 313 384 367 :=
  r.join (j5745 r d) (j5749 r d) 12363 12519 (by decide +kernel)
theorem j5751 (r : Rules) (d : Data r) : r.good 12307 12703 397 402 68 :=
  r.join (g76_77_31_31 r d) (g77_78_30_31 r d) 12307 12703 (by decide +kernel)
theorem j5752 (r : Rules) (d : Data r) : r.good 12307 12678 397 410 102 :=
  r.join (j5751 r d) (g78_79_30_30 r d) 12307 12678 (by decide +kernel)
theorem j5753 (r : Rules) (d : Data r) : r.good 12307 12678 389 410 136 :=
  r.join (g75_76_31_32 r d) (j5752 r d) 12307 12678 (by decide +kernel)
theorem j5754 (r : Rules) (d : Data r) : r.good 12292 12556 431 440 105 :=
  r.join (g81_82_28_29 r d) (g82_84_28_28 r d) 12292 12556 (by decide +kernel)
theorem j5755 (r : Rules) (d : Data r) : r.good 12292 12556 419 440 174 :=
  r.join (g79_81_29_29 r d) (j5754 r d) 12292 12556 (by decide +kernel)
theorem j5756 (r : Rules) (d : Data r) : r.good 12339 12571 449 462 105 :=
  r.join (g85_87_27_27 r d) (g87_88_26_27 r d) 12339 12571 (by decide +kernel)
theorem j5757 (r : Rules) (d : Data r) : r.good 12339 12571 443 462 140 :=
  r.join (g84_85_27_28 r d) (j5756 r d) 12339 12571 (by decide +kernel)
theorem j5758 (r : Rules) (d : Data r) : r.good 12339 12571 443 464 175 :=
  r.join (j5757 r d) (g88_89_26_27 r d) 12339 12571 (by decide +kernel)
theorem j5759 (r : Rules) (d : Data r) : r.good 12339 12556 419 464 349 :=
  r.join (j5755 r d) (j5758 r d) 12339 12556 (by decide +kernel)
theorem j5760 (r : Rules) (d : Data r) : r.good 12339 12556 389 464 485 :=
  r.join (j5753 r d) (j5759 r d) 12339 12556 (by decide +kernel)
theorem j5761 (r : Rules) (d : Data r) : r.good 12363 12519 313 464 852 :=
  r.join (j5750 r d) (j5760 r d) 12363 12519 (by decide +kernel)
theorem j5762 (r : Rules) (d : Data r) : r.good 12142 12608 467 480 70 :=
  r.join (g89_90_26_26 r d) (g90_91_25_26 r d) 12142 12608 (by decide +kernel)
theorem j5763 (r : Rules) (d : Data r) : r.good 12216 12574 499 510 70 :=
  r.join (g93_94_24_25 r d) (g94_96_24_24 r d) 12216 12574 (by decide +kernel)
theorem j5764 (r : Rules) (d : Data r) : r.good 12275 12574 487 510 141 :=
  r.join (g91_93_25_25 r d) (j5763 r d) 12275 12574 (by decide +kernel)
theorem j5765 (r : Rules) (d : Data r) : r.good 12275 12574 467 510 211 :=
  r.join (j5762 r d) (j5764 r d) 12275 12574 (by decide +kernel)
theorem j5766 (r : Rules) (d : Data r) : r.good 12029 12551 521 524 72 :=
  r.join (g96_97_23_24 r d) (g97_98_23_23 r d) 12029 12551 (by decide +kernel)
theorem j5767 (r : Rules) (d : Data r) : r.good 12029 12551 521 542 108 :=
  r.join (j5766 r d) (g98_99_22_23 r d) 12029 12551 (by decide +kernel)
theorem j5768 (r : Rules) (d : Data r) : r.good 12386 12551 521 564 217 :=
  r.join (j5767 r d) (g99_102_22_22 r d) 12386 12551 (by decide +kernel)
theorem j5769 (r : Rules) (d : Data r) : r.good 12327 12517 569 588 145 :=
  r.join (g102_105_21_21 r d) (g105_106_21_21 r d) 12327 12517 (by decide +kernel)
theorem j5770 (r : Rules) (d : Data r) : r.good 12340 12578 593 618 220 :=
  r.join (g106_107_20_21 r d) (g107_112_20_20 r d) 12340 12578 (by decide +kernel)
theorem j5771 (r : Rules) (d : Data r) : r.good 12340 12517 569 618 365 :=
  r.join (j5769 r d) (j5770 r d) 12340 12517 (by decide +kernel)
theorem j5772 (r : Rules) (d : Data r) : r.good 12386 12517 521 618 582 :=
  r.join (j5768 r d) (j5771 r d) 12386 12517 (by decide +kernel)
theorem j5773 (r : Rules) (d : Data r) : r.good 12380 12619 619 644 111 :=
  r.join (g112_113_20_20 r d) (g113_116_19_19 r d) 12380 12619 (by decide +kernel)
theorem j5774 (r : Rules) (d : Data r) : r.good 12293 12939 647 654 74 :=
  r.join (g116_117_19_19 r d) (g117_118_18_19 r d) 12293 12939 (by decide +kernel)
theorem j5775 (r : Rules) (d : Data r) : r.good 12380 12619 619 654 185 :=
  r.join (j5773 r d) (j5774 r d) 12380 12619 (by decide +kernel)
theorem j5776 (r : Rules) (d : Data r) : r.good 12294 12520 659 692 224 :=
  r.join (g118_123_18_18 r d) (g123_124_17_18 r d) 12294 12520 (by decide +kernel)
theorem j5777 (r : Rules) (d : Data r) : r.good 12359 12617 701 728 113 :=
  r.join (g124_127_17_17 r d) (g127_128_17_17 r d) 12359 12617 (by decide +kernel)
theorem j5778 (r : Rules) (d : Data r) : r.good 12359 12520 659 728 337 :=
  r.join (j5776 r d) (j5777 r d) 12359 12520 (by decide +kernel)
theorem j5779 (r : Rules) (d : Data r) : r.good 12380 12520 619 728 522 :=
  r.join (j5775 r d) (j5778 r d) 12380 12520 (by decide +kernel)
theorem j5780 (r : Rules) (d : Data r) : r.good 12386 12517 521 728 1104 :=
  r.join (j5772 r d) (j5779 r d) 12386 12517 (by decide +kernel)
theorem j5781 (r : Rules) (d : Data r) : r.good 12386 12517 467 728 1315 :=
  r.join (j5765 r d) (j5780 r d) 12386 12517 (by decide +kernel)
theorem j5782 (r : Rules) (d : Data r) : r.good 12386 12517 313 728 2167 :=
  r.join (j5761 r d) (j5781 r d) 12386 12517 (by decide +kernel)
theorem j5783 (r : Rules) (d : Data r) : r.good 12386 12517 193 728 2702 :=
  r.join (j5741 r d) (j5782 r d) 12386 12517 (by decide +kernel)
theorem j5784 (r : Rules) (d : Data r) : r.good 12368 12936 761 774 114 :=
  r.join (g133_135_16_16 r d) (g135_136_16_16 r d) 12368 12936 (by decide +kernel)
theorem j5785 (r : Rules) (d : Data r) : r.good 12368 12562 739 774 266 :=
  r.join (g129_133_16_16 r d) (j5784 r d) 12368 12562 (by decide +kernel)
theorem j5786 (r : Rules) (d : Data r) : r.good 12368 12562 733 774 304 :=
  r.join (g128_129_16_17 r d) (j5785 r d) 12368 12562 (by decide +kernel)
theorem j5787 (r : Rules) (d : Data r) : r.good 11606 13231 827 830 76 :=
  r.join (g142_143_14_15 r d) (g143_144_14_15 r d) 11606 13231 (by decide +kernel)
theorem j5788 (r : Rules) (d : Data r) : r.good 12345 13135 821 830 153 :=
  r.join (g140_142_15_15 r d) (j5787 r d) 12345 13135 (by decide +kernel)
theorem j5789 (r : Rules) (d : Data r) : r.good 12345 12591 787 830 307 :=
  r.join (g136_140_15_15 r d) (j5788 r d) 12345 12591 (by decide +kernel)
theorem j5790 (r : Rules) (d : Data r) : r.good 12368 12562 733 830 611 :=
  r.join (j5786 r d) (j5789 r d) 12368 12562 (by decide +kernel)
theorem j5791 (r : Rules) (d : Data r) : r.good 12362 12584 839 884 312 :=
  r.join (g144_151_14_14 r d) (g151_152_14_14 r d) 12362 12584 (by decide +kernel)
theorem j5792 (r : Rules) (d : Data r) : r.good 12311 12697 887 948 314 :=
  r.join (g152_153_13_14 r d) (g153_160_13_13 r d) 12311 12697 (by decide +kernel)
theorem j5793 (r : Rules) (d : Data r) : r.good 12362 12584 839 948 626 :=
  r.join (j5791 r d) (j5792 r d) 12362 12584 (by decide +kernel)
theorem j5794 (r : Rules) (d : Data r) : r.good 12368 12562 733 948 1237 :=
  r.join (j5790 r d) (j5793 r d) 12368 12562 (by decide +kernel)
theorem j5795 (r : Rules) (d : Data r) : r.good 12389 12570 953 998 277 :=
  r.join (g160_161_13_13 r d) (g161_167_12_12 r d) 12389 12570 (by decide +kernel)
theorem j5796 (r : Rules) (d : Data r) : r.good 12372 13116 1009 1032 199 :=
  r.join (g167_170_12_12 r d) (g170_172_12_12 r d) 12372 13116 (by decide +kernel)
theorem j5797 (r : Rules) (d : Data r) : r.good 11429 13428 1033 1040 80 :=
  r.join (g172_173_11_12 r d) (g173_174_11_12 r d) 11429 13428 (by decide +kernel)
theorem j5798 (r : Rules) (d : Data r) : r.good 12372 13116 1009 1040 279 :=
  r.join (j5796 r d) (j5797 r d) 12372 13116 (by decide +kernel)
theorem j5799 (r : Rules) (d : Data r) : r.good 12389 12570 953 1040 556 :=
  r.join (j5795 r d) (j5798 r d) 12389 12570 (by decide +kernel)
theorem j5800 (r : Rules) (d : Data r) : r.good 12353 13403 1117 1130 121 :=
  r.join (g185_187_11_11 r d) (g187_188_10_11 r d) 12353 13403 (by decide +kernel)
theorem j5801 (r : Rules) (d : Data r) : r.good 12353 12587 1049 1130 564 :=
  r.join (g174_185_11_11 r d) (j5800 r d) 12353 12587 (by decide +kernel)
theorem j5802 (r : Rules) (d : Data r) : r.good 12389 12570 953 1130 1120 :=
  r.join (j5799 r d) (j5801 r d) 12389 12570 (by decide +kernel)
theorem j5803 (r : Rules) (d : Data r) : r.good 12389 12562 733 1130 2357 :=
  r.join (j5794 r d) (j5802 r d) 12389 12562 (by decide +kernel)
theorem j5804 (r : Rules) (d : Data r) : r.good 12370 13386 1217 1238 205 :=
  r.join (g197_201_10_10 r d) (g201_202_10_10 r d) 12370 13386 (by decide +kernel)
theorem j5805 (r : Rules) (d : Data r) : r.good 12370 12660 1151 1238 572 :=
  r.join (g188_197_10_10 r d) (j5804 r d) 12370 12660 (by decide +kernel)
theorem j5806 (r : Rules) (d : Data r) : r.good 12357 12589 1259 1374 620 :=
  r.join (g203_217_9_9 r d) (g217_219_9_9 r d) 12357 12589 (by decide +kernel)
theorem j5807 (r : Rules) (d : Data r) : r.good 12357 12589 1249 1374 661 :=
  r.join (g202_203_9_10 r d) (j5806 r d) 12357 12589 (by decide +kernel)
theorem j5808 (r : Rules) (d : Data r) : r.good 12370 12589 1151 1374 1233 :=
  r.join (j5805 r d) (j5807 r d) 12370 12589 (by decide +kernel)
theorem j5809 (r : Rules) (d : Data r) : r.good 12392 12590 1399 1550 967 :=
  r.join (g220_238_8_8 r d) (g238_243_8_8 r d) 12392 12590 (by decide +kernel)
theorem j5810 (r : Rules) (d : Data r) : r.good 10913 13976 1553 1560 84 :=
  r.join (g243_244_7_8 r d) (g244_245_7_8 r d) 10913 13976 (by decide +kernel)
theorem j5811 (r : Rules) (d : Data r) : r.good 11347 12535 1553 1622 552 :=
  r.join (j5810 r d) (g245_256_7_7 r d) 11347 12535 (by decide +kernel)
theorem j5812 (r : Rules) (d : Data r) : r.good 12392 12535 1399 1622 1519 :=
  r.join (j5809 r d) (j5811 r d) 12392 12535 (by decide +kernel)
theorem j5813 (r : Rules) (d : Data r) : r.good 12392 12535 1381 1622 1560 :=
  r.join (g219_220_8_9 r d) (j5812 r d) 12392 12535 (by decide +kernel)
theorem j5814 (r : Rules) (d : Data r) : r.good 12392 12535 1151 1622 2793 :=
  r.join (j5808 r d) (j5813 r d) 12392 12535 (by decide +kernel)
theorem j5815 (r : Rules) (d : Data r) : r.good 12392 12535 733 1622 5150 :=
  r.join (j5803 r d) (j5814 r d) 12392 12535 (by decide +kernel)
theorem j5816 (r : Rules) (d : Data r) : r.good 12392 12517 193 1622 7852 :=
  r.join (j5783 r d) (j5815 r d) 12392 12517 (by decide +kernel)
theorem j5817 (r : Rules) (d : Data r) : r.good 12313 14071 1759 1778 86 :=
  r.join (g272_273_7_7 r d) (g273_274_6_7 r d) 12313 14071 (by decide +kernel)
theorem j5818 (r : Rules) (d : Data r) : r.good 10722 14263 1783 1788 86 :=
  r.join (g274_275_6_7 r d) (g275_276_6_7 r d) 10722 14263 (by decide +kernel)
theorem j5819 (r : Rules) (d : Data r) : r.good 12313 14071 1759 1788 172 :=
  r.join (j5817 r d) (j5818 r d) 12313 14071 (by decide +kernel)
theorem j5820 (r : Rules) (d : Data r) : r.good 12313 13015 1627 1788 858 :=
  r.join (g256_272_7_7 r d) (j5819 r d) 12313 13015 (by decide +kernel)
theorem j5821 (r : Rules) (d : Data r) : r.good 12378 12522 1789 2064 1483 :=
  r.join (g276_306_6_6 r d) (g306_310_6_6 r d) 12378 12522 (by decide +kernel)
theorem j5822 (r : Rules) (d : Data r) : r.good 10405 14482 2069 2082 88 :=
  r.join (g310_311_5_6 r d) (g311_312_5_6 r d) 10405 14482 (by decide +kernel)
theorem j5823 (r : Rules) (d : Data r) : r.good 10415 14482 2069 2084 132 :=
  r.join (j5822 r d) (g312_313_5_6 r d) 10415 14482 (by decide +kernel)
theorem j5824 (r : Rules) (d : Data r) : r.good 12378 12522 1789 2084 1615 :=
  r.join (j5821 r d) (j5823 r d) 12378 12522 (by decide +kernel)
theorem j5825 (r : Rules) (d : Data r) : r.good 12378 12522 1627 2084 2473 :=
  r.join (j5820 r d) (j5824 r d) 12378 12522 (by decide +kernel)
theorem j5826 (r : Rules) (d : Data r) : r.good 12385 14801 2467 2504 180 :=
  r.join (g363_366_5_5 r d) (g366_367_4_5 r d) 12385 14801 (by decide +kernel)
theorem j5827 (r : Rules) (d : Data r) : r.good 12385 12521 2087 2504 2410 :=
  r.join (g313_363_5_5 r d) (j5826 r d) 12385 12521 (by decide +kernel)
theorem j5828 (r : Rules) (d : Data r) : r.good 12385 12521 1627 2504 4883 :=
  r.join (j5825 r d) (j5827 r d) 12385 12521 (by decide +kernel)
theorem j5829 (r : Rules) (d : Data r) : r.good 12356 15444 3089 3110 92 :=
  r.join (g440_441_4_4 r d) (g441_442_3_4 r d) 12356 15444 (by decide +kernel)
theorem j5830 (r : Rules) (d : Data r) : r.good 12356 12604 2521 3110 3434 :=
  r.join (g367_440_4_4 r d) (j5829 r d) 12356 12604 (by decide +kernel)
theorem j5831 (r : Rules) (d : Data r) : r.good 9363 15594 3119 3122 92 :=
  r.join (g442_443_3_4 r d) (g443_444_3_4 r d) 9363 15594 (by decide +kernel)
theorem j5832 (r : Rules) (d : Data r) : r.good 11019 12547 3119 3674 3284 :=
  r.join (j5831 r d) (g444_512_3_3 r d) 11019 12547 (by decide +kernel)
theorem j5833 (r : Rules) (d : Data r) : r.good 12356 12547 2521 3674 6718 :=
  r.join (j5830 r d) (j5832 r d) 12356 12547 (by decide +kernel)
theorem j5834 (r : Rules) (d : Data r) : r.good 12385 12521 1627 3674 11601 :=
  r.join (j5828 r d) (j5833 r d) 12385 12521 (by decide +kernel)
theorem j5835 (r : Rules) (d : Data r) : r.good 12392 12517 193 3674 19453 :=
  r.join (j5816 r d) (j5834 r d) 12392 12517 (by decide +kernel)
theorem j5836 (r : Rules) (d : Data r) : r.good 12387 16507 4127 4134 144 :=
  r.join (g565_567_3_3 r d) (g567_568_2_3 r d) 12387 16507 (by decide +kernel)
theorem j5837 (r : Rules) (d : Data r) : r.good 12387 16227 4057 4134 479 :=
  r.join (g558_565_3_3 r d) (j5836 r d) 12387 16227 (by decide +kernel)
theorem j5838 (r : Rules) (d : Data r) : r.good 8306 16555 4139 4154 96 :=
  r.join (g568_569_2_3 r d) (g569_570_2_3 r d) 8306 16555 (by decide +kernel)
theorem j5839 (r : Rules) (d : Data r) : r.good 8318 16627 4157 4160 96 :=
  r.join (g570_571_2_3 r d) (g571_572_2_3 r d) 8318 16627 (by decide +kernel)
theorem j5840 (r : Rules) (d : Data r) : r.good 8318 16555 4139 4160 192 :=
  r.join (j5838 r d) (j5839 r d) 8318 16555 (by decide +kernel)
theorem j5841 (r : Rules) (d : Data r) : r.good 12387 16227 4057 4160 671 :=
  r.join (j5837 r d) (j5840 r d) 12387 16227 (by decide +kernel)
theorem j5842 (r : Rules) (d : Data r) : r.good 12387 15723 3931 4160 1341 :=
  r.join (g544_558_3_3 r d) (j5841 r d) 12387 15723 (by decide +kernel)
theorem j5843 (r : Rules) (d : Data r) : r.good 12387 14707 3677 4160 2863 :=
  r.join (g512_544_3_3 r d) (j5842 r d) 12387 14707 (by decide +kernel)
theorem j5844 (r : Rules) (d : Data r) : r.good 12387 12530 3677 5852 12496 :=
  r.join (j5843 r d) (g572_768_2_2 r d) 12387 12530 (by decide +kernel)
theorem j5845 (r : Rules) (d : Data r) : r.good 6203 18596 6199 6204 100 :=
  r.join (g804_805_1_2 r d) (g805_806_1_2 r d) 6203 18596 (by decide +kernel)
theorem j5846 (r : Rules) (d : Data r) : r.good 6217 18632 6211 6218 100 :=
  r.join (g806_807_1_2 r d) (g807_808_1_2 r d) 6217 18632 (by decide +kernel)
theorem j5847 (r : Rules) (d : Data r) : r.good 6217 18596 6199 6218 200 :=
  r.join (j5845 r d) (j5846 r d) 6217 18596 (by decide +kernel)
theorem j5848 (r : Rules) (d : Data r) : r.good 12394 18452 6151 6218 401 :=
  r.join (g800_804_2_2 r d) (j5847 r d) 12394 18452 (by decide +kernel)
theorem j5849 (r : Rules) (d : Data r) : r.good 6229 18662 6221 6230 100 :=
  r.join (g808_809_1_2 r d) (g809_810_1_2 r d) 6229 18662 (by decide +kernel)
theorem j5850 (r : Rules) (d : Data r) : r.good 6257 18740 6247 6258 100 :=
  r.join (g810_811_1_2 r d) (g811_812_1_2 r d) 6257 18740 (by decide +kernel)
theorem j5851 (r : Rules) (d : Data r) : r.good 6257 18662 6221 6258 200 :=
  r.join (j5849 r d) (j5850 r d) 6257 18662 (by decide +kernel)
theorem j5852 (r : Rules) (d : Data r) : r.good 12394 18452 6151 6258 601 :=
  r.join (j5848 r d) (j5851 r d) 12394 18452 (by decide +kernel)
theorem j5853 (r : Rules) (d : Data r) : r.good 12394 17570 5857 6258 2207 :=
  r.join (g768_800_2_2 r d) (j5852 r d) 12394 17570 (by decide +kernel)
theorem j5854 (r : Rules) (d : Data r) : r.good 12394 12525 5857 8168 13068 :=
  r.join (j5853 r d) (g812_1024_1_1 r d) 12394 12525 (by decide +kernel)
theorem j5855 (r : Rules) (d : Data r) : r.good 12394 12525 3677 8168 25564 :=
  r.join (j5844 r d) (j5854 r d) 12394 12525 (by decide +kernel)
theorem j5856 (r : Rules) (d : Data r) : r.good 12394 12517 193 8168 45017 :=
  r.join (j5835 r d) (j5855 r d) 12394 12517 (by decide +kernel)
theorem j5857 (r : Rules) (d : Data r) : r.good 12391 16341 8171 12392 24173 :=
  r.join (g1024_1280_1_1 r d) (g1280_1478_1_1 r d) 12391 16341 (by decide +kernel)
theorem j5858 (r : Rules) (d : Data r) : r.good 12394 12517 193 12392 69190 :=
  r.join (j5856 r d) (j5857 r d) 12394 12517 (by decide +kernel)
theorem block131 (r : Rules) (d : Data r) : r.cover 12395 12516 :=
  r.finish (j5858 r d) 12395 12516 45 (by decide +kernel)
theorem j5859 (r : Rules) (d : Data r) : r.good 12449 12659 199 212 0 :=
  r.join (g44_45_62_63 r d) (g45_46_59_59 r d) 12449 12659 (by decide +kernel)
theorem j5860 (r : Rules) (d : Data r) : r.good 12485 12659 199 228 31 :=
  r.join (j5859 r d) (g46_48_55_56 r d) 12485 12659 (by decide +kernel)
theorem j5861 (r : Rules) (d : Data r) : r.good 12485 12659 197 228 31 :=
  r.join (g43_44_63_64 r d) (j5860 r d) 12485 12659 (by decide +kernel)
theorem j5862 (r : Rules) (d : Data r) : r.good 12366 12814 229 234 62 :=
  r.join (g48_49_54_55 r d) (g49_50_53_54 r d) 12366 12814 (by decide +kernel)
theorem j5863 (r : Rules) (d : Data r) : r.good 12366 12666 229 242 125 :=
  r.join (j5862 r d) (g50_52_51_52 r d) 12366 12666 (by decide +kernel)
theorem j5864 (r : Rules) (d : Data r) : r.good 12336 12800 251 258 63 :=
  r.join (g52_53_49_50 r d) (g53_54_48_49 r d) 12336 12800 (by decide +kernel)
theorem j5865 (r : Rules) (d : Data r) : r.good 12361 12800 251 264 95 :=
  r.join (j5864 r d) (g54_55_47_48 r d) 12361 12800 (by decide +kernel)
theorem j5866 (r : Rules) (d : Data r) : r.good 12366 12666 229 264 220 :=
  r.join (j5863 r d) (j5865 r d) 12366 12666 (by decide +kernel)
theorem j5867 (r : Rules) (d : Data r) : r.good 12466 12642 269 282 64 :=
  r.join (g55_57_46_46 r d) (g57_59_44_45 r d) 12466 12642 (by decide +kernel)
theorem j5868 (r : Rules) (d : Data r) : r.good 12440 12891 293 312 98 :=
  r.join (g60_61_42_43 r d) (g61_63_40_41 r d) 12440 12891 (by decide +kernel)
end PiIntegral.Bulk

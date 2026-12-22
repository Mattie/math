module

public import classify.finite.GeneratedJoin10

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j6448 (r : Rules) (d : Data r) : r.good 15024 15235 239 314 353 :=
  r.join (j6445 r d) (j6447 r d) 15024 15235 (by decide +kernel)
theorem j6449 (r : Rules) (d : Data r) : r.good 14782 15482 379 410 206 :=
  r.join (g73_76_38_40 r d) (g76_79_36_38 r d) 14782 15482 (by decide +kernel)
theorem j6450 (r : Rules) (d : Data r) : r.good 14920 15267 347 410 273 :=
  r.join (g67_73_40_43 r d) (j6449 r d) 14920 15267 (by decide +kernel)
theorem j6451 (r : Rules) (d : Data r) : r.good 14920 15215 317 410 373 :=
  r.join (g64_67_44_47 r d) (j6450 r d) 14920 15215 (by decide +kernel)
theorem j6452 (r : Rules) (d : Data r) : r.good 15062 15265 419 480 422 :=
  r.join (g79_85_34_36 r d) (g85_91_31_33 r d) 15062 15265 (by decide +kernel)
theorem j6453 (r : Rules) (d : Data r) : r.good 15062 15215 317 480 795 :=
  r.join (j6451 r d) (j6452 r d) 15062 15215 (by decide +kernel)
theorem j6454 (r : Rules) (d : Data r) : r.good 14638 15583 487 564 396 :=
  r.join (g91_97_28_31 r d) (g97_102_26_29 r d) 14638 15583 (by decide +kernel)
theorem j6455 (r : Rules) (d : Data r) : r.good 14808 15362 569 674 629 :=
  r.join (g102_112_24_26 r d) (g112_121_22_24 r d) 14808 15362 (by decide +kernel)
theorem j6456 (r : Rules) (d : Data r) : r.good 14808 15362 487 674 1025 :=
  r.join (j6454 r d) (j6455 r d) 14808 15362 (by decide +kernel)
theorem j6457 (r : Rules) (d : Data r) : r.good 15062 15215 317 674 1820 :=
  r.join (j6453 r d) (j6456 r d) 15062 15215 (by decide +kernel)
theorem j6458 (r : Rules) (d : Data r) : r.good 15062 15215 239 674 2173 :=
  r.join (j6448 r d) (j6457 r d) 15062 15215 (by decide +kernel)
theorem j6459 (r : Rules) (d : Data r) : r.good 15062 15215 239 1622 7477 :=
  r.join (j6458 r d) (j6422 r d) 15062 15215 (by decide +kernel)
theorem j6460 (r : Rules) (d : Data r) : r.good 15062 15215 239 3674 18996 :=
  r.join (j6459 r d) (j6440 r d) 15062 15215 (by decide +kernel)
theorem j6461 (r : Rules) (d : Data r) : r.good 15062 15215 239 8168 44567 :=
  r.join (j6460 r d) (j6378 r d) 15062 15215 (by decide +kernel)
theorem j6462 (r : Rules) (d : Data r) : r.good 15073 16341 8171 15074 39616 :=
  r.join (j6053 r d) (g1536_1759_1_1 r d) 15073 16341 (by decide +kernel)
theorem j6463 (r : Rules) (d : Data r) : r.good 15073 15215 239 15074 84183 :=
  r.join (j6461 r d) (j6462 r d) 15073 15215 (by decide +kernel)
theorem block153 (r : Rules) (d : Data r) : r.cover 15076 15197 :=
  r.finish (j6463 r d) 15076 15197 46 (by decide +kernel)
theorem j6464 (r : Rules) (d : Data r) : r.good 15163 15516 251 270 127 :=
  r.join (g52_54_59_61 r d) (g54_56_56_58 r d) 15163 15516 (by decide +kernel)
theorem j6465 (r : Rules) (d : Data r) : r.good 15183 15516 239 270 190 :=
  r.join (g50_52_63_64 r d) (j6464 r d) 15183 15516 (by decide +kernel)
theorem j6466 (r : Rules) (d : Data r) : r.good 15043 15528 293 314 98 :=
  r.join (g60_62_49_52 r d) (g62_64_48_49 r d) 15043 15528 (by decide +kernel)
theorem j6467 (r : Rules) (d : Data r) : r.good 15043 15446 271 314 195 :=
  r.join (g56_60_53_56 r d) (j6466 r d) 15043 15446 (by decide +kernel)
theorem j6468 (r : Rules) (d : Data r) : r.good 15183 15446 239 314 385 :=
  r.join (j6465 r d) (j6467 r d) 15183 15446 (by decide +kernel)
theorem j6469 (r : Rules) (d : Data r) : r.good 15179 15532 317 354 201 :=
  r.join (g64_67_45_48 r d) (g67_70_43_44 r d) 15179 15532 (by decide +kernel)
theorem j6470 (r : Rules) (d : Data r) : r.good 15179 15436 317 390 338 :=
  r.join (j6469 r d) (g70_76_39_42 r d) 15179 15436 (by decide +kernel)
theorem j6471 (r : Rules) (d : Data r) : r.good 14970 15587 433 500 389 :=
  r.join (g82_88_32_35 r d) (g88_94_30_33 r d) 14970 15587 (by decide +kernel)
theorem j6472 (r : Rules) (d : Data r) : r.good 15085 15482 397 500 597 :=
  r.join (g76_82_35_38 r d) (j6471 r d) 15085 15482 (by decide +kernel)
theorem j6473 (r : Rules) (d : Data r) : r.good 15179 15436 317 500 935 :=
  r.join (j6470 r d) (j6472 r d) 15179 15436 (by decide +kernel)
theorem j6474 (r : Rules) (d : Data r) : r.good 15175 15324 557 662 665 :=
  r.join (g100_110_25_27 r d) (g110_120_22_24 r d) 15175 15324 (by decide +kernel)
theorem j6475 (r : Rules) (d : Data r) : r.good 15175 15324 503 662 881 :=
  r.join (g94_100_27_30 r d) (j6474 r d) 15175 15324 (by decide +kernel)
theorem j6476 (r : Rules) (d : Data r) : r.good 15179 15324 317 662 1816 :=
  r.join (j6473 r d) (j6475 r d) 15179 15324 (by decide +kernel)
theorem j6477 (r : Rules) (d : Data r) : r.good 15183 15324 239 662 2201 :=
  r.join (j6468 r d) (j6476 r d) 15183 15324 (by decide +kernel)
theorem j6478 (r : Rules) (d : Data r) : r.good 15011 15478 673 884 1229 :=
  r.join (g120_137_19_22 r d) (g137_152_17_19 r d) 15011 15478 (by decide +kernel)
theorem j6479 (r : Rules) (d : Data r) : r.good 14971 16034 1069 1622 3119 :=
  r.join (g178_217_11_14 r d) (g217_256_9_11 r d) 14971 16034 (by decide +kernel)
theorem j6480 (r : Rules) (d : Data r) : r.good 14971 15965 887 1622 4113 :=
  r.join (g152_178_14_17 r d) (j6479 r d) 14971 15965 (by decide +kernel)
theorem j6481 (r : Rules) (d : Data r) : r.good 15011 15478 673 1622 5342 :=
  r.join (j6478 r d) (j6480 r d) 15011 15478 (by decide +kernel)
theorem j6482 (r : Rules) (d : Data r) : r.good 15183 15324 239 1622 7543 :=
  r.join (j6477 r d) (j6481 r d) 15183 15324 (by decide +kernel)
theorem j6483 (r : Rules) (d : Data r) : r.good 15183 15324 239 3674 19062 :=
  r.join (j6482 r d) (j6440 r d) 15183 15324 (by decide +kernel)
theorem j6484 (r : Rules) (d : Data r) : r.good 15183 15324 239 8168 44633 :=
  r.join (j6483 r d) (j6378 r d) 15183 15324 (by decide +kernel)
theorem j6485 (r : Rules) (d : Data r) : r.good 15193 16341 8171 15194 40394 :=
  r.join (j6053 r d) (g1536_1773_1_1 r d) 15193 16341 (by decide +kernel)
theorem j6486 (r : Rules) (d : Data r) : r.good 15193 15324 239 15194 85027 :=
  r.join (j6484 r d) (j6485 r d) 15193 15324 (by decide +kernel)
theorem block154 (r : Rules) (d : Data r) : r.cover 15198 15319 :=
  r.finish (j6486 r d) 15198 15319 46 (by decide +kernel)
theorem j6487 (r : Rules) (d : Data r) : r.good 15183 15534 239 258 126 :=
  r.join (g50_52_63_64 r d) (g52_54_59_61 r d) 15183 15534 (by decide +kernel)
theorem j6488 (r : Rules) (d : Data r) : r.good 15282 15454 281 308 130 :=
  r.join (g58_60_54_54 r d) (g60_62_49_52 r d) 15282 15454 (by decide +kernel)
theorem j6489 (r : Rules) (d : Data r) : r.good 15282 15454 263 308 259 :=
  r.join (g54_58_55_58 r d) (j6488 r d) 15282 15454 (by decide +kernel)
theorem j6490 (r : Rules) (d : Data r) : r.good 15282 15454 239 308 385 :=
  r.join (j6487 r d) (j6489 r d) 15282 15454 (by decide +kernel)
theorem j6491 (r : Rules) (d : Data r) : r.good 15226 15501 311 350 166 :=
  r.join (g62_66_46_49 r d) (g66_69_43_45 r d) 15226 15501 (by decide +kernel)
theorem j6492 (r : Rules) (d : Data r) : r.good 15156 15515 389 458 417 :=
  r.join (g75_81_36_39 r d) (g81_87_33_35 r d) 15156 15515 (by decide +kernel)
theorem j6493 (r : Rules) (d : Data r) : r.good 15320 15515 353 458 519 :=
  r.join (g69_75_40_43 r d) (j6492 r d) 15320 15515 (by decide +kernel)
theorem j6494 (r : Rules) (d : Data r) : r.good 15320 15501 311 458 685 :=
  r.join (j6491 r d) (j6493 r d) 15320 15501 (by decide +kernel)
theorem j6495 (r : Rules) (d : Data r) : r.good 15148 15468 499 602 545 :=
  r.join (g93_99_28_30 r d) (g99_109_25_28 r d) 15148 15468 (by decide +kernel)
theorem j6496 (r : Rules) (d : Data r) : r.good 15267 15781 607 728 673 :=
  r.join (g109_119_23_25 r d) (g119_128_21_23 r d) 15267 15781 (by decide +kernel)
theorem j6497 (r : Rules) (d : Data r) : r.good 15267 15468 499 728 1218 :=
  r.join (j6495 r d) (j6496 r d) 15267 15468 (by decide +kernel)
theorem j6498 (r : Rules) (d : Data r) : r.good 15267 15468 461 728 1395 :=
  r.join (g87_93_31_33 r d) (j6497 r d) 15267 15468 (by decide +kernel)
theorem j6499 (r : Rules) (d : Data r) : r.good 15320 15468 311 728 2080 :=
  r.join (j6494 r d) (j6498 r d) 15320 15468 (by decide +kernel)
theorem j6500 (r : Rules) (d : Data r) : r.good 15320 15454 239 728 2465 :=
  r.join (j6490 r d) (j6499 r d) 15320 15454 (by decide +kernel)
theorem j6501 (r : Rules) (d : Data r) : r.good 14992 15940 733 938 1163 :=
  r.join (g128_144_18_21 r d) (g144_158_16_18 r d) 14992 15940 (by decide +kernel)
theorem j6502 (r : Rules) (d : Data r) : r.good 14992 15940 733 1098 2082 :=
  r.join (j6501 r d) (g158_183_13_16 r d) 14992 15940 (by decide +kernel)
theorem j6503 (r : Rules) (d : Data r) : r.good 15191 15441 1103 1622 2958 :=
  r.join (g183_220_11_13 r d) (g220_256_9_11 r d) 15191 15441 (by decide +kernel)
theorem j6504 (r : Rules) (d : Data r) : r.good 15191 15441 733 1622 5040 :=
  r.join (j6502 r d) (j6503 r d) 15191 15441 (by decide +kernel)
theorem j6505 (r : Rules) (d : Data r) : r.good 15320 15441 239 1622 7505 :=
  r.join (j6500 r d) (j6504 r d) 15320 15441 (by decide +kernel)
theorem j6506 (r : Rules) (d : Data r) : r.good 15320 15441 239 3674 19024 :=
  r.join (j6505 r d) (j6440 r d) 15320 15441 (by decide +kernel)
theorem j6507 (r : Rules) (d : Data r) : r.good 15320 15441 239 8168 44595 :=
  r.join (j6506 r d) (j6378 r d) 15320 15441 (by decide +kernel)
theorem j6508 (r : Rules) (d : Data r) : r.good 15319 16341 8171 15320 41283 :=
  r.join (j6053 r d) (g1536_1789_1_1 r d) 15319 16341 (by decide +kernel)
theorem j6509 (r : Rules) (d : Data r) : r.good 15320 15441 239 15320 85878 :=
  r.join (j6507 r d) (j6508 r d) 15320 15441 (by decide +kernel)
theorem block155 (r : Rules) (d : Data r) : r.cover 15320 15441 :=
  r.finish (j6509 r d) 15320 15441 46 (by decide +kernel)
theorem j6510 (r : Rules) (d : Data r) : r.good 15311 15664 241 264 95 :=
  r.join (g51_53_61_64 r d) (g53_55_58_60 r d) 15311 15664 (by decide +kernel)
theorem j6511 (r : Rules) (d : Data r) : r.good 15236 15564 269 294 161 :=
  r.join (g55_59_54_57 r d) (g59_61_52_54 r d) 15236 15564 (by decide +kernel)
theorem j6512 (r : Rules) (d : Data r) : r.good 15311 15564 241 294 256 :=
  r.join (j6510 r d) (j6511 r d) 15311 15564 (by decide +kernel)
theorem j6513 (r : Rules) (d : Data r) : r.good 15268 15656 307 348 199 :=
  r.join (g61_65_48_50 r d) (g65_68_44_47 r d) 15268 15656 (by decide +kernel)
theorem j6514 (r : Rules) (d : Data r) : r.good 15160 15702 367 398 171 :=
  r.join (g71_74_40_42 r d) (g74_77_38_40 r d) 15160 15702 (by decide +kernel)
theorem j6515 (r : Rules) (d : Data r) : r.good 15437 15702 349 398 238 :=
  r.join (g68_71_43_44 r d) (j6514 r d) 15437 15702 (by decide +kernel)
theorem j6516 (r : Rules) (d : Data r) : r.good 15437 15656 307 398 437 :=
  r.join (j6513 r d) (j6515 r d) 15437 15656 (by decide +kernel)
theorem j6517 (r : Rules) (d : Data r) : r.good 15279 15803 439 504 389 :=
  r.join (g83_89_33_35 r d) (g89_95_30_33 r d) 15279 15803 (by decide +kernel)
theorem j6518 (r : Rules) (d : Data r) : r.good 15279 15638 401 504 598 :=
  r.join (g77_83_35_38 r d) (j6517 r d) 15279 15638 (by decide +kernel)
theorem j6519 (r : Rules) (d : Data r) : r.good 15325 15763 563 674 666 :=
  r.join (g101_111_25_27 r d) (g111_121_22_25 r d) 15325 15763 (by decide +kernel)
theorem j6520 (r : Rules) (d : Data r) : r.good 15325 15763 509 674 883 :=
  r.join (g95_101_27_30 r d) (j6519 r d) 15325 15763 (by decide +kernel)
theorem j6521 (r : Rules) (d : Data r) : r.good 15325 15638 401 674 1481 :=
  r.join (j6518 r d) (j6520 r d) 15325 15638 (by decide +kernel)
theorem j6522 (r : Rules) (d : Data r) : r.good 15437 15638 307 674 1918 :=
  r.join (j6516 r d) (j6521 r d) 15437 15638 (by decide +kernel)
theorem j6523 (r : Rules) (d : Data r) : r.good 15437 15564 241 674 2174 :=
  r.join (j6512 r d) (j6522 r d) 15437 15564 (by decide +kernel)
theorem j6524 (r : Rules) (d : Data r) : r.good 15143 15570 677 888 1230 :=
  r.join (g121_138_19_22 r d) (g138_153_17_19 r d) 15143 15570 (by decide +kernel)
theorem j6525 (r : Rules) (d : Data r) : r.good 15037 16304 1087 1622 3078 :=
  r.join (g179_218_11_14 r d) (g218_256_9_11 r d) 15037 16304 (by decide +kernel)
theorem j6526 (r : Rules) (d : Data r) : r.good 15037 16304 907 1622 4073 :=
  r.join (g153_179_14_17 r d) (j6525 r d) 15037 16304 (by decide +kernel)
theorem j6527 (r : Rules) (d : Data r) : r.good 15143 15570 677 1622 5303 :=
  r.join (j6524 r d) (j6526 r d) 15143 15570 (by decide +kernel)
theorem j6528 (r : Rules) (d : Data r) : r.good 15437 15564 241 1622 7477 :=
  r.join (j6523 r d) (j6527 r d) 15437 15564 (by decide +kernel)
theorem j6529 (r : Rules) (d : Data r) : r.good 15437 15564 241 3674 18996 :=
  r.join (j6528 r d) (j6440 r d) 15437 15564 (by decide +kernel)
theorem j6530 (r : Rules) (d : Data r) : r.good 15437 15564 241 8168 44567 :=
  r.join (j6529 r d) (j6378 r d) 15437 15564 (by decide +kernel)
theorem j6531 (r : Rules) (d : Data r) : r.good 15439 25833 12917 15440 14672 :=
  r.join (g1536_1792_1_1 r d) (g1792_1802_1_1 r d) 15439 25833 (by decide +kernel)
theorem j6532 (r : Rules) (d : Data r) : r.good 15439 16341 8171 15440 42006 :=
  r.join (j6053 r d) (j6531 r d) 15439 16341 (by decide +kernel)
theorem j6533 (r : Rules) (d : Data r) : r.good 15439 15564 241 15440 86573 :=
  r.join (j6530 r d) (j6532 r d) 15439 15564 (by decide +kernel)
theorem block156 (r : Rules) (d : Data r) : r.cover 15442 15563 :=
  r.finish (j6533 r d) 15442 15563 46 (by decide +kernel)
theorem j6534 (r : Rules) (d : Data r) : r.good 15350 15735 281 308 130 :=
  r.join (g58_60_54_55 r d) (g60_62_50_53 r d) 15350 15735 (by decide +kernel)
theorem j6535 (r : Rules) (d : Data r) : r.good 15512 15735 263 308 227 :=
  r.join (g54_58_56_59 r d) (j6534 r d) 15512 15735 (by decide +kernel)
theorem j6536 (r : Rules) (d : Data r) : r.good 15512 15735 251 308 290 :=
  r.join (g52_54_60_62 r d) (j6535 r d) 15512 15735 (by decide +kernel)
theorem j6537 (r : Rules) (d : Data r) : r.good 15557 15838 311 350 166 :=
  r.join (g62_66_47_50 r d) (g66_69_44_46 r d) 15557 15838 (by decide +kernel)
theorem j6538 (r : Rules) (d : Data r) : r.good 15320 15948 373 402 205 :=
  r.join (g72_75_40_42 r d) (g75_78_38_40 r d) 15320 15948 (by decide +kernel)
theorem j6539 (r : Rules) (d : Data r) : r.good 15414 15884 353 402 239 :=
  r.join (g69_72_42_44 r d) (j6538 r d) 15414 15884 (by decide +kernel)
theorem j6540 (r : Rules) (d : Data r) : r.good 15557 15838 311 402 405 :=
  r.join (j6537 r d) (j6539 r d) 15557 15838 (by decide +kernel)
theorem j6541 (r : Rules) (d : Data r) : r.good 15411 15806 443 510 391 :=
  r.join (g84_90_33_35 r d) (g90_96_30_32 r d) 15411 15806 (by decide +kernel)
theorem j6542 (r : Rules) (d : Data r) : r.good 15411 15806 409 510 600 :=
  r.join (g78_84_35_38 r d) (j6541 r d) 15411 15806 (by decide +kernel)
theorem j6543 (r : Rules) (d : Data r) : r.good 15325 15763 521 614 512 :=
  r.join (g96_101_27_30 r d) (g101_111_25_27 r d) 15325 15763 (by decide +kernel)
theorem j6544 (r : Rules) (d : Data r) : r.good 15479 15763 521 674 847 :=
  r.join (j6543 r d) (g111_121_23_25 r d) 15479 15763 (by decide +kernel)
theorem j6545 (r : Rules) (d : Data r) : r.good 15479 15763 409 674 1447 :=
  r.join (j6542 r d) (j6544 r d) 15479 15763 (by decide +kernel)
theorem j6546 (r : Rules) (d : Data r) : r.good 15557 15763 311 674 1852 :=
  r.join (j6540 r d) (j6545 r d) 15557 15763 (by decide +kernel)
theorem j6547 (r : Rules) (d : Data r) : r.good 15557 15735 251 674 2142 :=
  r.join (j6536 r d) (j6546 r d) 15557 15735 (by decide +kernel)
theorem j6548 (r : Rules) (d : Data r) : r.good 15354 16282 743 948 1165 :=
  r.join (g130_146_18_21 r d) (g146_160_16_18 r d) 15354 16282 (by decide +kernel)
theorem j6549 (r : Rules) (d : Data r) : r.good 15519 16247 677 948 1505 :=
  r.join (g121_130_21_23 r d) (j6548 r d) 15519 16247 (by decide +kernel)
theorem j6550 (r : Rules) (d : Data r) : r.good 15191 16634 1109 1622 2877 :=
  r.join (g184_220_11_14 r d) (g220_256_9_11 r d) 15191 16634 (by decide +kernel)
theorem j6551 (r : Rules) (d : Data r) : r.good 15442 16200 953 1622 3757 :=
  r.join (g160_184_14_16 r d) (j6550 r d) 15442 16200 (by decide +kernel)
theorem j6552 (r : Rules) (d : Data r) : r.good 15519 16200 677 1622 5262 :=
  r.join (j6549 r d) (j6551 r d) 15519 16200 (by decide +kernel)
theorem j6553 (r : Rules) (d : Data r) : r.good 15557 15735 251 1622 7404 :=
  r.join (j6547 r d) (j6552 r d) 15557 15735 (by decide +kernel)
theorem j6554 (r : Rules) (d : Data r) : r.good 15557 15735 251 3674 18923 :=
  r.join (j6553 r d) (j6440 r d) 15557 15735 (by decide +kernel)
theorem j6555 (r : Rules) (d : Data r) : r.good 15557 15735 251 8168 44494 :=
  r.join (j6554 r d) (j6378 r d) 15557 15735 (by decide +kernel)
theorem j6556 (r : Rules) (d : Data r) : r.good 15559 25833 12917 15560 15340 :=
  r.join (g1536_1792_1_1 r d) (g1792_1814_1_1 r d) 15559 25833 (by decide +kernel)
theorem j6557 (r : Rules) (d : Data r) : r.good 15559 16341 8171 15560 42674 :=
  r.join (j6053 r d) (j6556 r d) 15559 16341 (by decide +kernel)
theorem j6558 (r : Rules) (d : Data r) : r.good 15559 15735 251 15560 87168 :=
  r.join (j6555 r d) (j6557 r d) 15559 15735 (by decide +kernel)
theorem block157 (r : Rules) (d : Data r) : r.cover 15564 15685 :=
  r.finish (j6558 r d) 15564 15685 46 (by decide +kernel)
theorem j6559 (r : Rules) (d : Data r) : r.good 15677 15812 251 270 95 :=
  r.join (g52_54_61_62 r d) (g54_56_58_60 r d) 15677 15812 (by decide +kernel)
theorem j6560 (r : Rules) (d : Data r) : r.good 15650 15821 271 314 227 :=
  r.join (g56_60_55_58 r d) (g60_64_50_53 r d) 15650 15821 (by decide +kernel)
theorem j6561 (r : Rules) (d : Data r) : r.good 15677 15812 251 314 322 :=
  r.join (j6559 r d) (j6560 r d) 15677 15812 (by decide +kernel)
theorem j6562 (r : Rules) (d : Data r) : r.good 15666 15917 347 410 308 :=
  r.join (g67_73_42_45 r d) (g73_79_38_41 r d) 15666 15917 (by decide +kernel)
theorem j6563 (r : Rules) (d : Data r) : r.good 15666 15849 317 410 408 :=
  r.join (g64_67_46_49 r d) (j6562 r d) 15666 15849 (by decide +kernel)
theorem j6564 (r : Rules) (d : Data r) : r.good 15505 15921 419 480 422 :=
  r.join (g79_85_35_37 r d) (g85_91_32_35 r d) 15505 15921 (by decide +kernel)
theorem j6565 (r : Rules) (d : Data r) : r.good 15666 15849 317 480 830 :=
  r.join (j6563 r d) (j6564 r d) 15666 15849 (by decide +kernel)
theorem j6566 (r : Rules) (d : Data r) : r.good 15630 16070 487 564 360 :=
  r.join (g91_97_30_32 r d) (g97_102_27_30 r d) 15630 16070 (by decide +kernel)
theorem j6567 (r : Rules) (d : Data r) : r.good 15479 15931 569 674 629 :=
  r.join (g102_112_25_27 r d) (g112_121_23_25 r d) 15479 15931 (by decide +kernel)
theorem j6568 (r : Rules) (d : Data r) : r.good 15630 15931 487 674 989 :=
  r.join (j6566 r d) (j6567 r d) 15630 15931 (by decide +kernel)
theorem j6569 (r : Rules) (d : Data r) : r.good 15666 15849 317 674 1819 :=
  r.join (j6565 r d) (j6568 r d) 15666 15849 (by decide +kernel)
theorem j6570 (r : Rules) (d : Data r) : r.good 15677 15812 251 674 2141 :=
  r.join (j6561 r d) (j6569 r d) 15677 15812 (by decide +kernel)
theorem j6571 (r : Rules) (d : Data r) : r.good 15585 16282 743 1040 1684 :=
  r.join (g130_146_18_21 r d) (g146_174_15_18 r d) 15585 16282 (by decide +kernel)
theorem j6572 (r : Rules) (d : Data r) : r.good 15585 16247 677 1040 2024 :=
  r.join (g121_130_21_23 r d) (j6571 r d) 15585 16247 (by decide +kernel)
theorem j6573 (r : Rules) (d : Data r) : r.good 14589 15828 1201 1622 2469 :=
  r.join (g195_226_10_13 r d) (g226_256_9_10 r d) 14589 15828 (by decide +kernel)
theorem j6574 (r : Rules) (d : Data r) : r.good 15509 15828 1049 1622 3238 :=
  r.join (g174_195_13_15 r d) (j6573 r d) 15509 15828 (by decide +kernel)
theorem j6575 (r : Rules) (d : Data r) : r.good 15585 15828 677 1622 5262 :=
  r.join (j6572 r d) (j6574 r d) 15585 15828 (by decide +kernel)
theorem j6576 (r : Rules) (d : Data r) : r.good 15677 15812 251 1622 7403 :=
  r.join (j6570 r d) (j6575 r d) 15677 15812 (by decide +kernel)
theorem j6577 (r : Rules) (d : Data r) : r.good 15677 15812 251 3674 18922 :=
  r.join (j6576 r d) (j6440 r d) 15677 15812 (by decide +kernel)
theorem j6578 (r : Rules) (d : Data r) : r.good 15677 15812 251 8168 44493 :=
  r.join (j6577 r d) (j6378 r d) 15677 15812 (by decide +kernel)
theorem j6579 (r : Rules) (d : Data r) : r.good 15683 25833 12917 15684 16232 :=
  r.join (g1536_1792_1_1 r d) (g1792_1830_1_1 r d) 15683 25833 (by decide +kernel)
theorem j6580 (r : Rules) (d : Data r) : r.good 15683 16341 8171 15684 43566 :=
  r.join (j6053 r d) (j6579 r d) 15683 16341 (by decide +kernel)
theorem j6581 (r : Rules) (d : Data r) : r.good 15683 15812 251 15684 88059 :=
  r.join (j6578 r d) (j6580 r d) 15683 15812 (by decide +kernel)
theorem block158 (r : Rules) (d : Data r) : r.cover 15686 15807 :=
  r.finish (j6581 r d) 15686 15807 46 (by decide +kernel)
theorem j6582 (r : Rules) (d : Data r) : r.good 15677 16063 251 270 95 :=
  r.join (g52_54_61_63 r d) (g54_56_58_61 r d) 15677 16063 (by decide +kernel)
theorem j6583 (r : Rules) (d : Data r) : r.good 15789 16259 271 284 129 :=
  r.join (g56_58_57_59 r d) (g58_60_55_57 r d) 15789 16259 (by decide +kernel)
theorem j6584 (r : Rules) (d : Data r) : r.good 15657 16114 293 314 131 :=
  r.join (g60_62_51_54 r d) (g62_64_50_51 r d) 15657 16114 (by decide +kernel)
theorem j6585 (r : Rules) (d : Data r) : r.good 15789 16114 271 314 260 :=
  r.join (j6583 r d) (j6584 r d) 15789 16114 (by decide +kernel)
theorem j6586 (r : Rules) (d : Data r) : r.good 15789 16063 251 314 355 :=
  r.join (j6582 r d) (j6585 r d) 15789 16063 (by decide +kernel)
theorem j6587 (r : Rules) (d : Data r) : r.good 15781 16175 337 368 134 :=
  r.join (g66_69_45_47 r d) (g69_72_43_45 r d) 15781 16175 (by decide +kernel)
theorem j6588 (r : Rules) (d : Data r) : r.good 15781 16166 317 368 200 :=
  r.join (g64_66_47_50 r d) (j6587 r d) 15781 16166 (by decide +kernel)
theorem j6589 (r : Rules) (d : Data r) : r.good 15703 16337 373 402 205 :=
  r.join (g72_75_41_43 r d) (g75_78_39_41 r d) 15703 16337 (by decide +kernel)
theorem j6590 (r : Rules) (d : Data r) : r.good 15781 16166 317 402 405 :=
  r.join (j6588 r d) (j6589 r d) 15781 16166 (by decide +kernel)
theorem j6591 (r : Rules) (d : Data r) : r.good 15779 16285 443 510 391 :=
  r.join (g84_90_33_36 r d) (g90_96_31_33 r d) 15779 16285 (by decide +kernel)
theorem j6592 (r : Rules) (d : Data r) : r.good 15804 16285 409 510 600 :=
  r.join (g78_84_36_39 r d) (j6591 r d) 15804 16285 (by decide +kernel)
theorem j6593 (r : Rules) (d : Data r) : r.good 15804 16166 317 510 1005 :=
  r.join (j6590 r d) (j6592 r d) 15804 16166 (by decide +kernel)
theorem j6594 (r : Rules) (d : Data r) : r.good 15596 16150 521 614 512 :=
  r.join (g96_101_28_30 r d) (g101_111_25_28 r d) 15596 16150 (by decide +kernel)
theorem j6595 (r : Rules) (d : Data r) : r.good 15596 16150 521 674 847 :=
  r.join (j6594 r d) (g111_121_23_26 r d) 15596 16150 (by decide +kernel)
theorem j6596 (r : Rules) (d : Data r) : r.good 15804 16150 317 674 1852 :=
  r.join (j6593 r d) (j6595 r d) 15804 16150 (by decide +kernel)
theorem j6597 (r : Rules) (d : Data r) : r.good 15804 16063 251 674 2207 :=
  r.join (j6586 r d) (j6596 r d) 15804 16063 (by decide +kernel)
theorem j6598 (r : Rules) (d : Data r) : r.good 15763 16813 1201 1622 2469 :=
  r.join (g195_226_11_13 r d) (g226_256_9_11 r d) 15763 16813 (by decide +kernel)
theorem j6599 (r : Rules) (d : Data r) : r.good 15763 16783 1049 1622 3238 :=
  r.join (g174_195_13_15 r d) (j6598 r d) 15763 16783 (by decide +kernel)
theorem j6600 (r : Rules) (d : Data r) : r.good 15763 16247 677 1622 5262 :=
  r.join (j6572 r d) (j6599 r d) 15763 16247 (by decide +kernel)
theorem j6601 (r : Rules) (d : Data r) : r.good 15804 16063 251 1622 7469 :=
  r.join (j6597 r d) (j6600 r d) 15804 16063 (by decide +kernel)
theorem j6602 (r : Rules) (d : Data r) : r.good 15804 16063 251 3674 18988 :=
  r.join (j6601 r d) (j6440 r d) 15804 16063 (by decide +kernel)
theorem j6603 (r : Rules) (d : Data r) : r.good 15804 16063 251 8168 44559 :=
  r.join (j6602 r d) (j6378 r d) 15804 16063 (by decide +kernel)
theorem j6604 (r : Rules) (d : Data r) : r.good 15803 25833 12917 15804 16957 :=
  r.join (g1536_1792_1_1 r d) (g1792_1843_1_1 r d) 15803 25833 (by decide +kernel)
theorem j6605 (r : Rules) (d : Data r) : r.good 15803 16341 8171 15804 44291 :=
  r.join (j6053 r d) (j6604 r d) 15803 16341 (by decide +kernel)
theorem j6606 (r : Rules) (d : Data r) : r.good 15804 16063 251 15804 88850 :=
  r.join (j6603 r d) (j6605 r d) 15804 16063 (by decide +kernel)
theorem block159 (r : Rules) (d : Data r) : r.cover 15808 16050 :=
  r.finish (j6606 r d) 15808 16050 46 (by decide +kernel)
theorem j6607 (r : Rules) (d : Data r) : r.good 15934 16314 251 258 63 :=
  r.join (g52_53_63_64 r d) (g53_54_62_63 r d) 15934 16314 (by decide +kernel)
theorem j6608 (r : Rules) (d : Data r) : r.good 16043 16305 251 264 95 :=
  r.join (j6607 r d) (g54_55_61_61 r d) 16043 16305 (by decide +kernel)
theorem j6609 (r : Rules) (d : Data r) : r.good 16017 16342 277 284 96 :=
  r.join (g57_59_57_58 r d) (g59_60_56_57 r d) 16017 16342 (by decide +kernel)
theorem j6610 (r : Rules) (d : Data r) : r.good 16017 16342 269 284 160 :=
  r.join (g55_57_59_60 r d) (j6609 r d) 16017 16342 (by decide +kernel)
theorem j6611 (r : Rules) (d : Data r) : r.good 15964 16407 293 308 65 :=
  r.join (g60_61_54_55 r d) (g61_62_52_53 r d) 15964 16407 (by decide +kernel)
theorem j6612 (r : Rules) (d : Data r) : r.good 15964 16407 293 314 131 :=
  r.join (j6611 r d) (g62_64_51_52 r d) 15964 16407 (by decide +kernel)
theorem j6613 (r : Rules) (d : Data r) : r.good 16017 16342 269 314 291 :=
  r.join (j6610 r d) (j6612 r d) 16017 16342 (by decide +kernel)
theorem j6614 (r : Rules) (d : Data r) : r.good 16043 16305 251 314 386 :=
  r.join (j6608 r d) (j6613 r d) 16043 16305 (by decide +kernel)
theorem j6615 (r : Rules) (d : Data r) : r.good 15888 16483 317 332 66 :=
  r.join (g64_65_50_51 r d) (g65_66_48_49 r d) 15888 16483 (by decide +kernel)
theorem j6616 (r : Rules) (d : Data r) : r.good 15888 16483 317 338 99 :=
  r.join (j6615 r d) (g66_67_47_48 r d) 15888 16483 (by decide +kernel)
theorem j6617 (r : Rules) (d : Data r) : r.good 15885 16308 347 360 100 :=
  r.join (g67_70_45_46 r d) (g70_71_44_45 r d) 15885 16308 (by decide +kernel)
theorem j6618 (r : Rules) (d : Data r) : r.good 15888 16308 317 360 199 :=
  r.join (j6616 r d) (j6617 r d) 15888 16308 (by decide +kernel)
theorem j6619 (r : Rules) (d : Data r) : r.good 16040 16296 379 402 172 :=
  r.join (g73_76_41_42 r d) (g76_78_40_41 r d) 16040 16296 (by decide +kernel)
theorem j6620 (r : Rules) (d : Data r) : r.good 16040 16296 367 402 240 :=
  r.join (g71_73_43_44 r d) (j6619 r d) 16040 16296 (by decide +kernel)
theorem j6621 (r : Rules) (d : Data r) : r.good 16040 16296 317 402 439 :=
  r.join (j6618 r d) (j6620 r d) 16040 16296 (by decide +kernel)
theorem j6622 (r : Rules) (d : Data r) : r.good 15995 16377 431 458 210 :=
  r.join (g81_84_36_37 r d) (g84_87_35_36 r d) 15995 16377 (by decide +kernel)
theorem j6623 (r : Rules) (d : Data r) : r.good 15998 16359 409 458 314 :=
  r.join (g78_81_38_39 r d) (j6622 r d) 15998 16359 (by decide +kernel)
theorem j6624 (r : Rules) (d : Data r) : r.good 15878 16595 461 480 141 :=
  r.join (g87_90_34_35 r d) (g90_91_33_34 r d) 15878 16595 (by decide +kernel)
theorem j6625 (r : Rules) (d : Data r) : r.good 15968 16557 487 510 142 :=
  r.join (g91_94_32_33 r d) (g94_96_31_32 r d) 15968 16557 (by decide +kernel)
theorem j6626 (r : Rules) (d : Data r) : r.good 15968 16557 461 510 283 :=
  r.join (j6624 r d) (j6625 r d) 15968 16557 (by decide +kernel)
theorem j6627 (r : Rules) (d : Data r) : r.good 15998 16359 409 510 597 :=
  r.join (j6623 r d) (j6626 r d) 15998 16359 (by decide +kernel)
theorem j6628 (r : Rules) (d : Data r) : r.good 16040 16296 317 510 1036 :=
  r.join (j6621 r d) (j6627 r d) 16040 16296 (by decide +kernel)
theorem j6629 (r : Rules) (d : Data r) : r.good 15863 16671 521 548 144 :=
  r.join (g96_98_30_31 r d) (g98_100_29_30 r d) 15863 16671 (by decide +kernel)
theorem j6630 (r : Rules) (d : Data r) : r.good 15932 16671 521 570 253 :=
  r.join (j6629 r d) (g100_103_28_29 r d) 15932 16671 (by decide +kernel)
theorem j6631 (r : Rules) (d : Data r) : r.good 15938 16558 571 614 257 :=
  r.join (g103_106_27_28 r d) (g106_111_26_27 r d) 15938 16558 (by decide +kernel)
theorem j6632 (r : Rules) (d : Data r) : r.good 15938 16558 521 614 510 :=
  r.join (j6630 r d) (j6631 r d) 15938 16558 (by decide +kernel)
theorem j6633 (r : Rules) (d : Data r) : r.good 15816 16658 617 660 297 :=
  r.join (g111_114_25_26 r d) (g114_119_24_25 r d) 15816 16658 (by decide +kernel)
theorem j6634 (r : Rules) (d : Data r) : r.good 15893 16524 661 720 301 :=
  r.join (g119_124_23_24 r d) (g124_127_22_23 r d) 15893 16524 (by decide +kernel)
theorem j6635 (r : Rules) (d : Data r) : r.good 15893 16524 617 720 598 :=
  r.join (j6633 r d) (j6634 r d) 15893 16524 (by decide +kernel)
theorem j6636 (r : Rules) (d : Data r) : r.good 15938 16524 521 720 1108 :=
  r.join (j6632 r d) (j6635 r d) 15938 16524 (by decide +kernel)
theorem j6637 (r : Rules) (d : Data r) : r.good 16040 16296 317 720 2144 :=
  r.join (j6628 r d) (j6636 r d) 16040 16296 (by decide +kernel)
theorem j6638 (r : Rules) (d : Data r) : r.good 16043 16296 251 720 2530 :=
  r.join (j6614 r d) (j6637 r d) 16043 16296 (by decide +kernel)
theorem j6639 (r : Rules) (d : Data r) : r.good 15751 16526 757 830 462 :=
  r.join (g132_136_20_21 r d) (g136_144_19_20 r d) 15751 16526 (by decide +kernel)
theorem j6640 (r : Rules) (d : Data r) : r.good 15771 16526 727 830 652 :=
  r.join (g127_132_21_22 r d) (j6639 r d) 15771 16526 (by decide +kernel)
theorem j6641 (r : Rules) (d : Data r) : r.good 15929 16776 839 938 548 :=
  r.join (g144_151_18_19 r d) (g151_158_17_18 r d) 15929 16776 (by decide +kernel)
theorem j6642 (r : Rules) (d : Data r) : r.good 15929 16776 839 984 785 :=
  r.join (j6641 r d) (g158_165_16_17 r d) 15929 16776 (by decide +kernel)
theorem j6643 (r : Rules) (d : Data r) : r.good 15929 16526 727 984 1437 :=
  r.join (j6640 r d) (j6642 r d) 15929 16526 (by decide +kernel)
theorem j6644 (r : Rules) (d : Data r) : r.good 15915 16846 991 1124 803 :=
  r.join (g165_177_15_16 r d) (g177_187_14_15 r d) 15915 16846 (by decide +kernel)
theorem j6645 (r : Rules) (d : Data r) : r.good 15613 16934 1129 1302 942 :=
  r.join (g187_196_13_14 r d) (g196_211_12_13 r d) 15613 16934 (by decide +kernel)
theorem j6646 (r : Rules) (d : Data r) : r.good 15230 16840 1427 1622 1353 :=
  r.join (g223_240_10_11 r d) (g240_256_9_10 r d) 15230 16840 (by decide +kernel)
theorem j6647 (r : Rules) (d : Data r) : r.good 15653 16840 1303 1622 1852 :=
  r.join (g211_223_11_12 r d) (j6646 r d) 15653 16840 (by decide +kernel)
theorem j6648 (r : Rules) (d : Data r) : r.good 15653 16840 1129 1622 2794 :=
  r.join (j6645 r d) (j6647 r d) 15653 16840 (by decide +kernel)
theorem j6649 (r : Rules) (d : Data r) : r.good 15915 16840 991 1622 3597 :=
  r.join (j6644 r d) (j6648 r d) 15915 16840 (by decide +kernel)
theorem j6650 (r : Rules) (d : Data r) : r.good 15929 16526 727 1622 5034 :=
  r.join (j6643 r d) (j6649 r d) 15929 16526 (by decide +kernel)
theorem j6651 (r : Rules) (d : Data r) : r.good 16043 16296 251 1622 7564 :=
  r.join (j6638 r d) (j6650 r d) 16043 16296 (by decide +kernel)
theorem j6652 (r : Rules) (d : Data r) : r.good 15992 17589 1627 2000 1904 :=
  r.join (g256_272_9_10 r d) (g272_302_8_9 r d) 15992 17589 (by decide +kernel)
theorem j6653 (r : Rules) (d : Data r) : r.good 15491 17767 2003 2580 3256 :=
  r.join (g302_329_7_8 r d) (g329_375_6_7 r d) 15491 17767 (by decide +kernel)
theorem j6654 (r : Rules) (d : Data r) : r.good 15992 17589 1627 2580 5160 :=
  r.join (j6652 r d) (j6653 r d) 15992 17589 (by decide +kernel)
theorem j6655 (r : Rules) (d : Data r) : r.good 15605 18136 2591 3674 6357 :=
  r.join (g375_444_5_6 r d) (g444_512_4_5 r d) 15605 18136 (by decide +kernel)
theorem j6656 (r : Rules) (d : Data r) : r.good 15992 17589 1627 3674 11517 :=
  r.join (j6654 r d) (j6655 r d) 15992 17589 (by decide +kernel)
theorem j6657 (r : Rules) (d : Data r) : r.good 16043 16296 251 3674 19081 :=
  r.join (j6651 r d) (j6656 r d) 16043 16296 (by decide +kernel)
theorem j6658 (r : Rules) (d : Data r) : r.good 14277 18384 3677 5852 12497 :=
  r.join (g512_640_3_4 r d) (g640_768_2_3 r d) 14277 18384 (by decide +kernel)
theorem j6659 (r : Rules) (d : Data r) : r.good 14277 17570 3677 8168 25570 :=
  r.join (j6658 r d) (g768_1024_1_2 r d) 14277 17570 (by decide +kernel)
theorem j6660 (r : Rules) (d : Data r) : r.good 16043 16296 251 8168 44651 :=
  r.join (j6657 r d) (j6659 r d) 16043 16296 (by decide +kernel)
theorem j6661 (r : Rules) (d : Data r) : r.good 16033 25833 12917 16034 18129 :=
  r.join (g1536_1792_1_1 r d) (g1792_1864_1_1 r d) 16033 25833 (by decide +kernel)
theorem j6662 (r : Rules) (d : Data r) : r.good 16033 16341 8171 16034 45463 :=
  r.join (j6053 r d) (j6661 r d) 16033 16341 (by decide +kernel)
theorem j6663 (r : Rules) (d : Data r) : r.good 16043 16296 251 16034 90114 :=
  r.join (j6660 r d) (j6662 r d) 16043 16296 (by decide +kernel)
theorem block160 (r : Rules) (d : Data r) : r.cover 16051 16294 :=
  r.finish (j6663 r d) 16051 16294 46 (by decide +kernel)
theorem j6664 (r : Rules) (d : Data r) : r.good 16115 16619 277 294 129 :=
  r.join (g57_59_57_59 r d) (g59_61_55_58 r d) 16115 16619 (by decide +kernel)
theorem j6665 (r : Rules) (d : Data r) : r.good 16260 16619 269 294 193 :=
  r.join (g55_57_60_61 r d) (j6664 r d) 16260 16619 (by decide +kernel)
theorem j6666 (r : Rules) (d : Data r) : r.good 16260 16619 257 294 225 :=
  r.join (g53_55_61_64 r d) (j6665 r d) 16260 16619 (by decide +kernel)
theorem j6667 (r : Rules) (d : Data r) : r.good 16155 16549 331 360 167 :=
  r.join (g65_68_46_49 r d) (g68_71_45_47 r d) 16155 16549 (by decide +kernel)
theorem j6668 (r : Rules) (d : Data r) : r.good 16167 16549 307 360 266 :=
  r.join (g61_65_51_53 r d) (j6667 r d) 16167 16549 (by decide +kernel)
theorem j6669 (r : Rules) (d : Data r) : r.good 16277 16841 383 420 207 :=
  r.join (g74_77_41_43 r d) (g77_80_38_41 r d) 16277 16841 (by decide +kernel)
theorem j6670 (r : Rules) (d : Data r) : r.good 16277 16841 367 420 275 :=
  r.join (g71_74_42_45 r d) (j6669 r d) 16277 16841 (by decide +kernel)
theorem j6671 (r : Rules) (d : Data r) : r.good 16277 16549 307 420 541 :=
  r.join (j6668 r d) (j6670 r d) 16277 16549 (by decide +kernel)
theorem j6672 (r : Rules) (d : Data r) : r.good 16164 16839 421 488 422 :=
  r.join (g80_86_36_39 r d) (g86_92_33_36 r d) 16164 16839 (by decide +kernel)
theorem j6673 (r : Rules) (d : Data r) : r.good 16213 16693 491 600 544 :=
  r.join (g92_98_31_33 r d) (g98_108_27_30 r d) 16213 16693 (by decide +kernel)
theorem j6674 (r : Rules) (d : Data r) : r.good 15818 16827 601 720 710 :=
  r.join (g108_118_24_27 r d) (g118_127_22_25 r d) 15818 16827 (by decide +kernel)
theorem j6675 (r : Rules) (d : Data r) : r.good 16213 16693 491 720 1254 :=
  r.join (j6673 r d) (j6674 r d) 16213 16693 (by decide +kernel)
theorem j6676 (r : Rules) (d : Data r) : r.good 16213 16693 421 720 1676 :=
  r.join (j6672 r d) (j6675 r d) 16213 16693 (by decide +kernel)
theorem j6677 (r : Rules) (d : Data r) : r.good 16277 16549 307 720 2217 :=
  r.join (j6671 r d) (j6676 r d) 16277 16549 (by decide +kernel)
theorem j6678 (r : Rules) (d : Data r) : r.good 16277 16549 257 720 2442 :=
  r.join (j6666 r d) (j6677 r d) 16277 16549 (by decide +kernel)
theorem j6679 (r : Rules) (d : Data r) : r.good 15929 16720 727 938 1201 :=
  r.join (g127_144_19_22 r d) (g144_158_17_19 r d) 15929 16720 (by decide +kernel)
theorem j6680 (r : Rules) (d : Data r) : r.good 16210 16544 1103 1622 2917 :=
  r.join (g183_220_11_14 r d) (g220_256_10_11 r d) 16210 16544 (by decide +kernel)
theorem j6681 (r : Rules) (d : Data r) : r.good 16210 16544 941 1622 3836 :=
  r.join (g158_183_14_17 r d) (j6680 r d) 16210 16544 (by decide +kernel)
theorem j6682 (r : Rules) (d : Data r) : r.good 16210 16544 727 1622 5037 :=
  r.join (j6679 r d) (j6681 r d) 16210 16544 (by decide +kernel)
theorem j6683 (r : Rules) (d : Data r) : r.good 16277 16544 257 1622 7479 :=
  r.join (j6678 r d) (j6682 r d) 16277 16544 (by decide +kernel)
theorem j6684 (r : Rules) (d : Data r) : r.good 14917 17095 1627 3674 11474 :=
  r.join (g256_320_7_10 r d) (g320_512_4_7 r d) 14917 17095 (by decide +kernel)
theorem j6685 (r : Rules) (d : Data r) : r.good 16277 16544 257 3674 18953 :=
  r.join (j6683 r d) (j6684 r d) 16277 16544 (by decide +kernel)
theorem j6686 (r : Rules) (d : Data r) : r.good 16277 16544 257 8168 44524 :=
  r.join (j6685 r d) (j6378 r d) 16277 16544 (by decide +kernel)
theorem j6687 (r : Rules) (d : Data r) : r.good 12911 20953 8171 12912 27334 :=
  r.join (g1024_1280_1_2 r d) (g1280_1536_1_1 r d) 12911 20953 (by decide +kernel)
theorem j6688 (r : Rules) (d : Data r) : r.good 16273 25833 12917 16274 19583 :=
  r.join (g1536_1792_1_1 r d) (g1792_1890_1_1 r d) 16273 25833 (by decide +kernel)
theorem j6689 (r : Rules) (d : Data r) : r.good 16273 20953 8171 16274 46917 :=
  r.join (j6687 r d) (j6688 r d) 16273 20953 (by decide +kernel)
theorem j6690 (r : Rules) (d : Data r) : r.good 16277 16544 257 16274 91441 :=
  r.join (j6686 r d) (j6689 r d) 16277 16544 (by decide +kernel)
theorem block161 (r : Rules) (d : Data r) : r.cover 16295 16538 :=
  r.finish (j6690 r d) 16295 16538 47 (by decide +kernel)
theorem j6691 (r : Rules) (d : Data r) : r.good 16531 16896 269 278 96 :=
  r.join (g55_57_61_62 r d) (g57_58_59_60 r d) 16531 16896 (by decide +kernel)
theorem j6692 (r : Rules) (d : Data r) : r.good 16483 16884 293 312 98 :=
  r.join (g60_61_56_57 r d) (g61_63_53_54 r d) 16483 16884 (by decide +kernel)
theorem j6693 (r : Rules) (d : Data r) : r.good 16483 16859 281 312 163 :=
  r.join (g58_60_58_59 r d) (j6692 r d) 16483 16859 (by decide +kernel)
theorem j6694 (r : Rules) (d : Data r) : r.good 16531 16859 269 312 259 :=
  r.join (j6691 r d) (j6693 r d) 16531 16859 (by decide +kernel)
theorem j6695 (r : Rules) (d : Data r) : r.good 16531 16831 263 312 291 :=
  r.join (g54_55_62_63 r d) (j6694 r d) 16531 16831 (by decide +kernel)
theorem j6696 (r : Rules) (d : Data r) : r.good 16513 16880 331 350 134 :=
  r.join (g65_67_49_50 r d) (g67_69_47_48 r d) 16513 16880 (by decide +kernel)
theorem j6697 (r : Rules) (d : Data r) : r.good 16513 16880 313 350 167 :=
  r.join (g63_65_52_53 r d) (j6696 r d) 16513 16880 (by decide +kernel)
theorem j6698 (r : Rules) (d : Data r) : r.good 16469 16881 367 384 136 :=
  r.join (g71_73_44_45 r d) (g73_75_43_44 r d) 16469 16881 (by decide +kernel)
theorem j6699 (r : Rules) (d : Data r) : r.good 16514 16881 353 384 203 :=
  r.join (g69_71_46_47 r d) (j6698 r d) 16514 16881 (by decide +kernel)
theorem j6700 (r : Rules) (d : Data r) : r.good 16514 16880 313 384 370 :=
  r.join (j6697 r d) (j6699 r d) 16514 16880 (by decide +kernel)
theorem j6701 (r : Rules) (d : Data r) : r.good 16441 17070 397 410 68 :=
  r.join (g76_78_41_42 r d) (g78_79_40_41 r d) 16441 17070 (by decide +kernel)
theorem j6702 (r : Rules) (d : Data r) : r.good 16441 17070 389 410 102 :=
  r.join (g75_76_42_43 r d) (j6701 r d) 16441 17070 (by decide +kernel)
theorem j6703 (r : Rules) (d : Data r) : r.good 16452 16808 431 458 175 :=
  r.join (g81_84_37_38 r d) (g84_87_36_37 r d) 16452 16808 (by decide +kernel)
theorem j6704 (r : Rules) (d : Data r) : r.good 16452 16808 419 458 244 :=
  r.join (g79_81_39_40 r d) (j6703 r d) 16452 16808 (by decide +kernel)
theorem j6705 (r : Rules) (d : Data r) : r.good 16452 16808 389 458 346 :=
  r.join (j6702 r d) (j6704 r d) 16452 16808 (by decide +kernel)
theorem j6706 (r : Rules) (d : Data r) : r.good 16514 16808 313 458 716 :=
  r.join (j6700 r d) (j6705 r d) 16514 16808 (by decide +kernel)
theorem j6707 (r : Rules) (d : Data r) : r.good 16345 17056 461 480 141 :=
  r.join (g87_90_35_36 r d) (g90_91_34_35 r d) 16345 17056 (by decide +kernel)
theorem j6708 (r : Rules) (d : Data r) : r.good 16467 17044 487 510 178 :=
  r.join (g91_94_33_34 r d) (g94_96_32_33 r d) 16467 17044 (by decide +kernel)
theorem j6709 (r : Rules) (d : Data r) : r.good 16467 17044 461 510 319 :=
  r.join (j6707 r d) (j6708 r d) 16467 17044 (by decide +kernel)
theorem j6710 (r : Rules) (d : Data r) : r.good 16410 17192 521 548 144 :=
  r.join (g96_98_31_32 r d) (g98_100_30_31 r d) 16410 17192 (by decide +kernel)
theorem j6711 (r : Rules) (d : Data r) : r.good 16501 17192 521 570 253 :=
  r.join (j6710 r d) (g100_103_29_30 r d) 16501 17192 (by decide +kernel)
theorem j6712 (r : Rules) (d : Data r) : r.good 16436 17129 571 602 183 :=
  r.join (g103_106_28_29 r d) (g106_109_27_28 r d) 16436 17129 (by decide +kernel)
theorem j6713 (r : Rules) (d : Data r) : r.good 16501 17129 521 602 436 :=
  r.join (j6711 r d) (j6712 r d) 16501 17129 (by decide +kernel)
theorem j6714 (r : Rules) (d : Data r) : r.good 16475 16995 607 660 371 :=
  r.join (g109_114_26_27 r d) (g114_119_25_26 r d) 16475 16995 (by decide +kernel)
theorem j6715 (r : Rules) (d : Data r) : r.good 16537 17074 661 720 301 :=
  r.join (g119_122_24_25 r d) (g122_127_23_24 r d) 16537 17074 (by decide +kernel)
theorem j6716 (r : Rules) (d : Data r) : r.good 16537 16995 607 720 672 :=
  r.join (j6714 r d) (j6715 r d) 16537 16995 (by decide +kernel)
theorem j6717 (r : Rules) (d : Data r) : r.good 16537 16995 521 720 1108 :=
  r.join (j6713 r d) (j6716 r d) 16537 16995 (by decide +kernel)
theorem j6718 (r : Rules) (d : Data r) : r.good 16537 16995 461 720 1427 :=
  r.join (j6709 r d) (j6717 r d) 16537 16995 (by decide +kernel)
theorem j6719 (r : Rules) (d : Data r) : r.good 16537 16808 313 720 2143 :=
  r.join (j6706 r d) (j6718 r d) 16537 16808 (by decide +kernel)
theorem j6720 (r : Rules) (d : Data r) : r.good 16537 16808 263 720 2434 :=
  r.join (j6695 r d) (j6719 r d) 16537 16808 (by decide +kernel)
theorem j6721 (r : Rules) (d : Data r) : r.good 16233 17313 757 812 307 :=
  r.join (g132_136_21_22 r d) (g136_140_20_21 r d) 16233 17313 (by decide +kernel)
theorem j6722 (r : Rules) (d : Data r) : r.good 16522 17313 727 812 497 :=
  r.join (g127_132_22_23 r d) (j6721 r d) 16522 17313 (by decide +kernel)
theorem j6723 (r : Rules) (d : Data r) : r.good 16398 17240 821 912 584 :=
  r.join (g140_148_19_20 r d) (g148_155_18_19 r d) 16398 17240 (by decide +kernel)
theorem j6724 (r : Rules) (d : Data r) : r.good 16439 17240 821 968 821 :=
  r.join (j6723 r d) (g155_162_17_18 r d) 16439 17240 (by decide +kernel)
theorem j6725 (r : Rules) (d : Data r) : r.good 16522 17240 727 968 1318 :=
  r.join (j6722 r d) (j6724 r d) 16522 17240 (by decide +kernel)
theorem j6726 (r : Rules) (d : Data r) : r.good 16114 17220 1013 1152 764 :=
  r.join (g168_179_15_16 r d) (g179_189_14_15 r d) 16114 17220 (by decide +kernel)
theorem j6727 (r : Rules) (d : Data r) : r.good 16144 17220 971 1152 1002 :=
  r.join (g162_168_16_17 r d) (j6726 r d) 16144 17220 (by decide +kernel)
theorem j6728 (r : Rules) (d : Data r) : r.good 15821 17121 1153 1308 944 :=
  r.join (g189_198_13_14 r d) (g198_213_12_13 r d) 15821 17121 (by decide +kernel)
theorem j6729 (r : Rules) (d : Data r) : r.good 16357 17146 1319 1622 1770 :=
  r.join (g213_235_11_12 r d) (g235_256_10_11 r d) 16357 17146 (by decide +kernel)
theorem j6730 (r : Rules) (d : Data r) : r.good 16357 17121 1153 1622 2714 :=
  r.join (j6728 r d) (j6729 r d) 16357 17121 (by decide +kernel)
theorem j6731 (r : Rules) (d : Data r) : r.good 16357 17121 971 1622 3716 :=
  r.join (j6727 r d) (j6730 r d) 16357 17121 (by decide +kernel)
theorem j6732 (r : Rules) (d : Data r) : r.good 16522 17121 727 1622 5034 :=
  r.join (j6725 r d) (j6731 r d) 16522 17121 (by decide +kernel)
theorem j6733 (r : Rules) (d : Data r) : r.good 16537 16808 263 1622 7468 :=
  r.join (j6720 r d) (j6732 r d) 16537 16808 (by decide +kernel)
theorem j6734 (r : Rules) (d : Data r) : r.good 16537 16808 263 3674 18985 :=
  r.join (j6733 r d) (j6656 r d) 16537 16808 (by decide +kernel)
theorem j6735 (r : Rules) (d : Data r) : r.good 16334 17570 3677 8168 25570 :=
  r.join (j6658 r d) (g768_1024_2_2 r d) 16334 17570 (by decide +kernel)
theorem j6736 (r : Rules) (d : Data r) : r.good 16537 16808 263 8168 44555 :=
  r.join (j6734 r d) (j6735 r d) 16537 16808 (by decide +kernel)
theorem j6737 (r : Rules) (d : Data r) : r.good 16529 25833 12917 16530 20871 :=
  r.join (g1536_1792_1_1 r d) (g1792_1913_1_1 r d) 16529 25833 (by decide +kernel)
theorem j6738 (r : Rules) (d : Data r) : r.good 16529 20953 8171 16530 48205 :=
  r.join (j6687 r d) (j6737 r d) 16529 20953 (by decide +kernel)
theorem j6739 (r : Rules) (d : Data r) : r.good 16537 16808 263 16530 92760 :=
  r.join (j6736 r d) (j6738 r d) 16537 16808 (by decide +kernel)
theorem block162 (r : Rules) (d : Data r) : r.cover 16539 16782 :=
  r.finish (j6739 r d) 16539 16782 47 (by decide +kernel)
theorem j6740 (r : Rules) (d : Data r) : r.good 16678 17094 263 270 32 :=
  r.join (g54_55_63_64 r d) (g55_56_62_63 r d) 16678 17094 (by decide +kernel)
theorem j6741 (r : Rules) (d : Data r) : r.good 16620 17072 271 278 64 :=
  r.join (g56_57_61_62 r d) (g57_58_60_61 r d) 16620 17072 (by decide +kernel)
theorem j6742 (r : Rules) (d : Data r) : r.good 16697 17140 281 284 64 :=
  r.join (g58_59_59_60 r d) (g59_60_59_60 r d) 16697 17140 (by decide +kernel)
theorem j6743 (r : Rules) (d : Data r) : r.good 16697 17072 271 284 128 :=
  r.join (j6741 r d) (j6742 r d) 16697 17072 (by decide +kernel)
theorem j6744 (r : Rules) (d : Data r) : r.good 16701 17191 293 308 65 :=
  r.join (g60_61_57_58 r d) (g61_62_54_55 r d) 16701 17191 (by decide +kernel)
theorem j6745 (r : Rules) (d : Data r) : r.good 16589 17104 311 314 33 :=
  r.join (g62_63_53_54 r d) (g63_64_53_54 r d) 16589 17104 (by decide +kernel)
theorem j6746 (r : Rules) (d : Data r) : r.good 16701 17104 293 314 98 :=
  r.join (j6744 r d) (j6745 r d) 16701 17104 (by decide +kernel)
theorem j6747 (r : Rules) (d : Data r) : r.good 16701 17072 271 314 226 :=
  r.join (j6743 r d) (j6746 r d) 16701 17072 (by decide +kernel)
theorem j6748 (r : Rules) (d : Data r) : r.good 16701 17072 263 314 258 :=
  r.join (j6740 r d) (j6747 r d) 16701 17072 (by decide +kernel)
theorem j6749 (r : Rules) (d : Data r) : r.good 16550 17117 317 332 66 :=
  r.join (g64_65_52_53 r d) (g65_66_50_51 r d) 16550 17117 (by decide +kernel)
theorem j6750 (r : Rules) (d : Data r) : r.good 16656 17186 337 348 66 :=
  r.join (g66_67_49_50 r d) (g67_68_48_49 r d) 16656 17186 (by decide +kernel)
theorem j6751 (r : Rules) (d : Data r) : r.good 16656 17117 317 348 132 :=
  r.join (j6749 r d) (j6750 r d) 16656 17117 (by decide +kernel)
theorem j6752 (r : Rules) (d : Data r) : r.good 16752 17100 349 354 66 :=
  r.join (g68_69_48_48 r d) (g69_70_47_48 r d) 16752 17100 (by decide +kernel)
theorem j6753 (r : Rules) (d : Data r) : r.good 16515 17231 359 368 67 :=
  r.join (g70_71_46_47 r d) (g71_72_45_46 r d) 16515 17231 (by decide +kernel)
theorem j6754 (r : Rules) (d : Data r) : r.good 16752 17100 349 368 133 :=
  r.join (j6752 r d) (j6753 r d) 16752 17100 (by decide +kernel)
theorem j6755 (r : Rules) (d : Data r) : r.good 16752 17100 317 368 265 :=
  r.join (j6751 r d) (j6754 r d) 16752 17100 (by decide +kernel)
theorem j6756 (r : Rules) (d : Data r) : r.good 16676 17054 373 380 68 :=
  r.join (g72_73_44_45 r d) (g73_74_44_44 r d) 16676 17054 (by decide +kernel)
theorem j6757 (r : Rules) (d : Data r) : r.good 16727 17115 383 390 68 :=
  r.join (g74_75_43_44 r d) (g75_76_43_43 r d) 16727 17115 (by decide +kernel)
theorem j6758 (r : Rules) (d : Data r) : r.good 16727 17054 373 390 136 :=
  r.join (j6756 r d) (j6757 r d) 16727 17054 (by decide +kernel)
theorem j6759 (r : Rules) (d : Data r) : r.good 16674 17070 397 402 34 :=
  r.join (g76_77_42_42 r d) (g77_78_41_42 r d) 16674 17070 (by decide +kernel)
theorem j6760 (r : Rules) (d : Data r) : r.good 16769 17177 409 420 68 :=
  r.join (g78_79_41_41 r d) (g79_80_40_40 r d) 16769 17177 (by decide +kernel)
theorem j6761 (r : Rules) (d : Data r) : r.good 16769 17070 397 420 102 :=
  r.join (j6759 r d) (j6760 r d) 16769 17070 (by decide +kernel)
theorem j6762 (r : Rules) (d : Data r) : r.good 16769 17054 373 420 238 :=
  r.join (j6758 r d) (j6761 r d) 16769 17054 (by decide +kernel)
theorem j6763 (r : Rules) (d : Data r) : r.good 16769 17054 317 420 503 :=
  r.join (j6755 r d) (j6762 r d) 16769 17054 (by decide +kernel)
theorem j6764 (r : Rules) (d : Data r) : r.good 16419 17239 421 432 69 :=
  r.join (g80_81_39_40 r d) (g81_82_38_39 r d) 16419 17239 (by decide +kernel)
theorem j6765 (r : Rules) (d : Data r) : r.good 16682 17120 433 440 70 :=
  r.join (g82_83_38_39 r d) (g83_84_38_38 r d) 16682 17120 (by decide +kernel)
theorem j6766 (r : Rules) (d : Data r) : r.good 16682 17120 421 440 139 :=
  r.join (j6764 r d) (j6765 r d) 16682 17120 (by decide +kernel)
theorem j6767 (r : Rules) (d : Data r) : r.good 16613 17061 443 450 70 :=
  r.join (g84_85_37_38 r d) (g85_86_37_37 r d) 16613 17061 (by decide +kernel)
theorem j6768 (r : Rules) (d : Data r) : r.good 16613 17061 443 458 70 :=
  r.join (j6767 r d) (g86_87_36_37 r d) 16613 17061 (by decide +kernel)
theorem j6769 (r : Rules) (d : Data r) : r.good 16682 17061 421 458 209 :=
  r.join (j6766 r d) (j6768 r d) 16682 17061 (by decide +kernel)
theorem j6770 (r : Rules) (d : Data r) : r.good 16765 17243 467 480 70 :=
  r.join (g89_90_35_36 r d) (g90_91_35_35 r d) 16765 17243 (by decide +kernel)
theorem j6771 (r : Rules) (d : Data r) : r.good 16765 17056 461 480 140 :=
  r.join (g87_89_36_36 r d) (j6770 r d) 16765 17056 (by decide +kernel)
theorem j6772 (r : Rules) (d : Data r) : r.good 16694 17044 487 500 106 :=
  r.join (g91_93_34_34 r d) (g93_94_33_34 r d) 16694 17044 (by decide +kernel)
theorem j6773 (r : Rules) (d : Data r) : r.good 16599 17101 503 510 70 :=
  r.join (g94_95_33_33 r d) (g95_96_32_33 r d) 16599 17101 (by decide +kernel)
theorem j6774 (r : Rules) (d : Data r) : r.good 16694 17044 487 510 176 :=
  r.join (j6772 r d) (j6773 r d) 16694 17044 (by decide +kernel)
theorem j6775 (r : Rules) (d : Data r) : r.good 16765 17044 461 510 316 :=
  r.join (j6771 r d) (j6774 r d) 16765 17044 (by decide +kernel)
theorem j6776 (r : Rules) (d : Data r) : r.good 16765 17044 421 510 525 :=
  r.join (j6769 r d) (j6775 r d) 16765 17044 (by decide +kernel)
theorem j6777 (r : Rules) (d : Data r) : r.good 16769 17044 317 510 1028 :=
  r.join (j6763 r d) (j6776 r d) 16769 17044 (by decide +kernel)
theorem j6778 (r : Rules) (d : Data r) : r.good 16771 17311 541 548 72 :=
  r.join (g98_99_31_31 r d) (g99_100_30_31 r d) 16771 17311 (by decide +kernel)
theorem j6779 (r : Rules) (d : Data r) : r.good 16771 17192 521 548 144 :=
  r.join (g96_98_32_32 r d) (j6778 r d) 16771 17192 (by decide +kernel)
theorem j6780 (r : Rules) (d : Data r) : r.good 16710 17266 557 564 72 :=
  r.join (g100_101_30_30 r d) (g101_102_29_30 r d) 16710 17266 (by decide +kernel)
theorem j6781 (r : Rules) (d : Data r) : r.good 16771 17192 521 564 216 :=
  r.join (j6779 r d) (j6780 r d) 16771 17192 (by decide +kernel)
theorem j6782 (r : Rules) (d : Data r) : r.good 16733 17069 569 588 145 :=
  r.join (g102_105_29_29 r d) (g105_106_28_29 r d) 16733 17069 (by decide +kernel)
theorem j6783 (r : Rules) (d : Data r) : r.good 16389 17428 601 608 72 :=
  r.join (g108_109_27_28 r d) (g109_110_27_28 r d) 16389 17428 (by decide +kernel)
theorem j6784 (r : Rules) (d : Data r) : r.good 16772 17196 593 608 145 :=
  r.join (g106_108_28_28 r d) (j6783 r d) 16772 17196 (by decide +kernel)
theorem j6785 (r : Rules) (d : Data r) : r.good 16772 17069 569 608 290 :=
  r.join (j6782 r d) (j6784 r d) 16772 17069 (by decide +kernel)
theorem j6786 (r : Rules) (d : Data r) : r.good 16772 17069 521 608 506 :=
  r.join (j6781 r d) (j6785 r d) 16772 17069 (by decide +kernel)
theorem j6787 (r : Rules) (d : Data r) : r.good 16718 17036 613 644 222 :=
  r.join (g110_113_27_27 r d) (g113_116_26_26 r d) 16718 17036 (by decide +kernel)
theorem j6788 (r : Rules) (d : Data r) : r.good 16325 17468 647 654 74 :=
  r.join (g116_117_25_26 r d) (g117_118_25_26 r d) 16325 17468 (by decide +kernel)
theorem j6789 (r : Rules) (d : Data r) : r.good 16525 17133 647 662 148 :=
  r.join (j6788 r d) (g118_120_25_25 r d) 16525 17133 (by decide +kernel)
theorem j6790 (r : Rules) (d : Data r) : r.good 16718 17036 613 662 370 :=
  r.join (j6787 r d) (j6789 r d) 16718 17036 (by decide +kernel)
theorem j6791 (r : Rules) (d : Data r) : r.good 16248 17497 673 678 74 :=
  r.join (g120_121_24_25 r d) (g121_122_24_25 r d) 16248 17497 (by decide +kernel)
theorem j6792 (r : Rules) (d : Data r) : r.good 16584 17074 673 692 149 :=
  r.join (j6791 r d) (g122_124_24_24 r d) 16584 17074 (by decide +kernel)
theorem j6793 (r : Rules) (d : Data r) : r.good 16307 17524 701 710 74 :=
  r.join (g124_125_23_24 r d) (g125_126_23_24 r d) 16307 17524 (by decide +kernel)
theorem j6794 (r : Rules) (d : Data r) : r.good 16721 17255 701 728 149 :=
  r.join (j6793 r d) (g126_128_23_23 r d) 16721 17255 (by decide +kernel)
theorem j6795 (r : Rules) (d : Data r) : r.good 16721 17074 673 728 298 :=
  r.join (j6792 r d) (j6794 r d) 16721 17074 (by decide +kernel)
theorem j6796 (r : Rules) (d : Data r) : r.good 16721 17036 613 728 668 :=
  r.join (j6790 r d) (j6795 r d) 16721 17036 (by decide +kernel)
theorem j6797 (r : Rules) (d : Data r) : r.good 16772 17036 521 728 1174 :=
  r.join (j6786 r d) (j6796 r d) 16772 17036 (by decide +kernel)
theorem j6798 (r : Rules) (d : Data r) : r.good 16772 17036 317 728 2202 :=
  r.join (j6777 r d) (j6797 r d) 16772 17036 (by decide +kernel)
theorem j6799 (r : Rules) (d : Data r) : r.good 16772 17036 263 728 2460 :=
  r.join (j6748 r d) (j6798 r d) 16772 17036 (by decide +kernel)
theorem j6800 (r : Rules) (d : Data r) : r.good 16258 17591 733 740 76 :=
  r.join (g128_129_22_23 r d) (g129_130_22_23 r d) 16258 17591 (by decide +kernel)
theorem j6801 (r : Rules) (d : Data r) : r.good 16233 17686 769 774 76 :=
  r.join (g134_135_21_22 r d) (g135_136_21_22 r d) 16233 17686 (by decide +kernel)
theorem j6802 (r : Rules) (d : Data r) : r.good 16742 17088 743 774 228 :=
  r.join (g130_134_22_22 r d) (j6801 r d) 16742 17088 (by decide +kernel)
theorem j6803 (r : Rules) (d : Data r) : r.good 16742 17088 733 774 304 :=
  r.join (j6800 r d) (j6802 r d) 16742 17088 (by decide +kernel)
theorem j6804 (r : Rules) (d : Data r) : r.good 16737 17313 787 810 115 :=
  r.join (g136_138_21_21 r d) (g138_139_20_21 r d) 16737 17313 (by decide +kernel)
theorem j6805 (r : Rules) (d : Data r) : r.good 16737 17030 787 828 269 :=
  r.join (j6804 r d) (g139_143_20_20 r d) 16737 17030 (by decide +kernel)
theorem j6806 (r : Rules) (d : Data r) : r.good 16742 17030 733 828 573 :=
  r.join (j6803 r d) (j6805 r d) 16742 17030 (by decide +kernel)
theorem j6807 (r : Rules) (d : Data r) : r.good 16777 17059 853 888 312 :=
  r.join (g145_152_19_19 r d) (g152_153_18_19 r d) 16777 17059 (by decide +kernel)
theorem j6808 (r : Rules) (d : Data r) : r.good 16780 17059 829 888 389 :=
  r.join (g143_145_20_20 r d) (j6807 r d) 16780 17059 (by decide +kernel)
theorem j6809 (r : Rules) (d : Data r) : r.good 15997 17802 937 942 78 :=
  r.join (g157_158_17_18 r d) (g158_159_17_18 r d) 15997 17802 (by decide +kernel)
theorem j6810 (r : Rules) (d : Data r) : r.good 16722 17232 907 942 235 :=
  r.join (g153_157_18_18 r d) (j6809 r d) 16722 17232 (by decide +kernel)
theorem j6811 (r : Rules) (d : Data r) : r.good 16780 17059 829 942 624 :=
  r.join (j6808 r d) (j6810 r d) 16780 17059 (by decide +kernel)
theorem j6812 (r : Rules) (d : Data r) : r.good 16780 17030 733 942 1197 :=
  r.join (j6806 r d) (j6811 r d) 16780 17030 (by decide +kernel)
theorem j6813 (r : Rules) (d : Data r) : r.good 16711 17585 977 992 118 :=
  r.join (g163_165_17_17 r d) (g165_166_16_17 r d) 16711 17585 (by decide +kernel)
theorem j6814 (r : Rules) (d : Data r) : r.good 16711 17045 947 992 236 :=
  r.join (g159_163_17_17 r d) (j6813 r d) 16711 17045 (by decide +kernel)
theorem j6815 (r : Rules) (d : Data r) : r.good 16624 17662 1039 1050 80 :=
  r.join (g173_174_16_16 r d) (g174_175_15_16 r d) 16624 17662 (by decide +kernel)
theorem j6816 (r : Rules) (d : Data r) : r.good 16624 17152 1009 1050 319 :=
  r.join (g167_173_16_16 r d) (j6815 r d) 16624 17152 (by decide +kernel)
theorem j6817 (r : Rules) (d : Data r) : r.good 16624 17152 997 1050 358 :=
  r.join (g166_167_16_17 r d) (j6816 r d) 16624 17152 (by decide +kernel)
theorem j6818 (r : Rules) (d : Data r) : r.good 16711 17045 947 1050 594 :=
  r.join (j6814 r d) (j6817 r d) 16711 17045 (by decide +kernel)
theorem j6819 (r : Rules) (d : Data r) : r.good 15945 18036 1061 1064 80 :=
  r.join (g176_177_15_16 r d) (g177_178_15_16 r d) 15945 18036 (by decide +kernel)
theorem j6820 (r : Rules) (d : Data r) : r.good 16455 17103 1061 1098 241 :=
  r.join (j6819 r d) (g178_183_15_15 r d) 16455 17103 (by decide +kernel)
theorem j6821 (r : Rules) (d : Data r) : r.good 15806 17967 1123 1130 80 :=
  r.join (g186_187_14_15 r d) (g187_188_14_15 r d) 15806 17967 (by decide +kernel)
theorem j6822 (r : Rules) (d : Data r) : r.good 16755 17647 1103 1130 160 :=
  r.join (g183_186_15_15 r d) (j6821 r d) 16755 17647 (by decide +kernel)
theorem j6823 (r : Rules) (d : Data r) : r.good 16755 17103 1061 1130 401 :=
  r.join (j6820 r d) (j6822 r d) 16755 17103 (by decide +kernel)
theorem j6824 (r : Rules) (d : Data r) : r.good 16755 17103 1051 1130 441 :=
  r.join (g175_176_15_16 r d) (j6823 r d) 16755 17103 (by decide +kernel)
theorem j6825 (r : Rules) (d : Data r) : r.good 16755 17045 947 1130 1035 :=
  r.join (j6818 r d) (j6824 r d) 16755 17045 (by decide +kernel)
theorem j6826 (r : Rules) (d : Data r) : r.good 16780 17030 733 1130 2232 :=
  r.join (j6812 r d) (j6825 r d) 16780 17030 (by decide +kernel)
theorem j6827 (r : Rules) (d : Data r) : r.good 16702 17264 1151 1194 284 :=
  r.join (g188_193_14_14 r d) (g193_195_14_14 r d) 16702 17264 (by decide +kernel)
theorem j6828 (r : Rules) (d : Data r) : r.good 15769 18014 1201 1214 80 :=
  r.join (g195_196_13_14 r d) (g196_197_13_14 r d) 15769 18014 (by decide +kernel)
theorem j6829 (r : Rules) (d : Data r) : r.good 16702 17264 1151 1214 364 :=
  r.join (j6827 r d) (j6828 r d) 16702 17264 (by decide +kernel)
theorem j6830 (r : Rules) (d : Data r) : r.good 16783 17905 1279 1298 206 :=
  r.join (g205_209_13_13 r d) (g209_210_12_13 r d) 16783 17905 (by decide +kernel)
theorem j6831 (r : Rules) (d : Data r) : r.good 15636 18213 1301 1304 82 :=
  r.join (g210_211_12_13 r d) (g211_212_12_13 r d) 15636 18213 (by decide +kernel)
theorem j6832 (r : Rules) (d : Data r) : r.good 16783 17905 1279 1304 288 :=
  r.join (j6830 r d) (j6831 r d) 16783 17905 (by decide +kernel)
theorem j6833 (r : Rules) (d : Data r) : r.good 16783 17037 1217 1304 616 :=
  r.join (g197_205_13_13 r d) (j6832 r d) 16783 17037 (by decide +kernel)
theorem j6834 (r : Rules) (d : Data r) : r.good 16783 17037 1151 1304 980 :=
  r.join (j6829 r d) (j6833 r d) 16783 17037 (by decide +kernel)
theorem j6835 (r : Rules) (d : Data r) : r.good 16572 17146 1319 1382 290 :=
  r.join (g213_219_12_12 r d) (g219_220_12_12 r d) 16572 17146 (by decide +kernel)
theorem j6836 (r : Rules) (d : Data r) : r.good 15499 18186 1399 1410 82 :=
  r.join (g220_221_11_12 r d) (g221_222_11_12 r d) 15499 18186 (by decide +kernel)
theorem j6837 (r : Rules) (d : Data r) : r.good 16572 17146 1319 1410 372 :=
  r.join (j6835 r d) (j6836 r d) 16572 17146 (by decide +kernel)
theorem j6838 (r : Rules) (d : Data r) : r.good 16572 17146 1307 1410 413 :=
  r.join (g212_213_12_13 r d) (j6837 r d) 16572 17146 (by decide +kernel)
theorem j6839 (r : Rules) (d : Data r) : r.good 16753 17075 1423 1524 715 :=
  r.join (g222_239_11_11 r d) (g239_240_11_11 r d) 16753 17075 (by decide +kernel)
theorem j6840 (r : Rules) (d : Data r) : r.good 15430 18371 1531 1544 84 :=
  r.join (g240_241_10_11 r d) (g241_242_10_11 r d) 15430 18371 (by decide +kernel)
theorem j6841 (r : Rules) (d : Data r) : r.good 16210 17038 1531 1622 679 :=
  r.join (j6840 r d) (g242_256_10_10 r d) 16210 17038 (by decide +kernel)
theorem j6842 (r : Rules) (d : Data r) : r.good 16753 17038 1423 1622 1394 :=
  r.join (j6839 r d) (j6841 r d) 16753 17038 (by decide +kernel)
theorem j6843 (r : Rules) (d : Data r) : r.good 16753 17038 1307 1622 1807 :=
  r.join (j6838 r d) (j6842 r d) 16753 17038 (by decide +kernel)
theorem j6844 (r : Rules) (d : Data r) : r.good 16783 17037 1151 1622 2787 :=
  r.join (j6834 r d) (j6843 r d) 16783 17037 (by decide +kernel)
theorem j6845 (r : Rules) (d : Data r) : r.good 16783 17030 733 1622 5019 :=
  r.join (j6826 r d) (j6844 r d) 16783 17030 (by decide +kernel)
theorem j6846 (r : Rules) (d : Data r) : r.good 16783 17030 263 1622 7479 :=
  r.join (j6799 r d) (j6845 r d) 16783 17030 (by decide +kernel)
theorem j6847 (r : Rules) (d : Data r) : r.good 15273 18622 1693 1698 84 :=
  r.join (g262_263_9_10 r d) (g263_264_9_10 r d) 15273 18622 (by decide +kernel)
theorem j6848 (r : Rules) (d : Data r) : r.good 16690 18336 1667 1698 169 :=
  r.join (g260_262_10_10 r d) (j6847 r d) 16690 18336 (by decide +kernel)
theorem j6849 (r : Rules) (d : Data r) : r.good 16690 17896 1627 1698 339 :=
  r.join (g256_260_10_10 r d) (j6848 r d) 16690 17896 (by decide +kernel)
theorem j6850 (r : Rules) (d : Data r) : r.good 16690 17896 1627 1700 381 :=
  r.join (j6849 r d) (g264_265_9_10 r d) 16690 17896 (by decide +kernel)
theorem j6851 (r : Rules) (d : Data r) : r.good 16749 18469 1847 1868 129 :=
  r.join (g281_283_9_9 r d) (g283_284_8_9 r d) 16749 18469 (by decide +kernel)
theorem j6852 (r : Rules) (d : Data r) : r.good 16749 17089 1709 1868 776 :=
  r.join (g265_281_9_9 r d) (j6851 r d) 16749 17089 (by decide +kernel)
theorem j6853 (r : Rules) (d : Data r) : r.good 14984 18709 1871 1874 86 :=
  r.join (g284_285_8_9 r d) (g285_286_8_9 r d) 14984 18709 (by decide +kernel)
theorem j6854 (r : Rules) (d : Data r) : r.good 15032 18769 1877 1880 86 :=
  r.join (g286_287_8_9 r d) (g287_288_8_9 r d) 15032 18769 (by decide +kernel)
theorem j6855 (r : Rules) (d : Data r) : r.good 15032 18709 1871 1880 172 :=
  r.join (j6853 r d) (j6854 r d) 15032 18709 (by decide +kernel)
theorem j6856 (r : Rules) (d : Data r) : r.good 16749 17089 1709 1880 948 :=
  r.join (j6852 r d) (j6855 r d) 16749 17089 (by decide +kernel)
theorem j6857 (r : Rules) (d : Data r) : r.good 16749 17089 1627 1880 1329 :=
  r.join (j6850 r d) (j6856 r d) 16749 17089 (by decide +kernel)
theorem j6858 (r : Rules) (d : Data r) : r.good 16024 17108 1889 2004 655 :=
  r.join (g288_289_8_9 r d) (g289_303_8_8 r d) 16024 17108 (by decide +kernel)
theorem j6859 (r : Rules) (d : Data r) : r.good 16712 18620 2069 2090 220 :=
  r.join (g310_314_8_8 r d) (g314_315_8_8 r d) 16712 18620 (by decide +kernel)
theorem j6860 (r : Rules) (d : Data r) : r.good 16712 18098 2011 2090 527 :=
  r.join (g303_310_8_8 r d) (j6859 r d) 16712 18098 (by decide +kernel)
theorem j6861 (r : Rules) (d : Data r) : r.good 14791 18998 2111 2114 88 :=
  r.join (g316_317_7_8 r d) (g317_318_7_8 r d) 14791 18998 (by decide +kernel)
theorem j6862 (r : Rules) (d : Data r) : r.good 14791 18890 2099 2114 132 :=
  r.join (g315_316_7_8 r d) (j6861 r d) 14791 18890 (by decide +kernel)
theorem j6863 (r : Rules) (d : Data r) : r.good 16712 18098 2011 2114 659 :=
  r.join (j6860 r d) (j6862 r d) 16712 18098 (by decide +kernel)
theorem j6864 (r : Rules) (d : Data r) : r.good 16712 17108 1889 2114 1314 :=
  r.join (j6858 r d) (j6863 r d) 16712 17108 (by decide +kernel)
theorem j6865 (r : Rules) (d : Data r) : r.good 16749 17089 1627 2114 2643 :=
  r.join (j6857 r d) (j6864 r d) 16749 17089 (by decide +kernel)
theorem j6866 (r : Rules) (d : Data r) : r.good 16751 18663 2333 2394 537 :=
  r.join (g343_354_7_7 r d) (g354_355_7_7 r d) 16751 18663 (by decide +kernel)
theorem j6867 (r : Rules) (d : Data r) : r.good 16751 17031 2129 2394 1648 :=
  r.join (g318_343_7_7 r d) (j6866 r d) 16751 17031 (by decide +kernel)
theorem j6868 (r : Rules) (d : Data r) : r.good 14502 19287 2411 2418 88 :=
  r.join (g356_357_6_7 r d) (g357_358_6_7 r d) 14502 19287 (by decide +kernel)
theorem j6869 (r : Rules) (d : Data r) : r.good 14538 19287 2411 2424 132 :=
  r.join (j6868 r d) (g358_359_6_7 r d) 14538 19287 (by decide +kernel)
theorem j6870 (r : Rules) (d : Data r) : r.good 14538 19191 2399 2424 176 :=
  r.join (g355_356_6_7 r d) (j6869 r d) 14538 19191 (by decide +kernel)
theorem j6871 (r : Rules) (d : Data r) : r.good 16751 17031 2129 2424 1824 :=
  r.join (j6867 r d) (j6870 r d) 16751 17031 (by decide +kernel)
theorem j6872 (r : Rules) (d : Data r) : r.good 16751 17031 1627 2424 4467 :=
  r.join (j6865 r d) (j6871 r d) 16751 17031 (by decide +kernel)
theorem j6873 (r : Rules) (d : Data r) : r.good 16782 17058 2437 2798 2134 :=
  r.join (g359_398_6_6 r d) (g398_406_6_6 r d) 16782 17058 (by decide +kernel)
theorem j6874 (r : Rules) (d : Data r) : r.good 14015 19606 2801 2804 90 :=
  r.join (g406_407_5_6 r d) (g407_408_5_6 r d) 14015 19606 (by decide +kernel)
theorem j6875 (r : Rules) (d : Data r) : r.good 16782 17058 2437 2804 2224 :=
  r.join (j6873 r d) (j6874 r d) 16782 17058 (by decide +kernel)
theorem j6876 (r : Rules) (d : Data r) : r.good 14165 19732 2819 2834 90 :=
  r.join (g408_409_5_6 r d) (g409_410_5_6 r d) 14165 19732 (by decide +kernel)
theorem j6877 (r : Rules) (d : Data r) : r.good 14185 19732 2819 2838 135 :=
  r.join (j6876 r d) (g410_411_5_6 r d) 14185 19732 (by decide +kernel)
theorem j6878 (r : Rules) (d : Data r) : r.good 16495 17057 2819 3300 2497 :=
  r.join (j6877 r d) (g411_462_5_5 r d) 16495 17057 (by decide +kernel)
theorem j6879 (r : Rules) (d : Data r) : r.good 16782 17057 2437 3300 4721 :=
  r.join (j6875 r d) (j6878 r d) 16782 17057 (by decide +kernel)
theorem j6880 (r : Rules) (d : Data r) : r.good 16735 19805 3301 3348 420 :=
  r.join (g462_469_5_5 r d) (g469_471_5_5 r d) 16735 19805 (by decide +kernel)
theorem j6881 (r : Rules) (d : Data r) : r.good 13444 20153 3359 3362 92 :=
  r.join (g471_472_4_5 r d) (g472_473_4_5 r d) 13444 20153 (by decide +kernel)
theorem j6882 (r : Rules) (d : Data r) : r.good 16735 19805 3301 3362 512 :=
  r.join (j6880 r d) (j6881 r d) 16735 19805 (by decide +kernel)
theorem j6883 (r : Rules) (d : Data r) : r.good 13556 20237 3373 3390 92 :=
  r.join (g474_475_4_5 r d) (g475_476_4_5 r d) 13556 20237 (by decide +kernel)
theorem j6884 (r : Rules) (d : Data r) : r.good 13556 20225 3371 3390 138 :=
  r.join (g473_474_4_5 r d) (j6883 r d) 13556 20225 (by decide +kernel)
theorem j6885 (r : Rules) (d : Data r) : r.good 13564 20225 3371 3392 184 :=
  r.join (j6884 r d) (g476_477_4_5 r d) 13564 20225 (by decide +kernel)
theorem j6886 (r : Rules) (d : Data r) : r.good 16735 19805 3301 3392 696 :=
  r.join (j6882 r d) (j6885 r d) 16735 19805 (by decide +kernel)
theorem j6887 (r : Rules) (d : Data r) : r.good 16735 17034 3301 3674 2346 :=
  r.join (j6886 r d) (g477_512_4_4 r d) 16735 17034 (by decide +kernel)
theorem j6888 (r : Rules) (d : Data r) : r.good 16782 17034 2437 3674 7067 :=
  r.join (j6879 r d) (j6887 r d) 16782 17034 (by decide +kernel)
theorem j6889 (r : Rules) (d : Data r) : r.good 16782 17031 1627 3674 11534 :=
  r.join (j6872 r d) (j6888 r d) 16782 17031 (by decide +kernel)
theorem j6890 (r : Rules) (d : Data r) : r.good 16783 17030 263 3674 19013 :=
  r.join (j6846 r d) (j6889 r d) 16783 17030 (by decide +kernel)
theorem j6891 (r : Rules) (d : Data r) : r.good 16708 19654 3931 4178 1390 :=
  r.join (g544_572_4_4 r d) (g572_573_4_4 r d) 16708 19654 (by decide +kernel)
theorem j6892 (r : Rules) (d : Data r) : r.good 12651 21054 4211 4218 96 :=
  r.join (g574_575_3_4 r d) (g575_576_3_4 r d) 12651 21054 (by decide +kernel)
theorem j6893 (r : Rules) (d : Data r) : r.good 12651 21004 4201 4218 144 :=
  r.join (g573_574_3_4 r d) (j6892 r d) 12651 21004 (by decide +kernel)
theorem j6894 (r : Rules) (d : Data r) : r.good 16708 19654 3931 4218 1534 :=
  r.join (j6891 r d) (j6893 r d) 16708 19654 (by decide +kernel)
theorem j6895 (r : Rules) (d : Data r) : r.good 16708 18384 3677 4218 3056 :=
  r.join (g512_544_4_4 r d) (j6894 r d) 16708 18384 (by decide +kernel)
theorem j6896 (r : Rules) (d : Data r) : r.good 12687 21094 4219 4230 96 :=
  r.join (g576_577_3_4 r d) (g577_578_3_4 r d) 12687 21094 (by decide +kernel)
theorem j6897 (r : Rules) (d : Data r) : r.good 12723 21154 4231 4242 96 :=
  r.join (g578_579_3_4 r d) (g579_580_3_4 r d) 12723 21154 (by decide +kernel)
theorem j6898 (r : Rules) (d : Data r) : r.good 12723 21094 4219 4242 192 :=
  r.join (j6896 r d) (j6897 r d) 12723 21094 (by decide +kernel)
theorem j6899 (r : Rules) (d : Data r) : r.good 12759 21214 4243 4254 96 :=
  r.join (g580_581_3_4 r d) (g581_582_3_4 r d) 12759 21214 (by decide +kernel)
theorem j6900 (r : Rules) (d : Data r) : r.good 12759 21094 4219 4254 288 :=
  r.join (j6898 r d) (j6899 r d) 12759 21094 (by decide +kernel)
theorem j6901 (r : Rules) (d : Data r) : r.good 16708 18384 3677 4254 3344 :=
  r.join (j6895 r d) (j6900 r d) 16708 18384 (by decide +kernel)
theorem j6902 (r : Rules) (d : Data r) : r.good 16707 20235 5059 5570 2920 :=
  r.join (g675_722_3_3 r d) (g722_734_3_3 r d) 16707 20235 (by decide +kernel)
theorem j6903 (r : Rules) (d : Data r) : r.good 16707 17035 4259 5570 7453 :=
  r.join (g582_675_3_3 r d) (j6902 r d) 16707 17035 (by decide +kernel)
theorem j6904 (r : Rules) (d : Data r) : r.good 16773 22291 5573 5624 198 :=
  r.join (g734_737_3_3 r d) (g737_738_2_3 r d) 16773 22291 (by decide +kernel)
theorem j6905 (r : Rules) (d : Data r) : r.good 11282 22555 5639 5642 98 :=
  r.join (g738_739_2_3 r d) (g739_740_2_3 r d) 11282 22555 (by decide +kernel)
theorem j6906 (r : Rules) (d : Data r) : r.good 16773 22291 5573 5642 296 :=
  r.join (j6904 r d) (j6905 r d) 16773 22291 (by decide +kernel)
theorem j6907 (r : Rules) (d : Data r) : r.good 16773 17035 4259 5642 7749 :=
  r.join (j6903 r d) (j6906 r d) 16773 17035 (by decide +kernel)
theorem j6908 (r : Rules) (d : Data r) : r.good 11302 22587 5647 5652 98 :=
  r.join (g740_741_2_3 r d) (g741_742_2_3 r d) 11302 22587 (by decide +kernel)
theorem j6909 (r : Rules) (d : Data r) : r.good 11314 22611 5653 5658 98 :=
  r.join (g742_743_2_3 r d) (g743_744_2_3 r d) 11314 22611 (by decide +kernel)
theorem j6910 (r : Rules) (d : Data r) : r.good 11314 22587 5647 5658 196 :=
  r.join (j6908 r d) (j6909 r d) 11314 22587 (by decide +kernel)
theorem j6911 (r : Rules) (d : Data r) : r.good 11338 22635 5659 5670 98 :=
  r.join (g744_745_2_3 r d) (g745_746_2_3 r d) 11338 22635 (by decide +kernel)
theorem j6912 (r : Rules) (d : Data r) : r.good 11338 22587 5647 5670 294 :=
  r.join (j6910 r d) (j6911 r d) 11338 22587 (by decide +kernel)
theorem j6913 (r : Rules) (d : Data r) : r.good 11702 17048 5647 5852 1393 :=
  r.join (j6912 r d) (g746_768_2_2 r d) 11702 17048 (by decide +kernel)
theorem j6914 (r : Rules) (d : Data r) : r.good 16773 17035 4259 5852 9142 :=
  r.join (j6907 r d) (j6913 r d) 16773 17035 (by decide +kernel)
theorem j6915 (r : Rules) (d : Data r) : r.good 16773 17035 3677 5852 12486 :=
  r.join (j6901 r d) (j6914 r d) 16773 17035 (by decide +kernel)
theorem j6916 (r : Rules) (d : Data r) : r.good 16773 17035 3677 8168 25559 :=
  r.join (j6915 r d) (g768_1024_2_2 r d) 16773 17035 (by decide +kernel)
theorem j6917 (r : Rules) (d : Data r) : r.good 16783 17030 263 8168 44572 :=
  r.join (j6890 r d) (j6916 r d) 16783 17030 (by decide +kernel)
theorem j6918 (r : Rules) (d : Data r) : r.good 8423 25256 8419 8424 104 :=
  r.join (g1050_1051_1_2 r d) (g1051_1052_1_2 r d) 8423 25256 (by decide +kernel)
theorem j6919 (r : Rules) (d : Data r) : r.good 16778 25160 8387 8424 208 :=
  r.join (g1048_1050_2_2 r d) (j6918 r d) 16778 25160 (by decide +kernel)
theorem j6920 (r : Rules) (d : Data r) : r.good 8431 25286 8429 8432 104 :=
  r.join (g1052_1053_1_2 r d) (g1053_1054_1_2 r d) 8431 25286 (by decide +kernel)
theorem j6921 (r : Rules) (d : Data r) : r.good 8447 25328 8443 8448 104 :=
  r.join (g1054_1055_1_2 r d) (g1055_1056_1_2 r d) 8447 25328 (by decide +kernel)
theorem j6922 (r : Rules) (d : Data r) : r.good 8447 25286 8429 8448 208 :=
  r.join (j6920 r d) (j6921 r d) 8447 25286 (by decide +kernel)
theorem j6923 (r : Rules) (d : Data r) : r.good 16778 25160 8387 8448 416 :=
  r.join (j6919 r d) (j6922 r d) 16778 25160 (by decide +kernel)
theorem j6924 (r : Rules) (d : Data r) : r.good 16778 24890 8297 8448 832 :=
  r.join (g1040_1048_2_2 r d) (j6923 r d) 16778 24890 (by decide +kernel)
theorem j6925 (r : Rules) (d : Data r) : r.good 16778 24512 8171 8448 1664 :=
  r.join (g1024_1040_2_2 r d) (j6924 r d) 16778 24512 (by decide +kernel)
theorem j6926 (r : Rules) (d : Data r) : r.good 8467 25382 8461 8468 104 :=
  r.join (g1056_1057_1_2 r d) (g1057_1058_1_2 r d) 8467 25382 (by decide +kernel)
theorem j6927 (r : Rules) (d : Data r) : r.good 8501 25382 8461 8502 156 :=
  r.join (j6926 r d) (g1058_1059_1_2 r d) 8501 25382 (by decide +kernel)
theorem j6928 (r : Rules) (d : Data r) : r.good 16778 24512 8171 8502 1820 :=
  r.join (j6925 r d) (j6927 r d) 16778 24512 (by decide +kernel)
theorem j6929 (r : Rules) (d : Data r) : r.good 16778 17025 8171 10464 13494 :=
  r.join (j6928 r d) (g1059_1280_1_1 r d) 16778 17025 (by decide +kernel)
theorem j6930 (r : Rules) (d : Data r) : r.good 16778 17025 8171 12912 27331 :=
  r.join (j6929 r d) (g1280_1536_1_1 r d) 16778 17025 (by decide +kernel)
theorem j6931 (r : Rules) (d : Data r) : r.good 16763 25833 12917 16764 22218 :=
  r.join (g1536_1792_1_1 r d) (g1792_1937_1_1 r d) 16763 25833 (by decide +kernel)
theorem j6932 (r : Rules) (d : Data r) : r.good 16778 17025 8171 16764 49549 :=
  r.join (j6930 r d) (j6931 r d) 16778 17025 (by decide +kernel)
theorem j6933 (r : Rules) (d : Data r) : r.good 16783 17025 263 16764 94121 :=
  r.join (j6917 r d) (j6932 r d) 16783 17025 (by decide +kernel)
theorem block163 (r : Rules) (d : Data r) : r.cover 16783 17025 :=
  r.finish (j6933 r d) 16783 17025 47 (by decide +kernel)
theorem j6934 (r : Rules) (d : Data r) : r.good 16897 17343 271 278 64 :=
  r.join (g56_57_62_63 r d) (g57_58_61_62 r d) 16897 17343 (by decide +kernel)
theorem j6935 (r : Rules) (d : Data r) : r.good 16980 17343 271 284 129 :=
  r.join (j6934 r d) (g58_60_60_61 r d) 16980 17343 (by decide +kernel)
theorem j6936 (r : Rules) (d : Data r) : r.good 16994 17286 293 308 65 :=
  r.join (g60_61_58_58 r d) (g61_62_55_56 r d) 16994 17286 (by decide +kernel)
theorem j6937 (r : Rules) (d : Data r) : r.good 16994 17286 293 314 131 :=
  r.join (j6936 r d) (g62_64_54_55 r d) 16994 17286 (by decide +kernel)
theorem j6938 (r : Rules) (d : Data r) : r.good 16994 17286 271 314 260 :=
  r.join (j6935 r d) (j6937 r d) 16994 17286 (by decide +kernel)
theorem j6939 (r : Rules) (d : Data r) : r.good 16994 17286 269 314 292 :=
  r.join (g55_56_63_64 r d) (j6938 r d) 16994 17286 (by decide +kernel)
theorem j6940 (r : Rules) (d : Data r) : r.good 16881 17434 317 332 66 :=
  r.join (g64_65_53_54 r d) (g65_66_51_52 r d) 16881 17434 (by decide +kernel)
theorem j6941 (r : Rules) (d : Data r) : r.good 16881 17434 317 338 99 :=
  r.join (j6940 r d) (g66_67_50_51 r d) 16881 17434 (by decide +kernel)
theorem j6942 (r : Rules) (d : Data r) : r.good 16882 17590 359 368 67 :=
  r.join (g70_71_47_48 r d) (g71_72_46_47 r d) 16882 17590 (by decide +kernel)
theorem j6943 (r : Rules) (d : Data r) : r.good 16944 17349 347 368 168 :=
  r.join (g67_70_48_49 r d) (j6942 r d) 16944 17349 (by decide +kernel)
theorem j6944 (r : Rules) (d : Data r) : r.good 16944 17349 317 368 267 :=
  r.join (j6941 r d) (j6943 r d) 16944 17349 (by decide +kernel)
theorem j6945 (r : Rules) (d : Data r) : r.good 16852 17433 379 390 0 :=
  r.join (g73_75_44_45 r d) (g75_76_43_44 r d) 16852 17433 (by decide +kernel)
theorem j6946 (r : Rules) (d : Data r) : r.good 16852 17433 373 390 34 :=
  r.join (g72_73_45_46 r d) (j6945 r d) 16852 17433 (by decide +kernel)
theorem j6947 (r : Rules) (d : Data r) : r.good 16842 17467 397 410 68 :=
  r.join (g76_78_42_43 r d) (g78_79_41_42 r d) 16842 17467 (by decide +kernel)
theorem j6948 (r : Rules) (d : Data r) : r.good 16852 17433 373 410 102 :=
  r.join (j6946 r d) (j6947 r d) 16852 17433 (by decide +kernel)
theorem j6949 (r : Rules) (d : Data r) : r.good 16944 17349 317 410 369 :=
  r.join (j6944 r d) (j6948 r d) 16944 17349 (by decide +kernel)
theorem j6950 (r : Rules) (d : Data r) : r.good 16887 17597 419 434 139 :=
  r.join (g79_81_40_41 r d) (g81_83_39_40 r d) 16887 17597 (by decide +kernel)
theorem j6951 (r : Rules) (d : Data r) : r.good 16909 17510 439 458 105 :=
  r.join (g83_85_38_39 r d) (g85_87_37_38 r d) 16909 17510 (by decide +kernel)
theorem j6952 (r : Rules) (d : Data r) : r.good 16909 17510 419 458 244 :=
  r.join (j6950 r d) (j6951 r d) 16909 17510 (by decide +kernel)
theorem j6953 (r : Rules) (d : Data r) : r.good 16812 17517 461 480 141 :=
  r.join (g87_90_36_37 r d) (g90_91_35_36 r d) 16812 17517 (by decide +kernel)
theorem j6954 (r : Rules) (d : Data r) : r.good 16966 17531 487 510 178 :=
  r.join (g91_94_34_35 r d) (g94_96_33_34 r d) 16966 17531 (by decide +kernel)
theorem j6955 (r : Rules) (d : Data r) : r.good 16966 17517 461 510 319 :=
  r.join (j6953 r d) (j6954 r d) 16966 17517 (by decide +kernel)
theorem j6956 (r : Rules) (d : Data r) : r.good 16966 17510 419 510 563 :=
  r.join (j6952 r d) (j6955 r d) 16966 17510 (by decide +kernel)
theorem j6957 (r : Rules) (d : Data r) : r.good 16966 17349 317 510 932 :=
  r.join (j6949 r d) (j6956 r d) 16966 17349 (by decide +kernel)
theorem j6958 (r : Rules) (d : Data r) : r.good 16736 17311 521 558 181 :=
  r.join (g96_98_32_33 r d) (g98_101_30_31 r d) 16736 17311 (by decide +kernel)
theorem j6959 (r : Rules) (d : Data r) : r.good 16828 17602 593 618 221 :=
  r.join (g106_109_28_29 r d) (g109_112_27_28 r d) 16828 17602 (by decide +kernel)
theorem j6960 (r : Rules) (d : Data r) : r.good 17023 17452 563 618 404 :=
  r.join (g101_106_29_30 r d) (j6959 r d) 17023 17452 (by decide +kernel)
theorem j6961 (r : Rules) (d : Data r) : r.good 17023 17311 521 618 585 :=
  r.join (j6958 r d) (j6960 r d) 17023 17311 (by decide +kernel)
theorem j6962 (r : Rules) (d : Data r) : r.good 16925 17630 653 702 300 :=
  r.join (g117_122_25_26 r d) (g122_125_24_25 r d) 16925 17630 (by decide +kernel)
theorem j6963 (r : Rules) (d : Data r) : r.good 16925 17331 619 702 486 :=
  r.join (g112_117_26_27 r d) (j6962 r d) 16925 17331 (by decide +kernel)
theorem j6964 (r : Rules) (d : Data r) : r.good 17023 17311 521 702 1071 :=
  r.join (j6961 r d) (j6963 r d) 17023 17311 (by decide +kernel)
theorem j6965 (r : Rules) (d : Data r) : r.good 17023 17311 317 702 2003 :=
  r.join (j6957 r d) (j6964 r d) 17023 17311 (by decide +kernel)
theorem j6966 (r : Rules) (d : Data r) : r.good 17023 17286 269 702 2295 :=
  r.join (j6939 r d) (j6965 r d) 17023 17286 (by decide +kernel)
theorem j6967 (r : Rules) (d : Data r) : r.good 16742 17686 743 798 305 :=
  r.join (g130_134_22_23 r d) (g134_138_21_22 r d) 16742 17686 (by decide +kernel)
theorem j6968 (r : Rules) (d : Data r) : r.good 16997 17686 709 798 495 :=
  r.join (g125_130_23_24 r d) (j6967 r d) 16997 17686 (by decide +kernel)
theorem j6969 (r : Rules) (d : Data r) : r.good 16722 17366 827 930 585 :=
  r.join (g142_150_19_20 r d) (g150_157_18_19 r d) 16722 17366 (by decide +kernel)
theorem j6970 (r : Rules) (d : Data r) : r.good 16722 17366 809 930 739 :=
  r.join (g138_142_20_21 r d) (j6969 r d) 16722 17366 (by decide +kernel)
theorem j6971 (r : Rules) (d : Data r) : r.good 16722 17366 809 978 976 :=
  r.join (j6970 r d) (g157_164_17_18 r d) 16722 17366 (by decide +kernel)
theorem j6972 (r : Rules) (d : Data r) : r.good 16997 17366 709 978 1471 :=
  r.join (j6968 r d) (j6971 r d) 16997 17366 (by decide +kernel)
theorem j6973 (r : Rules) (d : Data r) : r.good 16816 17693 983 1118 801 :=
  r.join (g164_176_16_17 r d) (g176_186_15_16 r d) 16816 17693 (by decide +kernel)
theorem j6974 (r : Rules) (d : Data r) : r.good 16913 17967 1123 1302 1024 :=
  r.join (g186_195_14_15 r d) (g195_211_13_14 r d) 16913 17967 (by decide +kernel)
theorem j6975 (r : Rules) (d : Data r) : r.good 16423 17770 1367 1622 1603 :=
  r.join (g217_237_11_12 r d) (g237_256_10_11 r d) 16423 17770 (by decide +kernel)
theorem j6976 (r : Rules) (d : Data r) : r.good 16423 17770 1303 1622 1851 :=
  r.join (g211_217_12_13 r d) (j6975 r d) 16423 17770 (by decide +kernel)
theorem j6977 (r : Rules) (d : Data r) : r.good 16913 17770 1123 1622 2875 :=
  r.join (j6974 r d) (j6976 r d) 16913 17770 (by decide +kernel)
theorem j6978 (r : Rules) (d : Data r) : r.good 16913 17693 983 1622 3676 :=
  r.join (j6973 r d) (j6977 r d) 16913 17693 (by decide +kernel)
theorem j6979 (r : Rules) (d : Data r) : r.good 16997 17366 709 1622 5147 :=
  r.join (j6972 r d) (j6978 r d) 16997 17366 (by decide +kernel)
theorem j6980 (r : Rules) (d : Data r) : r.good 17023 17286 269 1622 7442 :=
  r.join (j6966 r d) (j6979 r d) 17023 17286 (by decide +kernel)
theorem j6981 (r : Rules) (d : Data r) : r.good 16911 17896 1627 2100 2520 :=
  r.join (g256_288_9_10 r d) (g288_316_8_9 r d) 16911 17896 (by decide +kernel)
theorem j6982 (r : Rules) (d : Data r) : r.good 16079 18471 2111 2660 3048 :=
  r.join (g316_341_7_8 r d) (g341_384_6_7 r d) 16079 18471 (by decide +kernel)
theorem j6983 (r : Rules) (d : Data r) : r.good 16911 17896 1627 2660 5568 :=
  r.join (j6981 r d) (j6982 r d) 16911 17896 (by decide +kernel)
theorem j6984 (r : Rules) (d : Data r) : r.good 15845 18640 2663 3674 5948 :=
  r.join (g384_448_5_6 r d) (g448_512_4_5 r d) 15845 18640 (by decide +kernel)
theorem j6985 (r : Rules) (d : Data r) : r.good 16911 17896 1627 3674 11516 :=
  r.join (j6983 r d) (j6984 r d) 16911 17896 (by decide +kernel)
theorem j6986 (r : Rules) (d : Data r) : r.good 17023 17286 269 3674 18958 :=
  r.join (j6980 r d) (j6985 r d) 17023 17286 (by decide +kernel)
theorem j6987 (r : Rules) (d : Data r) : r.good 17023 17286 269 8168 44528 :=
  r.join (j6986 r d) (j6735 r d) 17023 17286 (by decide +kernel)
theorem j6988 (r : Rules) (d : Data r) : r.good 17021 25833 12917 17022 23566 :=
  r.join (g1536_1792_1_1 r d) (g1792_1961_1_1 r d) 17021 25833 (by decide +kernel)
theorem j6989 (r : Rules) (d : Data r) : r.good 17021 20953 8171 17022 50900 :=
  r.join (j6687 r d) (j6988 r d) 17021 20953 (by decide +kernel)
theorem j6990 (r : Rules) (d : Data r) : r.good 17023 17286 269 17022 95428 :=
  r.join (j6987 r d) (j6989 r d) 17023 17286 (by decide +kernel)
theorem block164 (r : Rules) (d : Data r) : r.cover 17026 17269 :=
  r.finish (j6990 r d) 17026 17269 47 (by decide +kernel)
theorem j6991 (r : Rules) (d : Data r) : r.good 17174 17614 271 278 32 :=
  r.join (g56_57_63_64 r d) (g57_58_62_63 r d) 17174 17614 (by decide +kernel)
theorem j6992 (r : Rules) (d : Data r) : r.good 17263 17545 281 284 64 :=
  r.join (g58_59_61_62 r d) (g59_60_61_61 r d) 17263 17545 (by decide +kernel)
theorem j6993 (r : Rules) (d : Data r) : r.good 17263 17545 271 284 96 :=
  r.join (j6991 r d) (j6992 r d) 17263 17545 (by decide +kernel)
theorem j6994 (r : Rules) (d : Data r) : r.good 17192 17579 293 308 65 :=
  r.join (g60_61_58_59 r d) (g61_62_56_57 r d) 17192 17579 (by decide +kernel)
theorem j6995 (r : Rules) (d : Data r) : r.good 17215 17527 311 314 66 :=
  r.join (g62_63_55_56 r d) (g63_64_55_55 r d) 17215 17527 (by decide +kernel)
theorem j6996 (r : Rules) (d : Data r) : r.good 17215 17527 293 314 131 :=
  r.join (j6994 r d) (j6995 r d) 17215 17527 (by decide +kernel)
theorem j6997 (r : Rules) (d : Data r) : r.good 17263 17527 271 314 227 :=
  r.join (j6993 r d) (j6996 r d) 17263 17527 (by decide +kernel)
theorem j6998 (r : Rules) (d : Data r) : r.good 17212 17542 317 332 66 :=
  r.join (g64_65_54_55 r d) (g65_66_52_52 r d) 17212 17542 (by decide +kernel)
theorem j6999 (r : Rules) (d : Data r) : r.good 17187 17523 337 348 66 :=
  r.join (g66_67_51_51 r d) (g67_68_49_50 r d) 17187 17523 (by decide +kernel)
theorem j7000 (r : Rules) (d : Data r) : r.good 17212 17523 317 348 132 :=
  r.join (j6998 r d) (j6999 r d) 17212 17523 (by decide +kernel)
theorem j7001 (r : Rules) (d : Data r) : r.good 17101 17649 349 354 66 :=
  r.join (g68_69_49_50 r d) (g69_70_48_49 r d) 17101 17649 (by decide +kernel)
theorem j7002 (r : Rules) (d : Data r) : r.good 17249 17590 359 368 67 :=
  r.join (g70_71_48_48 r d) (g71_72_47_47 r d) 17249 17590 (by decide +kernel)
theorem j7003 (r : Rules) (d : Data r) : r.good 17249 17590 349 368 133 :=
  r.join (j7001 r d) (j7002 r d) 17249 17590 (by decide +kernel)
theorem j7004 (r : Rules) (d : Data r) : r.good 17249 17523 317 368 265 :=
  r.join (j7000 r d) (j7003 r d) 17249 17523 (by decide +kernel)
theorem j7005 (r : Rules) (d : Data r) : r.good 17158 17530 373 380 34 :=
  r.join (g72_73_46_46 r d) (g73_74_45_46 r d) 17158 17530 (by decide +kernel)
theorem j7006 (r : Rules) (d : Data r) : r.good 17235 17617 383 390 0 :=
  r.join (g74_75_45_45 r d) (g75_76_44_45 r d) 17235 17617 (by decide +kernel)
theorem j7007 (r : Rules) (d : Data r) : r.good 17235 17530 373 390 34 :=
  r.join (j7005 r d) (j7006 r d) 17235 17530 (by decide +kernel)
theorem j7008 (r : Rules) (d : Data r) : r.good 17243 17643 397 402 34 :=
  r.join (g76_77_43_44 r d) (g77_78_43_43 r d) 17243 17643 (by decide +kernel)
theorem j7009 (r : Rules) (d : Data r) : r.good 17243 17586 397 410 68 :=
  r.join (j7008 r d) (g78_79_42_42 r d) 17243 17586 (by decide +kernel)
theorem j7010 (r : Rules) (d : Data r) : r.good 17243 17530 373 410 102 :=
  r.join (j7007 r d) (j7009 r d) 17243 17530 (by decide +kernel)
theorem j7011 (r : Rules) (d : Data r) : r.good 17249 17523 317 410 367 :=
  r.join (j7004 r d) (j7010 r d) 17249 17523 (by decide +kernel)
theorem j7012 (r : Rules) (d : Data r) : r.good 17240 17670 431 434 70 :=
  r.join (g81_82_40_40 r d) (g82_83_39_40 r d) 17240 17670 (by decide +kernel)
theorem j7013 (r : Rules) (d : Data r) : r.good 17261 17597 419 434 139 :=
  r.join (g79_81_41_41 r d) (j7012 r d) 17261 17597 (by decide +kernel)
theorem j7014 (r : Rules) (d : Data r) : r.good 17062 17719 443 450 70 :=
  r.join (g84_85_38_39 r d) (g85_86_38_39 r d) 17062 17719 (by decide +kernel)
theorem j7015 (r : Rules) (d : Data r) : r.good 17062 17719 443 458 70 :=
  r.join (j7014 r d) (g86_87_37_38 r d) 17062 17719 (by decide +kernel)
theorem j7016 (r : Rules) (d : Data r) : r.good 17121 17559 439 458 105 :=
  r.join (g83_84_39_39 r d) (j7015 r d) 17121 17559 (by decide +kernel)
theorem j7017 (r : Rules) (d : Data r) : r.good 17261 17559 419 458 244 :=
  r.join (j7013 r d) (j7016 r d) 17261 17559 (by decide +kernel)
theorem j7018 (r : Rules) (d : Data r) : r.good 17244 17722 467 480 70 :=
  r.join (g89_90_36_37 r d) (g90_91_36_36 r d) 17244 17722 (by decide +kernel)
theorem j7019 (r : Rules) (d : Data r) : r.good 17244 17517 461 480 140 :=
  r.join (g87_89_37_37 r d) (j7018 r d) 17244 17517 (by decide +kernel)
theorem j7020 (r : Rules) (d : Data r) : r.good 17185 17531 487 500 106 :=
  r.join (g91_93_35_35 r d) (g93_94_34_35 r d) 17185 17531 (by decide +kernel)
theorem j7021 (r : Rules) (d : Data r) : r.good 17102 17604 503 510 70 :=
  r.join (g94_95_34_34 r d) (g95_96_33_34 r d) 17102 17604 (by decide +kernel)
theorem j7022 (r : Rules) (d : Data r) : r.good 17185 17531 487 510 176 :=
  r.join (j7020 r d) (j7021 r d) 17185 17531 (by decide +kernel)
theorem j7023 (r : Rules) (d : Data r) : r.good 17244 17517 461 510 316 :=
  r.join (j7019 r d) (j7022 r d) 17244 17517 (by decide +kernel)
theorem j7024 (r : Rules) (d : Data r) : r.good 17261 17517 419 510 560 :=
  r.join (j7017 r d) (j7023 r d) 17261 17517 (by decide +kernel)
theorem j7025 (r : Rules) (d : Data r) : r.good 17261 17517 317 510 927 :=
  r.join (j7011 r d) (j7024 r d) 17261 17517 (by decide +kernel)
theorem j7026 (r : Rules) (d : Data r) : r.good 16957 17852 541 548 72 :=
  r.join (g98_99_31_32 r d) (g99_100_31_32 r d) 16957 17852 (by decide +kernel)
theorem j7027 (r : Rules) (d : Data r) : r.good 17259 17713 521 548 144 :=
  r.join (g96_98_33_33 r d) (j7026 r d) 17259 17713 (by decide +kernel)
theorem j7028 (r : Rules) (d : Data r) : r.good 17267 17823 557 564 72 :=
  r.join (g100_101_31_31 r d) (g101_102_30_31 r d) 17267 17823 (by decide +kernel)
theorem j7029 (r : Rules) (d : Data r) : r.good 17267 17638 557 572 145 :=
  r.join (j7028 r d) (g102_104_30_30 r d) 17267 17638 (by decide +kernel)
theorem j7030 (r : Rules) (d : Data r) : r.good 17267 17638 521 572 289 :=
  r.join (j7027 r d) (j7029 r d) 17267 17638 (by decide +kernel)
theorem j7031 (r : Rules) (d : Data r) : r.good 17197 17609 587 600 109 :=
  r.join (g105_107_29_29 r d) (g107_108_28_29 r d) 17197 17609 (by decide +kernel)
theorem j7032 (r : Rules) (d : Data r) : r.good 17197 17609 577 600 145 :=
  r.join (g104_105_29_30 r d) (j7031 r d) 17197 17609 (by decide +kernel)
theorem j7033 (r : Rules) (d : Data r) : r.good 17164 17602 607 618 111 :=
  r.join (g109_111_28_28 r d) (g111_112_27_28 r d) 17164 17602 (by decide +kernel)
theorem j7034 (r : Rules) (d : Data r) : r.good 17164 17602 601 618 147 :=
  r.join (g108_109_28_29 r d) (j7033 r d) 17164 17602 (by decide +kernel)
theorem j7035 (r : Rules) (d : Data r) : r.good 17197 17602 577 618 292 :=
  r.join (j7032 r d) (j7034 r d) 17197 17602 (by decide +kernel)
end PiIntegral.Bulk

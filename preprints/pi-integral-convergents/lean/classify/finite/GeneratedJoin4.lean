module

public import classify.finite.GeneratedJoin3

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j2345 (r : Rules) (d : Data r) : r.good 7450 7505 139 150 56 :=
  r.join (g32_33_53_53 r d) (g33_34_50_50 r d) 7450 7505 (by decide +kernel)
theorem j2346 (r : Rules) (d : Data r) : r.good 7450 7505 139 158 113 :=
  r.join (j2345 r d) (j2295 r d) 7450 7505 (by decide +kernel)
theorem j2347 (r : Rules) (d : Data r) : r.good 7450 7497 139 174 142 :=
  r.join (j2346 r d) (j2297 r d) 7450 7497 (by decide +kernel)
theorem j2348 (r : Rules) (d : Data r) : r.good 7449 7526 191 194 60 :=
  r.join (g41_42_39_39 r d) (g42_43_38_38 r d) 7449 7526 (by decide +kernel)
theorem j2349 (r : Rules) (d : Data r) : r.good 7449 7517 179 194 119 :=
  r.join (g39_41_41_41 r d) (j2348 r d) 7449 7517 (by decide +kernel)
theorem j2350 (r : Rules) (d : Data r) : r.good 7449 7485 179 224 241 :=
  r.join (j2349 r d) (j2162 r d) 7449 7485 (by decide +kernel)
theorem j2351 (r : Rules) (d : Data r) : r.good 7450 7485 139 224 383 :=
  r.join (j2347 r d) (j2350 r d) 7450 7485 (by decide +kernel)
theorem j2352 (r : Rules) (d : Data r) : r.good 7456 7647 233 240 31 :=
  r.join (g49_50_32_32 r d) (g50_51_31_31 r d) 7456 7647 (by decide +kernel)
theorem j2353 (r : Rules) (d : Data r) : r.good 7456 7490 227 240 93 :=
  r.join (g47_49_32_32 r d) (j2352 r d) 7456 7490 (by decide +kernel)
theorem j2354 (r : Rules) (d : Data r) : r.good 7453 7529 251 264 64 :=
  r.join (g52_54_29_29 r d) (g54_55_28_28 r d) 7453 7529 (by decide +kernel)
theorem j2355 (r : Rules) (d : Data r) : r.good 7453 7529 241 264 95 :=
  r.join (g51_52_30_31 r d) (j2354 r d) 7453 7529 (by decide +kernel)
theorem j2356 (r : Rules) (d : Data r) : r.good 7456 7490 227 264 188 :=
  r.join (j2353 r d) (j2355 r d) 7456 7490 (by decide +kernel)
theorem j2357 (r : Rules) (d : Data r) : r.good 7368 7617 293 312 98 :=
  r.join (j2091 r d) (g62_63_23_24 r d) 7368 7617 (by decide +kernel)
theorem j2358 (r : Rules) (d : Data r) : r.good 7368 7478 269 312 258 :=
  r.join (j2090 r d) (j2357 r d) 7368 7478 (by decide +kernel)
theorem j2359 (r : Rules) (d : Data r) : r.good 7456 7478 227 312 446 :=
  r.join (j2356 r d) (j2358 r d) 7456 7478 (by decide +kernel)
theorem j2360 (r : Rules) (d : Data r) : r.good 7456 7478 139 312 829 :=
  r.join (j2351 r d) (j2359 r d) 7456 7478 (by decide +kernel)
theorem j2361 (r : Rules) (d : Data r) : r.good 7456 7478 127 312 857 :=
  r.join (j2344 r d) (j2360 r d) 7456 7478 (by decide +kernel)
theorem j2362 (r : Rules) (d : Data r) : r.good 7414 7511 313 338 133 :=
  r.join (g63_65_23_23 r d) (g65_67_22_22 r d) 7414 7511 (by decide +kernel)
theorem j2363 (r : Rules) (d : Data r) : r.good 7413 7538 347 374 203 :=
  r.join (j2246 r d) (g72_73_19_20 r d) 7413 7538 (by decide +kernel)
theorem j2364 (r : Rules) (d : Data r) : r.good 7414 7511 313 374 336 :=
  r.join (j2362 r d) (j2363 r d) 7414 7511 (by decide +kernel)
theorem j2365 (r : Rules) (d : Data r) : r.good 7391 7542 379 410 206 :=
  r.join (g73_76_19_19 r d) (g76_79_18_18 r d) 7391 7542 (by decide +kernel)
theorem j2366 (r : Rules) (d : Data r) : r.good 7312 7530 439 458 140 :=
  r.join (g83_84_16_17 r d) (g84_87_16_16 r d) 7312 7530 (by decide +kernel)
theorem j2367 (r : Rules) (d : Data r) : r.good 7361 7530 419 458 279 :=
  r.join (j2104 r d) (j2366 r d) 7361 7530 (by decide +kernel)
theorem j2368 (r : Rules) (d : Data r) : r.good 7391 7530 379 458 485 :=
  r.join (j2365 r d) (j2367 r d) 7391 7530 (by decide +kernel)
theorem j2369 (r : Rules) (d : Data r) : r.good 7414 7511 313 458 821 :=
  r.join (j2364 r d) (j2368 r d) 7414 7511 (by decide +kernel)
theorem j2370 (r : Rules) (d : Data r) : r.good 7408 7836 461 468 105 :=
  r.join (g87_89_16_16 r d) (g89_90_15_16 r d) 7408 7836 (by decide +kernel)
theorem j2371 (r : Rules) (d : Data r) : r.good 7365 7484 479 510 214 :=
  r.join (g90_93_15_15 r d) (g93_96_14_14 r d) 7365 7484 (by decide +kernel)
theorem j2372 (r : Rules) (d : Data r) : r.good 7408 7484 461 510 319 :=
  r.join (j2370 r d) (j2371 r d) 7408 7484 (by decide +kernel)
theorem j2373 (r : Rules) (d : Data r) : r.good 7447 7571 619 678 373 :=
  r.join (g112_113_12_12 r d) (g113_122_11_11 r d) 7447 7571 (by decide +kernel)
theorem j2374 (r : Rules) (d : Data r) : r.good 7447 7500 521 678 958 :=
  r.join (j2257 r d) (j2373 r d) 7447 7500 (by decide +kernel)
theorem j2375 (r : Rules) (d : Data r) : r.good 7447 7484 461 678 1277 :=
  r.join (j2372 r d) (j2374 r d) 7447 7484 (by decide +kernel)
theorem j2376 (r : Rules) (d : Data r) : r.good 7447 7484 313 678 2098 :=
  r.join (j2369 r d) (j2375 r d) 7447 7484 (by decide +kernel)
theorem j2377 (r : Rules) (d : Data r) : r.good 7456 7478 127 678 2955 :=
  r.join (j2361 r d) (j2376 r d) 7456 7478 (by decide +kernel)
theorem j2378 (r : Rules) (d : Data r) : r.good 7443 8109 811 830 192 :=
  r.join (g139_143_9_9 r d) (g143_144_8_9 r d) 7443 8109 (by decide +kernel)
theorem j2379 (r : Rules) (d : Data r) : r.good 7443 7509 683 830 840 :=
  r.join (j2317 r d) (j2378 r d) 7443 7509 (by decide +kernel)
theorem j2380 (r : Rules) (d : Data r) : r.good 7432 7550 839 930 507 :=
  r.join (g144_151_8_8 r d) (j2320 r d) 7432 7550 (by decide +kernel)
theorem j2381 (r : Rules) (d : Data r) : r.good 7432 7495 839 1020 1023 :=
  r.join (j2380 r d) (g157_170_7_7 r d) 7432 7495 (by decide +kernel)
theorem j2382 (r : Rules) (d : Data r) : r.good 7443 7495 683 1020 1863 :=
  r.join (j2379 r d) (j2381 r d) 7443 7495 (by decide +kernel)
theorem j2383 (r : Rules) (d : Data r) : r.good 7441 8167 1021 1064 320 :=
  r.join (g170_176_7_7 r d) (g176_178_7_7 r d) 7441 8167 (by decide +kernel)
theorem j2384 (r : Rules) (d : Data r) : r.good 7445 8717 1453 1494 336 :=
  r.join (g229_236_5_5 r d) (g236_237_4_5 r d) 7445 8717 (by decide +kernel)
theorem j2385 (r : Rules) (d : Data r) : r.good 7445 7494 1453 1622 1142 :=
  r.join (j2384 r d) (g237_256_4_4 r d) 7445 7494 (by decide +kernel)
theorem j2386 (r : Rules) (d : Data r) : r.good 7445 7482 1069 1622 3240 :=
  r.join (j2276 r d) (j2385 r d) 7445 7482 (by decide +kernel)
theorem j2387 (r : Rules) (d : Data r) : r.good 7445 7482 1021 1622 3560 :=
  r.join (j2383 r d) (j2386 r d) 7445 7482 (by decide +kernel)
theorem j2388 (r : Rules) (d : Data r) : r.good 7445 7482 683 1622 5423 :=
  r.join (j2382 r d) (j2387 r d) 7445 7482 (by decide +kernel)
theorem j2389 (r : Rules) (d : Data r) : r.good 7456 7478 127 1622 8378 :=
  r.join (j2377 r d) (j2388 r d) 7456 7478 (by decide +kernel)
theorem j2390 (r : Rules) (d : Data r) : r.good 7444 9304 1861 1868 86 :=
  r.join (g282_283_4_4 r d) (g283_284_3_4 r d) 7444 9304 (by decide +kernel)
theorem j2391 (r : Rules) (d : Data r) : r.good 7444 9154 1831 1868 172 :=
  r.join (g280_282_4_4 r d) (j2390 r d) 7444 9154 (by decide +kernel)
theorem j2392 (r : Rules) (d : Data r) : r.good 7444 8794 1759 1868 517 :=
  r.join (g272_280_4_4 r d) (j2391 r d) 7444 8794 (by decide +kernel)
theorem j2393 (r : Rules) (d : Data r) : r.good 7444 8134 1627 1868 1203 :=
  r.join (g256_272_4_4 r d) (j2392 r d) 7444 8134 (by decide +kernel)
theorem j2394 (r : Rules) (d : Data r) : r.good 7431 7483 1871 2478 3634 :=
  r.join (g284_341_3_3 r d) (j2333 r d) 7431 7483 (by decide +kernel)
theorem j2395 (r : Rules) (d : Data r) : r.good 7444 7483 1627 2478 4837 :=
  r.join (j2393 r d) (j2394 r d) 7444 7483 (by decide +kernel)
theorem j2396 (r : Rules) (d : Data r) : r.good 7444 7483 1627 3674 11602 :=
  r.join (j2395 r d) (g366_512_2_2 r d) 7444 7483 (by decide +kernel)
theorem j2397 (r : Rules) (d : Data r) : r.good 7456 7478 127 3674 19980 :=
  r.join (j2389 r d) (j2396 r d) 7456 7478 (by decide +kernel)
theorem j2398 (r : Rules) (d : Data r) : r.good 7454 11180 3727 3734 94 :=
  r.join (g518_519_2_2 r d) (g519_520_1_2 r d) 7454 11180 (by decide +kernel)
theorem j2399 (r : Rules) (d : Data r) : r.good 7454 11126 3709 3734 188 :=
  r.join (g516_518_2_2 r d) (j2398 r d) 7454 11126 (by decide +kernel)
theorem j2400 (r : Rules) (d : Data r) : r.good 7454 11030 3677 3734 377 :=
  r.join (g512_516_2_2 r d) (j2399 r d) 7454 11030 (by decide +kernel)
theorem j2401 (r : Rules) (d : Data r) : r.good 7454 7477 3677 5852 12496 :=
  r.join (j2400 r d) (g520_768_1_1 r d) 7454 7477 (by decide +kernel)
theorem j2402 (r : Rules) (d : Data r) : r.good 7459 7477 3677 7460 21432 :=
  r.join (j2401 r d) (g768_944_1_1 r d) 7459 7477 (by decide +kernel)
theorem j2403 (r : Rules) (d : Data r) : r.good 7459 7477 127 7460 41412 :=
  r.join (j2397 r d) (j2402 r d) 7459 7477 (by decide +kernel)
theorem block56 (r : Rules) (d : Data r) : r.cover 7459 7474 :=
  r.finish (j2403 r d) 7459 7474 43 (by decide +kernel)
theorem j2404 (r : Rules) (d : Data r) : r.good 7467 7534 131 138 28 :=
  r.join (g30_31_57_57 r d) (g31_32_54_54 r d) 7467 7534 (by decide +kernel)
theorem j2405 (r : Rules) (d : Data r) : r.good 7467 7492 127 138 28 :=
  r.join (g29_30_58_58 r d) (j2404 r d) 7467 7492 (by decide +kernel)
theorem j2406 (r : Rules) (d : Data r) : r.good 7456 7490 227 234 93 :=
  r.join (g47_49_32_32 r d) (g49_50_32_32 r d) 7456 7490 (by decide +kernel)
theorem j2407 (r : Rules) (d : Data r) : r.good 7471 7529 239 264 95 :=
  r.join (g50_52_31_31 r d) (j2354 r d) 7471 7529 (by decide +kernel)
theorem j2408 (r : Rules) (d : Data r) : r.good 7471 7490 227 264 188 :=
  r.join (j2406 r d) (j2407 r d) 7471 7490 (by decide +kernel)
theorem j2409 (r : Rules) (d : Data r) : r.good 7317 7531 269 278 96 :=
  r.join (g55_57_27_27 r d) (g57_58_26_27 r d) 7317 7531 (by decide +kernel)
theorem j2410 (r : Rules) (d : Data r) : r.good 7464 7617 293 312 98 :=
  r.join (g60_61_25_25 r d) (g61_63_24_24 r d) 7464 7617 (by decide +kernel)
theorem j2411 (r : Rules) (d : Data r) : r.good 7464 7586 281 312 163 :=
  r.join (g58_60_26_26 r d) (j2410 r d) 7464 7586 (by decide +kernel)
theorem j2412 (r : Rules) (d : Data r) : r.good 7464 7531 269 312 259 :=
  r.join (j2409 r d) (j2411 r d) 7464 7531 (by decide +kernel)
theorem j2413 (r : Rules) (d : Data r) : r.good 7471 7490 227 312 447 :=
  r.join (j2408 r d) (j2412 r d) 7471 7490 (by decide +kernel)
theorem j2414 (r : Rules) (d : Data r) : r.good 7471 7485 139 312 830 :=
  r.join (j2351 r d) (j2413 r d) 7471 7485 (by decide +kernel)
theorem j2415 (r : Rules) (d : Data r) : r.good 7471 7485 127 312 858 :=
  r.join (j2405 r d) (j2414 r d) 7471 7485 (by decide +kernel)
theorem j2416 (r : Rules) (d : Data r) : r.good 7460 7538 347 374 203 :=
  r.join (g67_70_21_21 r d) (g70_73_20_20 r d) 7460 7538 (by decide +kernel)
theorem j2417 (r : Rules) (d : Data r) : r.good 7460 7511 313 374 336 :=
  r.join (j2362 r d) (j2416 r d) 7460 7511 (by decide +kernel)
theorem j2418 (r : Rules) (d : Data r) : r.good 7472 7530 433 468 282 :=
  r.join (g82_84_17_17 r d) (g84_90_16_16 r d) 7472 7530 (by decide +kernel)
theorem j2419 (r : Rules) (d : Data r) : r.good 7472 7530 419 468 386 :=
  r.join (g79_82_17_17 r d) (j2418 r d) 7472 7530 (by decide +kernel)
theorem j2420 (r : Rules) (d : Data r) : r.good 7472 7530 379 468 592 :=
  r.join (j2365 r d) (j2419 r d) 7472 7530 (by decide +kernel)
theorem j2421 (r : Rules) (d : Data r) : r.good 7472 7511 313 468 928 :=
  r.join (j2417 r d) (j2420 r d) 7472 7511 (by decide +kernel)
theorem j2422 (r : Rules) (d : Data r) : r.good 7447 7484 479 678 1172 :=
  r.join (j2371 r d) (j2374 r d) 7447 7484 (by decide +kernel)
theorem j2423 (r : Rules) (d : Data r) : r.good 7472 7484 313 678 2100 :=
  r.join (j2421 r d) (j2422 r d) 7472 7484 (by decide +kernel)
theorem j2424 (r : Rules) (d : Data r) : r.good 7472 7484 127 678 2958 :=
  r.join (j2415 r d) (j2423 r d) 7472 7484 (by decide +kernel)
theorem j2425 (r : Rules) (d : Data r) : r.good 7461 8109 811 830 192 :=
  r.join (g139_143_9_9 r d) (g143_144_9_9 r d) 7461 8109 (by decide +kernel)
theorem j2426 (r : Rules) (d : Data r) : r.good 7461 7509 683 830 840 :=
  r.join (j2317 r d) (j2425 r d) 7461 7509 (by decide +kernel)
theorem j2427 (r : Rules) (d : Data r) : r.good 7461 7495 683 1020 1863 :=
  r.join (j2426 r d) (j2381 r d) 7461 7495 (by decide +kernel)
theorem j2428 (r : Rules) (d : Data r) : r.good 7465 8717 1453 1494 336 :=
  r.join (g229_236_5_5 r d) (g236_237_5_5 r d) 7465 8717 (by decide +kernel)
theorem j2429 (r : Rules) (d : Data r) : r.good 7465 7494 1453 1622 1142 :=
  r.join (j2428 r d) (g237_256_4_4 r d) 7465 7494 (by decide +kernel)
theorem j2430 (r : Rules) (d : Data r) : r.good 7465 7482 1069 1622 3240 :=
  r.join (j2276 r d) (j2429 r d) 7465 7482 (by decide +kernel)
theorem j2431 (r : Rules) (d : Data r) : r.good 7465 7482 1021 1622 3560 :=
  r.join (j2383 r d) (j2430 r d) 7465 7482 (by decide +kernel)
theorem j2432 (r : Rules) (d : Data r) : r.good 7465 7482 683 1622 5423 :=
  r.join (j2427 r d) (j2431 r d) 7465 7482 (by decide +kernel)
theorem j2433 (r : Rules) (d : Data r) : r.good 7472 7482 127 1622 8381 :=
  r.join (j2424 r d) (j2432 r d) 7472 7482 (by decide +kernel)
theorem j2434 (r : Rules) (d : Data r) : r.good 7468 8794 1759 1868 518 :=
  r.join (g272_280_4_4 r d) (g280_284_4_4 r d) 7468 8794 (by decide +kernel)
theorem j2435 (r : Rules) (d : Data r) : r.good 7468 8134 1627 1868 1204 :=
  r.join (g256_272_4_4 r d) (j2434 r d) 7468 8134 (by decide +kernel)
theorem j2436 (r : Rules) (d : Data r) : r.good 7468 7483 1627 2478 4838 :=
  r.join (j2435 r d) (j2394 r d) 7468 7483 (by decide +kernel)
theorem j2437 (r : Rules) (d : Data r) : r.good 7468 7483 1627 3674 11603 :=
  r.join (j2436 r d) (g366_512_2_2 r d) 7468 7483 (by decide +kernel)
theorem j2438 (r : Rules) (d : Data r) : r.good 7472 7482 127 3674 19984 :=
  r.join (j2433 r d) (j2437 r d) 7472 7482 (by decide +kernel)
theorem j2439 (r : Rules) (d : Data r) : r.good 7466 11030 3677 3740 426 :=
  r.join (g512_520_2_2 r d) (g520_521_1_2 r d) 7466 11030 (by decide +kernel)
theorem j2440 (r : Rules) (d : Data r) : r.good 7466 7521 3677 5852 12497 :=
  r.join (j2439 r d) (g521_768_1_1 r d) 7466 7521 (by decide +kernel)
theorem j2441 (r : Rules) (d : Data r) : r.good 7466 7521 3677 7460 21433 :=
  r.join (j2440 r d) (g768_944_1_1 r d) 7466 7521 (by decide +kernel)
theorem j2442 (r : Rules) (d : Data r) : r.good 7472 7482 127 7460 41417 :=
  r.join (j2438 r d) (j2441 r d) 7472 7482 (by decide +kernel)
theorem block57 (r : Rules) (d : Data r) : r.cover 7475 7482 :=
  r.finish (j2442 r d) 7475 7482 43 (by decide +kernel)
theorem j2443 (r : Rules) (d : Data r) : r.good 7385 7561 199 212 60 :=
  r.join (g44_45_37_37 r d) (g45_46_35_35 r d) 7385 7561 (by decide +kernel)
theorem j2444 (r : Rules) (d : Data r) : r.good 7385 7561 199 224 91 :=
  r.join (j2443 r d) (g46_47_33_33 r d) 7385 7561 (by decide +kernel)
theorem j2445 (r : Rules) (d : Data r) : r.good 7385 7561 197 224 121 :=
  r.join (g43_44_37_38 r d) (j2444 r d) 7385 7561 (by decide +kernel)
theorem j2446 (r : Rules) (d : Data r) : r.good 7449 7517 179 224 240 :=
  r.join (j2349 r d) (j2445 r d) 7449 7517 (by decide +kernel)
theorem j2447 (r : Rules) (d : Data r) : r.good 7450 7497 139 224 382 :=
  r.join (j2347 r d) (j2446 r d) 7450 7497 (by decide +kernel)
theorem j2448 (r : Rules) (d : Data r) : r.good 7479 7531 269 278 96 :=
  r.join (g55_57_27_27 r d) (g57_58_27_27 r d) 7479 7531 (by decide +kernel)
theorem j2449 (r : Rules) (d : Data r) : r.good 7479 7531 269 312 259 :=
  r.join (j2448 r d) (j2411 r d) 7479 7531 (by decide +kernel)
theorem j2450 (r : Rules) (d : Data r) : r.good 7479 7490 227 312 447 :=
  r.join (j2408 r d) (j2449 r d) 7479 7490 (by decide +kernel)
theorem j2451 (r : Rules) (d : Data r) : r.good 7479 7490 139 312 829 :=
  r.join (j2447 r d) (j2450 r d) 7479 7490 (by decide +kernel)
theorem j2452 (r : Rules) (d : Data r) : r.good 7479 7490 127 312 857 :=
  r.join (j2405 r d) (j2451 r d) 7479 7490 (by decide +kernel)
theorem j2453 (r : Rules) (d : Data r) : r.good 7365 7663 479 500 142 :=
  r.join (g90_93_15_15 r d) (g93_94_14_15 r d) 7365 7663 (by decide +kernel)
theorem j2454 (r : Rules) (d : Data r) : r.good 7322 7544 503 524 143 :=
  r.join (g94_97_14_14 r d) (g97_98_14_14 r d) 7322 7544 (by decide +kernel)
theorem j2455 (r : Rules) (d : Data r) : r.good 7423 7544 503 572 361 :=
  r.join (j2454 r d) (j2254 r d) 7423 7544 (by decide +kernel)
theorem j2456 (r : Rules) (d : Data r) : r.good 7447 7500 577 678 668 :=
  r.join (j2256 r d) (j2373 r d) 7447 7500 (by decide +kernel)
theorem j2457 (r : Rules) (d : Data r) : r.good 7447 7500 503 678 1029 :=
  r.join (j2455 r d) (j2456 r d) 7447 7500 (by decide +kernel)
theorem j2458 (r : Rules) (d : Data r) : r.good 7447 7500 479 678 1171 :=
  r.join (j2453 r d) (j2457 r d) 7447 7500 (by decide +kernel)
theorem j2459 (r : Rules) (d : Data r) : r.good 7472 7500 313 678 2099 :=
  r.join (j2421 r d) (j2458 r d) 7472 7500 (by decide +kernel)
theorem j2460 (r : Rules) (d : Data r) : r.good 7479 7490 127 678 2956 :=
  r.join (j2452 r d) (j2459 r d) 7479 7490 (by decide +kernel)
theorem j2461 (r : Rules) (d : Data r) : r.good 7483 8167 1021 1070 360 :=
  r.join (g170_176_7_7 r d) (g176_179_7_7 r d) 7483 8167 (by decide +kernel)
theorem j2462 (r : Rules) (d : Data r) : r.good 7422 8602 1229 1238 123 :=
  r.join (g199_201_6_6 r d) (g201_202_6_6 r d) 7422 8602 (by decide +kernel)
theorem j2463 (r : Rules) (d : Data r) : r.good 7422 7608 1087 1238 936 :=
  r.join (g179_199_6_6 r d) (j2462 r d) 7422 7608 (by decide +kernel)
theorem j2464 (r : Rules) (d : Data r) : r.good 7445 7493 1249 1490 1416 :=
  r.join (g202_229_5_5 r d) (g229_236_5_5 r d) 7445 7493 (by decide +kernel)
theorem j2465 (r : Rules) (d : Data r) : r.good 7465 7494 1493 1622 848 :=
  r.join (g236_237_5_5 r d) (g237_256_4_4 r d) 7465 7494 (by decide +kernel)
theorem j2466 (r : Rules) (d : Data r) : r.good 7465 7493 1249 1622 2264 :=
  r.join (j2464 r d) (j2465 r d) 7465 7493 (by decide +kernel)
theorem j2467 (r : Rules) (d : Data r) : r.good 7465 7493 1087 1622 3200 :=
  r.join (j2463 r d) (j2466 r d) 7465 7493 (by decide +kernel)
theorem j2468 (r : Rules) (d : Data r) : r.good 7483 7493 1021 1622 3560 :=
  r.join (j2461 r d) (j2467 r d) 7483 7493 (by decide +kernel)
theorem j2469 (r : Rules) (d : Data r) : r.good 7483 7493 683 1622 5423 :=
  r.join (j2427 r d) (j2468 r d) 7483 7493 (by decide +kernel)
theorem j2470 (r : Rules) (d : Data r) : r.good 7483 7490 127 1622 8379 :=
  r.join (j2460 r d) (j2469 r d) 7483 7490 (by decide +kernel)
theorem j2471 (r : Rules) (d : Data r) : r.good 7468 9154 1831 1872 216 :=
  r.join (g280_284_4_4 r d) (g284_285_3_4 r d) 7468 9154 (by decide +kernel)
theorem j2472 (r : Rules) (d : Data r) : r.good 7468 8794 1759 1872 561 :=
  r.join (g272_280_4_4 r d) (j2471 r d) 7468 8794 (by decide +kernel)
theorem j2473 (r : Rules) (d : Data r) : r.good 7468 8134 1627 1872 1247 :=
  r.join (g256_272_4_4 r d) (j2472 r d) 7468 8134 (by decide +kernel)
theorem j2474 (r : Rules) (d : Data r) : r.good 7431 9243 2311 2478 1077 :=
  r.join (g342_364_3_3 r d) (g364_366_3_3 r d) 7431 9243 (by decide +kernel)
theorem j2475 (r : Rules) (d : Data r) : r.good 7431 7491 1873 2478 3591 :=
  r.join (g285_342_3_3 r d) (j2474 r d) 7431 7491 (by decide +kernel)
theorem j2476 (r : Rules) (d : Data r) : r.good 7468 7491 1627 2478 4838 :=
  r.join (j2473 r d) (j2475 r d) 7468 7491 (by decide +kernel)
theorem j2477 (r : Rules) (d : Data r) : r.good 7468 7491 1627 3674 11603 :=
  r.join (j2476 r d) (g366_512_2_2 r d) 7468 7491 (by decide +kernel)
theorem j2478 (r : Rules) (d : Data r) : r.good 7483 7490 127 3674 19982 :=
  r.join (j2470 r d) (j2477 r d) 7483 7490 (by decide +kernel)
theorem j2479 (r : Rules) (d : Data r) : r.good 7478 11030 3677 3740 426 :=
  r.join (g512_520_2_2 r d) (g520_521_2_2 r d) 7478 11030 (by decide +kernel)
theorem j2480 (r : Rules) (d : Data r) : r.good 7478 7521 3677 5852 12497 :=
  r.join (j2479 r d) (g521_768_1_1 r d) 7478 7521 (by decide +kernel)
theorem j2481 (r : Rules) (d : Data r) : r.good 7481 7521 3677 7482 21536 :=
  r.join (j2480 r d) (g768_946_1_1 r d) 7481 7521 (by decide +kernel)
theorem j2482 (r : Rules) (d : Data r) : r.good 7483 7490 127 7482 41518 :=
  r.join (j2478 r d) (j2481 r d) 7483 7490 (by decide +kernel)
theorem block58 (r : Rules) (d : Data r) : r.cover 7483 7489 :=
  r.finish (j2482 r d) 7483 7489 43 (by decide +kernel)
theorem j2483 (r : Rules) (d : Data r) : r.good 7467 7597 127 132 0 :=
  r.join (g29_30_58_59 r d) (g30_31_57_57 r d) 7467 7597 (by decide +kernel)
theorem j2484 (r : Rules) (d : Data r) : r.good 7399 7534 137 152 85 :=
  r.join (g31_33_53_54 r d) (g33_35_49_50 r d) 7399 7534 (by decide +kernel)
theorem j2485 (r : Rules) (d : Data r) : r.good 7379 7535 157 164 29 :=
  r.join (g35_36_47_47 r d) (g36_37_45_46 r d) 7379 7535 (by decide +kernel)
theorem j2486 (r : Rules) (d : Data r) : r.good 7399 7534 137 164 114 :=
  r.join (j2484 r d) (j2485 r d) 7399 7534 (by decide +kernel)
theorem j2487 (r : Rules) (d : Data r) : r.good 7363 7639 191 200 91 :=
  r.join (g41_43_38_39 r d) (g43_45_37_38 r d) 7363 7639 (by decide +kernel)
theorem j2488 (r : Rules) (d : Data r) : r.good 7421 7517 179 200 150 :=
  r.join (g39_41_41_41 r d) (j2487 r d) 7421 7517 (by decide +kernel)
theorem j2489 (r : Rules) (d : Data r) : r.good 7439 7514 167 200 179 :=
  r.join (g37_39_43_44 r d) (j2488 r d) 7439 7514 (by decide +kernel)
theorem j2490 (r : Rules) (d : Data r) : r.good 7439 7514 137 200 293 :=
  r.join (j2486 r d) (j2489 r d) 7439 7514 (by decide +kernel)
theorem j2491 (r : Rules) (d : Data r) : r.good 7471 7529 239 258 63 :=
  r.join (g50_52_31_31 r d) (g52_54_29_29 r d) 7471 7529 (by decide +kernel)
theorem j2492 (r : Rules) (d : Data r) : r.good 7471 7529 223 258 156 :=
  r.join (g46_50_32_33 r d) (j2491 r d) 7471 7529 (by decide +kernel)
theorem j2493 (r : Rules) (d : Data r) : r.good 7479 7586 263 284 194 :=
  r.join (g54_58_27_28 r d) (g58_60_26_26 r d) 7479 7586 (by decide +kernel)
theorem j2494 (r : Rules) (d : Data r) : r.good 7368 7617 293 314 131 :=
  r.join (g60_62_24_25 r d) (g62_64_23_24 r d) 7368 7617 (by decide +kernel)
theorem j2495 (r : Rules) (d : Data r) : r.good 7479 7586 263 314 325 :=
  r.join (j2493 r d) (j2494 r d) 7479 7586 (by decide +kernel)
theorem j2496 (r : Rules) (d : Data r) : r.good 7479 7529 223 314 481 :=
  r.join (j2492 r d) (j2495 r d) 7479 7529 (by decide +kernel)
theorem j2497 (r : Rules) (d : Data r) : r.good 7479 7529 211 314 511 :=
  r.join (g45_46_35_35 r d) (j2496 r d) 7479 7529 (by decide +kernel)
theorem j2498 (r : Rules) (d : Data r) : r.good 7479 7514 137 314 804 :=
  r.join (j2490 r d) (j2497 r d) 7479 7514 (by decide +kernel)
theorem j2499 (r : Rules) (d : Data r) : r.good 7479 7514 127 314 804 :=
  r.join (j2483 r d) (j2498 r d) 7479 7514 (by decide +kernel)
theorem j2500 (r : Rules) (d : Data r) : r.good 7460 7579 347 410 375 :=
  r.join (g67_73_20_21 r d) (g73_79_18_19 r d) 7460 7579 (by decide +kernel)
theorem j2501 (r : Rules) (d : Data r) : r.good 7460 7579 317 410 475 :=
  r.join (g64_67_22_23 r d) (j2500 r d) 7460 7579 (by decide +kernel)
theorem j2502 (r : Rules) (d : Data r) : r.good 7460 7541 317 480 897 :=
  r.join (j2501 r d) (j1900 r d) 7460 7541 (by decide +kernel)
theorem j2503 (r : Rules) (d : Data r) : r.good 7319 7791 487 564 396 :=
  r.join (g91_97_14_15 r d) (g97_102_13_14 r d) 7319 7791 (by decide +kernel)
theorem j2504 (r : Rules) (d : Data r) : r.good 7404 7965 569 674 704 :=
  r.join (g102_112_12_13 r d) (g112_121_11_12 r d) 7404 7965 (by decide +kernel)
theorem j2505 (r : Rules) (d : Data r) : r.good 7404 7791 487 674 1100 :=
  r.join (j2503 r d) (j2504 r d) 7404 7791 (by decide +kernel)
theorem j2506 (r : Rules) (d : Data r) : r.good 7460 7541 317 674 1997 :=
  r.join (j2502 r d) (j2505 r d) 7460 7541 (by decide +kernel)
theorem j2507 (r : Rules) (d : Data r) : r.good 7479 7514 127 674 2801 :=
  r.join (j2499 r d) (j2506 r d) 7479 7514 (by decide +kernel)
theorem j2508 (r : Rules) (d : Data r) : r.good 7173 8089 743 888 889 :=
  r.join (g130_138_9_10 r d) (g138_153_8_9 r d) 7173 8089 (by decide +kernel)
theorem j2509 (r : Rules) (d : Data r) : r.good 7390 8089 677 888 1229 :=
  r.join (g121_130_10_11 r d) (j2508 r d) 7390 8089 (by decide +kernel)
theorem j2510 (r : Rules) (d : Data r) : r.good 6835 7608 1087 1622 3202 :=
  r.join (g179_218_5_6 r d) (g218_256_4_5 r d) 6835 7608 (by decide +kernel)
theorem j2511 (r : Rules) (d : Data r) : r.good 7483 7608 907 1622 4237 :=
  r.join (g153_179_7_8 r d) (j2510 r d) 7483 7608 (by decide +kernel)
theorem j2512 (r : Rules) (d : Data r) : r.good 7483 7608 677 1622 5466 :=
  r.join (j2509 r d) (j2511 r d) 7483 7608 (by decide +kernel)
theorem j2513 (r : Rules) (d : Data r) : r.good 7483 7514 127 1622 8267 :=
  r.join (j2507 r d) (j2512 r d) 7483 7514 (by decide +kernel)
theorem j2514 (r : Rules) (d : Data r) : r.good 7346 8134 1627 3674 11606 :=
  r.join (g256_320_3_4 r d) (g320_512_2_3 r d) 7346 8134 (by decide +kernel)
theorem j2515 (r : Rules) (d : Data r) : r.good 7483 7514 127 3674 19873 :=
  r.join (j2513 r d) (j2514 r d) 7483 7514 (by decide +kernel)
theorem j2516 (r : Rules) (d : Data r) : r.good 7489 11030 3677 7490 21640 :=
  r.join (g512_768_1_2 r d) (g768_948_1_1 r d) 7489 11030 (by decide +kernel)
theorem j2517 (r : Rules) (d : Data r) : r.good 7489 7514 127 7490 41513 :=
  r.join (j2515 r d) (j2516 r d) 7489 7514 (by decide +kernel)
theorem block59 (r : Rules) (d : Data r) : r.cover 7490 7504 :=
  r.finish (j2517 r d) 7490 7504 43 (by decide +kernel)
theorem j2518 (r : Rules) (d : Data r) : r.good 7493 7534 127 138 55 :=
  r.join (g29_30_59_59 r d) (j2404 r d) 7493 7534 (by decide +kernel)
theorem j2519 (r : Rules) (d : Data r) : r.good 7450 7598 139 150 28 :=
  r.join (g32_33_53_54 r d) (g33_34_50_50 r d) 7450 7598 (by decide +kernel)
theorem j2520 (r : Rules) (d : Data r) : r.good 7450 7535 139 158 85 :=
  r.join (j2519 r d) (j2295 r d) 7450 7535 (by decide +kernel)
theorem j2521 (r : Rules) (d : Data r) : r.good 7498 7660 163 168 0 :=
  r.join (g36_37_46_46 r d) (g37_38_44_45 r d) 7498 7660 (by decide +kernel)
theorem j2522 (r : Rules) (d : Data r) : r.good 7439 7611 173 180 29 :=
  r.join (g38_39_43_43 r d) (g39_40_41_42 r d) 7439 7611 (by decide +kernel)
theorem j2523 (r : Rules) (d : Data r) : r.good 7498 7611 163 180 29 :=
  r.join (j2521 r d) (j2522 r d) 7498 7611 (by decide +kernel)
theorem j2524 (r : Rules) (d : Data r) : r.good 7498 7535 139 180 114 :=
  r.join (j2520 r d) (j2523 r d) 7498 7535 (by decide +kernel)
theorem j2525 (r : Rules) (d : Data r) : r.good 7449 7601 181 192 59 :=
  r.join (g40_41_41_41 r d) (g41_42_39_39 r d) 7449 7601 (by decide +kernel)
theorem j2526 (r : Rules) (d : Data r) : r.good 7486 7526 181 198 119 :=
  r.join (j2525 r d) (g42_44_38_38 r d) 7486 7526 (by decide +kernel)
theorem j2527 (r : Rules) (d : Data r) : r.good 7491 7561 199 228 122 :=
  r.join (j2443 r d) (g46_48_33_33 r d) 7491 7561 (by decide +kernel)
theorem j2528 (r : Rules) (d : Data r) : r.good 7491 7526 181 228 241 :=
  r.join (j2526 r d) (j2527 r d) 7491 7526 (by decide +kernel)
theorem j2529 (r : Rules) (d : Data r) : r.good 7498 7526 139 228 355 :=
  r.join (j2524 r d) (j2528 r d) 7498 7526 (by decide +kernel)
theorem j2530 (r : Rules) (d : Data r) : r.good 7471 7556 229 242 93 :=
  r.join (g48_50_32_32 r d) (g50_52_31_31 r d) 7471 7556 (by decide +kernel)
theorem j2531 (r : Rules) (d : Data r) : r.good 7471 7529 229 264 157 :=
  r.join (j2530 r d) (j2354 r d) 7471 7529 (by decide +kernel)
theorem j2532 (r : Rules) (d : Data r) : r.good 7479 7586 277 284 97 :=
  r.join (g57_58_27_27 r d) (g58_60_26_26 r d) 7479 7586 (by decide +kernel)
theorem j2533 (r : Rules) (d : Data r) : r.good 7479 7531 269 284 161 :=
  r.join (g55_57_27_27 r d) (j2532 r d) 7479 7531 (by decide +kernel)
theorem j2534 (r : Rules) (d : Data r) : r.good 7464 7674 307 314 99 :=
  r.join (g61_63_24_24 r d) (g63_64_23_24 r d) 7464 7674 (by decide +kernel)
theorem j2535 (r : Rules) (d : Data r) : r.good 7464 7617 293 314 131 :=
  r.join (g60_61_25_25 r d) (j2534 r d) 7464 7617 (by decide +kernel)
theorem j2536 (r : Rules) (d : Data r) : r.good 7479 7531 269 314 292 :=
  r.join (j2533 r d) (j2535 r d) 7479 7531 (by decide +kernel)
theorem j2537 (r : Rules) (d : Data r) : r.good 7479 7529 229 314 449 :=
  r.join (j2531 r d) (j2536 r d) 7479 7529 (by decide +kernel)
theorem j2538 (r : Rules) (d : Data r) : r.good 7498 7526 139 314 804 :=
  r.join (j2529 r d) (j2537 r d) 7498 7526 (by decide +kernel)
theorem j2539 (r : Rules) (d : Data r) : r.good 7498 7526 127 314 859 :=
  r.join (j2518 r d) (j2538 r d) 7498 7526 (by decide +kernel)
theorem j2540 (r : Rules) (d : Data r) : r.good 7414 7607 317 354 201 :=
  r.join (j2245 r d) (g67_70_21_21 r d) 7414 7607 (by decide +kernel)
theorem j2541 (r : Rules) (d : Data r) : r.good 7460 7538 359 410 308 :=
  r.join (g70_73_20_20 r d) (j2365 r d) 7460 7538 (by decide +kernel)
theorem j2542 (r : Rules) (d : Data r) : r.good 7460 7538 317 410 509 :=
  r.join (j2540 r d) (j2541 r d) 7460 7538 (by decide +kernel)
theorem j2543 (r : Rules) (d : Data r) : r.good 7463 7541 419 440 174 :=
  r.join (g79_82_17_17 r d) (g82_84_17_17 r d) 7463 7541 (by decide +kernel)
theorem j2544 (r : Rules) (d : Data r) : r.good 7485 7663 479 500 142 :=
  r.join (g90_93_15_15 r d) (g93_94_15_15 r d) 7485 7663 (by decide +kernel)
theorem j2545 (r : Rules) (d : Data r) : r.good 7485 7530 443 500 354 :=
  r.join (g84_90_16_16 r d) (j2544 r d) 7485 7530 (by decide +kernel)
theorem j2546 (r : Rules) (d : Data r) : r.good 7485 7530 419 500 528 :=
  r.join (j2543 r d) (j2545 r d) 7485 7530 (by decide +kernel)
theorem j2547 (r : Rules) (d : Data r) : r.good 7485 7530 317 500 1037 :=
  r.join (j2542 r d) (j2546 r d) 7485 7530 (by decide +kernel)
theorem j2548 (r : Rules) (d : Data r) : r.good 7501 7573 541 578 255 :=
  r.join (g98_103_13_13 r d) (g103_105_13_13 r d) 7501 7573 (by decide +kernel)
theorem j2549 (r : Rules) (d : Data r) : r.good 7501 7544 503 578 398 :=
  r.join (j2454 r d) (j2548 r d) 7501 7544 (by decide +kernel)
theorem j2550 (r : Rules) (d : Data r) : r.good 7447 7571 613 678 447 :=
  r.join (g110_113_12_12 r d) (g113_122_11_11 r d) 7447 7571 (by decide +kernel)
theorem j2551 (r : Rules) (d : Data r) : r.good 7270 7600 683 728 226 :=
  r.join (g122_123_10_11 r d) (g123_128_10_10 r d) 7270 7600 (by decide +kernel)
theorem j2552 (r : Rules) (d : Data r) : r.good 7447 7571 613 728 673 :=
  r.join (j2550 r d) (j2551 r d) 7447 7571 (by decide +kernel)
theorem j2553 (r : Rules) (d : Data r) : r.good 7447 7571 587 728 857 :=
  r.join (g105_110_12_12 r d) (j2552 r d) 7447 7571 (by decide +kernel)
theorem j2554 (r : Rules) (d : Data r) : r.good 7501 7544 503 728 1255 :=
  r.join (j2549 r d) (j2553 r d) 7501 7544 (by decide +kernel)
theorem j2555 (r : Rules) (d : Data r) : r.good 7501 7530 317 728 2292 :=
  r.join (j2547 r d) (j2554 r d) 7501 7530 (by decide +kernel)
theorem j2556 (r : Rules) (d : Data r) : r.good 7501 7526 127 728 3151 :=
  r.join (j2539 r d) (j2555 r d) 7501 7526 (by decide +kernel)
theorem j2557 (r : Rules) (d : Data r) : r.good 7430 8172 743 752 76 :=
  r.join (g130_131_10_10 r d) (g131_132_9_10 r d) 7430 8172 (by decide +kernel)
theorem j2558 (r : Rules) (d : Data r) : r.good 7430 8062 733 752 152 :=
  r.join (g128_130_10_10 r d) (j2557 r d) 7430 8062 (by decide +kernel)
theorem j2559 (r : Rules) (d : Data r) : r.good 7461 7569 757 830 462 :=
  r.join (g132_140_9_9 r d) (g140_144_9_9 r d) 7461 7569 (by decide +kernel)
theorem j2560 (r : Rules) (d : Data r) : r.good 7461 7569 733 830 614 :=
  r.join (j2558 r d) (j2559 r d) 7461 7569 (by decide +kernel)
theorem j2561 (r : Rules) (d : Data r) : r.good 7496 7550 733 938 1162 :=
  r.join (j2560 r d) (g144_158_8_8 r d) 7496 7550 (by decide +kernel)
theorem j2562 (r : Rules) (d : Data r) : r.good 7483 8247 1031 1070 320 :=
  r.join (g171_177_7_7 r d) (g177_179_7_7 r d) 7483 8247 (by decide +kernel)
theorem j2563 (r : Rules) (d : Data r) : r.good 7483 7527 941 1070 836 :=
  r.join (g158_171_7_7 r d) (j2562 r d) 7483 7527 (by decide +kernel)
theorem j2564 (r : Rules) (d : Data r) : r.good 7496 7527 733 1070 1998 :=
  r.join (j2561 r d) (j2563 r d) 7496 7527 (by decide +kernel)
theorem j2565 (r : Rules) (d : Data r) : r.good 7494 7553 1229 1454 1287 :=
  r.join (g199_203_6_6 r d) (g203_230_5_5 r d) 7494 7553 (by decide +kernel)
theorem j2566 (r : Rules) (d : Data r) : r.good 7494 7553 1087 1454 2100 :=
  r.join (g179_199_6_6 r d) (j2565 r d) 7494 7553 (by decide +kernel)
theorem j2567 (r : Rules) (d : Data r) : r.good 7495 8753 1459 1500 336 :=
  r.join (g230_237_5_5 r d) (g237_238_5_5 r d) 7495 8753 (by decide +kernel)
theorem j2568 (r : Rules) (d : Data r) : r.good 7495 7554 1459 1622 1100 :=
  r.join (j2567 r d) (g238_256_4_4 r d) 7495 7554 (by decide +kernel)
theorem j2569 (r : Rules) (d : Data r) : r.good 7495 7553 1087 1622 3200 :=
  r.join (j2566 r d) (j2568 r d) 7495 7553 (by decide +kernel)
theorem j2570 (r : Rules) (d : Data r) : r.good 7496 7527 733 1622 5198 :=
  r.join (j2564 r d) (j2569 r d) 7496 7527 (by decide +kernel)
theorem j2571 (r : Rules) (d : Data r) : r.good 7501 7526 127 1622 8349 :=
  r.join (j2556 r d) (j2570 r d) 7501 7526 (by decide +kernel)
theorem j2572 (r : Rules) (d : Data r) : r.good 5637 9384 1877 1880 86 :=
  r.join (g286_287_3_4 r d) (g287_288_3_4 r d) 5637 9384 (by decide +kernel)
theorem j2573 (r : Rules) (d : Data r) : r.good 7492 9354 1871 1880 172 :=
  r.join (g284_286_4_4 r d) (j2572 r d) 7492 9354 (by decide +kernel)
theorem j2574 (r : Rules) (d : Data r) : r.good 7492 9154 1831 1880 345 :=
  r.join (g280_284_4_4 r d) (j2573 r d) 7492 9154 (by decide +kernel)
theorem j2575 (r : Rules) (d : Data r) : r.good 7492 8794 1759 1880 690 :=
  r.join (g272_280_4_4 r d) (j2574 r d) 7492 8794 (by decide +kernel)
theorem j2576 (r : Rules) (d : Data r) : r.good 7492 8134 1627 1880 1376 :=
  r.join (g256_272_4_4 r d) (j2575 r d) 7492 8134 (by decide +kernel)
theorem j2577 (r : Rules) (d : Data r) : r.good 7419 7555 1889 2474 3416 :=
  r.join (g288_344_3_3 r d) (g344_365_3_3 r d) 7419 7555 (by decide +kernel)
theorem j2578 (r : Rules) (d : Data r) : r.good 7431 9907 2477 2504 90 :=
  r.join (g365_366_3_3 r d) (g366_367_2_3 r d) 7431 9907 (by decide +kernel)
theorem j2579 (r : Rules) (d : Data r) : r.good 7431 7555 1889 2504 3506 :=
  r.join (j2577 r d) (j2578 r d) 7431 7555 (by decide +kernel)
theorem j2580 (r : Rules) (d : Data r) : r.good 7492 7555 1627 2504 4882 :=
  r.join (j2576 r d) (j2579 r d) 7492 7555 (by decide +kernel)
theorem j2581 (r : Rules) (d : Data r) : r.good 7492 7555 1627 3674 11601 :=
  r.join (j2580 r d) (g367_512_2_2 r d) 7492 7555 (by decide +kernel)
theorem j2582 (r : Rules) (d : Data r) : r.good 7501 7526 127 3674 19950 :=
  r.join (j2571 r d) (j2581 r d) 7501 7526 (by decide +kernel)
theorem j2583 (r : Rules) (d : Data r) : r.good 7499 7521 3677 7500 21690 :=
  r.join (j2480 r d) (g768_949_1_1 r d) 7499 7521 (by decide +kernel)
theorem j2584 (r : Rules) (d : Data r) : r.good 7501 7521 127 7500 41640 :=
  r.join (j2582 r d) (j2583 r d) 7501 7521 (by decide +kernel)
theorem block60 (r : Rules) (d : Data r) : r.cover 7505 7519 :=
  r.finish (j2584 r d) 7505 7519 43 (by decide +kernel)
theorem j2585 (r : Rules) (d : Data r) : r.good 7467 7597 131 138 28 :=
  r.join (g30_31_57_57 r d) (g31_32_54_55 r d) 7467 7597 (by decide +kernel)
theorem j2586 (r : Rules) (d : Data r) : r.good 7493 7597 127 138 55 :=
  r.join (g29_30_59_59 r d) (j2585 r d) 7493 7597 (by decide +kernel)
theorem j2587 (r : Rules) (d : Data r) : r.good 7506 7598 139 150 28 :=
  r.join (g32_33_54_54 r d) (g33_34_50_50 r d) 7506 7598 (by decide +kernel)
theorem j2588 (r : Rules) (d : Data r) : r.good 7506 7535 139 158 85 :=
  r.join (j2587 r d) (j2295 r d) 7506 7535 (by decide +kernel)
theorem j2589 (r : Rules) (d : Data r) : r.good 7515 7660 163 168 0 :=
  r.join (g36_37_46_46 r d) (g37_38_45_45 r d) 7515 7660 (by decide +kernel)
theorem j2590 (r : Rules) (d : Data r) : r.good 7518 7611 173 180 29 :=
  r.join (g38_39_43_43 r d) (g39_40_42_42 r d) 7518 7611 (by decide +kernel)
theorem j2591 (r : Rules) (d : Data r) : r.good 7518 7611 163 180 29 :=
  r.join (j2589 r d) (j2590 r d) 7518 7611 (by decide +kernel)
theorem j2592 (r : Rules) (d : Data r) : r.good 7518 7535 139 180 114 :=
  r.join (j2588 r d) (j2591 r d) 7518 7535 (by decide +kernel)
theorem j2593 (r : Rules) (d : Data r) : r.good 7486 7682 193 198 60 :=
  r.join (g42_43_38_39 r d) (g43_44_38_38 r d) 7486 7682 (by decide +kernel)
theorem j2594 (r : Rules) (d : Data r) : r.good 7486 7601 181 198 119 :=
  r.join (j2525 r d) (j2593 r d) 7486 7601 (by decide +kernel)
theorem j2595 (r : Rules) (d : Data r) : r.good 7491 7561 181 228 241 :=
  r.join (j2594 r d) (j2527 r d) 7491 7561 (by decide +kernel)
theorem j2596 (r : Rules) (d : Data r) : r.good 7518 7535 139 228 355 :=
  r.join (j2592 r d) (j2595 r d) 7518 7535 (by decide +kernel)
theorem j2597 (r : Rules) (d : Data r) : r.good 7453 7709 251 258 32 :=
  r.join (g52_53_29_30 r d) (g53_54_29_29 r d) 7453 7709 (by decide +kernel)
theorem j2598 (r : Rules) (d : Data r) : r.good 7364 7626 263 270 64 :=
  r.join (g54_55_28_28 r d) (g55_56_27_28 r d) 7364 7626 (by decide +kernel)
theorem j2599 (r : Rules) (d : Data r) : r.good 7453 7626 251 270 96 :=
  r.join (j2597 r d) (j2598 r d) 7453 7626 (by decide +kernel)
theorem j2600 (r : Rules) (d : Data r) : r.good 7471 7556 229 270 189 :=
  r.join (j2530 r d) (j2599 r d) 7471 7556 (by decide +kernel)
theorem j2601 (r : Rules) (d : Data r) : r.good 7479 7586 271 284 129 :=
  r.join (g56_58_27_27 r d) (g58_60_26_26 r d) 7479 7586 (by decide +kernel)
theorem j2602 (r : Rules) (d : Data r) : r.good 7512 7674 307 314 99 :=
  r.join (g61_63_24_24 r d) (g63_64_24_24 r d) 7512 7674 (by decide +kernel)
theorem j2603 (r : Rules) (d : Data r) : r.good 7512 7617 293 314 131 :=
  r.join (g60_61_25_25 r d) (j2602 r d) 7512 7617 (by decide +kernel)
theorem j2604 (r : Rules) (d : Data r) : r.good 7512 7586 271 314 260 :=
  r.join (j2601 r d) (j2603 r d) 7512 7586 (by decide +kernel)
theorem j2605 (r : Rules) (d : Data r) : r.good 7512 7556 229 314 449 :=
  r.join (j2600 r d) (j2604 r d) 7512 7556 (by decide +kernel)
theorem j2606 (r : Rules) (d : Data r) : r.good 7518 7535 139 314 804 :=
  r.join (j2596 r d) (j2605 r d) 7518 7535 (by decide +kernel)
theorem j2607 (r : Rules) (d : Data r) : r.good 7518 7535 127 314 859 :=
  r.join (j2586 r d) (j2606 r d) 7518 7535 (by decide +kernel)
theorem j2608 (r : Rules) (d : Data r) : r.good 7463 7793 433 444 105 :=
  r.join (g82_84_17_17 r d) (g84_85_16_17 r d) 7463 7793 (by decide +kernel)
theorem j2609 (r : Rules) (d : Data r) : r.good 7463 7541 419 444 209 :=
  r.join (g79_82_17_17 r d) (j2608 r d) 7463 7541 (by decide +kernel)
theorem j2610 (r : Rules) (d : Data r) : r.good 7485 7663 463 500 212 :=
  r.join (g88_90_16_16 r d) (j2544 r d) 7485 7663 (by decide +kernel)
theorem j2611 (r : Rules) (d : Data r) : r.good 7485 7632 449 500 317 :=
  r.join (g85_88_16_16 r d) (j2610 r d) 7485 7632 (by decide +kernel)
theorem j2612 (r : Rules) (d : Data r) : r.good 7485 7541 419 500 526 :=
  r.join (j2609 r d) (j2611 r d) 7485 7541 (by decide +kernel)
theorem j2613 (r : Rules) (d : Data r) : r.good 7485 7538 317 500 1035 :=
  r.join (j2542 r d) (j2612 r d) 7485 7538 (by decide +kernel)
theorem j2614 (r : Rules) (d : Data r) : r.good 7513 7571 631 684 373 :=
  r.join (g113_122_11_11 r d) (g122_123_11_11 r d) 7513 7571 (by decide +kernel)
theorem j2615 (r : Rules) (d : Data r) : r.good 7513 7571 613 684 484 :=
  r.join (g110_113_12_12 r d) (j2614 r d) 7513 7571 (by decide +kernel)
theorem j2616 (r : Rules) (d : Data r) : r.good 7513 7571 587 684 668 :=
  r.join (g105_110_12_12 r d) (j2615 r d) 7513 7571 (by decide +kernel)
theorem j2617 (r : Rules) (d : Data r) : r.good 7513 7544 503 684 1066 :=
  r.join (j2549 r d) (j2616 r d) 7513 7544 (by decide +kernel)
theorem j2618 (r : Rules) (d : Data r) : r.good 7513 7538 317 684 2101 :=
  r.join (j2613 r d) (j2617 r d) 7513 7538 (by decide +kernel)
theorem j2619 (r : Rules) (d : Data r) : r.good 7518 7535 127 684 2960 :=
  r.join (j2607 r d) (j2618 r d) 7518 7535 (by decide +kernel)
theorem j2620 (r : Rules) (d : Data r) : r.good 7510 7569 691 830 803 :=
  r.join (g123_132_10_10 r d) (j2559 r d) 7510 7569 (by decide +kernel)
theorem j2621 (r : Rules) (d : Data r) : r.good 7496 7550 839 942 587 :=
  r.join (g144_158_8_8 r d) (g158_159_7_8 r d) 7496 7550 (by decide +kernel)
theorem j2622 (r : Rules) (d : Data r) : r.good 7441 7575 947 1064 757 :=
  r.join (g159_172_7_7 r d) (g172_178_7_7 r d) 7441 7575 (by decide +kernel)
theorem j2623 (r : Rules) (d : Data r) : r.good 7496 7550 839 1064 1344 :=
  r.join (j2621 r d) (j2622 r d) 7496 7550 (by decide +kernel)
theorem j2624 (r : Rules) (d : Data r) : r.good 7510 7550 691 1064 2147 :=
  r.join (j2620 r d) (j2623 r d) 7510 7550 (by decide +kernel)
theorem j2625 (r : Rules) (d : Data r) : r.good 7495 7553 1069 1622 3240 :=
  r.join (g178_179_7_7 r d) (j2569 r d) 7495 7553 (by decide +kernel)
theorem j2626 (r : Rules) (d : Data r) : r.good 7510 7550 691 1622 5387 :=
  r.join (j2624 r d) (j2625 r d) 7510 7550 (by decide +kernel)
theorem j2627 (r : Rules) (d : Data r) : r.good 7518 7535 127 1622 8347 :=
  r.join (j2619 r d) (j2626 r d) 7518 7535 (by decide +kernel)
theorem j2628 (r : Rules) (d : Data r) : r.good 7509 9355 2339 2504 1033 :=
  r.join (g344_365_3_3 r d) (g365_367_3_3 r d) 7509 9355 (by decide +kernel)
theorem j2629 (r : Rules) (d : Data r) : r.good 7509 7555 1889 2504 3506 :=
  r.join (g288_344_3_3 r d) (j2628 r d) 7509 7555 (by decide +kernel)
theorem j2630 (r : Rules) (d : Data r) : r.good 7516 7555 1627 2504 4886 :=
  r.join (g256_288_4_4 r d) (j2629 r d) 7516 7555 (by decide +kernel)
theorem j2631 (r : Rules) (d : Data r) : r.good 7516 7555 1627 3674 11605 :=
  r.join (j2630 r d) (g367_512_2_2 r d) 7516 7555 (by decide +kernel)
theorem j2632 (r : Rules) (d : Data r) : r.good 7518 7535 127 3674 19952 :=
  r.join (j2627 r d) (j2631 r d) 7518 7535 (by decide +kernel)
theorem j2633 (r : Rules) (d : Data r) : r.good 7478 11216 3739 3762 94 :=
  r.join (g520_521_2_2 r d) (g521_522_1_2 r d) 7478 11216 (by decide +kernel)
theorem j2634 (r : Rules) (d : Data r) : r.good 7478 11216 3739 3768 141 :=
  r.join (j2633 r d) (g522_523_1_2 r d) 7478 11216 (by decide +kernel)
theorem j2635 (r : Rules) (d : Data r) : r.good 7478 11030 3677 3768 520 :=
  r.join (g512_520_2_2 r d) (j2634 r d) 7478 11030 (by decide +kernel)
theorem j2636 (r : Rules) (d : Data r) : r.good 7478 7537 3677 5852 12496 :=
  r.join (j2635 r d) (g523_768_1_1 r d) 7478 7537 (by decide +kernel)
theorem j2637 (r : Rules) (d : Data r) : r.good 7517 7537 3677 7518 21792 :=
  r.join (j2636 r d) (g768_951_1_1 r d) 7517 7537 (by decide +kernel)
theorem j2638 (r : Rules) (d : Data r) : r.good 7518 7535 127 7518 41744 :=
  r.join (j2632 r d) (j2637 r d) 7518 7535 (by decide +kernel)
theorem block61 (r : Rules) (d : Data r) : r.cover 7520 7535 :=
  r.finish (j2638 r d) 7520 7535 43 (by decide +kernel)
theorem j2639 (r : Rules) (d : Data r) : r.good 7493 7597 127 132 27 :=
  r.join (g29_30_59_59 r d) (g30_31_57_57 r d) 7493 7597 (by decide +kernel)
theorem j2640 (r : Rules) (d : Data r) : r.good 7536 7598 149 158 86 :=
  r.join (g33_35_49_50 r d) (g35_36_48_48 r d) 7536 7598 (by decide +kernel)
theorem j2641 (r : Rules) (d : Data r) : r.good 7536 7598 137 158 114 :=
  r.join (g31_33_54_55 r d) (j2640 r d) 7536 7598 (by decide +kernel)
theorem j2642 (r : Rules) (d : Data r) : r.good 7518 7611 163 180 29 :=
  r.join (g36_38_45_46 r d) (g38_40_42_43 r d) 7518 7611 (by decide +kernel)
theorem j2643 (r : Rules) (d : Data r) : r.good 7527 7601 181 194 89 :=
  r.join (g40_41_41_41 r d) (g41_43_39_39 r d) 7527 7601 (by decide +kernel)
theorem j2644 (r : Rules) (d : Data r) : r.good 7527 7601 163 194 118 :=
  r.join (j2642 r d) (j2643 r d) 7527 7601 (by decide +kernel)
theorem j2645 (r : Rules) (d : Data r) : r.good 7536 7598 137 194 232 :=
  r.join (j2641 r d) (j2644 r d) 7536 7598 (by decide +kernel)
theorem j2646 (r : Rules) (d : Data r) : r.good 7385 7595 197 212 91 :=
  r.join (g43_45_37_38 r d) (g45_46_35_35 r d) 7385 7595 (by decide +kernel)
theorem j2647 (r : Rules) (d : Data r) : r.good 7471 7647 239 258 63 :=
  r.join (g50_52_31_31 r d) (g52_54_29_30 r d) 7471 7647 (by decide +kernel)
theorem j2648 (r : Rules) (d : Data r) : r.good 7471 7581 223 258 156 :=
  r.join (g46_50_32_33 r d) (j2647 r d) 7471 7581 (by decide +kernel)
theorem j2649 (r : Rules) (d : Data r) : r.good 7512 7586 281 314 197 :=
  r.join (g58_60_26_26 r d) (g60_64_24_25 r d) 7512 7586 (by decide +kernel)
theorem j2650 (r : Rules) (d : Data r) : r.good 7512 7586 263 314 326 :=
  r.join (g54_58_27_28 r d) (j2649 r d) 7512 7586 (by decide +kernel)
theorem j2651 (r : Rules) (d : Data r) : r.good 7512 7581 223 314 482 :=
  r.join (j2648 r d) (j2650 r d) 7512 7581 (by decide +kernel)
theorem j2652 (r : Rules) (d : Data r) : r.good 7512 7581 197 314 573 :=
  r.join (j2646 r d) (j2651 r d) 7512 7581 (by decide +kernel)
theorem j2653 (r : Rules) (d : Data r) : r.good 7536 7581 137 314 805 :=
  r.join (j2645 r d) (j2652 r d) 7536 7581 (by decide +kernel)
theorem j2654 (r : Rules) (d : Data r) : r.good 7536 7581 127 314 832 :=
  r.join (j2639 r d) (j2653 r d) 7536 7581 (by decide +kernel)
theorem j2655 (r : Rules) (d : Data r) : r.good 7531 7632 419 480 422 :=
  r.join (g79_85_17_18 r d) (g85_91_15_16 r d) 7531 7632 (by decide +kernel)
theorem j2656 (r : Rules) (d : Data r) : r.good 7531 7579 317 480 897 :=
  r.join (j2501 r d) (j2655 r d) 7531 7579 (by decide +kernel)
theorem j2657 (r : Rules) (d : Data r) : r.good 7531 7579 317 674 1997 :=
  r.join (j2656 r d) (j2505 r d) 7531 7579 (by decide +kernel)
theorem j2658 (r : Rules) (d : Data r) : r.good 7536 7579 127 674 2829 :=
  r.join (j2654 r d) (j2657 r d) 7536 7579 (by decide +kernel)
theorem j2659 (r : Rules) (d : Data r) : r.good 7536 7579 127 1622 8295 :=
  r.join (j2658 r d) (j2512 r d) 7536 7579 (by decide +kernel)
theorem j2660 (r : Rules) (d : Data r) : r.good 7536 7579 127 3674 19901 :=
  r.join (j2659 r d) (j2514 r d) 7536 7579 (by decide +kernel)
theorem j2661 (r : Rules) (d : Data r) : r.good 7529 11030 3677 7530 21897 :=
  r.join (g512_768_1_2 r d) (g768_953_1_1 r d) 7529 11030 (by decide +kernel)
theorem j2662 (r : Rules) (d : Data r) : r.good 7536 7579 127 7530 41798 :=
  r.join (j2660 r d) (j2661 r d) 7536 7579 (by decide +kernel)
theorem block62 (r : Rules) (d : Data r) : r.cover 7536 7550 :=
  r.finish (j2662 r d) 7536 7550 43 (by decide +kernel)
theorem j2663 (r : Rules) (d : Data r) : r.good 7550 7598 149 158 86 :=
  r.join (g33_35_50_50 r d) (g35_36_48_48 r d) 7550 7598 (by decide +kernel)
theorem j2664 (r : Rules) (d : Data r) : r.good 7550 7598 137 158 114 :=
  r.join (g31_33_54_55 r d) (j2663 r d) 7550 7598 (by decide +kernel)
theorem j2665 (r : Rules) (d : Data r) : r.good 7550 7598 137 194 232 :=
  r.join (j2664 r d) (j2644 r d) 7550 7598 (by decide +kernel)
theorem j2666 (r : Rules) (d : Data r) : r.good 7550 7581 137 314 805 :=
  r.join (j2665 r d) (j2652 r d) 7550 7581 (by decide +kernel)
theorem j2667 (r : Rules) (d : Data r) : r.good 7550 7581 127 314 832 :=
  r.join (j2639 r d) (j2666 r d) 7550 7581 (by decide +kernel)
theorem j2668 (r : Rules) (d : Data r) : r.good 7391 7939 379 410 206 :=
  r.join (g73_76_19_20 r d) (g76_79_18_19 r d) 7391 7939 (by decide +kernel)
theorem j2669 (r : Rules) (d : Data r) : r.good 7460 7633 347 410 409 :=
  r.join (g67_73_20_21 r d) (j2668 r d) 7460 7633 (by decide +kernel)
theorem j2670 (r : Rules) (d : Data r) : r.good 7460 7607 317 410 509 :=
  r.join (g64_67_22_23 r d) (j2669 r d) 7460 7607 (by decide +kernel)
theorem j2671 (r : Rules) (d : Data r) : r.good 7531 7607 317 480 931 :=
  r.join (j2670 r d) (j2655 r d) 7531 7607 (by decide +kernel)
theorem j2672 (r : Rules) (d : Data r) : r.good 7531 7607 317 674 2031 :=
  r.join (j2671 r d) (j2505 r d) 7531 7607 (by decide +kernel)
theorem j2673 (r : Rules) (d : Data r) : r.good 7550 7581 127 674 2863 :=
  r.join (j2667 r d) (j2672 r d) 7550 7581 (by decide +kernel)
theorem j2674 (r : Rules) (d : Data r) : r.good 7550 7581 127 1622 8329 :=
  r.join (j2673 r d) (j2512 r d) 7550 7581 (by decide +kernel)
theorem j2675 (r : Rules) (d : Data r) : r.good 7550 7581 127 3674 19935 :=
  r.join (j2674 r d) (j2514 r d) 7550 7581 (by decide +kernel)
theorem j2676 (r : Rules) (d : Data r) : r.good 7549 11030 3677 7550 22103 :=
  r.join (g512_768_1_2 r d) (g768_957_1_1 r d) 7549 11030 (by decide +kernel)
theorem j2677 (r : Rules) (d : Data r) : r.good 7550 7581 127 7550 42038 :=
  r.join (j2675 r d) (j2676 r d) 7550 7581 (by decide +kernel)
theorem block63 (r : Rules) (d : Data r) : r.cover 7551 7580 :=
  r.finish (j2677 r d) 7551 7580 43 (by decide +kernel)
theorem j2678 (r : Rules) (d : Data r) : r.good 7493 7619 127 132 27 :=
  r.join (g29_30_59_59 r d) (g30_31_57_58 r d) 7493 7619 (by decide +kernel)
theorem j2679 (r : Rules) (d : Data r) : r.good 7550 7692 149 158 86 :=
  r.join (g33_35_50_51 r d) (g35_36_48_48 r d) 7550 7692 (by decide +kernel)
theorem j2680 (r : Rules) (d : Data r) : r.good 7550 7671 137 158 114 :=
  r.join (g31_33_54_55 r d) (j2679 r d) 7550 7671 (by decide +kernel)
theorem j2681 (r : Rules) (d : Data r) : r.good 7562 7639 181 200 89 :=
  r.join (g40_41_41_42 r d) (g41_45_38_39 r d) 7562 7639 (by decide +kernel)
theorem j2682 (r : Rules) (d : Data r) : r.good 7562 7611 163 200 118 :=
  r.join (j2642 r d) (j2681 r d) 7562 7611 (by decide +kernel)
theorem j2683 (r : Rules) (d : Data r) : r.good 7562 7611 137 200 232 :=
  r.join (j2680 r d) (j2682 r d) 7562 7611 (by decide +kernel)
theorem j2684 (r : Rules) (d : Data r) : r.good 7491 7804 211 228 61 :=
  r.join (g45_46_35_36 r d) (g46_48_33_34 r d) 7491 7804 (by decide +kernel)
theorem j2685 (r : Rules) (d : Data r) : r.good 7471 7647 229 242 62 :=
  r.join (g48_50_32_33 r d) (g50_52_31_31 r d) 7471 7647 (by decide +kernel)
theorem j2686 (r : Rules) (d : Data r) : r.good 7471 7647 229 258 94 :=
  r.join (j2685 r d) (g52_54_29_30 r d) 7471 7647 (by decide +kernel)
theorem j2687 (r : Rules) (d : Data r) : r.good 7512 7617 281 314 197 :=
  r.join (g58_60_26_27 r d) (g60_64_24_25 r d) 7512 7617 (by decide +kernel)
theorem j2688 (r : Rules) (d : Data r) : r.good 7512 7617 263 314 326 :=
  r.join (g54_58_27_28 r d) (j2687 r d) 7512 7617 (by decide +kernel)
theorem j2689 (r : Rules) (d : Data r) : r.good 7512 7617 229 314 420 :=
  r.join (j2686 r d) (j2688 r d) 7512 7617 (by decide +kernel)
theorem j2690 (r : Rules) (d : Data r) : r.good 7512 7617 211 314 481 :=
  r.join (j2684 r d) (j2689 r d) 7512 7617 (by decide +kernel)
theorem j2691 (r : Rules) (d : Data r) : r.good 7562 7611 137 314 713 :=
  r.join (j2683 r d) (j2690 r d) 7562 7611 (by decide +kernel)
theorem j2692 (r : Rules) (d : Data r) : r.good 7562 7611 127 314 740 :=
  r.join (j2678 r d) (j2691 r d) 7562 7611 (by decide +kernel)
theorem j2693 (r : Rules) (d : Data r) : r.good 7539 7612 317 360 235 :=
  r.join (g64_65_23_24 r d) (g65_71_21_22 r d) 7539 7612 (by decide +kernel)
theorem j2694 (r : Rules) (d : Data r) : r.good 7543 7612 317 398 440 :=
  r.join (j2693 r d) (g71_77_19_20 r d) 7543 7612 (by decide +kernel)
theorem j2695 (r : Rules) (d : Data r) : r.good 7545 7901 439 504 425 :=
  r.join (g83_89_16_17 r d) (g89_95_15_16 r d) 7545 7901 (by decide +kernel)
theorem j2696 (r : Rules) (d : Data r) : r.good 7545 7618 401 504 634 :=
  r.join (g77_83_17_18 r d) (j2695 r d) 7545 7618 (by decide +kernel)
theorem j2697 (r : Rules) (d : Data r) : r.good 7545 7612 317 504 1074 :=
  r.join (j2694 r d) (j2696 r d) 7545 7612 (by decide +kernel)
theorem j2698 (r : Rules) (d : Data r) : r.good 7403 7881 563 674 740 :=
  r.join (g101_111_12_13 r d) (g111_121_11_12 r d) 7403 7881 (by decide +kernel)
theorem j2699 (r : Rules) (d : Data r) : r.good 7403 7634 509 674 957 :=
  r.join (g95_101_13_14 r d) (j2698 r d) 7403 7634 (by decide +kernel)
theorem j2700 (r : Rules) (d : Data r) : r.good 7545 7612 317 674 2031 :=
  r.join (j2697 r d) (j2699 r d) 7545 7612 (by decide +kernel)
theorem j2701 (r : Rules) (d : Data r) : r.good 7562 7611 127 674 2771 :=
  r.join (j2692 r d) (j2700 r d) 7562 7611 (by decide +kernel)
theorem j2702 (r : Rules) (d : Data r) : r.good 7235 8602 1229 1622 2389 :=
  r.join (g199_228_5_6 r d) (g228_256_4_5 r d) 7235 8602 (by decide +kernel)
theorem j2703 (r : Rules) (d : Data r) : r.good 7338 8602 1087 1622 3202 :=
  r.join (g179_199_6_7 r d) (j2702 r d) 7338 8602 (by decide +kernel)
theorem j2704 (r : Rules) (d : Data r) : r.good 7483 8162 907 1622 4237 :=
  r.join (g153_179_7_8 r d) (j2703 r d) 7483 8162 (by decide +kernel)
theorem j2705 (r : Rules) (d : Data r) : r.good 7483 8089 677 1622 5466 :=
  r.join (j2509 r d) (j2704 r d) 7483 8089 (by decide +kernel)
theorem j2706 (r : Rules) (d : Data r) : r.good 7562 7611 127 1622 8237 :=
  r.join (j2701 r d) (j2705 r d) 7562 7611 (by decide +kernel)
theorem j2707 (r : Rules) (d : Data r) : r.good 7562 7611 127 3674 19843 :=
  r.join (j2706 r d) (j2514 r d) 7562 7611 (by decide +kernel)
theorem j2708 (r : Rules) (d : Data r) : r.good 7577 11030 3677 7578 22309 :=
  r.join (g512_768_1_2 r d) (g768_961_1_1 r d) 7577 11030 (by decide +kernel)
theorem j2709 (r : Rules) (d : Data r) : r.good 7577 7611 127 7578 42152 :=
  r.join (j2707 r d) (j2708 r d) 7577 7611 (by decide +kernel)
theorem block64 (r : Rules) (d : Data r) : r.cover 7581 7611 :=
  r.finish (j2709 r d) 7581 7611 43 (by decide +kernel)
theorem j2710 (r : Rules) (d : Data r) : r.good 7598 7728 127 132 27 :=
  r.join (g29_30_59_60 r d) (g30_31_58_58 r d) 7598 7728 (by decide +kernel)
theorem j2711 (r : Rules) (d : Data r) : r.good 7550 7671 137 152 85 :=
  r.join (g31_33_54_55 r d) (g33_35_50_51 r d) 7550 7671 (by decide +kernel)
theorem j2712 (r : Rules) (d : Data r) : r.good 7536 7660 157 168 29 :=
  r.join (g35_36_48_48 r d) (g36_38_45_46 r d) 7536 7660 (by decide +kernel)
theorem j2713 (r : Rules) (d : Data r) : r.good 7550 7660 137 168 114 :=
  r.join (j2711 r d) (j2712 r d) 7550 7660 (by decide +kernel)
theorem j2714 (r : Rules) (d : Data r) : r.good 7562 7682 191 200 121 :=
  r.join (g41_43_39_40 r d) (g43_45_38_38 r d) 7562 7682 (by decide +kernel)
theorem j2715 (r : Rules) (d : Data r) : r.good 7602 7682 179 200 150 :=
  r.join (g39_41_42_42 r d) (j2714 r d) 7602 7682 (by decide +kernel)
theorem j2716 (r : Rules) (d : Data r) : r.good 7612 7682 173 200 179 :=
  r.join (g38_39_44_44 r d) (j2715 r d) 7612 7682 (by decide +kernel)
theorem j2717 (r : Rules) (d : Data r) : r.good 7612 7660 137 200 293 :=
  r.join (j2713 r d) (j2716 r d) 7612 7660 (by decide +kernel)
theorem j2718 (r : Rules) (d : Data r) : r.good 7596 7804 211 228 61 :=
  r.join (g45_46_36_36 r d) (g46_48_33_34 r d) 7596 7804 (by decide +kernel)
theorem j2719 (r : Rules) (d : Data r) : r.good 7532 7780 251 270 96 :=
  r.join (g52_54_29_30 r d) (g54_56_28_29 r d) 7532 7780 (by decide +kernel)
theorem j2720 (r : Rules) (d : Data r) : r.good 7532 7647 229 270 158 :=
  r.join (j2685 r d) (j2719 r d) 7532 7647 (by decide +kernel)
theorem j2721 (r : Rules) (d : Data r) : r.good 7479 7858 271 284 129 :=
  r.join (g56_58_27_28 r d) (g58_60_26_27 r d) 7479 7858 (by decide +kernel)
theorem j2722 (r : Rules) (d : Data r) : r.good 7479 7858 271 294 161 :=
  r.join (j2721 r d) (g60_61_25_26 r d) 7479 7858 (by decide +kernel)
theorem j2723 (r : Rules) (d : Data r) : r.good 7532 7647 229 294 319 :=
  r.join (j2720 r d) (j2722 r d) 7532 7647 (by decide +kernel)
theorem j2724 (r : Rules) (d : Data r) : r.good 7596 7647 211 294 380 :=
  r.join (j2718 r d) (j2723 r d) 7596 7647 (by decide +kernel)
theorem j2725 (r : Rules) (d : Data r) : r.good 7612 7647 137 294 673 :=
  r.join (j2717 r d) (j2724 r d) 7612 7647 (by decide +kernel)
theorem j2726 (r : Rules) (d : Data r) : r.good 7612 7647 127 294 700 :=
  r.join (j2710 r d) (j2725 r d) 7612 7647 (by decide +kernel)
theorem j2727 (r : Rules) (d : Data r) : r.good 7414 7943 331 354 168 :=
  r.join (g65_67_22_23 r d) (g67_70_21_22 r d) 7414 7943 (by decide +kernel)
theorem j2728 (r : Rules) (d : Data r) : r.good 7608 7674 307 354 300 :=
  r.join (g61_65_24_24 r d) (j2727 r d) 7608 7674 (by decide +kernel)
theorem j2729 (r : Rules) (d : Data r) : r.good 7460 7897 359 410 308 :=
  r.join (g70_73_20_21 r d) (j2668 r d) 7460 7897 (by decide +kernel)
theorem j2730 (r : Rules) (d : Data r) : r.good 7608 7674 307 410 608 :=
  r.join (j2728 r d) (j2729 r d) 7608 7674 (by decide +kernel)
theorem j2731 (r : Rules) (d : Data r) : r.good 7485 7870 449 500 318 :=
  r.join (g85_88_16_17 r d) (g88_94_15_16 r d) 7485 7870 (by decide +kernel)
theorem j2732 (r : Rules) (d : Data r) : r.good 7531 7870 419 500 528 :=
  r.join (g79_85_17_18 r d) (j2731 r d) 7531 7870 (by decide +kernel)
theorem j2733 (r : Rules) (d : Data r) : r.good 7319 7844 503 564 288 :=
  r.join (g94_97_14_15 r d) (g97_102_13_14 r d) 7319 7844 (by decide +kernel)
theorem j2734 (r : Rules) (d : Data r) : r.good 7404 7844 503 674 992 :=
  r.join (j2733 r d) (j2504 r d) 7404 7844 (by decide +kernel)
theorem j2735 (r : Rules) (d : Data r) : r.good 7531 7844 419 674 1520 :=
  r.join (j2732 r d) (j2734 r d) 7531 7844 (by decide +kernel)
theorem j2736 (r : Rules) (d : Data r) : r.good 7608 7674 307 674 2128 :=
  r.join (j2730 r d) (j2735 r d) 7608 7674 (by decide +kernel)
theorem j2737 (r : Rules) (d : Data r) : r.good 7612 7647 127 674 2828 :=
  r.join (j2726 r d) (j2736 r d) 7612 7647 (by decide +kernel)
theorem j2738 (r : Rules) (d : Data r) : r.good 7612 7647 127 1622 8294 :=
  r.join (j2737 r d) (j2705 r d) 7612 7647 (by decide +kernel)
theorem j2739 (r : Rules) (d : Data r) : r.good 7612 7647 127 3674 19900 :=
  r.join (j2738 r d) (j2514 r d) 7612 7647 (by decide +kernel)
theorem j2740 (r : Rules) (d : Data r) : r.good 7607 11030 3677 7608 22567 :=
  r.join (g512_768_1_2 r d) (g768_966_1_1 r d) 7607 11030 (by decide +kernel)
theorem j2741 (r : Rules) (d : Data r) : r.good 7612 7647 127 7608 42467 :=
  r.join (j2739 r d) (j2740 r d) 7612 7647 (by decide +kernel)
theorem block65 (r : Rules) (d : Data r) : r.cover 7612 7641 :=
  r.finish (j2741 r d) 7612 7641 43 (by decide +kernel)
theorem j2742 (r : Rules) (d : Data r) : r.good 7598 7728 131 138 28 :=
  r.join (g30_31_58_58 r d) (g31_32_55_56 r d) 7598 7728 (by decide +kernel)
theorem j2743 (r : Rules) (d : Data r) : r.good 7620 7728 127 138 55 :=
  r.join (g29_30_60_60 r d) (j2742 r d) 7620 7728 (by decide +kernel)
theorem j2744 (r : Rules) (d : Data r) : r.good 7550 7692 139 158 86 :=
  r.join (g32_33_54_55 r d) (j2679 r d) 7550 7692 (by decide +kernel)
theorem j2745 (r : Rules) (d : Data r) : r.good 7612 7681 163 174 29 :=
  r.join (g36_37_46_47 r d) (g37_39_44_45 r d) 7612 7681 (by decide +kernel)
theorem j2746 (r : Rules) (d : Data r) : r.good 7612 7681 139 174 115 :=
  r.join (j2744 r d) (j2745 r d) 7612 7681 (by decide +kernel)
theorem j2747 (r : Rules) (d : Data r) : r.good 7602 7696 179 194 89 :=
  r.join (g39_41_42_42 r d) (g41_43_39_40 r d) 7602 7696 (by decide +kernel)
theorem j2748 (r : Rules) (d : Data r) : r.good 7596 7682 197 228 122 :=
  r.join (g43_45_38_38 r d) (j2718 r d) 7596 7682 (by decide +kernel)
theorem j2749 (r : Rules) (d : Data r) : r.good 7602 7682 179 228 211 :=
  r.join (j2747 r d) (j2748 r d) 7602 7682 (by decide +kernel)
theorem j2750 (r : Rules) (d : Data r) : r.good 7612 7681 139 228 326 :=
  r.join (j2746 r d) (j2749 r d) 7612 7681 (by decide +kernel)
theorem j2751 (r : Rules) (d : Data r) : r.good 7471 7785 229 242 62 :=
  r.join (g48_50_32_33 r d) (g50_52_31_32 r d) 7471 7785 (by decide +kernel)
theorem j2752 (r : Rules) (d : Data r) : r.good 7532 7780 229 270 158 :=
  r.join (j2751 r d) (j2719 r d) 7532 7780 (by decide +kernel)
theorem j2753 (r : Rules) (d : Data r) : r.good 7641 7858 271 294 161 :=
  r.join (g56_60_27_28 r d) (g60_61_26_26 r d) 7641 7858 (by decide +kernel)
theorem j2754 (r : Rules) (d : Data r) : r.good 7641 7780 229 294 319 :=
  r.join (j2752 r d) (j2753 r d) 7641 7780 (by decide +kernel)
theorem j2755 (r : Rules) (d : Data r) : r.good 7641 7681 139 294 645 :=
  r.join (j2750 r d) (j2754 r d) 7641 7681 (by decide +kernel)
theorem j2756 (r : Rules) (d : Data r) : r.good 7641 7681 127 294 700 :=
  r.join (j2743 r d) (j2755 r d) 7641 7681 (by decide +kernel)
theorem j2757 (r : Rules) (d : Data r) : r.good 7634 7674 307 348 232 :=
  r.join (g61_65_24_24 r d) (g65_68_22_23 r d) 7634 7674 (by decide +kernel)
theorem j2758 (r : Rules) (d : Data r) : r.good 7543 8019 383 420 207 :=
  r.join (g74_77_19_20 r d) (g77_80_18_19 r d) 7543 8019 (by decide +kernel)
theorem j2759 (r : Rules) (d : Data r) : r.good 7580 7677 349 420 411 :=
  r.join (g68_74_20_21 r d) (j2758 r d) 7580 7677 (by decide +kernel)
theorem j2760 (r : Rules) (d : Data r) : r.good 7634 7674 307 420 643 :=
  r.join (j2757 r d) (j2759 r d) 7634 7674 (by decide +kernel)
theorem j2761 (r : Rules) (d : Data r) : r.good 7633 7768 421 488 422 :=
  r.join (g80_86_17_18 r d) (g86_92_15_16 r d) 7633 7768 (by decide +kernel)
theorem j2762 (r : Rules) (d : Data r) : r.good 7397 7855 491 570 397 :=
  r.join (g92_98_14_15 r d) (g98_103_13_14 r d) 7397 7855 (by decide +kernel)
theorem j2763 (r : Rules) (d : Data r) : r.good 7447 7993 571 678 704 :=
  r.join (g103_113_12_13 r d) (g113_122_11_12 r d) 7447 7993 (by decide +kernel)
theorem j2764 (r : Rules) (d : Data r) : r.good 7447 7855 491 678 1101 :=
  r.join (j2762 r d) (j2763 r d) 7447 7855 (by decide +kernel)
theorem j2765 (r : Rules) (d : Data r) : r.good 7633 7768 421 678 1523 :=
  r.join (j2761 r d) (j2764 r d) 7633 7768 (by decide +kernel)
theorem j2766 (r : Rules) (d : Data r) : r.good 7634 7674 307 678 2166 :=
  r.join (j2760 r d) (j2765 r d) 7634 7674 (by decide +kernel)
theorem j2767 (r : Rules) (d : Data r) : r.good 7641 7674 127 678 2866 :=
  r.join (j2756 r d) (j2766 r d) 7641 7674 (by decide +kernel)
theorem j2768 (r : Rules) (d : Data r) : r.good 7281 8109 751 908 891 :=
  r.join (g131_139_9_10 r d) (g139_154_8_9 r d) 7281 8109 (by decide +kernel)
theorem j2769 (r : Rules) (d : Data r) : r.good 7430 8109 683 908 1232 :=
  r.join (g122_131_10_11 r d) (j2768 r d) 7430 8109 (by decide +kernel)
theorem j2770 (r : Rules) (d : Data r) : r.good 7338 8602 1091 1622 3161 :=
  r.join (g180_199_6_7 r d) (j2702 r d) 7338 8602 (by decide +kernel)
theorem j2771 (r : Rules) (d : Data r) : r.good 7609 8198 911 1622 4197 :=
  r.join (g154_180_7_8 r d) (j2770 r d) 7609 8198 (by decide +kernel)
theorem j2772 (r : Rules) (d : Data r) : r.good 7609 8109 683 1622 5429 :=
  r.join (j2769 r d) (j2771 r d) 7609 8109 (by decide +kernel)
theorem j2773 (r : Rules) (d : Data r) : r.good 7641 7674 127 1622 8295 :=
  r.join (j2767 r d) (j2772 r d) 7641 7674 (by decide +kernel)
theorem j2774 (r : Rules) (d : Data r) : r.good 7641 7674 127 3674 19901 :=
  r.join (j2773 r d) (j2514 r d) 7641 7674 (by decide +kernel)
theorem j2775 (r : Rules) (d : Data r) : r.good 7639 11030 3677 7640 22670 :=
  r.join (g512_768_1_2 r d) (g768_968_1_1 r d) 7639 11030 (by decide +kernel)
theorem j2776 (r : Rules) (d : Data r) : r.good 7641 7674 127 7640 42571 :=
  r.join (j2774 r d) (j2775 r d) 7641 7674 (by decide +kernel)
theorem block66 (r : Rules) (d : Data r) : r.cover 7642 7672 :=
  r.finish (j2776 r d) 7642 7672 43 (by decide +kernel)
theorem j2777 (r : Rules) (d : Data r) : r.good 7620 7728 127 132 27 :=
  r.join (g29_30_60_60 r d) (g30_31_58_58 r d) 7620 7728 (by decide +kernel)
theorem j2778 (r : Rules) (d : Data r) : r.good 7645 7747 137 152 113 :=
  r.join (g31_33_55_56 r d) (g33_35_50_51 r d) 7645 7747 (by decide +kernel)
theorem j2779 (r : Rules) (d : Data r) : r.good 7661 7823 157 164 58 :=
  r.join (g35_36_48_49 r d) (g36_37_47_47 r d) 7661 7823 (by decide +kernel)
theorem j2780 (r : Rules) (d : Data r) : r.good 7661 7747 137 164 171 :=
  r.join (j2778 r d) (j2779 r d) 7661 7747 (by decide +kernel)
theorem j2781 (r : Rules) (d : Data r) : r.good 7612 7784 167 174 29 :=
  r.join (g37_38_45_46 r d) (g38_39_44_44 r d) 7612 7784 (by decide +kernel)
theorem j2782 (r : Rules) (d : Data r) : r.good 7602 7830 179 194 89 :=
  r.join (g39_41_42_43 r d) (g41_43_39_40 r d) 7602 7830 (by decide +kernel)
theorem j2783 (r : Rules) (d : Data r) : r.good 7612 7784 167 194 118 :=
  r.join (j2781 r d) (j2782 r d) 7612 7784 (by decide +kernel)
theorem j2784 (r : Rules) (d : Data r) : r.good 7661 7747 137 194 289 :=
  r.join (j2780 r d) (j2783 r d) 7661 7747 (by decide +kernel)
theorem j2785 (r : Rules) (d : Data r) : r.good 7596 7804 197 228 91 :=
  r.join (g43_45_38_39 r d) (j2718 r d) 7596 7804 (by decide +kernel)
theorem j2786 (r : Rules) (d : Data r) : r.good 7641 7780 197 294 410 :=
  r.join (j2785 r d) (j2754 r d) 7641 7780 (by decide +kernel)
theorem j2787 (r : Rules) (d : Data r) : r.good 7661 7747 137 294 699 :=
  r.join (j2784 r d) (j2786 r d) 7661 7747 (by decide +kernel)
theorem j2788 (r : Rules) (d : Data r) : r.good 7661 7728 127 294 726 :=
  r.join (j2777 r d) (j2787 r d) 7661 7728 (by decide +kernel)
theorem j2789 (r : Rules) (d : Data r) : r.good 7634 7943 307 348 232 :=
  r.join (g61_65_24_25 r d) (g65_68_22_23 r d) 7634 7943 (by decide +kernel)
theorem j2790 (r : Rules) (d : Data r) : r.good 7543 7706 367 420 309 :=
  r.join (g71_77_19_20 r d) (g77_80_18_19 r d) 7543 7706 (by decide +kernel)
theorem j2791 (r : Rules) (d : Data r) : r.good 7543 7706 349 420 410 :=
  r.join (g68_71_21_22 r d) (j2790 r d) 7543 7706 (by decide +kernel)
theorem j2792 (r : Rules) (d : Data r) : r.good 7634 7706 307 420 642 :=
  r.join (j2789 r d) (j2791 r d) 7634 7706 (by decide +kernel)
theorem j2793 (r : Rules) (d : Data r) : r.good 7634 7706 307 678 2165 :=
  r.join (j2792 r d) (j2765 r d) 7634 7706 (by decide +kernel)
theorem j2794 (r : Rules) (d : Data r) : r.good 7661 7706 127 678 2891 :=
  r.join (j2788 r d) (j2793 r d) 7661 7706 (by decide +kernel)
theorem j2795 (r : Rules) (d : Data r) : r.good 7661 7706 127 1622 8320 :=
  r.join (j2794 r d) (j2772 r d) 7661 7706 (by decide +kernel)
theorem j2796 (r : Rules) (d : Data r) : r.good 7661 7706 127 3674 19926 :=
  r.join (j2795 r d) (j2514 r d) 7661 7706 (by decide +kernel)
theorem j2797 (r : Rules) (d : Data r) : r.good 7673 11030 3677 7674 22877 :=
  r.join (g512_768_1_2 r d) (g768_972_1_1 r d) 7673 11030 (by decide +kernel)
theorem j2798 (r : Rules) (d : Data r) : r.good 7673 7706 127 7674 42803 :=
  r.join (j2796 r d) (j2797 r d) 7673 7706 (by decide +kernel)
theorem block67 (r : Rules) (d : Data r) : r.cover 7673 7702 :=
  r.finish (j2798 r d) 7673 7702 43 (by decide +kernel)
theorem j2799 (r : Rules) (d : Data r) : r.good 7620 7859 127 132 27 :=
  r.join (g29_30_60_61 r d) (g30_31_58_59 r d) 7620 7859 (by decide +kernel)
theorem j2800 (r : Rules) (d : Data r) : r.good 7701 7849 149 158 86 :=
  r.join (g33_35_51_52 r d) (g35_36_49_49 r d) 7701 7849 (by decide +kernel)
theorem j2801 (r : Rules) (d : Data r) : r.good 7701 7808 137 158 142 :=
  r.join (g31_33_55_56 r d) (j2800 r d) 7701 7808 (by decide +kernel)
theorem j2802 (r : Rules) (d : Data r) : r.good 7697 7784 163 180 88 :=
  r.join (g36_38_46_47 r d) (g38_40_43_44 r d) 7697 7784 (by decide +kernel)
theorem j2803 (r : Rules) (d : Data r) : r.good 7602 7782 181 194 89 :=
  r.join (g40_41_42_42 r d) (g41_43_39_40 r d) 7602 7782 (by decide +kernel)
theorem j2804 (r : Rules) (d : Data r) : r.good 7697 7782 163 194 177 :=
  r.join (j2802 r d) (j2803 r d) 7697 7782 (by decide +kernel)
theorem j2805 (r : Rules) (d : Data r) : r.good 7701 7782 137 194 319 :=
  r.join (j2801 r d) (j2804 r d) 7701 7782 (by decide +kernel)
theorem j2806 (r : Rules) (d : Data r) : r.good 7596 7806 197 212 60 :=
  r.join (g43_45_38_39 r d) (g45_46_36_36 r d) 7596 7806 (by decide +kernel)
theorem j2807 (r : Rules) (d : Data r) : r.good 7471 7780 239 258 63 :=
  r.join (g50_52_31_32 r d) (g52_54_29_30 r d) 7471 7780 (by decide +kernel)
theorem j2808 (r : Rules) (d : Data r) : r.good 7689 7780 223 258 125 :=
  r.join (g46_50_33_34 r d) (j2807 r d) 7689 7780 (by decide +kernel)
theorem j2809 (r : Rules) (d : Data r) : r.good 7675 7858 271 308 161 :=
  r.join (g56_60_27_28 r d) (g60_62_25_26 r d) 7675 7858 (by decide +kernel)
theorem j2810 (r : Rules) (d : Data r) : r.good 7675 7858 263 308 225 :=
  r.join (g54_56_28_29 r d) (j2809 r d) 7675 7858 (by decide +kernel)
theorem j2811 (r : Rules) (d : Data r) : r.good 7689 7780 223 308 350 :=
  r.join (j2808 r d) (j2810 r d) 7689 7780 (by decide +kernel)
theorem j2812 (r : Rules) (d : Data r) : r.good 7689 7780 197 308 410 :=
  r.join (j2806 r d) (j2811 r d) 7689 7780 (by decide +kernel)
theorem j2813 (r : Rules) (d : Data r) : r.good 7701 7780 137 308 729 :=
  r.join (j2805 r d) (j2812 r d) 7701 7780 (by decide +kernel)
theorem j2814 (r : Rules) (d : Data r) : r.good 7701 7780 127 308 756 :=
  r.join (j2799 r d) (j2813 r d) 7701 7780 (by decide +kernel)
theorem j2815 (r : Rules) (d : Data r) : r.good 7678 7774 311 350 233 :=
  r.join (g62_66_23_24 r d) (g66_69_22_23 r d) 7678 7774 (by decide +kernel)
theorem j2816 (r : Rules) (d : Data r) : r.good 7578 7779 389 440 278 :=
  r.join (g75_81_18_19 r d) (g81_84_17_18 r d) 7578 7779 (by decide +kernel)
theorem j2817 (r : Rules) (d : Data r) : r.good 7660 7765 353 440 482 :=
  r.join (g69_75_20_21 r d) (j2816 r d) 7660 7765 (by decide +kernel)
theorem j2818 (r : Rules) (d : Data r) : r.good 7678 7765 311 440 715 :=
  r.join (j2815 r d) (j2817 r d) 7678 7765 (by decide +kernel)
theorem j2819 (r : Rules) (d : Data r) : r.good 7635 7973 443 510 426 :=
  r.join (g84_90_16_17 r d) (g90_96_15_16 r d) 7635 7973 (by decide +kernel)
theorem j2820 (r : Rules) (d : Data r) : r.good 7631 7814 521 614 548 :=
  r.join (g96_106_13_14 r d) (g106_111_12_13 r d) 7631 7814 (by decide +kernel)
theorem j2821 (r : Rules) (d : Data r) : r.good 7631 7814 521 674 921 :=
  r.join (j2820 r d) (g111_121_11_12 r d) 7631 7814 (by decide +kernel)
theorem j2822 (r : Rules) (d : Data r) : r.good 7635 7814 443 674 1347 :=
  r.join (j2819 r d) (j2821 r d) 7635 7814 (by decide +kernel)
theorem j2823 (r : Rules) (d : Data r) : r.good 7678 7765 311 674 2062 :=
  r.join (j2818 r d) (j2822 r d) 7678 7765 (by decide +kernel)
theorem j2824 (r : Rules) (d : Data r) : r.good 7701 7765 127 674 2818 :=
  r.join (j2814 r d) (j2823 r d) 7701 7765 (by decide +kernel)
theorem j2825 (r : Rules) (d : Data r) : r.good 7677 8172 743 948 1165 :=
  r.join (g130_146_9_10 r d) (g146_160_8_9 r d) 7677 8172 (by decide +kernel)
theorem j2826 (r : Rules) (d : Data r) : r.good 7677 8123 677 948 1505 :=
  r.join (g121_130_10_11 r d) (j2825 r d) 7677 8123 (by decide +kernel)
theorem j2827 (r : Rules) (d : Data r) : r.good 7145 8308 1187 1622 2634 :=
  r.join (g193_225_5_6 r d) (g225_256_4_5 r d) 7145 8308 (by decide +kernel)
theorem j2828 (r : Rules) (d : Data r) : r.good 7145 8263 1033 1622 3482 :=
  r.join (g172_193_6_7 r d) (j2827 r d) 7145 8263 (by decide +kernel)
theorem j2829 (r : Rules) (d : Data r) : r.good 7217 8263 953 1622 3959 :=
  r.join (g160_172_7_8 r d) (j2828 r d) 7217 8263 (by decide +kernel)
theorem j2830 (r : Rules) (d : Data r) : r.good 7677 8123 677 1622 5464 :=
  r.join (j2826 r d) (j2829 r d) 7677 8123 (by decide +kernel)
theorem j2831 (r : Rules) (d : Data r) : r.good 7701 7765 127 1622 8282 :=
  r.join (j2824 r d) (j2830 r d) 7701 7765 (by decide +kernel)
theorem j2832 (r : Rules) (d : Data r) : r.good 7701 7765 127 3674 19888 :=
  r.join (j2831 r d) (j2514 r d) 7701 7765 (by decide +kernel)
theorem j2833 (r : Rules) (d : Data r) : r.good 7703 11030 3677 7704 23135 :=
  r.join (g512_768_1_2 r d) (g768_977_1_1 r d) 7703 11030 (by decide +kernel)
theorem j2834 (r : Rules) (d : Data r) : r.good 7703 7765 127 7704 43023 :=
  r.join (j2832 r d) (j2833 r d) 7703 7765 (by decide +kernel)
theorem block68 (r : Rules) (d : Data r) : r.cover 7703 7763 :=
  r.finish (j2834 r d) 7703 7763 43 (by decide +kernel)
theorem j2835 (r : Rules) (d : Data r) : r.good 7729 7859 131 138 28 :=
  r.join (g30_31_59_59 r d) (g31_32_56_57 r d) 7729 7859 (by decide +kernel)
theorem j2836 (r : Rules) (d : Data r) : r.good 7747 7859 127 138 55 :=
  r.join (g29_30_61_61 r d) (j2835 r d) 7747 7859 (by decide +kernel)
theorem j2837 (r : Rules) (d : Data r) : r.good 7701 7849 139 158 114 :=
  r.join (g32_33_55_56 r d) (j2800 r d) 7701 7849 (by decide +kernel)
theorem j2838 (r : Rules) (d : Data r) : r.good 7682 7848 163 168 58 :=
  r.join (g36_37_47_48 r d) (g37_38_46_46 r d) 7682 7848 (by decide +kernel)
theorem j2839 (r : Rules) (d : Data r) : r.good 7682 7848 163 174 87 :=
  r.join (j2838 r d) (g38_39_44_45 r d) 7682 7848 (by decide +kernel)
theorem j2840 (r : Rules) (d : Data r) : r.good 7701 7848 139 174 201 :=
  r.join (j2837 r d) (j2839 r d) 7701 7848 (by decide +kernel)
theorem j2841 (r : Rules) (d : Data r) : r.good 7761 7830 179 200 120 :=
  r.join (g39_41_42_43 r d) (g41_45_39_40 r d) 7761 7830 (by decide +kernel)
theorem j2842 (r : Rules) (d : Data r) : r.good 7718 8017 211 228 61 :=
  r.join (g45_46_36_37 r d) (g46_48_34_35 r d) 7718 8017 (by decide +kernel)
theorem j2843 (r : Rules) (d : Data r) : r.good 7761 7830 179 228 181 :=
  r.join (j2841 r d) (j2842 r d) 7761 7830 (by decide +kernel)
theorem j2844 (r : Rules) (d : Data r) : r.good 7761 7830 139 228 382 :=
  r.join (j2840 r d) (j2843 r d) 7761 7830 (by decide +kernel)
theorem j2845 (r : Rules) (d : Data r) : r.good 7712 7886 229 242 62 :=
  r.join (g48_50_33_34 r d) (g50_52_32_32 r d) 7712 7886 (by decide +kernel)
theorem j2846 (r : Rules) (d : Data r) : r.good 7712 7886 229 258 94 :=
  r.join (j2845 r d) (g52_54_30_31 r d) 7712 7886 (by decide +kernel)
theorem j2847 (r : Rules) (d : Data r) : r.good 7756 7867 263 284 194 :=
  r.join (g54_58_28_29 r d) (g58_60_27_27 r d) 7756 7867 (by decide +kernel)
theorem j2848 (r : Rules) (d : Data r) : r.good 7675 7910 293 314 98 :=
  r.join (g60_62_25_26 r d) (g62_64_24_25 r d) 7675 7910 (by decide +kernel)
theorem j2849 (r : Rules) (d : Data r) : r.good 7756 7867 263 314 292 :=
  r.join (j2847 r d) (j2848 r d) 7756 7867 (by decide +kernel)
theorem j2850 (r : Rules) (d : Data r) : r.good 7756 7867 229 314 386 :=
  r.join (j2846 r d) (j2849 r d) 7756 7867 (by decide +kernel)
theorem j2851 (r : Rules) (d : Data r) : r.good 7761 7830 139 314 768 :=
  r.join (j2844 r d) (j2850 r d) 7761 7830 (by decide +kernel)
theorem j2852 (r : Rules) (d : Data r) : r.good 7761 7830 127 314 823 :=
  r.join (j2836 r d) (j2851 r d) 7761 7830 (by decide +kernel)
theorem j2853 (r : Rules) (d : Data r) : r.good 7751 7924 317 354 201 :=
  r.join (g64_67_23_24 r d) (g67_70_21_22 r d) 7751 7924 (by decide +kernel)
theorem j2854 (r : Rules) (d : Data r) : r.good 7460 7897 359 390 205 :=
  r.join (g70_73_20_21 r d) (g73_76_19_20 r d) 7460 7897 (by decide +kernel)
theorem j2855 (r : Rules) (d : Data r) : r.good 7751 7897 317 390 406 :=
  r.join (j2853 r d) (j2854 r d) 7751 7897 (by decide +kernel)
theorem j2856 (r : Rules) (d : Data r) : r.good 7758 7939 397 444 313 :=
  r.join (g76_82_18_19 r d) (g82_85_17_18 r d) 7758 7939 (by decide +kernel)
theorem j2857 (r : Rules) (d : Data r) : r.good 7664 8081 449 500 319 :=
  r.join (g85_91_16_17 r d) (g91_94_15_16 r d) 7664 8081 (by decide +kernel)
theorem j2858 (r : Rules) (d : Data r) : r.good 7758 7939 397 500 632 :=
  r.join (j2856 r d) (j2857 r d) 7758 7939 (by decide +kernel)
theorem j2859 (r : Rules) (d : Data r) : r.good 7758 7897 317 500 1038 :=
  r.join (j2855 r d) (j2858 r d) 7758 7897 (by decide +kernel)
theorem j2860 (r : Rules) (d : Data r) : r.good 7658 8047 503 578 398 :=
  r.join (g94_100_14_15 r d) (g100_105_13_14 r d) 7658 8047 (by decide +kernel)
theorem j2861 (r : Rules) (d : Data r) : r.good 7692 8217 587 692 707 :=
  r.join (g105_115_12_13 r d) (g115_124_11_12 r d) 7692 8217 (by decide +kernel)
theorem j2862 (r : Rules) (d : Data r) : r.good 7692 8047 503 692 1105 :=
  r.join (j2860 r d) (j2861 r d) 7692 8047 (by decide +kernel)
theorem j2863 (r : Rules) (d : Data r) : r.good 7758 7897 317 692 2143 :=
  r.join (j2859 r d) (j2862 r d) 7758 7897 (by decide +kernel)
theorem j2864 (r : Rules) (d : Data r) : r.good 7761 7830 127 692 2966 :=
  r.join (j2852 r d) (j2863 r d) 7761 7830 (by decide +kernel)
theorem j2865 (r : Rules) (d : Data r) : r.good 7389 8229 761 920 893 :=
  r.join (g133_141_9_10 r d) (g141_156_8_9 r d) 7389 8229 (by decide +kernel)
theorem j2866 (r : Rules) (d : Data r) : r.good 7570 8229 701 920 1235 :=
  r.join (g124_133_10_11 r d) (j2865 r d) 7570 8229 (by decide +kernel)
theorem j2867 (r : Rules) (d : Data r) : r.good 7235 8616 1231 1622 2347 :=
  r.join (g200_228_5_6 r d) (g228_256_4_5 r d) 7235 8616 (by decide +kernel)
theorem j2868 (r : Rules) (d : Data r) : r.good 7374 8616 1093 1622 3120 :=
  r.join (g181_200_6_7 r d) (j2867 r d) 7374 8616 (by decide +kernel)
theorem j2869 (r : Rules) (d : Data r) : r.good 7637 8360 929 1622 4117 :=
  r.join (g156_181_7_8 r d) (j2868 r d) 7637 8360 (by decide +kernel)
theorem j2870 (r : Rules) (d : Data r) : r.good 7637 8229 701 1622 5352 :=
  r.join (j2866 r d) (j2869 r d) 7637 8229 (by decide +kernel)
theorem j2871 (r : Rules) (d : Data r) : r.good 7761 7830 127 1622 8318 :=
  r.join (j2864 r d) (j2870 r d) 7761 7830 (by decide +kernel)
theorem j2872 (r : Rules) (d : Data r) : r.good 7761 7830 127 3674 19924 :=
  r.join (j2871 r d) (j2514 r d) 7761 7830 (by decide +kernel)
theorem j2873 (r : Rules) (d : Data r) : r.good 7759 11030 3677 7760 23497 :=
  r.join (g512_768_1_2 r d) (g768_984_1_1 r d) 7759 11030 (by decide +kernel)
theorem j2874 (r : Rules) (d : Data r) : r.good 7761 7830 127 7760 43421 :=
  r.join (j2872 r d) (j2873 r d) 7761 7830 (by decide +kernel)
theorem block69 (r : Rules) (d : Data r) : r.cover 7764 7824 :=
  r.finish (j2874 r d) 7764 7824 43 (by decide +kernel)
theorem j2875 (r : Rules) (d : Data r) : r.good 7809 7945 131 138 28 :=
  r.join (g30_31_59_60 r d) (g31_32_57_57 r d) 7809 7945 (by decide +kernel)
theorem j2876 (r : Rules) (d : Data r) : r.good 7809 7945 127 138 55 :=
  r.join (g29_30_61_62 r d) (j2875 r d) 7809 7945 (by decide +kernel)
theorem j2877 (r : Rules) (d : Data r) : r.good 7784 7896 139 150 56 :=
  r.join (g32_33_56_56 r d) (g33_34_52_52 r d) 7784 7896 (by decide +kernel)
theorem j2878 (r : Rules) (d : Data r) : r.good 7701 8002 151 158 57 :=
  r.join (g34_35_51_52 r d) (g35_36_49_50 r d) 7701 8002 (by decide +kernel)
theorem j2879 (r : Rules) (d : Data r) : r.good 7784 7896 139 158 113 :=
  r.join (j2877 r d) (j2878 r d) 7784 7896 (by decide +kernel)
theorem j2880 (r : Rules) (d : Data r) : r.good 7824 7986 163 168 58 :=
  r.join (g36_37_48_48 r d) (g37_38_46_47 r d) 7824 7986 (by decide +kernel)
theorem j2881 (r : Rules) (d : Data r) : r.good 7785 7957 173 180 58 :=
  r.join (g38_39_45_45 r d) (g39_40_43_44 r d) 7785 7957 (by decide +kernel)
theorem j2882 (r : Rules) (d : Data r) : r.good 7824 7957 163 180 116 :=
  r.join (j2880 r d) (j2881 r d) 7824 7957 (by decide +kernel)
theorem j2883 (r : Rules) (d : Data r) : r.good 7824 7896 139 180 229 :=
  r.join (j2879 r d) (j2882 r d) 7824 7896 (by decide +kernel)
theorem j2884 (r : Rules) (d : Data r) : r.good 7783 7963 181 192 29 :=
  r.join (g40_41_43_43 r d) (g41_42_40_41 r d) 7783 7963 (by decide +kernel)
theorem j2885 (r : Rules) (d : Data r) : r.good 7720 7912 193 198 60 :=
  r.join (g42_43_40_40 r d) (g43_44_39_40 r d) 7720 7912 (by decide +kernel)
theorem j2886 (r : Rules) (d : Data r) : r.good 7783 7912 181 198 89 :=
  r.join (j2884 r d) (j2885 r d) 7783 7912 (by decide +kernel)
theorem j2887 (r : Rules) (d : Data r) : r.good 7807 7959 199 212 30 :=
  r.join (g44_45_39_39 r d) (g45_46_37_37 r d) 7807 7959 (by decide +kernel)
theorem j2888 (r : Rules) (d : Data r) : r.good 7807 7959 199 224 61 :=
  r.join (j2887 r d) (g46_47_35_35 r d) 7807 7959 (by decide +kernel)
theorem j2889 (r : Rules) (d : Data r) : r.good 7807 7912 181 224 150 :=
  r.join (j2886 r d) (j2888 r d) 7807 7912 (by decide +kernel)
theorem j2890 (r : Rules) (d : Data r) : r.good 7824 7896 139 224 379 :=
  r.join (j2883 r d) (j2889 r d) 7824 7896 (by decide +kernel)
theorem j2891 (r : Rules) (d : Data r) : r.good 7712 7886 233 242 31 :=
  r.join (g49_50_33_33 r d) (g50_52_32_32 r d) 7712 7886 (by decide +kernel)
theorem j2892 (r : Rules) (d : Data r) : r.good 7786 7886 227 242 62 :=
  r.join (g47_49_34_34 r d) (j2891 r d) 7786 7886 (by decide +kernel)
theorem j2893 (r : Rules) (d : Data r) : r.good 7781 7966 251 258 63 :=
  r.join (g52_53_31_31 r d) (g53_54_30_30 r d) 7781 7966 (by decide +kernel)
theorem j2894 (r : Rules) (d : Data r) : r.good 7801 7889 251 270 127 :=
  r.join (j2893 r d) (g54_56_29_29 r d) 7801 7889 (by decide +kernel)
theorem j2895 (r : Rules) (d : Data r) : r.good 7801 7886 227 270 189 :=
  r.join (j2892 r d) (j2894 r d) 7801 7886 (by decide +kernel)
theorem j2896 (r : Rules) (d : Data r) : r.good 7756 8032 271 278 64 :=
  r.join (g56_57_28_29 r d) (g57_58_28_28 r d) 7756 8032 (by decide +kernel)
theorem j2897 (r : Rules) (d : Data r) : r.good 7641 7923 281 284 64 :=
  r.join (g58_59_27_28 r d) (g59_60_27_27 r d) 7641 7923 (by decide +kernel)
theorem j2898 (r : Rules) (d : Data r) : r.good 7756 7923 271 284 128 :=
  r.join (j2896 r d) (j2897 r d) 7756 7923 (by decide +kernel)
theorem j2899 (r : Rules) (d : Data r) : r.good 7825 7981 307 314 99 :=
  r.join (g61_63_25_25 r d) (g63_64_25_25 r d) 7825 7981 (by decide +kernel)
theorem j2900 (r : Rules) (d : Data r) : r.good 7825 7910 293 314 131 :=
  r.join (g60_61_26_26 r d) (j2899 r d) 7825 7910 (by decide +kernel)
theorem j2901 (r : Rules) (d : Data r) : r.good 7825 7910 271 314 259 :=
  r.join (j2898 r d) (j2900 r d) 7825 7910 (by decide +kernel)
theorem j2902 (r : Rules) (d : Data r) : r.good 7825 7886 227 314 448 :=
  r.join (j2895 r d) (j2901 r d) 7825 7886 (by decide +kernel)
theorem j2903 (r : Rules) (d : Data r) : r.good 7825 7886 139 314 827 :=
  r.join (j2890 r d) (j2902 r d) 7825 7886 (by decide +kernel)
theorem j2904 (r : Rules) (d : Data r) : r.good 7825 7886 127 314 882 :=
  r.join (j2876 r d) (j2903 r d) 7825 7886 (by decide +kernel)
theorem j2905 (r : Rules) (d : Data r) : r.good 7751 7924 317 338 100 :=
  r.join (g64_65_24_24 r d) (g65_67_23_23 r d) 7751 7924 (by decide +kernel)
theorem j2906 (r : Rules) (d : Data r) : r.good 7766 7897 347 368 169 :=
  r.join (g67_70_22_22 r d) (g70_72_21_21 r d) 7766 7897 (by decide +kernel)
theorem j2907 (r : Rules) (d : Data r) : r.good 7766 7897 317 368 269 :=
  r.join (j2905 r d) (j2906 r d) 7766 7897 (by decide +kernel)
theorem j2908 (r : Rules) (d : Data r) : r.good 7780 7958 373 390 137 :=
  r.join (g72_73_20_21 r d) (g73_76_20_20 r d) 7780 7958 (by decide +kernel)
theorem j2909 (r : Rules) (d : Data r) : r.good 7780 7939 373 410 240 :=
  r.join (j2908 r d) (g76_79_19_19 r d) 7780 7939 (by decide +kernel)
theorem j2910 (r : Rules) (d : Data r) : r.good 7780 7897 317 410 509 :=
  r.join (j2907 r d) (j2909 r d) 7780 7897 (by decide +kernel)
theorem j2911 (r : Rules) (d : Data r) : r.good 7794 7960 419 434 139 :=
  r.join (g79_82_18_18 r d) (g82_83_18_18 r d) 7794 7960 (by decide +kernel)
theorem j2912 (r : Rules) (d : Data r) : r.good 7769 7901 439 458 140 :=
  r.join (g83_86_17_17 r d) (g86_87_17_17 r d) 7769 7901 (by decide +kernel)
theorem j2913 (r : Rules) (d : Data r) : r.good 7794 7901 419 458 279 :=
  r.join (j2911 r d) (j2912 r d) 7794 7901 (by decide +kernel)
theorem j2914 (r : Rules) (d : Data r) : r.good 7792 7938 463 488 141 :=
  r.join (g88_89_16_17 r d) (g89_92_16_16 r d) 7792 7938 (by decide +kernel)
theorem j2915 (r : Rules) (d : Data r) : r.good 7635 7983 491 510 142 :=
  r.join (g92_93_15_16 r d) (g93_96_15_15 r d) 7635 7983 (by decide +kernel)
theorem j2916 (r : Rules) (d : Data r) : r.good 7792 7938 463 510 283 :=
  r.join (j2914 r d) (j2915 r d) 7792 7938 (by decide +kernel)
theorem j2917 (r : Rules) (d : Data r) : r.good 7792 7938 461 510 318 :=
  r.join (g87_88_16_17 r d) (j2916 r d) 7792 7938 (by decide +kernel)
theorem j2918 (r : Rules) (d : Data r) : r.good 7794 7901 419 510 597 :=
  r.join (j2913 r d) (j2917 r d) 7794 7901 (by decide +kernel)
theorem j2919 (r : Rules) (d : Data r) : r.good 7794 7897 317 510 1106 :=
  r.join (j2910 r d) (j2918 r d) 7794 7897 (by decide +kernel)
theorem j2920 (r : Rules) (d : Data r) : r.good 7815 8335 521 524 72 :=
  r.join (g96_97_15_15 r d) (g97_98_14_15 r d) 7815 8335 (by decide +kernel)
theorem j2921 (r : Rules) (d : Data r) : r.good 7798 8114 541 564 145 :=
  r.join (g98_101_14_14 r d) (g101_102_13_14 r d) 7798 8114 (by decide +kernel)
theorem j2922 (r : Rules) (d : Data r) : r.good 7815 8114 521 564 217 :=
  r.join (j2920 r d) (j2921 r d) 7815 8114 (by decide +kernel)
theorem j2923 (r : Rules) (d : Data r) : r.good 7813 7965 569 602 256 :=
  r.join (g102_107_13_13 r d) (g107_109_13_13 r d) 7813 7965 (by decide +kernel)
theorem j2924 (r : Rules) (d : Data r) : r.good 7815 7965 521 602 473 :=
  r.join (j2922 r d) (j2923 r d) 7815 7965 (by decide +kernel)
theorem j2925 (r : Rules) (d : Data r) : r.good 7764 7890 607 648 296 :=
  r.join (g109_114_12_12 r d) (g114_117_12_12 r d) 7764 7890 (by decide +kernel)
theorem j2926 (r : Rules) (d : Data r) : r.good 7799 7907 659 710 300 :=
  r.join (g118_123_11_11 r d) (g123_126_11_11 r d) 7799 7907 (by decide +kernel)
theorem j2927 (r : Rules) (d : Data r) : r.good 7799 7907 653 710 337 :=
  r.join (g117_118_11_12 r d) (j2926 r d) 7799 7907 (by decide +kernel)
theorem j2928 (r : Rules) (d : Data r) : r.good 7799 7890 607 710 633 :=
  r.join (j2925 r d) (j2927 r d) 7799 7890 (by decide +kernel)
theorem j2929 (r : Rules) (d : Data r) : r.good 7815 7890 521 710 1106 :=
  r.join (j2924 r d) (j2928 r d) 7815 7890 (by decide +kernel)
theorem j2930 (r : Rules) (d : Data r) : r.good 7815 7890 317 710 2212 :=
  r.join (j2919 r d) (j2929 r d) 7815 7890 (by decide +kernel)
end PiIntegral.Bulk

module

public import classify.finite.GeneratedJoin20

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j12282 (r : Rules) (d : Data r) : r.good 173029 178281 5857 8168 13019 :=
  r.join (j12280 r d) (j12281 r d) 173029 178281 (by decide +kernel)
theorem j12283 (r : Rules) (d : Data r) : r.good 173412 178044 3677 8168 25077 :=
  r.join (j12279 r d) (j12282 r d) 173412 178044 (by decide +kernel)
theorem j12284 (r : Rules) (d : Data r) : r.good 173911 177936 2741 8168 30289 :=
  r.join (j12271 r d) (j12283 r d) 173911 177936 (by decide +kernel)
theorem j12285 (r : Rules) (d : Data r) : r.good 167742 179761 8171 10464 13497 :=
  r.join (g1024_1152_18_21 r d) (g1152_1280_16_19 r d) 167742 179761 (by decide +kernel)
theorem j12286 (r : Rules) (d : Data r) : r.good 167843 178108 8171 12912 27280 :=
  r.join (j12285 r d) (g1280_1536_13_16 r d) 167843 178108 (by decide +kernel)
theorem j12287 (r : Rules) (d : Data r) : r.good 168839 178108 8171 17882 55749 :=
  r.join (j12286 r d) (j12235 r d) 168839 178108 (by decide +kernel)
theorem j12288 (r : Rules) (d : Data r) : r.good 173911 177936 2741 17882 86038 :=
  r.join (j12284 r d) (j12287 r d) 173911 177936 (by decide +kernel)
theorem j12289 (r : Rules) (d : Data r) : r.good 173911 177936 2741 38892 206876 :=
  r.join (j12288 r d) (j12242 r d) 173911 177936 (by decide +kernel)
theorem j12290 (r : Rules) (d : Data r) : r.good 149613 188595 44279 49872 31790 :=
  r.join (g4608_4864_3_4 r d) (g4864_5120_3_3 r d) 149613 188595 (by decide +kernel)
theorem j12291 (r : Rules) (d : Data r) : r.good 166468 188595 38903 49872 63211 :=
  r.join (j12244 r d) (j12290 r d) 166468 188595 (by decide +kernel)
theorem j12292 (r : Rules) (d : Data r) : r.good 121922 222043 55511 60962 32415 :=
  r.join (g5632_5888_2_3 r d) (g5888_6144_2_3 r d) 121922 222043 (by decide +kernel)
theorem j12293 (r : Rules) (d : Data r) : r.good 166503 199507 49877 60962 64535 :=
  r.join (j12246 r d) (j12292 r d) 166503 199507 (by decide +kernel)
theorem j12294 (r : Rules) (d : Data r) : r.good 166503 188595 38903 60962 127746 :=
  r.join (j12291 r d) (j12293 r d) 166503 188595 (by decide +kernel)
theorem j12295 (r : Rules) (d : Data r) : r.good 168094 183002 38903 84048 259960 :=
  r.join (j12294 r d) (j12251 r d) 168094 183002 (by decide +kernel)
theorem j12296 (r : Rules) (d : Data r) : r.good 173911 177936 2741 84048 466836 :=
  r.join (j12289 r d) (j12295 r d) 173911 177936 (by decide +kernel)
theorem j12297 (r : Rules) (d : Data r) : r.good 173962 252158 84053 89910 33603 :=
  r.join (g8192_8448_2_2 r d) (g8448_8704_1_2 r d) 173962 252158 (by decide +kernel)
theorem j12298 (r : Rules) (d : Data r) : r.good 173962 179833 84053 95618 67397 :=
  r.join (j12297 r d) (j10959 r d) 173962 179833 (by decide +kernel)
theorem j12299 (r : Rules) (d : Data r) : r.good 173962 179833 84053 107610 135519 :=
  r.join (j12298 r d) (j11186 r d) 173962 179833 (by decide +kernel)
theorem j12300 (r : Rules) (d : Data r) : r.good 173962 179833 84053 131544 273671 :=
  r.join (j12299 r d) (j11686 r d) 173962 179833 (by decide +kernel)
theorem j12301 (r : Rules) (d : Data r) : r.good 173993 336645 168323 173994 32822 :=
  r.join (g15360_15616_1_1 r d) (g15616_15832_1_1 r d) 173993 336645 (by decide +kernel)
theorem j12302 (r : Rules) (d : Data r) : r.good 173993 311445 155723 173994 103703 :=
  r.join (j12259 r d) (j12301 r d) 173993 311445 (by decide +kernel)
theorem j12303 (r : Rules) (d : Data r) : r.good 173993 263121 131561 173994 244033 :=
  r.join (j12117 r d) (j12302 r d) 173993 263121 (by decide +kernel)
theorem j12304 (r : Rules) (d : Data r) : r.good 173993 179833 84053 173994 517704 :=
  r.join (j12300 r d) (j12303 r d) 173993 179833 (by decide +kernel)
theorem j12305 (r : Rules) (d : Data r) : r.good 173993 177936 2741 173994 984540 :=
  r.join (j12296 r d) (j12304 r d) 173993 177936 (by decide +kernel)
theorem block319 (r : Rules) (d : Data r) : r.cover 174006 177905 :=
  r.finish (j12305 r d) 174006 177905 57 (by decide +kernel)
theorem j12306 (r : Rules) (d : Data r) : r.good 177780 182064 2801 2964 872 :=
  r.join (g406_420_61_64 r d) (g420_426_60_62 r d) 177780 182064 (by decide +kernel)
theorem j12307 (r : Rules) (d : Data r) : r.good 177538 184019 2969 3168 972 :=
  r.join (g426_437_58_61 r d) (g437_447_56_59 r d) 177538 184019 (by decide +kernel)
theorem j12308 (r : Rules) (d : Data r) : r.good 177780 182064 2801 3168 1844 :=
  r.join (j12306 r d) (j12307 r d) 177780 182064 (by decide +kernel)
theorem j12309 (r : Rules) (d : Data r) : r.good 177595 182055 3169 3344 979 :=
  r.join (g447_456_55_57 r d) (g456_470_53_55 r d) 177595 182055 (by decide +kernel)
theorem j12310 (r : Rules) (d : Data r) : r.good 177850 183220 3457 3674 1462 :=
  r.join (g481_497_50_52 r d) (g497_512_48_51 r d) 177850 183220 (by decide +kernel)
theorem j12311 (r : Rules) (d : Data r) : r.good 177850 183220 3347 3674 1977 :=
  r.join (g470_481_51_54 r d) (j12310 r d) 177850 183220 (by decide +kernel)
theorem j12312 (r : Rules) (d : Data r) : r.good 177850 182055 3169 3674 2956 :=
  r.join (j12309 r d) (j12311 r d) 177850 182055 (by decide +kernel)
theorem j12313 (r : Rules) (d : Data r) : r.good 177850 182055 2801 3674 4800 :=
  r.join (j12308 r d) (j12312 r d) 177850 182055 (by decide +kernel)
theorem j12314 (r : Rules) (d : Data r) : r.good 176535 183407 3677 3924 1379 :=
  r.join (g512_528_46_49 r d) (g528_543_45_47 r d) 176535 183407 (by decide +kernel)
theorem j12315 (r : Rules) (d : Data r) : r.good 176535 183407 3677 4052 2048 :=
  r.join (j12314 r d) (g543_558_43_46 r d) 176535 183407 (by decide +kernel)
theorem j12316 (r : Rules) (d : Data r) : r.good 176738 183738 4273 4652 2036 :=
  r.join (g585_608_39_42 r d) (g608_628_38_40 r d) 176738 183738 (by decide +kernel)
theorem j12317 (r : Rules) (d : Data r) : r.good 176738 182564 4057 4652 3238 :=
  r.join (g558_585_41_44 r d) (j12316 r d) 176738 182564 (by decide +kernel)
theorem j12318 (r : Rules) (d : Data r) : r.good 176738 182564 3677 4652 5286 :=
  r.join (j12315 r d) (j12317 r d) 176738 182564 (by decide +kernel)
theorem j12319 (r : Rules) (d : Data r) : r.good 177695 182893 4657 5078 2351 :=
  r.join (g628_646_37_39 r d) (g646_677_35_37 r d) 177695 182893 (by decide +kernel)
theorem j12320 (r : Rules) (d : Data r) : r.good 175530 182915 5081 5852 4469 :=
  r.join (g677_723_32_35 r d) (g723_768_30_33 r d) 175530 182915 (by decide +kernel)
theorem j12321 (r : Rules) (d : Data r) : r.good 177695 182893 4657 5852 6820 :=
  r.join (j12319 r d) (j12320 r d) 177695 182893 (by decide +kernel)
theorem j12322 (r : Rules) (d : Data r) : r.good 177695 182564 3677 5852 12106 :=
  r.join (j12318 r d) (j12321 r d) 177695 182564 (by decide +kernel)
theorem j12323 (r : Rules) (d : Data r) : r.good 172978 184529 5857 6654 4386 :=
  r.join (g768_800_28_31 r d) (g800_856_26_29 r d) 172978 184529 (by decide +kernel)
theorem j12324 (r : Rules) (d : Data r) : r.good 174271 181921 6997 8168 6495 :=
  r.join (g898_961_23_25 r d) (g961_1024_21_23 r d) 174271 181921 (by decide +kernel)
theorem j12325 (r : Rules) (d : Data r) : r.good 174775 181921 6659 8168 8583 :=
  r.join (g856_898_25_27 r d) (j12324 r d) 174775 181921 (by decide +kernel)
theorem j12326 (r : Rules) (d : Data r) : r.good 174775 181921 5857 8168 12969 :=
  r.join (j12323 r d) (j12325 r d) 174775 181921 (by decide +kernel)
theorem j12327 (r : Rules) (d : Data r) : r.good 177695 181921 3677 8168 25075 :=
  r.join (j12322 r d) (j12326 r d) 177695 181921 (by decide +kernel)
theorem j12328 (r : Rules) (d : Data r) : r.good 177850 181921 2801 8168 29875 :=
  r.join (j12313 r d) (j12327 r d) 177850 181921 (by decide +kernel)
theorem j12329 (r : Rules) (d : Data r) : r.good 177871 186459 8171 10464 13444 :=
  r.join (g1024_1152_19_22 r d) (g1152_1280_17_19 r d) 177871 186459 (by decide +kernel)
theorem j12330 (r : Rules) (d : Data r) : r.good 176145 188431 10477 12912 13783 :=
  r.join (g1280_1408_15_17 r d) (g1408_1536_13_15 r d) 176145 188431 (by decide +kernel)
theorem j12331 (r : Rules) (d : Data r) : r.good 177871 186459 8171 12912 27227 :=
  r.join (j12329 r d) (j12330 r d) 177871 186459 (by decide +kernel)
theorem j12332 (r : Rules) (d : Data r) : r.good 168839 184307 12917 17882 28469 :=
  r.join (g1536_1792_11_14 r d) (g1792_2048_9_11 r d) 168839 184307 (by decide +kernel)
theorem j12333 (r : Rules) (d : Data r) : r.good 177871 184307 8171 17882 55696 :=
  r.join (j12331 r d) (j12332 r d) 177871 184307 (by decide +kernel)
theorem j12334 (r : Rules) (d : Data r) : r.good 177871 181921 2801 17882 85571 :=
  r.join (j12328 r d) (j12333 r d) 177871 181921 (by decide +kernel)
theorem j12335 (r : Rules) (d : Data r) : r.good 163192 183662 17891 22962 29314 :=
  r.join (g2048_2304_8_10 r d) (g2304_2560_7_8 r d) 163192 183662 (by decide +kernel)
theorem j12336 (r : Rules) (d : Data r) : r.good 169098 183703 22963 28184 29979 :=
  r.join (g2560_2816_6_7 r d) (g2816_3072_6_7 r d) 169098 183703 (by decide +kernel)
theorem j12337 (r : Rules) (d : Data r) : r.good 169098 183662 17891 28184 59293 :=
  r.join (j12335 r d) (j12336 r d) 169098 183662 (by decide +kernel)
theorem j12338 (r : Rules) (d : Data r) : r.good 155564 200957 33493 38892 31007 :=
  r.join (g3584_3840_4_5 r d) (g3840_4096_4_5 r d) 155564 200957 (by decide +kernel)
theorem j12339 (r : Rules) (d : Data r) : r.good 167435 185225 28201 38892 61545 :=
  r.join (j12240 r d) (j12338 r d) 167435 185225 (by decide +kernel)
theorem j12340 (r : Rules) (d : Data r) : r.good 169098 183662 17891 38892 120838 :=
  r.join (j12337 r d) (j12339 r d) 169098 183662 (by decide +kernel)
theorem j12341 (r : Rules) (d : Data r) : r.good 177871 181921 2801 38892 206409 :=
  r.join (j12334 r d) (j12340 r d) 177871 181921 (by decide +kernel)
theorem j12342 (r : Rules) (d : Data r) : r.good 177092 194514 38903 44274 31421 :=
  r.join (g4096_4352_4_4 r d) (g4352_4608_4_4 r d) 177092 194514 (by decide +kernel)
theorem j12343 (r : Rules) (d : Data r) : r.good 177092 188595 38903 49872 63211 :=
  r.join (j12342 r d) (j12290 r d) 177092 188595 (by decide +kernel)
theorem j12344 (r : Rules) (d : Data r) : r.good 174459 222043 55511 60962 32415 :=
  r.join (g5632_5888_3_3 r d) (g5888_6144_2_3 r d) 174459 222043 (by decide +kernel)
theorem j12345 (r : Rules) (d : Data r) : r.good 174459 199507 49877 60962 64535 :=
  r.join (j12246 r d) (j12344 r d) 174459 199507 (by decide +kernel)
theorem j12346 (r : Rules) (d : Data r) : r.good 177092 188595 38903 60962 127746 :=
  r.join (j12343 r d) (j12345 r d) 177092 188595 (by decide +kernel)
theorem j12347 (r : Rules) (d : Data r) : r.good 177092 183002 38903 84048 259960 :=
  r.join (j12346 r d) (j12251 r d) 177092 183002 (by decide +kernel)
theorem j12348 (r : Rules) (d : Data r) : r.good 177871 181921 2801 84048 466369 :=
  r.join (j12341 r d) (j12347 r d) 177871 181921 (by decide +kernel)
theorem j12349 (r : Rules) (d : Data r) : r.good 95617 185533 89917 95618 33794 :=
  r.join (g8704_8960_1_2 r d) (g8960_9216_1_1 r d) 95617 185533 (by decide +kernel)
theorem j12350 (r : Rules) (d : Data r) : r.good 173962 185533 84053 95618 67397 :=
  r.join (j12297 r d) (j12349 r d) 173962 185533 (by decide +kernel)
theorem j12351 (r : Rules) (d : Data r) : r.good 173962 185533 84053 107610 135519 :=
  r.join (j12350 r d) (j11186 r d) 173962 185533 (by decide +kernel)
theorem j12352 (r : Rules) (d : Data r) : r.good 173962 185533 84053 131544 273671 :=
  r.join (j12351 r d) (j11686 r d) 173962 185533 (by decide +kernel)
theorem j12353 (r : Rules) (d : Data r) : r.good 174467 336645 168323 174468 35608 :=
  r.join (g15360_15616_1_1 r d) (g15616_15872_1_1 r d) 174467 336645 (by decide +kernel)
theorem j12354 (r : Rules) (d : Data r) : r.good 177893 348937 174469 177894 19307 :=
  r.join (g15872_16128_1_1 r d) (g16128_16149_1_1 r d) 177893 348937 (by decide +kernel)
theorem j12355 (r : Rules) (d : Data r) : r.good 177893 336645 168323 177894 54915 :=
  r.join (j12353 r d) (j12354 r d) 177893 336645 (by decide +kernel)
theorem j12356 (r : Rules) (d : Data r) : r.good 177893 311445 155723 177894 125796 :=
  r.join (j12259 r d) (j12355 r d) 177893 311445 (by decide +kernel)
theorem j12357 (r : Rules) (d : Data r) : r.good 177893 263121 131561 177894 266126 :=
  r.join (j12117 r d) (j12356 r d) 177893 263121 (by decide +kernel)
theorem j12358 (r : Rules) (d : Data r) : r.good 177893 185533 84053 177894 539797 :=
  r.join (j12352 r d) (j12357 r d) 177893 185533 (by decide +kernel)
theorem j12359 (r : Rules) (d : Data r) : r.good 177893 181921 2801 177894 1006166 :=
  r.join (j12348 r d) (j12358 r d) 177893 181921 (by decide +kernel)
theorem block320 (r : Rules) (d : Data r) : r.cover 177906 181805 :=
  r.finish (j12359 r d) 177906 181805 57 (by decide +kernel)
theorem j12360 (r : Rules) (d : Data r) : r.good 180953 187172 2971 3170 972 :=
  r.join (g427_438_59_62 r d) (g438_448_57_60 r d) 180953 187172 (by decide +kernel)
theorem j12361 (r : Rules) (d : Data r) : r.good 181109 185964 2861 3170 1524 :=
  r.join (g414_427_61_64 r d) (j12360 r d) 181109 185964 (by decide +kernel)
theorem j12362 (r : Rules) (d : Data r) : r.good 180824 187678 3181 3344 980 :=
  r.join (g448_456_56_58 r d) (g456_470_54_57 r d) 180824 187678 (by decide +kernel)
theorem j12363 (r : Rules) (d : Data r) : r.good 181407 186677 3457 3674 1462 :=
  r.join (g481_497_51_53 r d) (g497_512_49_52 r d) 181407 186677 (by decide +kernel)
theorem j12364 (r : Rules) (d : Data r) : r.good 181407 186677 3347 3674 1931 :=
  r.join (g470_481_52_55 r d) (j12363 r d) 181407 186677 (by decide +kernel)
theorem j12365 (r : Rules) (d : Data r) : r.good 181407 186677 3181 3674 2911 :=
  r.join (j12362 r d) (j12364 r d) 181407 186677 (by decide +kernel)
theorem j12366 (r : Rules) (d : Data r) : r.good 181407 185964 2861 3674 4435 :=
  r.join (j12361 r d) (j12365 r d) 181407 185964 (by decide +kernel)
theorem j12367 (r : Rules) (d : Data r) : r.good 180458 187228 3677 3924 1379 :=
  r.join (g512_528_47_50 r d) (g528_543_46_48 r d) 180458 187228 (by decide +kernel)
theorem j12368 (r : Rules) (d : Data r) : r.good 180458 187228 3677 4052 2048 :=
  r.join (j12367 r d) (g543_558_44_47 r d) 180458 187228 (by decide +kernel)
theorem j12369 (r : Rules) (d : Data r) : r.good 181389 188011 4273 4652 2036 :=
  r.join (g585_608_40_43 r d) (g608_628_39_41 r d) 181389 188011 (by decide +kernel)
theorem j12370 (r : Rules) (d : Data r) : r.good 181389 186621 4057 4652 3286 :=
  r.join (g558_585_42_45 r d) (j12369 r d) 181389 186621 (by decide +kernel)
theorem j12371 (r : Rules) (d : Data r) : r.good 181389 186621 3677 4652 5334 :=
  r.join (j12368 r d) (j12370 r d) 181389 186621 (by decide +kernel)
theorem j12372 (r : Rules) (d : Data r) : r.good 181615 186279 4657 5190 2992 :=
  r.join (g628_663_36_39 r d) (g663_690_35_37 r d) 181615 186279 (by decide +kernel)
theorem j12373 (r : Rules) (d : Data r) : r.good 181381 187091 5197 5852 3829 :=
  r.join (g690_729_32_35 r d) (g729_768_31_33 r d) 181381 187091 (by decide +kernel)
theorem j12374 (r : Rules) (d : Data r) : r.good 181615 186279 4657 5852 6821 :=
  r.join (j12372 r d) (j12373 r d) 181615 186279 (by decide +kernel)
theorem j12375 (r : Rules) (d : Data r) : r.good 181615 186279 3677 5852 12155 :=
  r.join (j12371 r d) (j12374 r d) 181615 186279 (by decide +kernel)
theorem j12376 (r : Rules) (d : Data r) : r.good 178892 187423 5857 6842 5607 :=
  r.join (g768_832_28_31 r d) (g832_880_26_29 r d) 178892 187423 (by decide +kernel)
theorem j12377 (r : Rules) (d : Data r) : r.good 180552 188224 6857 8168 7310 :=
  r.join (g880_952_24_27 r d) (g952_1024_22_24 r d) 180552 188224 (by decide +kernel)
theorem j12378 (r : Rules) (d : Data r) : r.good 180552 187423 5857 8168 12917 :=
  r.join (j12376 r d) (j12377 r d) 180552 187423 (by decide +kernel)
theorem j12379 (r : Rules) (d : Data r) : r.good 181615 186279 3677 8168 25072 :=
  r.join (j12375 r d) (j12378 r d) 181615 186279 (by decide +kernel)
theorem j12380 (r : Rules) (d : Data r) : r.good 181615 185964 2861 8168 29507 :=
  r.join (j12366 r d) (j12379 r d) 181615 185964 (by decide +kernel)
theorem j12381 (r : Rules) (d : Data r) : r.good 180754 186459 8171 12912 27227 :=
  r.join (j12329 r d) (g1280_1536_14_17 r d) 180754 186459 (by decide +kernel)
theorem j12382 (r : Rules) (d : Data r) : r.good 178810 193754 12917 17882 28469 :=
  r.join (g1536_1792_11_14 r d) (g1792_2048_10_12 r d) 178810 193754 (by decide +kernel)
theorem j12383 (r : Rules) (d : Data r) : r.good 180754 186459 8171 17882 55696 :=
  r.join (j12381 r d) (j12382 r d) 180754 186459 (by decide +kernel)
theorem j12384 (r : Rules) (d : Data r) : r.good 181615 185964 2861 17882 85203 :=
  r.join (j12380 r d) (j12383 r d) 181615 185964 (by decide +kernel)
theorem j12385 (r : Rules) (d : Data r) : r.good 163192 196800 17891 22962 29314 :=
  r.join (g2048_2304_8_10 r d) (g2304_2560_7_9 r d) 163192 196800 (by decide +kernel)
theorem j12386 (r : Rules) (d : Data r) : r.good 179081 204711 22963 28184 29979 :=
  r.join (g2560_2816_7_8 r d) (g2816_3072_6_7 r d) 179081 204711 (by decide +kernel)
theorem j12387 (r : Rules) (d : Data r) : r.good 179081 196800 17891 28184 59293 :=
  r.join (j12385 r d) (j12386 r d) 179081 196800 (by decide +kernel)
theorem j12388 (r : Rules) (d : Data r) : r.good 167435 197406 28201 33488 30538 :=
  r.join (g3072_3328_5_6 r d) (g3328_3584_5_6 r d) 167435 197406 (by decide +kernel)
theorem j12389 (r : Rules) (d : Data r) : r.good 180935 200957 33493 38892 31007 :=
  r.join (g3584_3840_5_5 r d) (g3840_4096_4_5 r d) 180935 200957 (by decide +kernel)
theorem j12390 (r : Rules) (d : Data r) : r.good 180935 197406 28201 38892 61545 :=
  r.join (j12388 r d) (j12389 r d) 180935 197406 (by decide +kernel)
theorem j12391 (r : Rules) (d : Data r) : r.good 180935 196800 17891 38892 120838 :=
  r.join (j12387 r d) (j12390 r d) 180935 196800 (by decide +kernel)
theorem j12392 (r : Rules) (d : Data r) : r.good 181615 185964 2861 38892 206041 :=
  r.join (j12384 r d) (j12391 r d) 181615 185964 (by decide +kernel)
theorem j12393 (r : Rules) (d : Data r) : r.good 133594 191516 61001 66798 32692 :=
  r.join (g6144_6400_2_3 r d) (g6400_6656_2_2 r d) 133594 191516 (by decide +kernel)
theorem j12394 (r : Rules) (d : Data r) : r.good 144938 191516 61001 72470 65638 :=
  r.join (j12393 r d) (j11934 r d) 144938 191516 (by decide +kernel)
theorem j12395 (r : Rules) (d : Data r) : r.good 168094 191516 61001 84048 132214 :=
  r.join (j12394 r d) (j12250 r d) 168094 191516 (by decide +kernel)
theorem j12396 (r : Rules) (d : Data r) : r.good 177092 188595 38903 84048 259960 :=
  r.join (j12346 r d) (j12395 r d) 177092 188595 (by decide +kernel)
theorem j12397 (r : Rules) (d : Data r) : r.good 181615 185964 2861 84048 466001 :=
  r.join (j12392 r d) (j12396 r d) 181615 185964 (by decide +kernel)
theorem j12398 (r : Rules) (d : Data r) : r.good 179818 252158 84053 89910 33603 :=
  r.join (g8192_8448_2_2 r d) (g8448_8704_2_2 r d) 179818 252158 (by decide +kernel)
theorem j12399 (r : Rules) (d : Data r) : r.good 95617 269750 89917 95618 33794 :=
  r.join (g8704_8960_1_2 r d) (g8960_9216_1_2 r d) 95617 269750 (by decide +kernel)
theorem j12400 (r : Rules) (d : Data r) : r.good 179818 252158 84053 95618 67397 :=
  r.join (j12398 r d) (j12399 r d) 179818 252158 (by decide +kernel)
theorem j12401 (r : Rules) (d : Data r) : r.good 179818 191241 84053 107610 135519 :=
  r.join (j12400 r d) (j11186 r d) 179818 191241 (by decide +kernel)
theorem j12402 (r : Rules) (d : Data r) : r.good 179818 191241 84053 131544 273671 :=
  r.join (j12401 r d) (j11686 r d) 179818 191241 (by decide +kernel)
theorem j12403 (r : Rules) (d : Data r) : r.good 180511 348937 174469 180512 35712 :=
  r.join (g15872_16128_1_1 r d) (g16128_16384_1_1 r d) 180511 348937 (by decide +kernel)
theorem j12404 (r : Rules) (d : Data r) : r.good 180511 336645 168323 180512 71320 :=
  r.join (j12353 r d) (j12403 r d) 180511 336645 (by decide +kernel)
theorem j12405 (r : Rules) (d : Data r) : r.good 180511 311445 155723 180512 142201 :=
  r.join (j12259 r d) (j12404 r d) 180511 311445 (by decide +kernel)
theorem j12406 (r : Rules) (d : Data r) : r.good 180511 263121 131561 180512 282531 :=
  r.join (j12117 r d) (j12405 r d) 180511 263121 (by decide +kernel)
theorem j12407 (r : Rules) (d : Data r) : r.good 180511 191241 84053 180512 556202 :=
  r.join (j12402 r d) (j12406 r d) 180511 191241 (by decide +kernel)
theorem j12408 (r : Rules) (d : Data r) : r.good 181615 185964 2861 180512 1022203 :=
  r.join (j12397 r d) (j12407 r d) 181615 185964 (by decide +kernel)
theorem j12409 (r : Rules) (d : Data r) : r.good 181789 185964 2861 181790 1028561 :=
  r.join (j12408 r d) (g16384_16475_1_1 r d) 181789 185964 (by decide +kernel)
theorem block321 (r : Rules) (d : Data r) : r.cover 181806 185705 :=
  r.finish (j12409 r d) 181806 185705 57 (by decide +kernel)
theorem j12410 (r : Rules) (d : Data r) : r.good 184403 190254 2927 3120 1016 :=
  r.join (g421_433_61_64 r d) (g433_443_59_62 r d) 184403 190254 (by decide +kernel)
theorem j12411 (r : Rules) (d : Data r) : r.good 184855 189717 3209 3362 934 :=
  r.join (g452_460_56_59 r d) (g460_473_55_57 r d) 184855 189717 (by decide +kernel)
theorem j12412 (r : Rules) (d : Data r) : r.good 184855 189717 3121 3362 1306 :=
  r.join (g443_452_57_60 r d) (j12411 r d) 184855 189717 (by decide +kernel)
theorem j12413 (r : Rules) (d : Data r) : r.good 185068 190464 3463 3674 1368 :=
  r.join (g483_498_52_54 r d) (g498_512_50_53 r d) 185068 190464 (by decide +kernel)
theorem j12414 (r : Rules) (d : Data r) : r.good 185068 190464 3371 3674 1837 :=
  r.join (g473_483_53_56 r d) (j12413 r d) 185068 190464 (by decide +kernel)
theorem j12415 (r : Rules) (d : Data r) : r.good 185068 189717 3121 3674 3143 :=
  r.join (j12412 r d) (j12414 r d) 185068 189717 (by decide +kernel)
theorem j12416 (r : Rules) (d : Data r) : r.good 185068 189717 2927 3674 4159 :=
  r.join (j12410 r d) (j12415 r d) 185068 189717 (by decide +kernel)
theorem j12417 (r : Rules) (d : Data r) : r.good 184381 191049 3677 3924 1332 :=
  r.join (g512_528_48_51 r d) (g528_543_47_49 r d) 184381 191049 (by decide +kernel)
theorem j12418 (r : Rules) (d : Data r) : r.good 184381 191049 3677 4052 2001 :=
  r.join (j12417 r d) (g543_558_45_48 r d) 184381 191049 (by decide +kernel)
theorem j12419 (r : Rules) (d : Data r) : r.good 183803 192284 4273 4652 2036 :=
  r.join (g585_608_41_44 r d) (g608_628_39_42 r d) 183803 192284 (by decide +kernel)
theorem j12420 (r : Rules) (d : Data r) : r.good 183803 190678 4057 4652 3286 :=
  r.join (g558_585_43_46 r d) (j12419 r d) 183803 190678 (by decide +kernel)
theorem j12421 (r : Rules) (d : Data r) : r.good 184381 190678 3677 4652 5287 :=
  r.join (j12418 r d) (j12420 r d) 184381 190678 (by decide +kernel)
theorem j12422 (r : Rules) (d : Data r) : r.good 183779 190936 4657 5190 2992 :=
  r.join (g628_663_37_40 r d) (g663_690_35_38 r d) 183779 190936 (by decide +kernel)
theorem j12423 (r : Rules) (d : Data r) : r.good 182193 192288 5197 5852 3829 :=
  r.join (g690_729_33_36 r d) (g729_768_31_34 r d) 182193 192288 (by decide +kernel)
theorem j12424 (r : Rules) (d : Data r) : r.good 183779 190936 4657 5852 6821 :=
  r.join (j12422 r d) (j12423 r d) 183779 190936 (by decide +kernel)
theorem j12425 (r : Rules) (d : Data r) : r.good 184381 190678 3677 5852 12108 :=
  r.join (j12421 r d) (j12424 r d) 184381 190678 (by decide +kernel)
theorem j12426 (r : Rules) (d : Data r) : r.good 185281 191909 5857 6842 5607 :=
  r.join (g768_832_29_32 r d) (g832_880_27_29 r d) 185281 191909 (by decide +kernel)
theorem j12427 (r : Rules) (d : Data r) : r.good 180552 191995 6857 8168 7310 :=
  r.join (g880_952_24_27 r d) (g952_1024_22_25 r d) 180552 191995 (by decide +kernel)
theorem j12428 (r : Rules) (d : Data r) : r.good 185281 191909 5857 8168 12917 :=
  r.join (j12426 r d) (j12427 r d) 185281 191909 (by decide +kernel)
theorem j12429 (r : Rules) (d : Data r) : r.good 185281 190678 3677 8168 25025 :=
  r.join (j12425 r d) (j12428 r d) 185281 190678 (by decide +kernel)
theorem j12430 (r : Rules) (d : Data r) : r.good 185281 189717 2927 8168 29184 :=
  r.join (j12416 r d) (j12429 r d) 185281 189717 (by decide +kernel)
theorem j12431 (r : Rules) (d : Data r) : r.good 182419 192259 8741 10464 10157 :=
  r.join (g1088_1184_19_21 r d) (g1184_1280_17_19 r d) 182419 192259 (by decide +kernel)
theorem j12432 (r : Rules) (d : Data r) : r.good 183477 192259 8171 10464 13496 :=
  r.join (g1024_1088_21_23 r d) (j12431 r d) 183477 192259 (by decide +kernel)
theorem j12433 (r : Rules) (d : Data r) : r.good 180754 199062 10477 12912 13783 :=
  r.join (g1280_1408_15_18 r d) (g1408_1536_14_16 r d) 180754 199062 (by decide +kernel)
theorem j12434 (r : Rules) (d : Data r) : r.good 183477 192259 8171 12912 27279 :=
  r.join (j12432 r d) (j12433 r d) 183477 192259 (by decide +kernel)
theorem j12435 (r : Rules) (d : Data r) : r.good 184188 193754 12917 17882 28469 :=
  r.join (g1536_1792_12_14 r d) (g1792_2048_10_12 r d) 184188 193754 (by decide +kernel)
theorem j12436 (r : Rules) (d : Data r) : r.good 184188 192259 8171 17882 55748 :=
  r.join (j12434 r d) (j12435 r d) 184188 192259 (by decide +kernel)
theorem j12437 (r : Rules) (d : Data r) : r.good 185281 189717 2927 17882 84932 :=
  r.join (j12430 r d) (j12436 r d) 185281 189717 (by decide +kernel)
theorem j12438 (r : Rules) (d : Data r) : r.good 183688 196800 17891 22962 29314 :=
  r.join (g2048_2304_9_10 r d) (g2304_2560_8_9 r d) 183688 196800 (by decide +kernel)
theorem j12439 (r : Rules) (d : Data r) : r.good 183688 196800 17891 28184 59293 :=
  r.join (j12438 r d) (j12386 r d) 183688 196800 (by decide +kernel)
theorem j12440 (r : Rules) (d : Data r) : r.good 185214 197406 28201 33488 30538 :=
  r.join (g3072_3328_6_6 r d) (g3328_3584_5_6 r d) 185214 197406 (by decide +kernel)
theorem j12441 (r : Rules) (d : Data r) : r.good 185214 197406 28201 38892 61545 :=
  r.join (j12440 r d) (j12389 r d) 185214 197406 (by decide +kernel)
theorem j12442 (r : Rules) (d : Data r) : r.good 185214 196800 17891 38892 120838 :=
  r.join (j12439 r d) (j12441 r d) 185214 196800 (by decide +kernel)
theorem j12443 (r : Rules) (d : Data r) : r.good 185281 189717 2927 38892 205770 :=
  r.join (j12437 r d) (j12442 r d) 185281 189717 (by decide +kernel)
theorem j12444 (r : Rules) (d : Data r) : r.good 149613 221394 44279 49872 31790 :=
  r.join (g4608_4864_3_4 r d) (g4864_5120_3_4 r d) 149613 221394 (by decide +kernel)
theorem j12445 (r : Rules) (d : Data r) : r.good 177092 194514 38903 49872 63211 :=
  r.join (j12342 r d) (j12444 r d) 177092 194514 (by decide +kernel)
theorem j12446 (r : Rules) (d : Data r) : r.good 182883 222043 55511 60962 32415 :=
  r.join (g5632_5888_3_3 r d) (g5888_6144_3_3 r d) 182883 222043 (by decide +kernel)
theorem j12447 (r : Rules) (d : Data r) : r.good 182883 199507 49877 60962 64535 :=
  r.join (j12246 r d) (j12446 r d) 182883 199507 (by decide +kernel)
theorem j12448 (r : Rules) (d : Data r) : r.good 182883 194514 38903 60962 127746 :=
  r.join (j12445 r d) (j12447 r d) 182883 194514 (by decide +kernel)
theorem j12449 (r : Rules) (d : Data r) : r.good 182883 191516 38903 84048 259960 :=
  r.join (j12448 r d) (j12395 r d) 182883 191516 (by decide +kernel)
theorem j12450 (r : Rules) (d : Data r) : r.good 185281 189717 2927 84048 465730 :=
  r.join (j12443 r d) (j12449 r d) 185281 189717 (by decide +kernel)
theorem j12451 (r : Rules) (d : Data r) : r.good 185522 269750 89917 95618 33794 :=
  r.join (g8704_8960_2_2 r d) (g8960_9216_1_2 r d) 185522 269750 (by decide +kernel)
theorem j12452 (r : Rules) (d : Data r) : r.good 185522 252158 84053 95618 67397 :=
  r.join (j12398 r d) (j12451 r d) 185522 252158 (by decide +kernel)
theorem j12453 (r : Rules) (d : Data r) : r.good 185522 191241 84053 107610 135519 :=
  r.join (j12452 r d) (j11186 r d) 185522 191241 (by decide +kernel)
theorem j12454 (r : Rules) (d : Data r) : r.good 185522 191241 84053 131544 273671 :=
  r.join (j12453 r d) (j11686 r d) 185522 191241 (by decide +kernel)
theorem j12455 (r : Rules) (d : Data r) : r.good 185522 191241 84053 180512 556202 :=
  r.join (j12454 r d) (j12406 r d) 185522 191241 (by decide +kernel)
theorem j12456 (r : Rules) (d : Data r) : r.good 185522 189717 2927 180512 1021932 :=
  r.join (j12450 r d) (j12455 r d) 185522 189717 (by decide +kernel)
theorem j12457 (r : Rules) (d : Data r) : r.good 185699 361065 180533 185700 29440 :=
  r.join (g16384_16640_1_1 r d) (g16640_16805_1_1 r d) 185699 361065 (by decide +kernel)
theorem j12458 (r : Rules) (d : Data r) : r.good 185699 189717 2927 185700 1051372 :=
  r.join (j12456 r d) (j12457 r d) 185699 189717 (by decide +kernel)
theorem block322 (r : Rules) (d : Data r) : r.cover 185706 189605 :=
  r.finish (j12458 r d) 185706 189605 57 (by decide +kernel)
theorem j12459 (r : Rules) (d : Data r) : r.good 188841 194228 3083 3314 1071 :=
  r.join (g439_449_59_62 r d) (g449_465_57_60 r d) 188841 194228 (by decide +kernel)
theorem j12460 (r : Rules) (d : Data r) : r.good 187673 194198 3407 3674 1603 :=
  r.join (g477_495_53_56 r d) (g495_512_51_54 r d) 187673 194198 (by decide +kernel)
theorem j12461 (r : Rules) (d : Data r) : r.good 187673 194198 3319 3674 2118 :=
  r.join (g465_477_55_58 r d) (j12460 r d) 187673 194198 (by decide +kernel)
theorem j12462 (r : Rules) (d : Data r) : r.good 188841 194198 3083 3674 3189 :=
  r.join (j12459 r d) (j12461 r d) 188841 194198 (by decide +kernel)
theorem j12463 (r : Rules) (d : Data r) : r.good 188841 194198 2999 3674 3697 :=
  r.join (g428_439_61_64 r d) (j12462 r d) 188841 194198 (by decide +kernel)
theorem j12464 (r : Rules) (d : Data r) : r.good 188304 194870 3677 3924 1379 :=
  r.join (g512_528_49_52 r d) (g528_543_48_50 r d) 188304 194870 (by decide +kernel)
theorem j12465 (r : Rules) (d : Data r) : r.good 188304 194870 3677 4052 2096 :=
  r.join (j12464 r d) (g543_558_46_49 r d) 188304 194870 (by decide +kernel)
theorem j12466 (r : Rules) (d : Data r) : r.good 188286 196557 4273 4652 2085 :=
  r.join (g585_608_42_45 r d) (g608_628_40_43 r d) 188286 196557 (by decide +kernel)
theorem j12467 (r : Rules) (d : Data r) : r.good 188286 194735 4057 4652 3335 :=
  r.join (g558_585_44_47 r d) (j12466 r d) 188286 194735 (by decide +kernel)
theorem j12468 (r : Rules) (d : Data r) : r.good 188304 194735 3677 4652 5431 :=
  r.join (j12465 r d) (j12467 r d) 188304 194735 (by decide +kernel)
theorem j12469 (r : Rules) (d : Data r) : r.good 188746 193790 4657 5190 2992 :=
  r.join (g628_663_38_41 r d) (g663_690_36_38 r d) 188746 193790 (by decide +kernel)
theorem j12470 (r : Rules) (d : Data r) : r.good 187714 197485 5197 5852 3829 :=
  r.join (g690_729_34_37 r d) (g729_768_32_35 r d) 187714 197485 (by decide +kernel)
theorem j12471 (r : Rules) (d : Data r) : r.good 188746 193790 4657 5852 6821 :=
  r.join (j12469 r d) (j12470 r d) 188746 193790 (by decide +kernel)
theorem j12472 (r : Rules) (d : Data r) : r.good 188746 193790 3677 5852 12252 :=
  r.join (j12468 r d) (j12471 r d) 188746 193790 (by decide +kernel)
theorem j12473 (r : Rules) (d : Data r) : r.good 186284 196831 5857 6654 4386 :=
  r.join (g768_800_30_33 r d) (g800_856_28_31 r d) 186284 196831 (by decide +kernel)
theorem j12474 (r : Rules) (d : Data r) : r.good 189425 195915 6997 8168 6443 :=
  r.join (g898_961_25_27 r d) (g961_1024_23_25 r d) 189425 195915 (by decide +kernel)
theorem j12475 (r : Rules) (d : Data r) : r.good 189425 195915 6659 8168 8531 :=
  r.join (g856_898_27_29 r d) (j12474 r d) 189425 195915 (by decide +kernel)
theorem j12476 (r : Rules) (d : Data r) : r.good 189425 195915 5857 8168 12917 :=
  r.join (j12473 r d) (j12475 r d) 189425 195915 (by decide +kernel)
theorem j12477 (r : Rules) (d : Data r) : r.good 189425 193790 3677 8168 25169 :=
  r.join (j12472 r d) (j12476 r d) 189425 193790 (by decide +kernel)
theorem j12478 (r : Rules) (d : Data r) : r.good 189425 193790 2999 8168 28866 :=
  r.join (j12463 r d) (j12477 r d) 189425 193790 (by decide +kernel)
theorem j12479 (r : Rules) (d : Data r) : r.good 188334 195782 8171 10464 13444 :=
  r.join (g1024_1152_20_23 r d) (g1152_1280_18_20 r d) 188334 195782 (by decide +kernel)
theorem j12480 (r : Rules) (d : Data r) : r.good 187888 199062 10477 12912 13837 :=
  r.join (g1280_1408_16_18 r d) (g1408_1536_14_16 r d) 187888 199062 (by decide +kernel)
theorem j12481 (r : Rules) (d : Data r) : r.good 188334 195782 8171 12912 27281 :=
  r.join (j12479 r d) (j12480 r d) 188334 195782 (by decide +kernel)
theorem j12482 (r : Rules) (d : Data r) : r.good 188334 193754 8171 17882 55750 :=
  r.join (j12481 r d) (j12435 r d) 188334 193754 (by decide +kernel)
theorem j12483 (r : Rules) (d : Data r) : r.good 189425 193754 2999 17882 84616 :=
  r.join (j12478 r d) (j12482 r d) 189425 193754 (by decide +kernel)
theorem j12484 (r : Rules) (d : Data r) : r.good 189425 193754 2999 38892 205454 :=
  r.join (j12483 r d) (j12442 r d) 189425 193754 (by decide +kernel)
theorem j12485 (r : Rules) (d : Data r) : r.good 188588 221394 44279 49872 31790 :=
  r.join (g4608_4864_4_4 r d) (g4864_5120_3_4 r d) 188588 221394 (by decide +kernel)
theorem j12486 (r : Rules) (d : Data r) : r.good 188588 194514 38903 49872 63211 :=
  r.join (j12342 r d) (j12485 r d) 188588 194514 (by decide +kernel)
theorem j12487 (r : Rules) (d : Data r) : r.good 188588 194514 38903 60962 127746 :=
  r.join (j12486 r d) (j12447 r d) 188588 194514 (by decide +kernel)
theorem j12488 (r : Rules) (d : Data r) : r.good 133594 244003 61001 66798 32692 :=
  r.join (g6144_6400_2_3 r d) (g6400_6656_2_3 r d) 133594 244003 (by decide +kernel)
theorem j12489 (r : Rules) (d : Data r) : r.good 144938 200426 61001 72470 65638 :=
  r.join (j12488 r d) (j11934 r d) 144938 200426 (by decide +kernel)
theorem j12490 (r : Rules) (d : Data r) : r.good 168094 200426 61001 84048 132214 :=
  r.join (j12489 r d) (j12250 r d) 168094 200426 (by decide +kernel)
theorem j12491 (r : Rules) (d : Data r) : r.good 188588 194514 38903 84048 259960 :=
  r.join (j12487 r d) (j12490 r d) 188588 194514 (by decide +kernel)
theorem j12492 (r : Rules) (d : Data r) : r.good 189425 193754 2999 84048 465414 :=
  r.join (j12484 r d) (j12491 r d) 189425 193754 (by decide +kernel)
theorem j12493 (r : Rules) (d : Data r) : r.good 101581 197377 95621 101582 33975 :=
  r.join (g9216_9472_1_2 r d) (g9472_9728_1_1 r d) 101581 197377 (by decide +kernel)
theorem j12494 (r : Rules) (d : Data r) : r.good 107609 197377 95621 107610 68122 :=
  r.join (j12493 r d) (j11185 r d) 107609 197377 (by decide +kernel)
theorem j12495 (r : Rules) (d : Data r) : r.good 185522 197377 84053 107610 135519 :=
  r.join (j12452 r d) (j12494 r d) 185522 197377 (by decide +kernel)
theorem j12496 (r : Rules) (d : Data r) : r.good 185522 197377 84053 131544 273671 :=
  r.join (j12495 r d) (j11686 r d) 185522 197377 (by decide +kernel)
theorem j12497 (r : Rules) (d : Data r) : r.good 185522 197377 84053 180512 556202 :=
  r.join (j12496 r d) (j12406 r d) 185522 197377 (by decide +kernel)
theorem j12498 (r : Rules) (d : Data r) : r.good 189425 193754 2999 180512 1021616 :=
  r.join (j12492 r d) (j12497 r d) 189425 193754 (by decide +kernel)
theorem j12499 (r : Rules) (d : Data r) : r.good 186727 361065 180533 186728 35813 :=
  r.join (g16384_16640_1_1 r d) (g16640_16896_1_1 r d) 186727 361065 (by decide +kernel)
theorem j12500 (r : Rules) (d : Data r) : r.good 189599 361065 180533 189600 52423 :=
  r.join (j12499 r d) (g16896_17133_1_1 r d) 189599 361065 (by decide +kernel)
theorem j12501 (r : Rules) (d : Data r) : r.good 189599 193754 2999 189600 1074039 :=
  r.join (j12498 r d) (j12500 r d) 189599 193754 (by decide +kernel)
theorem block323 (r : Rules) (d : Data r) : r.cover 189606 193505 :=
  r.finish (j12501 r d) 189606 193505 57 (by decide +kernel)
theorem j12502 (r : Rules) (d : Data r) : r.good 192989 197630 3137 3372 1306 :=
  r.join (g444_461_59_62 r d) (g461_474_57_59 r d) 192989 197630 (by decide +kernel)
theorem j12503 (r : Rules) (d : Data r) : r.good 192186 197618 3467 3674 1226 :=
  r.join (g484_498_54_56 r d) (g498_512_52_55 r d) 192186 197618 (by decide +kernel)
theorem j12504 (r : Rules) (d : Data r) : r.good 192186 197618 3373 3674 1695 :=
  r.join (g474_484_55_58 r d) (j12503 r d) 192186 197618 (by decide +kernel)
theorem j12505 (r : Rules) (d : Data r) : r.good 192989 197618 3137 3674 3001 :=
  r.join (j12502 r d) (j12504 r d) 192989 197618 (by decide +kernel)
theorem j12506 (r : Rules) (d : Data r) : r.good 193502 197618 3041 3674 3464 :=
  r.join (g434_444_62_64 r d) (j12505 r d) 193502 197618 (by decide +kernel)
theorem j12507 (r : Rules) (d : Data r) : r.good 192227 198557 3677 3924 1379 :=
  r.join (g512_528_50_53 r d) (g528_543_49_51 r d) 192227 198557 (by decide +kernel)
theorem j12508 (r : Rules) (d : Data r) : r.good 192227 198557 3677 4052 2096 :=
  r.join (j12507 r d) (g543_558_47_50 r d) 192227 198557 (by decide +kernel)
theorem j12509 (r : Rules) (d : Data r) : r.good 192769 198792 4057 4484 2411 :=
  r.join (g558_585_45_48 r d) (g585_608_43_46 r d) 192769 198792 (by decide +kernel)
theorem j12510 (r : Rules) (d : Data r) : r.good 192769 198557 3677 4484 4507 :=
  r.join (j12508 r d) (j12509 r d) 192769 198557 (by decide +kernel)
theorem j12511 (r : Rules) (d : Data r) : r.good 193078 197691 4493 5082 3324 :=
  r.join (g608_648_40_43 r d) (g648_678_38_40 r d) 193078 197691 (by decide +kernel)
theorem j12512 (r : Rules) (d : Data r) : r.good 193083 198392 5087 5852 4420 :=
  r.join (g678_723_35_38 r d) (g723_768_33_36 r d) 193083 198392 (by decide +kernel)
theorem j12513 (r : Rules) (d : Data r) : r.good 193083 197691 4493 5852 7744 :=
  r.join (j12511 r d) (j12512 r d) 193083 197691 (by decide +kernel)
theorem j12514 (r : Rules) (d : Data r) : r.good 193083 197691 3677 5852 12251 :=
  r.join (j12510 r d) (j12513 r d) 193083 197691 (by decide +kernel)
theorem j12515 (r : Rules) (d : Data r) : r.good 191670 198306 5857 6842 5658 :=
  r.join (g768_832_30_33 r d) (g832_880_28_30 r d) 191670 198306 (by decide +kernel)
theorem j12516 (r : Rules) (d : Data r) : r.good 188075 198852 6857 8168 7310 :=
  r.join (g880_952_25_28 r d) (g952_1024_23_26 r d) 188075 198852 (by decide +kernel)
theorem j12517 (r : Rules) (d : Data r) : r.good 191670 198306 5857 8168 12968 :=
  r.join (j12515 r d) (j12516 r d) 191670 198306 (by decide +kernel)
theorem j12518 (r : Rules) (d : Data r) : r.good 193083 197691 3677 8168 25219 :=
  r.join (j12514 r d) (j12517 r d) 193083 197691 (by decide +kernel)
theorem j12519 (r : Rules) (d : Data r) : r.good 193502 197618 3041 8168 28683 :=
  r.join (j12506 r d) (j12518 r d) 193502 197618 (by decide +kernel)
theorem j12520 (r : Rules) (d : Data r) : r.good 192020 201042 8741 10464 10104 :=
  r.join (g1088_1184_20_22 r d) (g1184_1280_18_20 r d) 192020 201042 (by decide +kernel)
theorem j12521 (r : Rules) (d : Data r) : r.good 192214 201042 8171 10464 13443 :=
  r.join (g1024_1088_22_24 r d) (j12520 r d) 192214 201042 (by decide +kernel)
theorem j12522 (r : Rules) (d : Data r) : r.good 192214 199062 8171 12912 27280 :=
  r.join (j12521 r d) (j12480 r d) 192214 199062 (by decide +kernel)
theorem j12523 (r : Rules) (d : Data r) : r.good 184188 199666 12917 17882 28469 :=
  r.join (g1536_1792_12_15 r d) (g1792_2048_10_12 r d) 184188 199666 (by decide +kernel)
theorem j12524 (r : Rules) (d : Data r) : r.good 192214 199062 8171 17882 55749 :=
  r.join (j12522 r d) (j12523 r d) 192214 199062 (by decide +kernel)
theorem j12525 (r : Rules) (d : Data r) : r.good 193502 197618 3041 17882 84432 :=
  r.join (j12519 r d) (j12524 r d) 193502 197618 (by decide +kernel)
theorem j12526 (r : Rules) (d : Data r) : r.good 183688 204069 17891 22962 29314 :=
  r.join (g2048_2304_9_11 r d) (g2304_2560_8_9 r d) 183688 204069 (by decide +kernel)
theorem j12527 (r : Rules) (d : Data r) : r.good 183688 204069 17891 28184 59293 :=
  r.join (j12526 r d) (j12386 r d) 183688 204069 (by decide +kernel)
theorem j12528 (r : Rules) (d : Data r) : r.good 185214 197406 17891 38892 120838 :=
  r.join (j12527 r d) (j12441 r d) 185214 197406 (by decide +kernel)
theorem j12529 (r : Rules) (d : Data r) : r.good 193502 197406 3041 38892 205270 :=
  r.join (j12525 r d) (j12528 r d) 193502 197406 (by decide +kernel)
theorem j12530 (r : Rules) (d : Data r) : r.good 177092 208104 38903 44274 31421 :=
  r.join (g4096_4352_4_5 r d) (g4352_4608_4_4 r d) 177092 208104 (by decide +kernel)
theorem j12531 (r : Rules) (d : Data r) : r.good 188588 208104 38903 49872 63211 :=
  r.join (j12530 r d) (j12485 r d) 188588 208104 (by decide +kernel)
theorem j12532 (r : Rules) (d : Data r) : r.good 188588 199507 38903 60962 127746 :=
  r.join (j12531 r d) (j12447 r d) 188588 199507 (by decide +kernel)
theorem j12533 (r : Rules) (d : Data r) : r.good 191469 244003 61001 66798 32692 :=
  r.join (g6144_6400_3_3 r d) (g6400_6656_2_3 r d) 191469 244003 (by decide +kernel)
theorem j12534 (r : Rules) (d : Data r) : r.good 191469 200426 61001 72470 65638 :=
  r.join (j12533 r d) (j11934 r d) 191469 200426 (by decide +kernel)
theorem j12535 (r : Rules) (d : Data r) : r.good 191469 200426 61001 84048 132214 :=
  r.join (j12534 r d) (j12250 r d) 191469 200426 (by decide +kernel)
theorem j12536 (r : Rules) (d : Data r) : r.good 191469 199507 38903 84048 259960 :=
  r.join (j12532 r d) (j12535 r d) 191469 199507 (by decide +kernel)
theorem j12537 (r : Rules) (d : Data r) : r.good 193502 197406 3041 84048 465230 :=
  r.join (j12529 r d) (j12536 r d) 193502 197406 (by decide +kernel)
theorem j12538 (r : Rules) (d : Data r) : r.good 191234 269750 89917 95618 33794 :=
  r.join (g8704_8960_2_2 r d) (g8960_9216_2_2 r d) 191234 269750 (by decide +kernel)
theorem j12539 (r : Rules) (d : Data r) : r.good 191234 252158 84053 95618 67397 :=
  r.join (j12398 r d) (j12538 r d) 191234 252158 (by decide +kernel)
theorem j12540 (r : Rules) (d : Data r) : r.good 101581 286862 95621 101582 33975 :=
  r.join (g9216_9472_1_2 r d) (g9472_9728_1_2 r d) 101581 286862 (by decide +kernel)
theorem j12541 (r : Rules) (d : Data r) : r.good 107609 203197 95621 107610 68122 :=
  r.join (j12540 r d) (j11185 r d) 107609 203197 (by decide +kernel)
theorem j12542 (r : Rules) (d : Data r) : r.good 191234 203197 84053 107610 135519 :=
  r.join (j12539 r d) (j12541 r d) 191234 203197 (by decide +kernel)
theorem j12543 (r : Rules) (d : Data r) : r.good 191234 203197 84053 131544 273671 :=
  r.join (j12542 r d) (j11686 r d) 191234 203197 (by decide +kernel)
theorem j12544 (r : Rules) (d : Data r) : r.good 191234 203197 84053 180512 556202 :=
  r.join (j12543 r d) (j12406 r d) 191234 203197 (by decide +kernel)
theorem j12545 (r : Rules) (d : Data r) : r.good 193502 197406 3041 180512 1021432 :=
  r.join (j12537 r d) (j12544 r d) 193502 197406 (by decide +kernel)
theorem j12546 (r : Rules) (d : Data r) : r.good 192931 373465 186733 192932 35910 :=
  r.join (g16896_17152_1_1 r d) (g17152_17408_1_1 r d) 192931 373465 (by decide +kernel)
theorem j12547 (r : Rules) (d : Data r) : r.good 192931 361065 180533 192932 71723 :=
  r.join (j12499 r d) (j12546 r d) 192931 361065 (by decide +kernel)
theorem j12548 (r : Rules) (d : Data r) : r.good 193493 361065 180533 193494 74954 :=
  r.join (j12547 r d) (g17408_17454_1_1 r d) 193493 361065 (by decide +kernel)
theorem j12549 (r : Rules) (d : Data r) : r.good 193502 197406 3041 193494 1096386 :=
  r.join (j12545 r d) (j12548 r d) 193502 197406 (by decide +kernel)
theorem block324 (r : Rules) (d : Data r) : r.cover 193506 197406 :=
  r.finish (j12549 r d) 193506 197406 57 (by decide +kernel)
theorem j12550 (r : Rules) (d : Data r) : r.good 195180 201933 3191 3360 980 :=
  r.join (g450_458_60_63 r d) (g458_472_58_61 r d) 195180 201933 (by decide +kernel)
theorem j12551 (r : Rules) (d : Data r) : r.good 195180 201933 3109 3360 1351 :=
  r.join (g441_450_61_64 r d) (j12550 r d) 195180 201933 (by decide +kernel)
theorem j12552 (r : Rules) (d : Data r) : r.good 195635 202862 3461 3674 1273 :=
  r.join (g482_497_55_58 r d) (g497_512_53_56 r d) 195635 202862 (by decide +kernel)
theorem j12553 (r : Rules) (d : Data r) : r.good 197049 201659 3361 3674 1742 :=
  r.join (g472_482_57_59 r d) (j12552 r d) 197049 201659 (by decide +kernel)
theorem j12554 (r : Rules) (d : Data r) : r.good 197049 201659 3109 3674 3093 :=
  r.join (j12551 r d) (j12553 r d) 197049 201659 (by decide +kernel)
theorem j12555 (r : Rules) (d : Data r) : r.good 196150 202234 3677 3924 1379 :=
  r.join (g512_528_51_54 r d) (g528_543_50_52 r d) 196150 202234 (by decide +kernel)
theorem j12556 (r : Rules) (d : Data r) : r.good 196150 202234 3677 4052 2096 :=
  r.join (j12555 r d) (g543_558_48_51 r d) 196150 202234 (by decide +kernel)
theorem j12557 (r : Rules) (d : Data r) : r.good 197252 202184 4273 4652 2085 :=
  r.join (g585_608_44_47 r d) (g608_628_42_44 r d) 197252 202184 (by decide +kernel)
theorem j12558 (r : Rules) (d : Data r) : r.good 197252 202184 4057 4652 3383 :=
  r.join (g558_585_46_49 r d) (j12557 r d) 197252 202184 (by decide +kernel)
theorem j12559 (r : Rules) (d : Data r) : r.good 197252 202184 3677 4652 5479 :=
  r.join (j12556 r d) (j12558 r d) 197252 202184 (by decide +kernel)
theorem j12560 (r : Rules) (d : Data r) : r.good 196841 202145 4657 5078 2351 :=
  r.join (g628_646_41_43 r d) (g646_677_38_41 r d) 196841 202145 (by decide +kernel)
theorem j12561 (r : Rules) (d : Data r) : r.good 197244 202870 5081 5852 4470 :=
  r.join (g677_723_36_39 r d) (g723_768_33_36 r d) 197244 202870 (by decide +kernel)
theorem j12562 (r : Rules) (d : Data r) : r.good 197244 202145 4657 5852 6821 :=
  r.join (j12560 r d) (j12561 r d) 197244 202145 (by decide +kernel)
theorem j12563 (r : Rules) (d : Data r) : r.good 197252 202145 3677 5852 12300 :=
  r.join (j12559 r d) (j12562 r d) 197252 202145 (by decide +kernel)
theorem j12564 (r : Rules) (d : Data r) : r.good 196576 202982 5857 6654 4286 :=
  r.join (g768_800_32_34 r d) (g800_856_29_32 r d) 196576 202982 (by decide +kernel)
theorem j12565 (r : Rules) (d : Data r) : r.good 197002 202912 6997 8168 6443 :=
  r.join (g898_961_26_28 r d) (g961_1024_24_26 r d) 197002 202912 (by decide +kernel)
theorem j12566 (r : Rules) (d : Data r) : r.good 197002 202912 6659 8168 8582 :=
  r.join (g856_898_28_30 r d) (j12565 r d) 197002 202912 (by decide +kernel)
theorem j12567 (r : Rules) (d : Data r) : r.good 197002 202912 5857 8168 12868 :=
  r.join (j12564 r d) (j12566 r d) 197002 202912 (by decide +kernel)
theorem j12568 (r : Rules) (d : Data r) : r.good 197252 202145 3677 8168 25168 :=
  r.join (j12563 r d) (j12567 r d) 197252 202145 (by decide +kernel)
theorem j12569 (r : Rules) (d : Data r) : r.good 197252 201659 3109 8168 28261 :=
  r.join (j12554 r d) (j12568 r d) 197252 201659 (by decide +kernel)
theorem j12570 (r : Rules) (d : Data r) : r.good 195699 204274 8171 10464 13444 :=
  r.join (g1024_1152_21_24 r d) (g1152_1280_18_21 r d) 195699 204274 (by decide +kernel)
theorem j12571 (r : Rules) (d : Data r) : r.good 193665 209539 10477 12912 13837 :=
  r.join (g1280_1408_16_19 r d) (g1408_1536_15_17 r d) 193665 209539 (by decide +kernel)
theorem j12572 (r : Rules) (d : Data r) : r.good 195699 204274 8171 12912 27281 :=
  r.join (j12570 r d) (j12571 r d) 195699 204274 (by decide +kernel)
theorem j12573 (r : Rules) (d : Data r) : r.good 196691 206671 12917 17882 28469 :=
  r.join (g1536_1792_12_15 r d) (g1792_2048_11_13 r d) 196691 206671 (by decide +kernel)
theorem j12574 (r : Rules) (d : Data r) : r.good 196691 204274 8171 17882 55750 :=
  r.join (j12572 r d) (j12573 r d) 196691 204274 (by decide +kernel)
theorem j12575 (r : Rules) (d : Data r) : r.good 197252 201659 3109 17882 84011 :=
  r.join (j12569 r d) (j12574 r d) 197252 201659 (by decide +kernel)
theorem j12576 (r : Rules) (d : Data r) : r.good 197281 204711 22963 28184 29979 :=
  r.join (g2560_2816_7_8 r d) (g2816_3072_7_7 r d) 197281 204711 (by decide +kernel)
theorem j12577 (r : Rules) (d : Data r) : r.good 197281 204069 17891 28184 59293 :=
  r.join (j12526 r d) (j12576 r d) 197281 204069 (by decide +kernel)
theorem j12578 (r : Rules) (d : Data r) : r.good 185214 216096 28201 33488 30538 :=
  r.join (g3072_3328_6_7 r d) (g3328_3584_5_6 r d) 185214 216096 (by decide +kernel)
theorem j12579 (r : Rules) (d : Data r) : r.good 194455 217145 33493 38892 31007 :=
  r.join (g3584_3840_5_6 r d) (g3840_4096_5_5 r d) 194455 217145 (by decide +kernel)
theorem j12580 (r : Rules) (d : Data r) : r.good 194455 216096 28201 38892 61545 :=
  r.join (j12578 r d) (j12579 r d) 194455 216096 (by decide +kernel)
theorem j12581 (r : Rules) (d : Data r) : r.good 197281 204069 17891 38892 120838 :=
  r.join (j12577 r d) (j12580 r d) 197281 204069 (by decide +kernel)
theorem j12582 (r : Rules) (d : Data r) : r.good 197281 201659 3109 38892 204849 :=
  r.join (j12575 r d) (j12581 r d) 197281 201659 (by decide +kernel)
theorem j12583 (r : Rules) (d : Data r) : r.good 166503 210763 49877 55502 32120 :=
  r.join (g5120_5376_3_4 r d) (g5376_5632_3_3 r d) 166503 210763 (by decide +kernel)
theorem j12584 (r : Rules) (d : Data r) : r.good 182883 210763 49877 60962 64535 :=
  r.join (j12583 r d) (j12446 r d) 182883 210763 (by decide +kernel)
theorem j12585 (r : Rules) (d : Data r) : r.good 188588 208104 38903 60962 127746 :=
  r.join (j12531 r d) (j12584 r d) 188588 208104 (by decide +kernel)
theorem j12586 (r : Rules) (d : Data r) : r.good 144938 209216 66809 72470 32946 :=
  r.join (g6656_6912_2_3 r d) (g6912_7168_2_2 r d) 144938 209216 (by decide +kernel)
theorem j12587 (r : Rules) (d : Data r) : r.good 191469 209216 61001 72470 65638 :=
  r.join (j12533 r d) (j12586 r d) 191469 209216 (by decide +kernel)
theorem j12588 (r : Rules) (d : Data r) : r.good 191469 209216 61001 84048 132214 :=
  r.join (j12587 r d) (j12250 r d) 191469 209216 (by decide +kernel)
theorem j12589 (r : Rules) (d : Data r) : r.good 191469 208104 38903 84048 259960 :=
  r.join (j12585 r d) (j12588 r d) 191469 208104 (by decide +kernel)
theorem j12590 (r : Rules) (d : Data r) : r.good 197281 201659 3109 84048 464809 :=
  r.join (j12582 r d) (j12589 r d) 197281 201659 (by decide +kernel)
theorem j12591 (r : Rules) (d : Data r) : r.good 197338 286862 95621 101582 33975 :=
  r.join (g9216_9472_2_2 r d) (g9472_9728_1_2 r d) 197338 286862 (by decide +kernel)
theorem j12592 (r : Rules) (d : Data r) : r.good 197338 203197 95621 107610 68122 :=
  r.join (j12591 r d) (j11185 r d) 197338 203197 (by decide +kernel)
theorem j12593 (r : Rules) (d : Data r) : r.good 197338 203197 84053 107610 135519 :=
  r.join (j12539 r d) (j12592 r d) 197338 203197 (by decide +kernel)
theorem j12594 (r : Rules) (d : Data r) : r.good 197338 203197 84053 131544 273671 :=
  r.join (j12593 r d) (j11686 r d) 197338 203197 (by decide +kernel)
theorem j12595 (r : Rules) (d : Data r) : r.good 197338 203197 84053 180512 556202 :=
  r.join (j12594 r d) (j12406 r d) 197338 203197 (by decide +kernel)
theorem j12596 (r : Rules) (d : Data r) : r.good 197338 201659 3109 180512 1021011 :=
  r.join (j12590 r d) (j12595 r d) 197338 201659 (by decide +kernel)
theorem j12597 (r : Rules) (d : Data r) : r.good 197389 385897 192949 197390 25588 :=
  r.join (g17408_17664_1_1 r d) (g17664_17772_1_1 r d) 197389 385897 (by decide +kernel)
theorem j12598 (r : Rules) (d : Data r) : r.good 197389 361065 180533 197390 97311 :=
  r.join (j12547 r d) (j12597 r d) 197389 361065 (by decide +kernel)
theorem j12599 (r : Rules) (d : Data r) : r.good 197389 201659 3109 197390 1118322 :=
  r.join (j12596 r d) (j12598 r d) 197389 201659 (by decide +kernel)
theorem block325 (r : Rules) (d : Data r) : r.cover 197407 201306 :=
  r.finish (j12599 r d) 197407 201306 57 (by decide +kernel)
theorem j12600 (r : Rules) (d : Data r) : r.good 201239 205594 3163 3374 1353 :=
  r.join (g445_462_61_64 r d) (g462_475_59_62 r d) 201239 205594 (by decide +kernel)
theorem j12601 (r : Rules) (d : Data r) : r.good 199976 207697 3469 3674 1085 :=
  r.join (g485_499_56_59 r d) (g499_512_54_57 r d) 199976 207697 (by decide +kernel)
theorem j12602 (r : Rules) (d : Data r) : r.good 201086 206728 3389 3674 1554 :=
  r.join (g475_485_58_60 r d) (j12601 r d) 201086 206728 (by decide +kernel)
theorem j12603 (r : Rules) (d : Data r) : r.good 201239 205594 3163 3674 2907 :=
  r.join (j12600 r d) (j12602 r d) 201239 205594 (by decide +kernel)
theorem j12604 (r : Rules) (d : Data r) : r.good 200073 205911 3677 3924 1331 :=
  r.join (g512_528_52_55 r d) (g528_543_51_53 r d) 200073 205911 (by decide +kernel)
theorem j12605 (r : Rules) (d : Data r) : r.good 200073 205911 3677 4052 2048 :=
  r.join (j12604 r d) (g543_558_49_52 r d) 200073 205911 (by decide +kernel)
theorem j12606 (r : Rules) (d : Data r) : r.good 200737 206906 4057 4392 1877 :=
  r.join (g558_585_47_50 r d) (g585_597_45_48 r d) 200737 206906 (by decide +kernel)
theorem j12607 (r : Rules) (d : Data r) : r.good 198786 206594 4397 4734 1993 :=
  r.join (g597_619_43_46 r d) (g619_638_42_44 r d) 198786 206594 (by decide +kernel)
theorem j12608 (r : Rules) (d : Data r) : r.good 200737 206594 4057 4734 3870 :=
  r.join (j12606 r d) (j12607 r d) 200737 206594 (by decide +kernel)
theorem j12609 (r : Rules) (d : Data r) : r.good 200737 205911 3677 4734 5918 :=
  r.join (j12605 r d) (j12608 r d) 200737 205911 (by decide +kernel)
theorem j12610 (r : Rules) (d : Data r) : r.good 200440 205860 4751 5238 2751 :=
  r.join (g638_671_40_43 r d) (g671_696_38_40 r d) 200440 205860 (by decide +kernel)
theorem j12611 (r : Rules) (d : Data r) : r.good 200052 205830 5261 5852 3533 :=
  r.join (g696_732_36_39 r d) (g732_768_34_36 r d) 200052 205830 (by decide +kernel)
theorem j12612 (r : Rules) (d : Data r) : r.good 200440 205830 4751 5852 6284 :=
  r.join (j12610 r d) (j12611 r d) 200440 205830 (by decide +kernel)
theorem j12613 (r : Rules) (d : Data r) : r.good 200737 205830 3677 5852 12202 :=
  r.join (j12609 r d) (j12612 r d) 200737 205830 (by decide +kernel)
theorem j12614 (r : Rules) (d : Data r) : r.good 199590 209133 5857 6654 4336 :=
  r.join (g768_800_32_35 r d) (g800_856_30_33 r d) 199590 209133 (by decide +kernel)
theorem j12615 (r : Rules) (d : Data r) : r.good 200259 206428 6659 8168 8480 :=
  r.join (g856_940_27_30 r d) (g940_1024_24_27 r d) 200259 206428 (by decide +kernel)
theorem j12616 (r : Rules) (d : Data r) : r.good 200259 206428 5857 8168 12816 :=
  r.join (j12614 r d) (j12615 r d) 200259 206428 (by decide +kernel)
theorem j12617 (r : Rules) (d : Data r) : r.good 200737 205830 3677 8168 25018 :=
  r.join (j12613 r d) (j12616 r d) 200737 205830 (by decide +kernel)
theorem j12618 (r : Rules) (d : Data r) : r.good 201239 205594 3163 8168 27925 :=
  r.join (j12603 r d) (j12617 r d) 201239 205594 (by decide +kernel)
theorem j12619 (r : Rules) (d : Data r) : r.good 198797 209783 8741 10464 10104 :=
  r.join (g1088_1184_20_23 r d) (g1184_1280_19_21 r d) 198797 209783 (by decide +kernel)
theorem j12620 (r : Rules) (d : Data r) : r.good 200951 209783 8171 10464 13443 :=
  r.join (g1024_1088_23_25 r d) (j12619 r d) 200951 209783 (by decide +kernel)
theorem j12621 (r : Rules) (d : Data r) : r.good 199631 209539 10477 12912 13837 :=
  r.join (g1280_1408_17_19 r d) (g1408_1536_15_17 r d) 199631 209539 (by decide +kernel)
theorem j12622 (r : Rules) (d : Data r) : r.good 200951 209539 8171 12912 27280 :=
  r.join (j12620 r d) (j12621 r d) 200951 209539 (by decide +kernel)
theorem j12623 (r : Rules) (d : Data r) : r.good 199537 206671 12917 17882 28469 :=
  r.join (g1536_1792_13_15 r d) (g1792_2048_11_13 r d) 199537 206671 (by decide +kernel)
theorem j12624 (r : Rules) (d : Data r) : r.good 200951 206671 8171 17882 55749 :=
  r.join (j12622 r d) (j12623 r d) 200951 206671 (by decide +kernel)
theorem j12625 (r : Rules) (d : Data r) : r.good 201239 205594 3163 17882 83674 :=
  r.join (j12618 r d) (j12624 r d) 201239 205594 (by decide +kernel)
theorem j12626 (r : Rules) (d : Data r) : r.good 183688 214691 17891 22962 29314 :=
  r.join (g2048_2304_9_11 r d) (g2304_2560_8_10 r d) 183688 214691 (by decide +kernel)
theorem j12627 (r : Rules) (d : Data r) : r.good 197281 206666 22963 28184 29979 :=
  r.join (g2560_2816_7_8 r d) (g2816_3072_7_8 r d) 197281 206666 (by decide +kernel)
theorem j12628 (r : Rules) (d : Data r) : r.good 197281 206666 17891 28184 59293 :=
  r.join (j12626 r d) (j12627 r d) 197281 206666 (by decide +kernel)
theorem j12629 (r : Rules) (d : Data r) : r.good 200922 216096 28201 33488 30538 :=
  r.join (g3072_3328_6_7 r d) (g3328_3584_6_6 r d) 200922 216096 (by decide +kernel)
theorem j12630 (r : Rules) (d : Data r) : r.good 200922 216096 28201 38892 61545 :=
  r.join (j12629 r d) (j12579 r d) 200922 216096 (by decide +kernel)
theorem j12631 (r : Rules) (d : Data r) : r.good 200922 206666 17891 38892 120838 :=
  r.join (j12628 r d) (j12630 r d) 200922 206666 (by decide +kernel)
theorem j12632 (r : Rules) (d : Data r) : r.good 201239 205594 3163 38892 204512 :=
  r.join (j12625 r d) (j12631 r d) 201239 205594 (by decide +kernel)
theorem j12633 (r : Rules) (d : Data r) : r.good 199484 221394 44279 49872 31790 :=
  r.join (g4608_4864_4_4 r d) (g4864_5120_4_4 r d) 199484 221394 (by decide +kernel)
theorem j12634 (r : Rules) (d : Data r) : r.good 199484 208104 38903 49872 63211 :=
  r.join (j12530 r d) (j12633 r d) 199484 208104 (by decide +kernel)
theorem j12635 (r : Rules) (d : Data r) : r.good 199484 208104 38903 60962 127746 :=
  r.join (j12634 r d) (j12584 r d) 199484 208104 (by decide +kernel)
theorem j12636 (r : Rules) (d : Data r) : r.good 200391 244003 61001 66798 32692 :=
  r.join (g6144_6400_3_3 r d) (g6400_6656_3_3 r d) 200391 244003 (by decide +kernel)
theorem j12637 (r : Rules) (d : Data r) : r.good 200391 209216 61001 72470 65638 :=
  r.join (j12636 r d) (j12586 r d) 200391 209216 (by decide +kernel)
theorem j12638 (r : Rules) (d : Data r) : r.good 200391 209216 61001 84048 132214 :=
  r.join (j12637 r d) (j12250 r d) 200391 209216 (by decide +kernel)
theorem j12639 (r : Rules) (d : Data r) : r.good 200391 208104 38903 84048 259960 :=
  r.join (j12635 r d) (j12638 r d) 200391 208104 (by decide +kernel)
theorem j12640 (r : Rules) (d : Data r) : r.good 201239 205594 3163 84048 464472 :=
  r.join (j12632 r d) (j12639 r d) 201239 205594 (by decide +kernel)
theorem j12641 (r : Rules) (d : Data r) : r.good 107609 209193 101599 107610 34147 :=
  r.join (g9728_9984_1_2 r d) (g9984_10240_1_1 r d) 107609 209193 (by decide +kernel)
theorem j12642 (r : Rules) (d : Data r) : r.good 197338 209193 95621 107610 68122 :=
  r.join (j12591 r d) (j12641 r d) 197338 209193 (by decide +kernel)
theorem j12643 (r : Rules) (d : Data r) : r.good 197338 209193 84053 107610 135519 :=
  r.join (j12539 r d) (j12642 r d) 197338 209193 (by decide +kernel)
theorem j12644 (r : Rules) (d : Data r) : r.good 197338 209193 84053 131544 273671 :=
  r.join (j12643 r d) (j11686 r d) 197338 209193 (by decide +kernel)
theorem j12645 (r : Rules) (d : Data r) : r.good 197338 209193 84053 180512 556202 :=
  r.join (j12644 r d) (j12406 r d) 197338 209193 (by decide +kernel)
theorem j12646 (r : Rules) (d : Data r) : r.good 201239 205594 3163 180512 1020674 :=
  r.join (j12640 r d) (j12645 r d) 201239 205594 (by decide +kernel)
theorem j12647 (r : Rules) (d : Data r) : r.good 199211 385897 192949 199212 36005 :=
  r.join (g17408_17664_1_1 r d) (g17664_17920_1_1 r d) 199211 385897 (by decide +kernel)
theorem j12648 (r : Rules) (d : Data r) : r.good 201307 385897 192949 201308 47558 :=
  r.join (j12647 r d) (g17920_18084_1_1 r d) 201307 385897 (by decide +kernel)
theorem j12649 (r : Rules) (d : Data r) : r.good 201307 361065 180533 201308 119281 :=
  r.join (j12547 r d) (j12648 r d) 201307 361065 (by decide +kernel)
theorem j12650 (r : Rules) (d : Data r) : r.good 201307 205594 3163 201308 1139955 :=
  r.join (j12646 r d) (j12649 r d) 201307 205594 (by decide +kernel)
theorem block326 (r : Rules) (d : Data r) : r.cover 201307 205206 :=
  r.finish (j12650 r d) 201307 205206 57 (by decide +kernel)
theorem j12651 (r : Rules) (d : Data r) : r.good 203191 209364 3221 3434 1215 :=
  r.join (g454_469_61_64 r d) (g469_480_59_62 r d) 203191 209364 (by decide +kernel)
theorem j12652 (r : Rules) (d : Data r) : r.good 202179 209862 3449 3674 1368 :=
  r.join (g480_496_57_60 r d) (g496_512_55_58 r d) 202179 209862 (by decide +kernel)
theorem j12653 (r : Rules) (d : Data r) : r.good 203191 209364 3221 3674 2583 :=
  r.join (j12651 r d) (j12652 r d) 203191 209364 (by decide +kernel)
theorem j12654 (r : Rules) (d : Data r) : r.good 203996 209588 3677 3924 1426 :=
  r.join (g512_528_53_56 r d) (g528_543_52_54 r d) 203996 209588 (by decide +kernel)
theorem j12655 (r : Rules) (d : Data r) : r.good 203996 209588 3677 4052 2143 :=
  r.join (j12654 r d) (g543_558_50_53 r d) 203996 209588 (by decide +kernel)
theorem j12656 (r : Rules) (d : Data r) : r.good 204644 209376 4273 4652 2085 :=
  r.join (g585_608_45_48 r d) (g608_628_44_46 r d) 204644 209376 (by decide +kernel)
theorem j12657 (r : Rules) (d : Data r) : r.good 205008 209376 4057 4652 3335 :=
  r.join (g558_585_48_51 r d) (j12656 r d) 205008 209376 (by decide +kernel)
theorem j12658 (r : Rules) (d : Data r) : r.good 205008 209376 3677 4652 5478 :=
  r.join (j12655 r d) (j12657 r d) 205008 209376 (by decide +kernel)
theorem j12659 (r : Rules) (d : Data r) : r.good 203647 209564 4657 5190 2942 :=
  r.join (g628_663_41_44 r d) (g663_690_39_42 r d) 203647 209564 (by decide +kernel)
theorem j12660 (r : Rules) (d : Data r) : r.good 204785 210025 5197 5852 3779 :=
  r.join (g690_729_37_40 r d) (g729_768_35_37 r d) 204785 210025 (by decide +kernel)
theorem j12661 (r : Rules) (d : Data r) : r.good 204785 209564 4657 5852 6721 :=
  r.join (j12659 r d) (j12660 r d) 204785 209564 (by decide +kernel)
theorem j12662 (r : Rules) (d : Data r) : r.good 205008 209376 3677 5852 12199 :=
  r.join (j12658 r d) (j12661 r d) 205008 209376 (by decide +kernel)
theorem j12663 (r : Rules) (d : Data r) : r.good 204448 210851 5857 6842 5558 :=
  r.join (g768_832_32_35 r d) (g832_880_29_32 r d) 204448 210851 (by decide +kernel)
theorem j12664 (r : Rules) (d : Data r) : r.good 204175 210811 6857 8168 7310 :=
  r.join (g880_952_27_30 r d) (g952_1024_25_27 r d) 204175 210811 (by decide +kernel)
theorem j12665 (r : Rules) (d : Data r) : r.good 204448 210811 5857 8168 12868 :=
  r.join (j12663 r d) (j12664 r d) 204448 210811 (by decide +kernel)
theorem j12666 (r : Rules) (d : Data r) : r.good 205008 209376 3677 8168 25067 :=
  r.join (j12662 r d) (j12665 r d) 205008 209376 (by decide +kernel)
theorem j12667 (r : Rules) (d : Data r) : r.good 205008 209364 3221 8168 27650 :=
  r.join (j12653 r d) (j12666 r d) 205008 209364 (by decide +kernel)
theorem j12668 (r : Rules) (d : Data r) : r.good 205018 212445 8171 10464 13391 :=
  r.join (g1024_1152_22_25 r d) (g1152_1280_19_22 r d) 205018 212445 (by decide +kernel)
theorem j12669 (r : Rules) (d : Data r) : r.good 205018 209539 8171 12912 27228 :=
  r.join (j12668 r d) (j12621 r d) 205018 209539 (by decide +kernel)
theorem j12670 (r : Rules) (d : Data r) : r.good 199537 215025 12917 17882 28469 :=
  r.join (g1536_1792_13_16 r d) (g1792_2048_11_13 r d) 199537 215025 (by decide +kernel)
theorem j12671 (r : Rules) (d : Data r) : r.good 205018 209539 8171 17882 55697 :=
  r.join (j12669 r d) (j12670 r d) 205018 209539 (by decide +kernel)
theorem j12672 (r : Rules) (d : Data r) : r.good 205018 209364 3221 17882 83347 :=
  r.join (j12667 r d) (j12671 r d) 205018 209364 (by decide +kernel)
theorem j12673 (r : Rules) (d : Data r) : r.good 203990 214691 17891 22962 29314 :=
  r.join (g2048_2304_10_11 r d) (g2304_2560_8_10 r d) 203990 214691 (by decide +kernel)
theorem j12674 (r : Rules) (d : Data r) : r.good 204664 229629 22963 28184 29979 :=
  r.join (g2560_2816_8_9 r d) (g2816_3072_7_8 r d) 204664 229629 (by decide +kernel)
theorem j12675 (r : Rules) (d : Data r) : r.good 204664 214691 17891 28184 59293 :=
  r.join (j12673 r d) (j12674 r d) 204664 214691 (by decide +kernel)
theorem j12676 (r : Rules) (d : Data r) : r.good 204664 214691 17891 38892 120838 :=
  r.join (j12675 r d) (j12630 r d) 204664 214691 (by decide +kernel)
theorem j12677 (r : Rules) (d : Data r) : r.good 205018 209364 3221 38892 204185 :=
  r.join (j12672 r d) (j12676 r d) 205018 209364 (by decide +kernel)
theorem j12678 (r : Rules) (d : Data r) : r.good 177092 233417 38903 44274 31421 :=
  r.join (g4096_4352_4_5 r d) (g4352_4608_4_5 r d) 177092 233417 (by decide +kernel)
theorem j12679 (r : Rules) (d : Data r) : r.good 199484 221394 38903 49872 63211 :=
  r.join (j12678 r d) (j12633 r d) 199484 221394 (by decide +kernel)
theorem j12680 (r : Rules) (d : Data r) : r.good 199484 210763 38903 60962 127746 :=
  r.join (j12679 r d) (j12584 r d) 199484 210763 (by decide +kernel)
theorem j12681 (r : Rules) (d : Data r) : r.good 200391 209216 38903 84048 259960 :=
  r.join (j12680 r d) (j12638 r d) 200391 209216 (by decide +kernel)
theorem j12682 (r : Rules) (d : Data r) : r.good 205018 209216 3221 84048 464145 :=
  r.join (j12677 r d) (j12681 r d) 205018 209216 (by decide +kernel)
theorem j12683 (r : Rules) (d : Data r) : r.good 203162 286862 95621 101582 33975 :=
  r.join (g9216_9472_2_2 r d) (g9472_9728_2_2 r d) 203162 286862 (by decide +kernel)
theorem j12684 (r : Rules) (d : Data r) : r.good 203162 209193 95621 107610 68122 :=
  r.join (j12683 r d) (j12641 r d) 203162 209193 (by decide +kernel)
theorem j12685 (r : Rules) (d : Data r) : r.good 203162 209193 84053 107610 135519 :=
  r.join (j12539 r d) (j12684 r d) 203162 209193 (by decide +kernel)
theorem j12686 (r : Rules) (d : Data r) : r.good 203162 209193 84053 131544 273671 :=
  r.join (j12685 r d) (j11686 r d) 203162 209193 (by decide +kernel)
theorem j12687 (r : Rules) (d : Data r) : r.good 203162 209193 84053 180512 556202 :=
  r.join (j12686 r d) (j12406 r d) 203162 209193 (by decide +kernel)
theorem j12688 (r : Rules) (d : Data r) : r.good 205018 209193 3221 180512 1020347 :=
  r.join (j12682 r d) (j12687 r d) 205018 209193 (by decide +kernel)
theorem j12689 (r : Rules) (d : Data r) : r.good 205201 398493 199247 205202 33699 :=
  r.join (g17920_18176_1_1 r d) (g18176_18398_1_1 r d) 205201 398493 (by decide +kernel)
theorem j12690 (r : Rules) (d : Data r) : r.good 205201 385897 192949 205202 69704 :=
  r.join (j12647 r d) (j12689 r d) 205201 385897 (by decide +kernel)
theorem j12691 (r : Rules) (d : Data r) : r.good 205201 361065 180533 205202 141427 :=
  r.join (j12547 r d) (j12690 r d) 205201 361065 (by decide +kernel)
theorem j12692 (r : Rules) (d : Data r) : r.good 205201 209193 3221 205202 1161774 :=
  r.join (j12688 r d) (j12691 r d) 205201 209193 (by decide +kernel)
theorem block327 (r : Rules) (d : Data r) : r.cover 205207 209106 :=
  r.finish (j12692 r d) 205207 209106 58 (by decide +kernel)
theorem j12693 (r : Rules) (d : Data r) : r.good 206422 214259 3467 3674 1227 :=
  r.join (g484_498_58_61 r d) (g498_512_56_59 r d) 206422 214259 (by decide +kernel)
theorem j12694 (r : Rules) (d : Data r) : r.good 207780 214259 3373 3674 1696 :=
  r.join (g474_484_60_63 r d) (j12693 r d) 207780 214259 (by decide +kernel)
theorem j12695 (r : Rules) (d : Data r) : r.good 209002 214259 3299 3674 2304 :=
  r.join (g461_474_62_64 r d) (j12694 r d) 209002 214259 (by decide +kernel)
theorem j12696 (r : Rules) (d : Data r) : r.good 207919 213265 3677 3924 1426 :=
  r.join (g512_528_54_57 r d) (g528_543_53_55 r d) 207919 213265 (by decide +kernel)
theorem j12697 (r : Rules) (d : Data r) : r.good 207950 215020 3929 4160 1341 :=
  r.join (g543_558_51_54 r d) (g558_572_50_52 r d) 207950 215020 (by decide +kernel)
theorem j12698 (r : Rules) (d : Data r) : r.good 207950 213265 3677 4160 2767 :=
  r.join (j12696 r d) (j12697 r d) 207950 213265 (by decide +kernel)
theorem j12699 (r : Rules) (d : Data r) : r.good 208252 215452 4397 4734 1993 :=
  r.join (g597_619_45_48 r d) (g619_638_44_46 r d) 208252 215452 (by decide +kernel)
theorem j12700 (r : Rules) (d : Data r) : r.good 208252 213026 4177 4734 3199 :=
  r.join (g572_597_47_50 r d) (j12699 r d) 208252 213026 (by decide +kernel)
theorem j12701 (r : Rules) (d : Data r) : r.good 208252 213026 3677 4734 5966 :=
  r.join (j12698 r d) (j12700 r d) 208252 213026 (by decide +kernel)
theorem j12702 (r : Rules) (d : Data r) : r.good 205451 213794 4751 5238 2702 :=
  r.join (g638_671_41_44 r d) (g671_696_39_42 r d) 205451 213794 (by decide +kernel)
theorem j12703 (r : Rules) (d : Data r) : r.good 205609 215700 5261 5852 3483 :=
  r.join (g696_732_37_40 r d) (g732_768_35_38 r d) 205609 215700 (by decide +kernel)
theorem j12704 (r : Rules) (d : Data r) : r.good 205609 213794 4751 5852 6185 :=
  r.join (j12702 r d) (j12703 r d) 205609 213794 (by decide +kernel)
theorem j12705 (r : Rules) (d : Data r) : r.good 208252 213026 3677 5852 12151 :=
  r.join (j12701 r d) (j12704 r d) 208252 213026 (by decide +kernel)
theorem j12706 (r : Rules) (d : Data r) : r.good 208862 215284 5857 6654 4336 :=
  r.join (g768_800_34_36 r d) (g800_856_31_34 r d) 208862 215284 (by decide +kernel)
theorem j12707 (r : Rules) (d : Data r) : r.good 207676 213087 6659 8168 8583 :=
  r.join (g856_940_28_31 r d) (g940_1024_25_28 r d) 207676 213087 (by decide +kernel)
theorem j12708 (r : Rules) (d : Data r) : r.good 208862 213087 5857 8168 12919 :=
  r.join (j12706 r d) (j12707 r d) 208862 213087 (by decide +kernel)
theorem j12709 (r : Rules) (d : Data r) : r.good 208862 213026 3677 8168 25070 :=
  r.join (j12705 r d) (j12708 r d) 208862 213026 (by decide +kernel)
theorem j12710 (r : Rules) (d : Data r) : r.good 209002 213026 3299 8168 27374 :=
  r.join (j12695 r d) (j12709 r d) 209002 213026 (by decide +kernel)
theorem j12711 (r : Rules) (d : Data r) : r.good 201621 218524 8741 10464 10051 :=
  r.join (g1088_1184_21_24 r d) (g1184_1280_19_22 r d) 201621 218524 (by decide +kernel)
theorem j12712 (r : Rules) (d : Data r) : r.good 201621 218524 8171 10464 13390 :=
  r.join (g1024_1088_23_26 r d) (j12711 r d) 201621 218524 (by decide +kernel)
theorem j12713 (r : Rules) (d : Data r) : r.good 206576 220016 10477 12912 13837 :=
  r.join (g1280_1408_17_20 r d) (g1408_1536_16_18 r d) 206576 220016 (by decide +kernel)
theorem j12714 (r : Rules) (d : Data r) : r.good 206576 218524 8171 12912 27227 :=
  r.join (j12712 r d) (j12713 r d) 206576 218524 (by decide +kernel)
theorem j12715 (r : Rules) (d : Data r) : r.good 206576 215025 8171 17882 55696 :=
  r.join (j12714 r d) (j12670 r d) 206576 215025 (by decide +kernel)
theorem j12716 (r : Rules) (d : Data r) : r.good 209002 213026 3299 17882 83070 :=
  r.join (j12710 r d) (j12715 r d) 209002 213026 (by decide +kernel)
theorem j12717 (r : Rules) (d : Data r) : r.good 206649 214691 17891 22962 29314 :=
  r.join (g2048_2304_10_11 r d) (g2304_2560_9_10 r d) 206649 214691 (by decide +kernel)
theorem j12718 (r : Rules) (d : Data r) : r.good 206649 214691 17891 28184 59293 :=
  r.join (j12717 r d) (j12674 r d) 206649 214691 (by decide +kernel)
theorem j12719 (r : Rules) (d : Data r) : r.good 206649 214691 17891 38892 120838 :=
  r.join (j12718 r d) (j12630 r d) 206649 214691 (by decide +kernel)
theorem j12720 (r : Rules) (d : Data r) : r.good 209002 213026 3299 38892 203908 :=
  r.join (j12716 r d) (j12719 r d) 209002 213026 (by decide +kernel)
theorem j12721 (r : Rules) (d : Data r) : r.good 208085 233417 38903 44274 31421 :=
  r.join (g4096_4352_5_5 r d) (g4352_4608_4_5 r d) 208085 233417 (by decide +kernel)
theorem j12722 (r : Rules) (d : Data r) : r.good 208085 221394 38903 49872 63211 :=
  r.join (j12721 r d) (j12633 r d) 208085 221394 (by decide +kernel)
theorem j12723 (r : Rules) (d : Data r) : r.good 166503 249384 49877 55502 32120 :=
  r.join (g5120_5376_3_4 r d) (g5376_5632_3_4 r d) 166503 249384 (by decide +kernel)
theorem j12724 (r : Rules) (d : Data r) : r.good 182883 222043 49877 60962 64535 :=
  r.join (j12723 r d) (j12446 r d) 182883 222043 (by decide +kernel)
theorem j12725 (r : Rules) (d : Data r) : r.good 208085 221394 38903 60962 127746 :=
  r.join (j12722 r d) (j12724 r d) 208085 221394 (by decide +kernel)
theorem j12726 (r : Rules) (d : Data r) : r.good 144938 267235 66809 72470 32946 :=
  r.join (g6656_6912_2_3 r d) (g6912_7168_2_3 r d) 144938 267235 (by decide +kernel)
theorem j12727 (r : Rules) (d : Data r) : r.good 200391 244003 61001 72470 65638 :=
  r.join (j12636 r d) (j12726 r d) 200391 244003 (by decide +kernel)
theorem j12728 (r : Rules) (d : Data r) : r.good 200391 217442 61001 84048 132214 :=
  r.join (j12727 r d) (j12250 r d) 200391 217442 (by decide +kernel)
theorem j12729 (r : Rules) (d : Data r) : r.good 208085 217442 38903 84048 259960 :=
  r.join (j12725 r d) (j12728 r d) 208085 217442 (by decide +kernel)
theorem j12730 (r : Rules) (d : Data r) : r.good 209002 213026 3299 84048 463868 :=
  r.join (j12720 r d) (j12729 r d) 209002 213026 (by decide +kernel)
theorem j12731 (r : Rules) (d : Data r) : r.good 107609 304796 101599 107610 34147 :=
  r.join (g9728_9984_1_2 r d) (g9984_10240_1_2 r d) 107609 304796 (by decide +kernel)
theorem j12732 (r : Rules) (d : Data r) : r.good 203162 286862 95621 107610 68122 :=
  r.join (j12683 r d) (j12731 r d) 203162 286862 (by decide +kernel)
theorem j12733 (r : Rules) (d : Data r) : r.good 203162 252158 84053 107610 135519 :=
  r.join (j12539 r d) (j12732 r d) 203162 252158 (by decide +kernel)
theorem j12734 (r : Rules) (d : Data r) : r.good 203162 215241 84053 131544 273671 :=
  r.join (j12733 r d) (j11686 r d) 203162 215241 (by decide +kernel)
theorem j12735 (r : Rules) (d : Data r) : r.good 203162 215241 84053 180512 556202 :=
  r.join (j12734 r d) (j12406 r d) 203162 215241 (by decide +kernel)
theorem j12736 (r : Rules) (d : Data r) : r.good 209002 213026 3299 180512 1020070 :=
  r.join (j12730 r d) (j12735 r d) 209002 213026 (by decide +kernel)
theorem j12737 (r : Rules) (d : Data r) : r.good 205559 398493 199247 205560 36099 :=
  r.join (g17920_18176_1_1 r d) (g18176_18432_1_1 r d) 205559 398493 (by decide +kernel)
theorem j12738 (r : Rules) (d : Data r) : r.good 205559 385897 192949 205560 72104 :=
  r.join (j12647 r d) (j12737 r d) 205559 385897 (by decide +kernel)
theorem j12739 (r : Rules) (d : Data r) : r.good 205559 361065 180533 205560 143827 :=
  r.join (j12547 r d) (j12738 r d) 205559 361065 (by decide +kernel)
theorem j12740 (r : Rules) (d : Data r) : r.good 209089 411177 205589 209090 20628 :=
  r.join (g18432_18688_1_1 r d) (g18688_18724_1_1 r d) 209089 411177 (by decide +kernel)
theorem j12741 (r : Rules) (d : Data r) : r.good 209089 361065 180533 209090 164455 :=
  r.join (j12739 r d) (j12740 r d) 209089 361065 (by decide +kernel)
theorem j12742 (r : Rules) (d : Data r) : r.good 209089 213026 3299 209090 1184525 :=
  r.join (j12736 r d) (j12741 r d) 209089 213026 (by decide +kernel)
theorem block328 (r : Rules) (d : Data r) : r.cover 209107 213006 :=
  r.finish (j12742 r d) 209107 213006 58 (by decide +kernel)
theorem j12743 (r : Rules) (d : Data r) : r.good 212820 216976 3449 3674 1415 :=
  r.join (g480_496_60_62 r d) (g496_512_57_60 r d) 212820 216976 (by decide +kernel)
theorem j12744 (r : Rules) (d : Data r) : r.good 212846 216976 3343 3674 1930 :=
  r.join (g469_480_62_64 r d) (j12743 r d) 212846 216976 (by decide +kernel)
theorem j12745 (r : Rules) (d : Data r) : r.good 212968 216942 3677 3924 1426 :=
  r.join (g512_528_56_58 r d) (g528_543_54_56 r d) 212968 216942 (by decide +kernel)
theorem j12746 (r : Rules) (d : Data r) : r.good 212109 219077 3929 4160 1341 :=
  r.join (g543_558_52_55 r d) (g558_572_51_53 r d) 212109 219077 (by decide +kernel)
theorem j12747 (r : Rules) (d : Data r) : r.good 212968 216942 3677 4160 2767 :=
  r.join (j12745 r d) (j12746 r d) 212968 216942 (by decide +kernel)
theorem j12748 (r : Rules) (d : Data r) : r.good 212985 219849 4397 4734 1993 :=
  r.join (g597_619_46_49 r d) (g619_638_45_47 r d) 212985 219849 (by decide +kernel)
theorem j12749 (r : Rules) (d : Data r) : r.good 212985 217203 4177 4734 3151 :=
  r.join (g572_597_48_51 r d) (j12748 r d) 212985 217203 (by decide +kernel)
theorem j12750 (r : Rules) (d : Data r) : r.good 212985 216942 3677 4734 5918 :=
  r.join (j12747 r d) (j12749 r d) 212985 216942 (by decide +kernel)
theorem j12751 (r : Rules) (d : Data r) : r.good 210462 218545 4751 5238 2702 :=
  r.join (g638_671_42_45 r d) (g671_696_40_43 r d) 210462 218545 (by decide +kernel)
theorem j12752 (r : Rules) (d : Data r) : r.good 211166 216956 5261 5852 3483 :=
  r.join (g696_732_38_41 r d) (g732_768_36_38 r d) 211166 216956 (by decide +kernel)
theorem j12753 (r : Rules) (d : Data r) : r.good 211166 216956 4751 5852 6185 :=
  r.join (j12751 r d) (j12752 r d) 211166 216956 (by decide +kernel)
theorem j12754 (r : Rules) (d : Data r) : r.good 212985 216942 3677 5852 12103 :=
  r.join (j12750 r d) (j12753 r d) 212985 216942 (by decide +kernel)
theorem j12755 (r : Rules) (d : Data r) : r.good 212896 221435 5857 6654 4336 :=
  r.join (g768_800_34_37 r d) (g800_856_32_35 r d) 212896 221435 (by decide +kernel)
theorem j12756 (r : Rules) (d : Data r) : r.good 212342 216906 6997 8168 6443 :=
  r.join (g898_961_28_30 r d) (g961_1024_26_28 r d) 212342 216906 (by decide +kernel)
theorem j12757 (r : Rules) (d : Data r) : r.good 212342 216906 6659 8168 8582 :=
  r.join (g856_898_30_32 r d) (j12756 r d) 212342 216906 (by decide +kernel)
theorem j12758 (r : Rules) (d : Data r) : r.good 212896 216906 5857 8168 12918 :=
  r.join (j12755 r d) (j12757 r d) 212896 216906 (by decide +kernel)
theorem j12759 (r : Rules) (d : Data r) : r.good 212985 216906 3677 8168 25021 :=
  r.join (j12754 r d) (j12758 r d) 212985 216906 (by decide +kernel)
theorem j12760 (r : Rules) (d : Data r) : r.good 212985 216906 3343 8168 26951 :=
  r.join (j12744 r d) (j12759 r d) 212985 216906 (by decide +kernel)
theorem j12761 (r : Rules) (d : Data r) : r.good 211222 218524 8741 10464 10051 :=
  r.join (g1088_1184_22_24 r d) (g1184_1280_20_22 r d) 211222 218524 (by decide +kernel)
theorem j12762 (r : Rules) (d : Data r) : r.good 211222 218524 8171 10464 13390 :=
  r.join (g1024_1088_24_26 r d) (j12761 r d) 211222 218524 (by decide +kernel)
theorem j12763 (r : Rules) (d : Data r) : r.good 211374 220016 10477 12912 13837 :=
  r.join (g1280_1408_18_20 r d) (g1408_1536_16_18 r d) 211374 220016 (by decide +kernel)
theorem j12764 (r : Rules) (d : Data r) : r.good 211374 218524 8171 12912 27227 :=
  r.join (j12762 r d) (j12763 r d) 211374 218524 (by decide +kernel)
theorem j12765 (r : Rules) (d : Data r) : r.good 199537 219588 12917 17882 28469 :=
  r.join (g1536_1792_13_16 r d) (g1792_2048_11_14 r d) 199537 219588 (by decide +kernel)
theorem j12766 (r : Rules) (d : Data r) : r.good 211374 218524 8171 17882 55696 :=
  r.join (j12764 r d) (j12765 r d) 211374 218524 (by decide +kernel)
theorem j12767 (r : Rules) (d : Data r) : r.good 212985 216906 3343 17882 82647 :=
  r.join (j12760 r d) (j12766 r d) 212985 216906 (by decide +kernel)
theorem j12768 (r : Rules) (d : Data r) : r.good 206649 224476 17891 22962 29314 :=
  r.join (g2048_2304_10_12 r d) (g2304_2560_9_10 r d) 206649 224476 (by decide +kernel)
theorem j12769 (r : Rules) (d : Data r) : r.good 206649 224476 17891 28184 59293 :=
  r.join (j12768 r d) (j12674 r d) 206649 224476 (by decide +kernel)
theorem j12770 (r : Rules) (d : Data r) : r.good 200922 225607 28201 33488 30538 :=
  r.join (g3072_3328_6_7 r d) (g3328_3584_6_7 r d) 200922 225607 (by decide +kernel)
theorem j12771 (r : Rules) (d : Data r) : r.good 200922 217145 28201 38892 61545 :=
  r.join (j12770 r d) (j12579 r d) 200922 217145 (by decide +kernel)
theorem j12772 (r : Rules) (d : Data r) : r.good 206649 217145 17891 38892 120838 :=
  r.join (j12769 r d) (j12771 r d) 206649 217145 (by decide +kernel)
theorem j12773 (r : Rules) (d : Data r) : r.good 212985 216906 3343 38892 203485 :=
  r.join (j12767 r d) (j12772 r d) 212985 216906 (by decide +kernel)
theorem j12774 (r : Rules) (d : Data r) : r.good 210692 249384 49877 55502 32120 :=
  r.join (g5120_5376_4_4 r d) (g5376_5632_3_4 r d) 210692 249384 (by decide +kernel)
theorem j12775 (r : Rules) (d : Data r) : r.good 210692 222043 49877 60962 64535 :=
  r.join (j12774 r d) (j12446 r d) 210692 222043 (by decide +kernel)
theorem j12776 (r : Rules) (d : Data r) : r.good 210692 221394 38903 60962 127746 :=
  r.join (j12722 r d) (j12775 r d) 210692 221394 (by decide +kernel)
theorem j12777 (r : Rules) (d : Data r) : r.good 209211 267235 66809 72470 32946 :=
  r.join (g6656_6912_3_3 r d) (g6912_7168_2_3 r d) 209211 267235 (by decide +kernel)
theorem j12778 (r : Rules) (d : Data r) : r.good 209211 244003 61001 72470 65638 :=
  r.join (j12636 r d) (j12777 r d) 209211 244003 (by decide +kernel)
theorem j12779 (r : Rules) (d : Data r) : r.good 209211 217442 61001 84048 132214 :=
  r.join (j12778 r d) (j12250 r d) 209211 217442 (by decide +kernel)
theorem j12780 (r : Rules) (d : Data r) : r.good 210692 217442 38903 84048 259960 :=
  r.join (j12776 r d) (j12779 r d) 210692 217442 (by decide +kernel)
theorem j12781 (r : Rules) (d : Data r) : r.good 212985 216906 3343 84048 463445 :=
  r.join (j12773 r d) (j12780 r d) 212985 216906 (by decide +kernel)
theorem j12782 (r : Rules) (d : Data r) : r.good 209186 304796 101599 107610 34147 :=
  r.join (g9728_9984_2_2 r d) (g9984_10240_1_2 r d) 209186 304796 (by decide +kernel)
theorem j12783 (r : Rules) (d : Data r) : r.good 209186 286862 95621 107610 68122 :=
  r.join (j12683 r d) (j12782 r d) 209186 286862 (by decide +kernel)
theorem j12784 (r : Rules) (d : Data r) : r.good 209186 252158 84053 107610 135519 :=
  r.join (j12539 r d) (j12783 r d) 209186 252158 (by decide +kernel)
theorem j12785 (r : Rules) (d : Data r) : r.good 113537 221161 107621 113538 34312 :=
  r.join (g10240_10496_1_2 r d) (g10496_10752_1_1 r d) 113537 221161 (by decide +kernel)
theorem j12786 (r : Rules) (d : Data r) : r.good 119633 221161 107621 119634 68780 :=
  r.join (j12785 r d) (j11446 r d) 119633 221161 (by decide +kernel)
theorem j12787 (r : Rules) (d : Data r) : r.good 131543 221161 107621 131544 138152 :=
  r.join (j12786 r d) (j11685 r d) 131543 221161 (by decide +kernel)
theorem j12788 (r : Rules) (d : Data r) : r.good 209186 221161 84053 131544 273671 :=
  r.join (j12784 r d) (j12787 r d) 209186 221161 (by decide +kernel)
theorem j12789 (r : Rules) (d : Data r) : r.good 209186 221161 84053 180512 556202 :=
  r.join (j12788 r d) (j12406 r d) 209186 221161 (by decide +kernel)
theorem j12790 (r : Rules) (d : Data r) : r.good 212985 216906 3343 180512 1019647 :=
  r.join (j12781 r d) (j12789 r d) 212985 216906 (by decide +kernel)
theorem j12791 (r : Rules) (d : Data r) : r.good 211643 411177 205589 211644 36189 :=
  r.join (g18432_18688_1_1 r d) (g18688_18944_1_1 r d) 211643 411177 (by decide +kernel)
theorem j12792 (r : Rules) (d : Data r) : r.good 212999 411177 205589 213000 43338 :=
  r.join (j12791 r d) (g18944_19045_1_1 r d) 212999 411177 (by decide +kernel)
theorem j12793 (r : Rules) (d : Data r) : r.good 212999 361065 180533 213000 187165 :=
  r.join (j12739 r d) (j12792 r d) 212999 361065 (by decide +kernel)
theorem j12794 (r : Rules) (d : Data r) : r.good 212999 216906 3343 213000 1206812 :=
  r.join (j12790 r d) (j12793 r d) 212999 216906 (by decide +kernel)
theorem block329 (r : Rules) (d : Data r) : r.cover 213007 216906 :=
  r.finish (j12794 r d) 213007 216906 58 (by decide +kernel)
theorem j12795 (r : Rules) (d : Data r) : r.good 216707 221454 3407 3674 1603 :=
  r.join (g477_495_61_64 r d) (g495_512_59_62 r d) 216707 221454 (by decide +kernel)
theorem j12796 (r : Rules) (d : Data r) : r.good 216771 221617 3677 3924 1474 :=
  r.join (g512_528_57_60 r d) (g528_543_55_57 r d) 216771 221617 (by decide +kernel)
theorem j12797 (r : Rules) (d : Data r) : r.good 216268 223134 3929 4160 1341 :=
  r.join (g543_558_53_56 r d) (g558_572_52_54 r d) 216268 223134 (by decide +kernel)
theorem j12798 (r : Rules) (d : Data r) : r.good 216771 221617 3677 4160 2815 :=
  r.join (j12796 r d) (j12797 r d) 216771 221617 (by decide +kernel)
theorem j12799 (r : Rules) (d : Data r) : r.good 215401 224246 4397 4734 1993 :=
  r.join (g597_619_47_50 r d) (g619_638_45_48 r d) 215401 224246 (by decide +kernel)
theorem j12800 (r : Rules) (d : Data r) : r.good 215401 221380 4177 4734 3151 :=
  r.join (g572_597_49_52 r d) (j12799 r d) 215401 221380 (by decide +kernel)
theorem j12801 (r : Rules) (d : Data r) : r.good 216771 221380 3677 4734 5966 :=
  r.join (j12798 r d) (j12800 r d) 216771 221380 (by decide +kernel)
theorem j12802 (r : Rules) (d : Data r) : r.good 215473 220923 4751 5238 2653 :=
  r.join (g638_671_43_46 r d) (g671_696_41_43 r d) 215473 220923 (by decide +kernel)
theorem j12803 (r : Rules) (d : Data r) : r.good 216723 220961 5261 5852 3532 :=
  r.join (g696_732_39_41 r d) (g732_768_37_39 r d) 216723 220961 (by decide +kernel)
theorem j12804 (r : Rules) (d : Data r) : r.good 216723 220923 4751 5852 6185 :=
  r.join (j12802 r d) (j12803 r d) 216723 220923 (by decide +kernel)
theorem j12805 (r : Rules) (d : Data r) : r.good 216771 220923 3677 5852 12151 :=
  r.join (j12801 r d) (j12804 r d) 216771 220923 (by decide +kernel)
theorem j12806 (r : Rules) (d : Data r) : r.good 215005 221435 5857 6654 4336 :=
  r.join (g768_800_35_37 r d) (g800_856_32_35 r d) 215005 221435 (by decide +kernel)
theorem j12807 (r : Rules) (d : Data r) : r.good 212342 223903 6997 8168 6443 :=
  r.join (g898_961_28_31 r d) (g961_1024_26_29 r d) 212342 223903 (by decide +kernel)
theorem j12808 (r : Rules) (d : Data r) : r.good 216721 223903 6659 8168 8582 :=
  r.join (g856_898_31_33 r d) (j12807 r d) 216721 223903 (by decide +kernel)
theorem j12809 (r : Rules) (d : Data r) : r.good 216721 221435 5857 8168 12918 :=
  r.join (j12806 r d) (j12808 r d) 216721 221435 (by decide +kernel)
theorem j12810 (r : Rules) (d : Data r) : r.good 216771 220923 3677 8168 25069 :=
  r.join (j12805 r d) (j12809 r d) 216771 220923 (by decide +kernel)
theorem j12811 (r : Rules) (d : Data r) : r.good 216771 220923 3407 8168 26672 :=
  r.join (j12795 r d) (j12810 r d) 216771 220923 (by decide +kernel)
theorem j12812 (r : Rules) (d : Data r) : r.good 211222 221098 8741 10464 10051 :=
  r.join (g1088_1184_22_25 r d) (g1184_1280_20_22 r d) 211222 221098 (by decide +kernel)
theorem j12813 (r : Rules) (d : Data r) : r.good 211222 221098 8171 10464 13390 :=
  r.join (g1024_1088_24_27 r d) (j12812 r d) 211222 221098 (by decide +kernel)
theorem j12814 (r : Rules) (d : Data r) : r.good 211374 223762 10477 12912 13837 :=
  r.join (g1280_1408_18_21 r d) (g1408_1536_16_18 r d) 211374 223762 (by decide +kernel)
theorem j12815 (r : Rules) (d : Data r) : r.good 211374 221098 8171 12912 27227 :=
  r.join (j12813 r d) (j12814 r d) 211374 221098 (by decide +kernel)
theorem j12816 (r : Rules) (d : Data r) : r.good 214886 230384 12917 17882 28469 :=
  r.join (g1536_1792_14_17 r d) (g1792_2048_12_14 r d) 214886 230384 (by decide +kernel)
theorem j12817 (r : Rules) (d : Data r) : r.good 214886 221098 8171 17882 55696 :=
  r.join (j12815 r d) (j12816 r d) 214886 221098 (by decide +kernel)
theorem j12818 (r : Rules) (d : Data r) : r.good 216771 220923 3407 17882 82368 :=
  r.join (j12811 r d) (j12817 r d) 216771 220923 (by decide +kernel)
theorem j12819 (r : Rules) (d : Data r) : r.good 216083 225607 28201 33488 30538 :=
  r.join (g3072_3328_7_7 r d) (g3328_3584_6_7 r d) 216083 225607 (by decide +kernel)
theorem j12820 (r : Rules) (d : Data r) : r.good 194455 234450 33493 38892 31007 :=
  r.join (g3584_3840_5_6 r d) (g3840_4096_5_6 r d) 194455 234450 (by decide +kernel)
theorem j12821 (r : Rules) (d : Data r) : r.good 216083 225607 28201 38892 61545 :=
  r.join (j12819 r d) (j12820 r d) 216083 225607 (by decide +kernel)
theorem j12822 (r : Rules) (d : Data r) : r.good 216083 224476 17891 38892 120838 :=
  r.join (j12769 r d) (j12821 r d) 216083 224476 (by decide +kernel)
theorem j12823 (r : Rules) (d : Data r) : r.good 216771 220923 3407 38892 203206 :=
  r.join (j12818 r d) (j12822 r d) 216771 220923 (by decide +kernel)
theorem j12824 (r : Rules) (d : Data r) : r.good 156406 226100 72481 78204 33179 :=
  r.join (g7168_7424_2_3 r d) (g7424_7680_2_2 r d) 156406 226100 (by decide +kernel)
theorem j12825 (r : Rules) (d : Data r) : r.good 168094 226100 72481 84048 66576 :=
  r.join (j12824 r d) (j12249 r d) 168094 226100 (by decide +kernel)
theorem j12826 (r : Rules) (d : Data r) : r.good 209211 226100 61001 84048 132214 :=
  r.join (j12778 r d) (j12825 r d) 209211 226100 (by decide +kernel)
theorem j12827 (r : Rules) (d : Data r) : r.good 210692 221394 38903 84048 259960 :=
  r.join (j12776 r d) (j12826 r d) 210692 221394 (by decide +kernel)
theorem j12828 (r : Rules) (d : Data r) : r.good 216771 220923 3407 84048 463166 :=
  r.join (j12823 r d) (j12827 r d) 216771 220923 (by decide +kernel)
theorem j12829 (r : Rules) (d : Data r) : r.good 215218 304796 101599 107610 34147 :=
  r.join (g9728_9984_2_2 r d) (g9984_10240_2_2 r d) 215218 304796 (by decide +kernel)
theorem j12830 (r : Rules) (d : Data r) : r.good 215218 286862 95621 107610 68122 :=
  r.join (j12683 r d) (j12829 r d) 215218 286862 (by decide +kernel)
theorem j12831 (r : Rules) (d : Data r) : r.good 215218 252158 84053 107610 135519 :=
  r.join (j12539 r d) (j12830 r d) 215218 252158 (by decide +kernel)
theorem j12832 (r : Rules) (d : Data r) : r.good 215218 221161 84053 131544 273671 :=
  r.join (j12831 r d) (j12787 r d) 215218 221161 (by decide +kernel)
theorem j12833 (r : Rules) (d : Data r) : r.good 215218 221161 84053 180512 556202 :=
  r.join (j12832 r d) (j12406 r d) 215218 221161 (by decide +kernel)
theorem j12834 (r : Rules) (d : Data r) : r.good 216771 220923 3407 180512 1019368 :=
  r.join (j12828 r d) (j12833 r d) 216771 220923 (by decide +kernel)
theorem j12835 (r : Rules) (d : Data r) : r.good 216901 423313 211657 216902 29113 :=
  r.join (g18944_19200_1_1 r d) (g19200_19355_1_1 r d) 216901 423313 (by decide +kernel)
theorem j12836 (r : Rules) (d : Data r) : r.good 216901 411177 205589 216902 65302 :=
  r.join (j12791 r d) (j12835 r d) 216901 411177 (by decide +kernel)
theorem j12837 (r : Rules) (d : Data r) : r.good 216901 361065 180533 216902 209129 :=
  r.join (j12739 r d) (j12836 r d) 216901 361065 (by decide +kernel)
theorem j12838 (r : Rules) (d : Data r) : r.good 216901 220923 3407 216902 1228497 :=
  r.join (j12834 r d) (j12837 r d) 216901 220923 (by decide +kernel)
theorem block330 (r : Rules) (d : Data r) : r.cover 216907 220806 :=
  r.finish (j12838 r d) 216907 220806 58 (by decide +kernel)
theorem j12839 (r : Rules) (d : Data r) : r.good 220534 224964 3461 3674 1367 :=
  r.join (g482_497_62_64 r d) (g497_512_60_63 r d) 220534 224964 (by decide +kernel)
theorem j12840 (r : Rules) (d : Data r) : r.good 220574 225438 3677 3924 1474 :=
  r.join (g512_528_58_61 r d) (g528_543_56_58 r d) 220574 225438 (by decide +kernel)
theorem j12841 (r : Rules) (d : Data r) : r.good 220427 227191 3929 4160 1341 :=
  r.join (g543_558_54_57 r d) (g558_572_53_55 r d) 220427 227191 (by decide +kernel)
theorem j12842 (r : Rules) (d : Data r) : r.good 220574 225438 3677 4160 2815 :=
  r.join (j12840 r d) (j12841 r d) 220574 225438 (by decide +kernel)
theorem j12843 (r : Rules) (d : Data r) : r.good 219984 224958 4397 4734 1993 :=
  r.join (g597_619_48_51 r d) (g619_638_46_48 r d) 219984 224958 (by decide +kernel)
theorem j12844 (r : Rules) (d : Data r) : r.good 219984 224958 4177 4734 3151 :=
  r.join (g572_597_50_53 r d) (j12843 r d) 219984 224958 (by decide +kernel)
theorem j12845 (r : Rules) (d : Data r) : r.good 220574 224958 3677 4734 5966 :=
  r.join (j12842 r d) (j12844 r d) 220574 224958 (by decide +kernel)
theorem j12846 (r : Rules) (d : Data r) : r.good 220484 225944 4751 5238 2702 :=
  r.join (g638_671_44_47 r d) (g671_696_42_44 r d) 220484 225944 (by decide +kernel)
theorem j12847 (r : Rules) (d : Data r) : r.good 216723 226222 5261 5852 3532 :=
  r.join (g696_732_39_42 r d) (g732_768_37_40 r d) 216723 226222 (by decide +kernel)
theorem j12848 (r : Rules) (d : Data r) : r.good 220484 225944 4751 5852 6234 :=
  r.join (j12846 r d) (j12847 r d) 220484 225944 (by decide +kernel)
theorem j12849 (r : Rules) (d : Data r) : r.good 220574 224958 3677 5852 12200 :=
  r.join (j12845 r d) (j12848 r d) 220574 224958 (by decide +kernel)
theorem j12850 (r : Rules) (d : Data r) : r.good 219549 227586 5857 6654 4287 :=
  r.join (g768_800_35_38 r d) (g800_856_33_36 r d) 219549 227586 (by decide +kernel)
theorem j12851 (r : Rules) (d : Data r) : r.good 220509 227489 6997 8168 6443 :=
  r.join (g898_961_29_32 r d) (g961_1024_27_29 r d) 220509 227489 (by decide +kernel)
theorem j12852 (r : Rules) (d : Data r) : r.good 220509 226405 6659 8168 8582 :=
  r.join (g856_898_31_33 r d) (j12851 r d) 220509 226405 (by decide +kernel)
theorem j12853 (r : Rules) (d : Data r) : r.good 220509 226405 5857 8168 12869 :=
  r.join (j12850 r d) (j12852 r d) 220509 226405 (by decide +kernel)
theorem j12854 (r : Rules) (d : Data r) : r.good 220574 224958 3677 8168 25069 :=
  r.join (j12849 r d) (j12853 r d) 220574 224958 (by decide +kernel)
theorem j12855 (r : Rules) (d : Data r) : r.good 220574 224958 3461 8168 26436 :=
  r.join (j12839 r d) (j12854 r d) 220574 224958 (by decide +kernel)
theorem j12856 (r : Rules) (d : Data r) : r.good 219723 227265 8741 10464 9998 :=
  r.join (g1088_1184_22_25 r d) (g1184_1280_21_23 r d) 219723 227265 (by decide +kernel)
theorem j12857 (r : Rules) (d : Data r) : r.good 219723 227265 8171 10464 13337 :=
  r.join (g1024_1088_25_27 r d) (j12856 r d) 219723 227265 (by decide +kernel)
theorem j12858 (r : Rules) (d : Data r) : r.good 219487 230493 10477 12912 13837 :=
  r.join (g1280_1408_18_21 r d) (g1408_1536_17_19 r d) 219487 230493 (by decide +kernel)
theorem j12859 (r : Rules) (d : Data r) : r.good 219723 227265 8171 12912 27174 :=
  r.join (j12857 r d) (j12858 r d) 219723 227265 (by decide +kernel)
theorem j12860 (r : Rules) (d : Data r) : r.good 219723 227265 8171 17882 55643 :=
  r.join (j12859 r d) (j12816 r d) 219723 227265 (by decide +kernel)
theorem j12861 (r : Rules) (d : Data r) : r.good 220574 224958 3461 17882 82079 :=
  r.join (j12855 r d) (j12860 r d) 220574 224958 (by decide +kernel)
theorem j12862 (r : Rules) (d : Data r) : r.good 206649 232582 17891 22962 29314 :=
  r.join (g2048_2304_10_12 r d) (g2304_2560_9_11 r d) 206649 232582 (by decide +kernel)
theorem j12863 (r : Rules) (d : Data r) : r.good 206649 229629 17891 28184 59293 :=
  r.join (j12862 r d) (j12674 r d) 206649 229629 (by decide +kernel)
theorem j12864 (r : Rules) (d : Data r) : r.good 217122 234450 33493 38892 31007 :=
  r.join (g3584_3840_6_6 r d) (g3840_4096_5_6 r d) 217122 234450 (by decide +kernel)
theorem j12865 (r : Rules) (d : Data r) : r.good 217122 225607 28201 38892 61545 :=
  r.join (j12819 r d) (j12864 r d) 217122 225607 (by decide +kernel)
theorem j12866 (r : Rules) (d : Data r) : r.good 217122 225607 17891 38892 120838 :=
  r.join (j12863 r d) (j12865 r d) 217122 225607 (by decide +kernel)
theorem j12867 (r : Rules) (d : Data r) : r.good 220574 224958 3461 38892 202917 :=
  r.join (j12861 r d) (j12866 r d) 220574 224958 (by decide +kernel)
theorem j12868 (r : Rules) (d : Data r) : r.good 199484 235744 44279 49872 31790 :=
  r.join (g4608_4864_4_5 r d) (g4864_5120_4_4 r d) 199484 235744 (by decide +kernel)
theorem j12869 (r : Rules) (d : Data r) : r.good 208085 233417 38903 49872 63211 :=
  r.join (j12721 r d) (j12868 r d) 208085 233417 (by decide +kernel)
end PiIntegral.Bulk

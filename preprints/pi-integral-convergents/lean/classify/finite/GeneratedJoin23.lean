module

public import classify.finite.GeneratedJoin22

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j13458 (r : Rules) (d : Data r) : r.good 131543 4016287 125509 131544 34756 :=
  r.join (g11776_12032_1_31 r d) (g12032_12288_1_31 r d) 131543 4016287 (by decide +kernel)
theorem j13459 (r : Rules) (d : Data r) : r.good 131543 4016287 119653 131544 69169 :=
  r.join (j13457 r d) (j13458 r d) 131543 4016287 (by decide +kernel)
theorem j13460 (r : Rules) (d : Data r) : r.good 131543 4016287 107621 131544 137882 :=
  r.join (j13456 r d) (j13459 r d) 131543 4016287 (by decide +kernel)
theorem j13461 (r : Rules) (d : Data r) : r.good 131543 4001677 84053 131544 272610 :=
  r.join (j13453 r d) (j13460 r d) 131543 4001677 (by decide +kernel)
theorem j13462 (r : Rules) (d : Data r) : r.good 137483 4037789 131561 137484 34893 :=
  r.join (g12288_12544_1_30 r d) (g12544_12800_1_29 r d) 137483 4037789 (by decide +kernel)
theorem j13463 (r : Rules) (d : Data r) : r.good 143617 4077022 137491 143618 34884 :=
  r.join (g12800_13056_1_29 r d) (g13056_13312_1_28 r d) 143617 4077022 (by decide +kernel)
theorem j13464 (r : Rules) (d : Data r) : r.good 143617 4037789 131561 143618 69777 :=
  r.join (j13462 r d) (j13463 r d) 143617 4037789 (by decide +kernel)
theorem j13465 (r : Rules) (d : Data r) : r.good 149729 4021611 143629 149730 35012 :=
  r.join (g13312_13568_1_27 r d) (g13568_13824_1_27 r d) 149729 4021611 (by decide +kernel)
theorem j13466 (r : Rules) (d : Data r) : r.good 155719 4042736 149731 155720 35267 :=
  r.join (g13824_14080_1_26 r d) (g14080_14336_1_26 r d) 155719 4042736 (by decide +kernel)
theorem j13467 (r : Rules) (d : Data r) : r.good 155719 4021611 143629 155720 70279 :=
  r.join (j13465 r d) (j13466 r d) 155719 4021611 (by decide +kernel)
theorem j13468 (r : Rules) (d : Data r) : r.good 155719 4021611 131561 155720 140056 :=
  r.join (j13464 r d) (j13467 r d) 155719 4021611 (by decide +kernel)
theorem j13469 (r : Rules) (d : Data r) : r.good 161971 4048797 155723 161972 35383 :=
  r.join (g14336_14592_1_25 r d) (g14592_14848_1_25 r d) 161971 4048797 (by decide +kernel)
theorem j13470 (r : Rules) (d : Data r) : r.good 168293 4049424 161977 168294 35498 :=
  r.join (g14848_15104_1_24 r d) (g15104_15360_1_24 r d) 168293 4049424 (by decide +kernel)
theorem j13471 (r : Rules) (d : Data r) : r.good 168293 4048797 155723 168294 70881 :=
  r.join (j13469 r d) (j13470 r d) 168293 4048797 (by decide +kernel)
theorem j13472 (r : Rules) (d : Data r) : r.good 174467 4039751 168323 174468 35538 :=
  r.join (g15360_15616_1_23 r d) (g15616_15872_1_23 r d) 174467 4039751 (by decide +kernel)
theorem j13473 (r : Rules) (d : Data r) : r.good 180511 4012786 174469 180512 35712 :=
  r.join (g15872_16128_1_22 r d) (g16128_16384_1_22 r d) 180511 4012786 (by decide +kernel)
theorem j13474 (r : Rules) (d : Data r) : r.good 180511 4012786 168323 180512 71250 :=
  r.join (j13472 r d) (j13473 r d) 180511 4012786 (by decide +kernel)
theorem j13475 (r : Rules) (d : Data r) : r.good 180511 4012786 155723 180512 142131 :=
  r.join (j13471 r d) (j13474 r d) 180511 4012786 (by decide +kernel)
theorem j13476 (r : Rules) (d : Data r) : r.good 180511 4012786 131561 180512 282187 :=
  r.join (j13468 r d) (j13475 r d) 180511 4012786 (by decide +kernel)
theorem j13477 (r : Rules) (d : Data r) : r.good 180511 4001677 84053 180512 554797 :=
  r.join (j13461 r d) (j13476 r d) 180511 4001677 (by decide +kernel)
theorem j13478 (r : Rules) (d : Data r) : r.good 180511 273064 4201 180512 997488 :=
  r.join (j13446 r d) (j13477 r d) 180511 273064 (by decide +kernel)
theorem j13479 (r : Rules) (d : Data r) : r.good 186727 4041553 180533 186728 35813 :=
  r.join (g16384_16640_1_22 r d) (g16640_16896_1_21 r d) 186727 4041553 (by decide +kernel)
theorem j13480 (r : Rules) (d : Data r) : r.good 192931 4108125 186733 192932 35910 :=
  r.join (g16896_17152_1_21 r d) (g17152_17408_1_21 r d) 192931 4108125 (by decide +kernel)
theorem j13481 (r : Rules) (d : Data r) : r.good 192931 4041553 180533 192932 71723 :=
  r.join (j13479 r d) (j13480 r d) 192931 4041553 (by decide +kernel)
theorem j13482 (r : Rules) (d : Data r) : r.good 199211 4051928 192949 199212 36005 :=
  r.join (g17408_17664_1_20 r d) (g17664_17920_1_20 r d) 199211 4051928 (by decide +kernel)
theorem j13483 (r : Rules) (d : Data r) : r.good 205559 4047739 199247 205560 36099 :=
  r.join (g17920_18176_1_20 r d) (g18176_18432_1_19 r d) 205559 4047739 (by decide +kernel)
theorem j13484 (r : Rules) (d : Data r) : r.good 205559 4047739 192949 205560 72104 :=
  r.join (j13482 r d) (j13483 r d) 205559 4047739 (by decide +kernel)
theorem j13485 (r : Rules) (d : Data r) : r.good 205559 4041553 180533 205560 143827 :=
  r.join (j13481 r d) (j13484 r d) 205559 4041553 (by decide +kernel)
theorem j13486 (r : Rules) (d : Data r) : r.good 211643 4111779 205589 211644 36118 :=
  r.join (g18432_18688_1_19 r d) (g18688_18944_1_19 r d) 211643 4111779 (by decide +kernel)
theorem j13487 (r : Rules) (d : Data r) : r.good 218143 4021482 211657 218144 36276 :=
  r.join (g18944_19200_1_18 r d) (g19200_19456_1_18 r d) 218143 4021482 (by decide +kernel)
theorem j13488 (r : Rules) (d : Data r) : r.good 218143 4021482 205589 218144 72394 :=
  r.join (j13486 r d) (j13487 r d) 218143 4021482 (by decide +kernel)
theorem j13489 (r : Rules) (d : Data r) : r.good 224351 4144830 218149 224352 36361 :=
  r.join (g19456_19712_1_18 r d) (g19712_19968_1_18 r d) 224351 4144830 (by decide +kernel)
theorem j13490 (r : Rules) (d : Data r) : r.good 230471 4038461 224359 230472 36444 :=
  r.join (g19968_20224_1_17 r d) (g20224_20480_1_17 r d) 230471 4038461 (by decide +kernel)
theorem j13491 (r : Rules) (d : Data r) : r.good 230471 4038461 218149 230472 72805 :=
  r.join (j13489 r d) (j13490 r d) 230471 4038461 (by decide +kernel)
theorem j13492 (r : Rules) (d : Data r) : r.good 230471 4021482 205589 230472 145199 :=
  r.join (j13488 r d) (j13491 r d) 230471 4021482 (by decide +kernel)
theorem j13493 (r : Rules) (d : Data r) : r.good 230471 4021482 180533 230472 289026 :=
  r.join (j13485 r d) (j13492 r d) 230471 4021482 (by decide +kernel)
theorem j13494 (r : Rules) (d : Data r) : r.good 237143 4148621 230479 237144 36525 :=
  r.join (g20480_20736_1_17 r d) (g20736_20992_1_17 r d) 237143 4148621 (by decide +kernel)
theorem j13495 (r : Rules) (d : Data r) : r.good 243479 4031566 237151 243480 36606 :=
  r.join (g20992_21248_1_16 r d) (g21248_21504_1_16 r d) 243479 4031566 (by decide +kernel)
theorem j13496 (r : Rules) (d : Data r) : r.good 243479 4031566 230479 243480 73131 :=
  r.join (j13494 r d) (j13495 r d) 243479 4031566 (by decide +kernel)
theorem j13497 (r : Rules) (d : Data r) : r.good 249659 4139278 243487 249660 36682 :=
  r.join (g21504_21760_1_16 r d) (g21760_22016_1_16 r d) 249659 4139278 (by decide +kernel)
theorem j13498 (r : Rules) (d : Data r) : r.good 256033 4046575 249671 256034 36757 :=
  r.join (g22016_22272_1_16 r d) (g22272_22528_1_15 r d) 256033 4046575 (by decide +kernel)
theorem j13499 (r : Rules) (d : Data r) : r.good 256033 4046575 243487 256034 73439 :=
  r.join (j13497 r d) (j13498 r d) 256033 4046575 (by decide +kernel)
theorem j13500 (r : Rules) (d : Data r) : r.good 256033 4031566 230479 256034 146570 :=
  r.join (j13496 r d) (j13499 r d) 256033 4031566 (by decide +kernel)
theorem j13501 (r : Rules) (d : Data r) : r.good 262649 4096783 256049 262650 36831 :=
  r.join (g22528_22784_1_15 r d) (g22784_23040_1_15 r d) 262649 4096783 (by decide +kernel)
theorem j13502 (r : Rules) (d : Data r) : r.good 267601 4202415 262651 267602 29402 :=
  r.join (g23040_23296_1_15 r d) (g23296_23448_1_15 r d) 267601 4202415 (by decide +kernel)
theorem j13503 (r : Rules) (d : Data r) : r.good 267601 4096783 256049 267602 66233 :=
  r.join (j13501 r d) (j13502 r d) 267601 4096783 (by decide +kernel)
theorem j13504 (r : Rules) (d : Data r) : r.good 267601 4031566 230479 267602 212803 :=
  r.join (j13500 r d) (j13503 r d) 267601 4031566 (by decide +kernel)
theorem j13505 (r : Rules) (d : Data r) : r.good 267601 4021482 180533 267602 501829 :=
  r.join (j13493 r d) (j13504 r d) 267601 4021482 (by decide +kernel)
theorem j13506 (r : Rules) (d : Data r) : r.good 267601 273064 4201 267602 1499317 :=
  r.join (j13478 r d) (j13505 r d) 267601 273064 (by decide +kernel)
theorem block343 (r : Rules) (d : Data r) : r.cover 267608 271507 :=
  r.finish (j13506 r d) 267608 271507 59 (by decide +kernel)
theorem j13507 (r : Rules) (d : Data r) : r.good 8167 275664 4241 8168 18749 :=
  r.join (g579_768_1_64 r d) (g768_1024_1_64 r d) 8167 275664 (by decide +kernel)
theorem j13508 (r : Rules) (d : Data r) : r.good 17881 275664 4241 17882 69945 :=
  r.join (j13507 r d) (j13421 r d) 17881 275664 (by decide +kernel)
theorem j13509 (r : Rules) (d : Data r) : r.good 38891 275664 4241 38892 186265 :=
  r.join (j13508 r d) (j13429 r d) 38891 275664 (by decide +kernel)
theorem j13510 (r : Rules) (d : Data r) : r.good 84047 275664 4241 84048 442498 :=
  r.join (j13509 r d) (j13445 r d) 84047 275664 (by decide +kernel)
theorem j13511 (r : Rules) (d : Data r) : r.good 180511 275664 4241 180512 997295 :=
  r.join (j13510 r d) (j13477 r d) 180511 275664 (by decide +kernel)
theorem j13512 (r : Rules) (d : Data r) : r.good 268897 4202415 262651 268898 36904 :=
  r.join (g23040_23296_1_15 r d) (g23296_23552_1_15 r d) 268897 4202415 (by decide +kernel)
theorem j13513 (r : Rules) (d : Data r) : r.good 268897 4096783 256049 268898 73735 :=
  r.join (j13501 r d) (j13512 r d) 268897 4096783 (by decide +kernel)
theorem j13514 (r : Rules) (d : Data r) : r.good 271501 4033634 256049 271502 89180 :=
  r.join (j13513 r d) (g23552_23766_1_14 r d) 271501 4033634 (by decide +kernel)
theorem j13515 (r : Rules) (d : Data r) : r.good 271501 4031566 230479 271502 235750 :=
  r.join (j13500 r d) (j13514 r d) 271501 4031566 (by decide +kernel)
theorem j13516 (r : Rules) (d : Data r) : r.good 271501 4021482 180533 271502 524776 :=
  r.join (j13493 r d) (j13515 r d) 271501 4021482 (by decide +kernel)
theorem j13517 (r : Rules) (d : Data r) : r.good 271501 275664 4241 271502 1522071 :=
  r.join (j13511 r d) (j13516 r d) 271501 275664 (by decide +kernel)
theorem block344 (r : Rules) (d : Data r) : r.cover 271508 275407 :=
  r.finish (j13517 r d) 271508 275407 59 (by decide +kernel)
theorem j13518 (r : Rules) (d : Data r) : r.good 8167 281254 4327 8168 18315 :=
  r.join (g589_768_1_64 r d) (g768_1024_1_64 r d) 8167 281254 (by decide +kernel)
theorem j13519 (r : Rules) (d : Data r) : r.good 17881 281254 4327 17882 69511 :=
  r.join (j13518 r d) (j13421 r d) 17881 281254 (by decide +kernel)
theorem j13520 (r : Rules) (d : Data r) : r.good 38891 281254 4327 38892 185831 :=
  r.join (j13519 r d) (j13429 r d) 38891 281254 (by decide +kernel)
theorem j13521 (r : Rules) (d : Data r) : r.good 84047 281254 4327 84048 442064 :=
  r.join (j13520 r d) (j13445 r d) 84047 281254 (by decide +kernel)
theorem j13522 (r : Rules) (d : Data r) : r.good 180511 281254 4327 180512 996861 :=
  r.join (j13521 r d) (j13477 r d) 180511 281254 (by decide +kernel)
theorem j13523 (r : Rules) (d : Data r) : r.good 275339 4033634 268909 275340 36973 :=
  r.join (g23552_23808_1_14 r d) (g23808_24064_1_14 r d) 275339 4033634 (by decide +kernel)
theorem j13524 (r : Rules) (d : Data r) : r.good 275399 4033634 268909 275400 37334 :=
  r.join (j13523 r d) (g24064_24069_1_14 r d) 275399 4033634 (by decide +kernel)
theorem j13525 (r : Rules) (d : Data r) : r.good 275399 4033634 256049 275400 111069 :=
  r.join (j13513 r d) (j13524 r d) 275399 4033634 (by decide +kernel)
theorem j13526 (r : Rules) (d : Data r) : r.good 275399 4031566 230479 275400 257639 :=
  r.join (j13500 r d) (j13525 r d) 275399 4031566 (by decide +kernel)
theorem j13527 (r : Rules) (d : Data r) : r.good 275399 4021482 180533 275400 546665 :=
  r.join (j13493 r d) (j13526 r d) 275399 4021482 (by decide +kernel)
theorem j13528 (r : Rules) (d : Data r) : r.good 275399 281254 4327 275400 1543526 :=
  r.join (j13522 r d) (j13527 r d) 275399 281254 (by decide +kernel)
theorem block345 (r : Rules) (d : Data r) : r.cover 275408 279307 :=
  r.finish (j13528 r d) 275408 279307 59 (by decide +kernel)
theorem j13529 (r : Rules) (d : Data r) : r.good 8167 283594 4363 8168 18170 :=
  r.join (g594_768_1_64 r d) (g768_1024_1_64 r d) 8167 283594 (by decide +kernel)
theorem j13530 (r : Rules) (d : Data r) : r.good 17881 283594 4363 17882 69366 :=
  r.join (j13529 r d) (j13421 r d) 17881 283594 (by decide +kernel)
theorem j13531 (r : Rules) (d : Data r) : r.good 38891 283594 4363 38892 185686 :=
  r.join (j13530 r d) (j13429 r d) 38891 283594 (by decide +kernel)
theorem j13532 (r : Rules) (d : Data r) : r.good 84047 283594 4363 84048 441919 :=
  r.join (j13531 r d) (j13445 r d) 84047 283594 (by decide +kernel)
theorem j13533 (r : Rules) (d : Data r) : r.good 180511 283594 4363 180512 996716 :=
  r.join (j13532 r d) (j13477 r d) 180511 283594 (by decide +kernel)
theorem j13534 (r : Rules) (d : Data r) : r.good 279269 4130354 275357 279270 22708 :=
  r.join (g24064_24320_1_14 r d) (g24320_24378_1_14 r d) 279269 4130354 (by decide +kernel)
theorem j13535 (r : Rules) (d : Data r) : r.good 279269 4033634 268909 279270 59681 :=
  r.join (j13523 r d) (j13534 r d) 279269 4033634 (by decide +kernel)
theorem j13536 (r : Rules) (d : Data r) : r.good 279269 4033634 256049 279270 133416 :=
  r.join (j13513 r d) (j13535 r d) 279269 4033634 (by decide +kernel)
theorem j13537 (r : Rules) (d : Data r) : r.good 279269 4031566 230479 279270 279986 :=
  r.join (j13500 r d) (j13536 r d) 279269 4031566 (by decide +kernel)
theorem j13538 (r : Rules) (d : Data r) : r.good 279269 4021482 180533 279270 569012 :=
  r.join (j13493 r d) (j13537 r d) 279269 4021482 (by decide +kernel)
theorem j13539 (r : Rules) (d : Data r) : r.good 279269 283594 4363 279270 1565728 :=
  r.join (j13533 r d) (j13538 r d) 279269 283594 (by decide +kernel)
theorem block346 (r : Rules) (d : Data r) : r.cover 279308 283207 :=
  r.finish (j13539 r d) 279308 283207 59 (by decide +kernel)
theorem j13540 (r : Rules) (d : Data r) : r.good 8167 287364 4421 8168 17928 :=
  r.join (g599_768_1_64 r d) (g768_1024_1_64 r d) 8167 287364 (by decide +kernel)
theorem j13541 (r : Rules) (d : Data r) : r.good 17881 287364 4421 17882 69124 :=
  r.join (j13540 r d) (j13421 r d) 17881 287364 (by decide +kernel)
theorem j13542 (r : Rules) (d : Data r) : r.good 38891 287364 4421 38892 185444 :=
  r.join (j13541 r d) (j13429 r d) 38891 287364 (by decide +kernel)
theorem j13543 (r : Rules) (d : Data r) : r.good 84047 287364 4421 84048 441677 :=
  r.join (j13542 r d) (j13445 r d) 84047 287364 (by decide +kernel)
theorem j13544 (r : Rules) (d : Data r) : r.good 180511 287364 4421 180512 996474 :=
  r.join (j13543 r d) (j13477 r d) 180511 287364 (by decide +kernel)
theorem j13545 (r : Rules) (d : Data r) : r.good 281719 4130354 275357 281720 37042 :=
  r.join (g24064_24320_1_14 r d) (g24320_24576_1_14 r d) 281719 4130354 (by decide +kernel)
theorem j13546 (r : Rules) (d : Data r) : r.good 281719 4033634 268909 281720 74015 :=
  r.join (j13523 r d) (j13545 r d) 281719 4033634 (by decide +kernel)
theorem j13547 (r : Rules) (d : Data r) : r.good 281719 4033634 256049 281720 147750 :=
  r.join (j13513 r d) (j13546 r d) 281719 4033634 (by decide +kernel)
theorem j13548 (r : Rules) (d : Data r) : r.good 281719 4031566 230479 281720 294320 :=
  r.join (j13500 r d) (j13547 r d) 281719 4031566 (by decide +kernel)
theorem j13549 (r : Rules) (d : Data r) : r.good 281719 4021482 180533 281720 583346 :=
  r.join (j13493 r d) (j13548 r d) 281719 4021482 (by decide +kernel)
theorem j13550 (r : Rules) (d : Data r) : r.good 283207 4021482 180533 283208 592327 :=
  r.join (j13549 r d) (g24576_24700_1_14 r d) 283207 4021482 (by decide +kernel)
theorem j13551 (r : Rules) (d : Data r) : r.good 283207 287364 4421 283208 1588801 :=
  r.join (j13544 r d) (j13550 r d) 283207 287364 (by decide +kernel)
theorem block347 (r : Rules) (d : Data r) : r.cover 283208 287107 :=
  r.finish (j13551 r d) 283208 287107 59 (by decide +kernel)
theorem j13552 (r : Rules) (d : Data r) : r.good 8167 291264 4481 8168 17637 :=
  r.join (g606_768_1_64 r d) (g768_1024_1_64 r d) 8167 291264 (by decide +kernel)
theorem j13553 (r : Rules) (d : Data r) : r.good 17881 291264 4481 17882 68833 :=
  r.join (j13552 r d) (j13421 r d) 17881 291264 (by decide +kernel)
theorem j13554 (r : Rules) (d : Data r) : r.good 38891 291264 4481 38892 185153 :=
  r.join (j13553 r d) (j13429 r d) 38891 291264 (by decide +kernel)
theorem j13555 (r : Rules) (d : Data r) : r.good 84047 291264 4481 84048 441386 :=
  r.join (j13554 r d) (j13445 r d) 84047 291264 (by decide +kernel)
theorem j13556 (r : Rules) (d : Data r) : r.good 180511 291264 4481 180512 996183 :=
  r.join (j13555 r d) (j13477 r d) 180511 291264 (by decide +kernel)
theorem j13557 (r : Rules) (d : Data r) : r.good 287107 4226054 281737 287108 30581 :=
  r.join (g24576_24832_1_14 r d) (g24832_24998_1_14 r d) 287107 4226054 (by decide +kernel)
theorem j13558 (r : Rules) (d : Data r) : r.good 287107 4021482 180533 287108 613927 :=
  r.join (j13549 r d) (j13557 r d) 287107 4021482 (by decide +kernel)
theorem j13559 (r : Rules) (d : Data r) : r.good 287107 291264 4481 287108 1610110 :=
  r.join (j13556 r d) (j13558 r d) 287107 291264 (by decide +kernel)
theorem block348 (r : Rules) (d : Data r) : r.cover 287108 291008 :=
  r.finish (j13559 r d) 287108 291008 59 (by decide +kernel)
theorem j13560 (r : Rules) (d : Data r) : r.good 8167 295554 4547 8168 17249 :=
  r.join (g614_768_1_64 r d) (g768_1024_1_64 r d) 8167 295554 (by decide +kernel)
theorem j13561 (r : Rules) (d : Data r) : r.good 17881 295554 4547 17882 68445 :=
  r.join (j13560 r d) (j13421 r d) 17881 295554 (by decide +kernel)
theorem j13562 (r : Rules) (d : Data r) : r.good 38891 295554 4547 38892 184765 :=
  r.join (j13561 r d) (j13429 r d) 38891 295554 (by decide +kernel)
theorem j13563 (r : Rules) (d : Data r) : r.good 84047 295554 4547 84048 440998 :=
  r.join (j13562 r d) (j13445 r d) 84047 295554 (by decide +kernel)
theorem j13564 (r : Rules) (d : Data r) : r.good 180511 295554 4547 180512 995795 :=
  r.join (j13563 r d) (j13477 r d) 180511 295554 (by decide +kernel)
theorem j13565 (r : Rules) (d : Data r) : r.good 288361 4226054 281737 288362 37109 :=
  r.join (g24576_24832_1_14 r d) (g24832_25088_1_14 r d) 288361 4226054 (by decide +kernel)
theorem j13566 (r : Rules) (d : Data r) : r.good 291007 4037361 281737 291008 53075 :=
  r.join (j13565 r d) (g25088_25308_1_13 r d) 291007 4037361 (by decide +kernel)
theorem j13567 (r : Rules) (d : Data r) : r.good 291007 4021482 180533 291008 636421 :=
  r.join (j13549 r d) (j13566 r d) 291007 4021482 (by decide +kernel)
theorem j13568 (r : Rules) (d : Data r) : r.good 291007 295554 4547 291008 1632216 :=
  r.join (j13564 r d) (j13567 r d) 291007 295554 (by decide +kernel)
theorem block349 (r : Rules) (d : Data r) : r.cover 291009 294908 :=
  r.finish (j13568 r d) 291009 294908 59 (by decide +kernel)
theorem j13569 (r : Rules) (d : Data r) : r.good 8167 299194 4603 8168 16908 :=
  r.join (g621_768_1_64 r d) (g768_1024_1_64 r d) 8167 299194 (by decide +kernel)
theorem j13570 (r : Rules) (d : Data r) : r.good 17881 299194 4603 17882 68104 :=
  r.join (j13569 r d) (j13421 r d) 17881 299194 (by decide +kernel)
theorem j13571 (r : Rules) (d : Data r) : r.good 38891 299194 4603 38892 184424 :=
  r.join (j13570 r d) (j13429 r d) 38891 299194 (by decide +kernel)
theorem j13572 (r : Rules) (d : Data r) : r.good 84047 299194 4603 84048 440657 :=
  r.join (j13571 r d) (j13445 r d) 84047 299194 (by decide +kernel)
theorem j13573 (r : Rules) (d : Data r) : r.good 180511 299194 4603 180512 995454 :=
  r.join (j13572 r d) (j13477 r d) 180511 299194 (by decide +kernel)
theorem j13574 (r : Rules) (d : Data r) : r.good 294821 4037361 288383 294822 37177 :=
  r.join (g25088_25344_1_13 r d) (g25344_25600_1_13 r d) 294821 4037361 (by decide +kernel)
theorem j13575 (r : Rules) (d : Data r) : r.good 294821 4037361 281737 294822 74286 :=
  r.join (j13565 r d) (j13574 r d) 294821 4037361 (by decide +kernel)
theorem j13576 (r : Rules) (d : Data r) : r.good 294893 4037361 281737 294894 74649 :=
  r.join (j13575 r d) (g25600_25605_1_13 r d) 294893 4037361 (by decide +kernel)
theorem j13577 (r : Rules) (d : Data r) : r.good 294893 4021482 180533 294894 657995 :=
  r.join (j13549 r d) (j13576 r d) 294893 4021482 (by decide +kernel)
theorem j13578 (r : Rules) (d : Data r) : r.good 294893 299194 4603 294894 1653449 :=
  r.join (j13573 r d) (j13577 r d) 294893 299194 (by decide +kernel)
theorem block350 (r : Rules) (d : Data r) : r.cover 294909 298808 :=
  r.finish (j13578 r d) 294909 298808 59 (by decide +kernel)
theorem j13579 (r : Rules) (d : Data r) : r.good 8167 303094 4663 8168 16616 :=
  r.join (g629_768_1_64 r d) (g768_1024_1_64 r d) 8167 303094 (by decide +kernel)
theorem j13580 (r : Rules) (d : Data r) : r.good 17881 303094 4663 17882 67812 :=
  r.join (j13579 r d) (j13421 r d) 17881 303094 (by decide +kernel)
theorem j13581 (r : Rules) (d : Data r) : r.good 38891 303094 4663 38892 184132 :=
  r.join (j13580 r d) (j13429 r d) 38891 303094 (by decide +kernel)
theorem j13582 (r : Rules) (d : Data r) : r.good 84047 303094 4663 84048 440365 :=
  r.join (j13581 r d) (j13445 r d) 84047 303094 (by decide +kernel)
theorem j13583 (r : Rules) (d : Data r) : r.good 180511 303094 4663 180512 995162 :=
  r.join (j13582 r d) (j13477 r d) 180511 303094 (by decide +kernel)
theorem j13584 (r : Rules) (d : Data r) : r.good 298801 4127605 294829 298802 22323 :=
  r.join (g25600_25856_1_13 r d) (g25856_25907_1_13 r d) 298801 4127605 (by decide +kernel)
theorem j13585 (r : Rules) (d : Data r) : r.good 298801 4037361 281737 298802 96609 :=
  r.join (j13575 r d) (j13584 r d) 298801 4037361 (by decide +kernel)
theorem j13586 (r : Rules) (d : Data r) : r.good 298801 4021482 180533 298802 679955 :=
  r.join (j13549 r d) (j13585 r d) 298801 4021482 (by decide +kernel)
theorem j13587 (r : Rules) (d : Data r) : r.good 298801 303094 4663 298802 1675117 :=
  r.join (j13583 r d) (j13586 r d) 298801 303094 (by decide +kernel)
theorem block351 (r : Rules) (d : Data r) : r.cover 298809 302708 :=
  r.finish (j13587 r d) 298809 302708 59 (by decide +kernel)
theorem j13588 (r : Rules) (d : Data r) : r.good 8167 306864 4721 8168 16372 :=
  r.join (g634_768_1_64 r d) (g768_1024_1_64 r d) 8167 306864 (by decide +kernel)
theorem j13589 (r : Rules) (d : Data r) : r.good 17881 306864 4721 17882 67568 :=
  r.join (j13588 r d) (j13421 r d) 17881 306864 (by decide +kernel)
theorem j13590 (r : Rules) (d : Data r) : r.good 38891 306864 4721 38892 183888 :=
  r.join (j13589 r d) (j13429 r d) 38891 306864 (by decide +kernel)
theorem j13591 (r : Rules) (d : Data r) : r.good 84047 306864 4721 84048 440121 :=
  r.join (j13590 r d) (j13445 r d) 84047 306864 (by decide +kernel)
theorem j13592 (r : Rules) (d : Data r) : r.good 180511 306864 4721 180512 994918 :=
  r.join (j13591 r d) (j13477 r d) 180511 306864 (by decide +kernel)
theorem j13593 (r : Rules) (d : Data r) : r.good 301403 4127605 294829 301404 37243 :=
  r.join (g25600_25856_1_13 r d) (g25856_26112_1_13 r d) 301403 4127605 (by decide +kernel)
theorem j13594 (r : Rules) (d : Data r) : r.good 302681 4127605 294829 302682 44233 :=
  r.join (j13593 r d) (g26112_26208_1_13 r d) 302681 4127605 (by decide +kernel)
theorem j13595 (r : Rules) (d : Data r) : r.good 302681 4037361 281737 302682 118519 :=
  r.join (j13575 r d) (j13594 r d) 302681 4037361 (by decide +kernel)
theorem j13596 (r : Rules) (d : Data r) : r.good 302681 4021482 180533 302682 701865 :=
  r.join (j13549 r d) (j13595 r d) 302681 4021482 (by decide +kernel)
theorem j13597 (r : Rules) (d : Data r) : r.good 302681 306864 4721 302682 1696783 :=
  r.join (j13592 r d) (j13596 r d) 302681 306864 (by decide +kernel)
theorem block352 (r : Rules) (d : Data r) : r.cover 302709 306608 :=
  r.finish (j13597 r d) 302709 306608 59 (by decide +kernel)
theorem j13598 (r : Rules) (d : Data r) : r.good 8167 310894 4783 8168 16128 :=
  r.join (g640_768_1_64 r d) (g768_1024_1_64 r d) 8167 310894 (by decide +kernel)
theorem j13599 (r : Rules) (d : Data r) : r.good 17881 310894 4783 17882 67324 :=
  r.join (j13598 r d) (j13421 r d) 17881 310894 (by decide +kernel)
theorem j13600 (r : Rules) (d : Data r) : r.good 38891 310894 4783 38892 183644 :=
  r.join (j13599 r d) (j13429 r d) 38891 310894 (by decide +kernel)
theorem j13601 (r : Rules) (d : Data r) : r.good 84047 310894 4783 84048 439877 :=
  r.join (j13600 r d) (j13445 r d) 84047 310894 (by decide +kernel)
theorem j13602 (r : Rules) (d : Data r) : r.good 180511 310894 4783 180512 994674 :=
  r.join (j13601 r d) (j13477 r d) 180511 310894 (by decide +kernel)
theorem j13603 (r : Rules) (d : Data r) : r.good 306589 4219725 301409 306590 31109 :=
  r.join (g26112_26368_1_13 r d) (g26368_26539_1_13 r d) 306589 4219725 (by decide +kernel)
theorem j13604 (r : Rules) (d : Data r) : r.good 306589 4127605 294829 306590 68352 :=
  r.join (j13593 r d) (j13603 r d) 306589 4127605 (by decide +kernel)
theorem j13605 (r : Rules) (d : Data r) : r.good 306589 4037361 281737 306590 142638 :=
  r.join (j13575 r d) (j13604 r d) 306589 4037361 (by decide +kernel)
theorem j13606 (r : Rules) (d : Data r) : r.good 306589 4021482 180533 306590 725984 :=
  r.join (j13549 r d) (j13605 r d) 306589 4021482 (by decide +kernel)
theorem j13607 (r : Rules) (d : Data r) : r.good 306589 310894 4783 306590 1720658 :=
  r.join (j13602 r d) (j13606 r d) 306589 310894 (by decide +kernel)
theorem block353 (r : Rules) (d : Data r) : r.cover 306609 310508 :=
  r.finish (j13607 r d) 306609 310508 59 (by decide +kernel)
theorem j13608 (r : Rules) (d : Data r) : r.good 307331 320191 5003 5210 1181 :=
  r.join (g668_681_60_63 r d) (g681_692_59_62 r d) 307331 320191 (by decide +kernel)
theorem j13609 (r : Rules) (d : Data r) : r.good 309938 318694 4903 5210 1917 :=
  r.join (g653_668_62_64 r d) (j13608 r d) 309938 318694 (by decide +kernel)
theorem j13610 (r : Rules) (d : Data r) : r.good 310255 319012 5407 5852 2789 :=
  r.join (g711_740_55_58 r d) (g740_768_53_56 r d) 310255 319012 (by decide +kernel)
theorem j13611 (r : Rules) (d : Data r) : r.good 310255 318846 5227 5852 3729 :=
  r.join (g692_711_57_60 r d) (j13610 r d) 310255 318846 (by decide +kernel)
theorem j13612 (r : Rules) (d : Data r) : r.good 310255 318694 4903 5852 5646 :=
  r.join (j13609 r d) (j13611 r d) 310255 318694 (by decide +kernel)
theorem j13613 (r : Rules) (d : Data r) : r.good 307181 319536 5857 6270 2210 :=
  r.join (g768_784_51_54 r d) (g784_814_49_52 r d) 307181 319536 (by decide +kernel)
theorem j13614 (r : Rules) (d : Data r) : r.good 308338 319528 6271 6704 2531 :=
  r.join (g814_841_47_50 r d) (g841_864_46_48 r d) 308338 319528 (by decide +kernel)
theorem j13615 (r : Rules) (d : Data r) : r.good 308338 319528 5857 6704 4741 :=
  r.join (j13613 r d) (j13614 r d) 308338 319528 (by decide +kernel)
theorem j13616 (r : Rules) (d : Data r) : r.good 309716 322031 6709 7334 3525 :=
  r.join (g864_904_44_47 r d) (g904_934_42_45 r d) 309716 322031 (by decide +kernel)
theorem j13617 (r : Rules) (d : Data r) : r.good 310346 323355 7349 8168 4494 :=
  r.join (g934_979_40_43 r d) (g979_1024_38_41 r d) 310346 323355 (by decide +kernel)
theorem j13618 (r : Rules) (d : Data r) : r.good 310346 322031 6709 8168 8019 :=
  r.join (j13616 r d) (j13617 r d) 310346 322031 (by decide +kernel)
theorem j13619 (r : Rules) (d : Data r) : r.good 310346 319528 5857 8168 12760 :=
  r.join (j13615 r d) (j13618 r d) 310346 319528 (by decide +kernel)
theorem j13620 (r : Rules) (d : Data r) : r.good 310346 318694 4903 8168 18406 :=
  r.join (j13612 r d) (j13619 r d) 310346 318694 (by decide +kernel)
theorem j13621 (r : Rules) (d : Data r) : r.good 305795 318668 8171 9174 5859 :=
  r.join (g1024_1088_35_38 r d) (g1088_1136_33_36 r d) 305795 318668 (by decide +kernel)
theorem j13622 (r : Rules) (d : Data r) : r.good 303893 321334 9181 10464 7636 :=
  r.join (g1136_1208_31_34 r d) (g1208_1280_29_32 r d) 303893 321334 (by decide +kernel)
theorem j13623 (r : Rules) (d : Data r) : r.good 305795 318668 8171 10464 13495 :=
  r.join (j13621 r d) (j13622 r d) 305795 318668 (by decide +kernel)
theorem j13624 (r : Rules) (d : Data r) : r.good 309864 322276 11113 12912 10407 :=
  r.join (g1344_1440_25_28 r d) (g1440_1536_24_26 r d) 309864 322276 (by decide +kernel)
theorem j13625 (r : Rules) (d : Data r) : r.good 309864 322276 10477 12912 13836 :=
  r.join (g1280_1344_27_30 r d) (j13624 r d) 309864 322276 (by decide +kernel)
theorem j13626 (r : Rules) (d : Data r) : r.good 309864 318668 8171 12912 27331 :=
  r.join (j13623 r d) (j13625 r d) 309864 318668 (by decide +kernel)
theorem j13627 (r : Rules) (d : Data r) : r.good 306980 322924 12917 15350 14061 :=
  r.join (g1536_1664_21_24 r d) (g1664_1792_20_22 r d) 306980 322924 (by decide +kernel)
theorem j13628 (r : Rules) (d : Data r) : r.good 306980 322538 12917 17882 28358 :=
  r.join (j13627 r d) (g1792_2048_17_20 r d) 306980 322538 (by decide +kernel)
theorem j13629 (r : Rules) (d : Data r) : r.good 309864 318668 8171 17882 55689 :=
  r.join (j13626 r d) (j13628 r d) 309864 318668 (by decide +kernel)
theorem j13630 (r : Rules) (d : Data r) : r.good 310346 318668 4903 17882 74095 :=
  r.join (j13620 r d) (j13629 r d) 310346 318668 (by decide +kernel)
theorem j13631 (r : Rules) (d : Data r) : r.good 305985 322037 17891 22962 29314 :=
  r.join (g2048_2304_15_17 r d) (g2304_2560_13_15 r d) 305985 322037 (by decide +kernel)
theorem j13632 (r : Rules) (d : Data r) : r.good 310013 321481 22963 28184 29921 :=
  r.join (g2560_2816_12_13 r d) (g2816_3072_11_12 r d) 310013 321481 (by decide +kernel)
theorem j13633 (r : Rules) (d : Data r) : r.good 310013 321481 17891 28184 59235 :=
  r.join (j13631 r d) (j13632 r d) 310013 321481 (by decide +kernel)
theorem j13634 (r : Rules) (d : Data r) : r.good 308690 338411 28201 33488 30538 :=
  r.join (g3072_3328_10_11 r d) (g3328_3584_9_10 r d) 308690 338411 (by decide +kernel)
theorem j13635 (r : Rules) (d : Data r) : r.good 289496 325718 33493 38892 31007 :=
  r.join (g3584_3840_8_9 r d) (g3840_4096_7_8 r d) 289496 325718 (by decide +kernel)
theorem j13636 (r : Rules) (d : Data r) : r.good 308690 325718 28201 38892 61545 :=
  r.join (j13634 r d) (j13635 r d) 308690 325718 (by decide +kernel)
theorem j13637 (r : Rules) (d : Data r) : r.good 310013 321481 17891 38892 120780 :=
  r.join (j13633 r d) (j13636 r d) 310013 321481 (by decide +kernel)
theorem j13638 (r : Rules) (d : Data r) : r.good 310346 318668 4903 38892 194875 :=
  r.join (j13630 r d) (j13637 r d) 310346 318668 (by decide +kernel)
theorem j13639 (r : Rules) (d : Data r) : r.good 309911 332967 38903 44274 31421 :=
  r.join (g4096_4352_7_8 r d) (g4352_4608_7_7 r d) 309911 332967 (by decide +kernel)
theorem j13640 (r : Rules) (d : Data r) : r.good 299226 330042 44279 49872 31790 :=
  r.join (g4608_4864_6_7 r d) (g4864_5120_6_6 r d) 299226 330042 (by decide +kernel)
theorem j13641 (r : Rules) (d : Data r) : r.good 309911 330042 38903 49872 63211 :=
  r.join (j13639 r d) (j13640 r d) 309911 330042 (by decide +kernel)
theorem j13642 (r : Rules) (d : Data r) : r.good 277505 349138 49877 55502 32120 :=
  r.join (g5120_5376_5_6 r d) (g5376_5632_5_6 r d) 277505 349138 (by decide +kernel)
theorem j13643 (r : Rules) (d : Data r) : r.good 304805 333065 55511 60962 32415 :=
  r.join (g5632_5888_5_5 r d) (g5888_6144_5_5 r d) 304805 333065 (by decide +kernel)
theorem j13644 (r : Rules) (d : Data r) : r.good 304805 333065 49877 60962 64535 :=
  r.join (j13642 r d) (j13643 r d) 304805 333065 (by decide +kernel)
theorem j13645 (r : Rules) (d : Data r) : r.good 309911 330042 38903 60962 127746 :=
  r.join (j13641 r d) (j13644 r d) 309911 330042 (by decide +kernel)
theorem j13646 (r : Rules) (d : Data r) : r.good 267188 319194 61001 66798 32692 :=
  r.join (g6144_6400_4_5 r d) (g6400_6656_4_4 r d) 267188 319194 (by decide +kernel)
theorem j13647 (r : Rules) (d : Data r) : r.good 289876 334044 66809 72470 32946 :=
  r.join (g6656_6912_4_4 r d) (g6912_7168_4_4 r d) 289876 334044 (by decide +kernel)
theorem j13648 (r : Rules) (d : Data r) : r.good 289876 319194 61001 72470 65638 :=
  r.join (j13646 r d) (j13647 r d) 289876 319194 (by decide +kernel)
theorem j13649 (r : Rules) (d : Data r) : r.good 301412 362404 72481 78204 33179 :=
  r.join (g7168_7424_4_4 r d) (g7424_7680_3_4 r d) 301412 362404 (by decide +kernel)
theorem j13650 (r : Rules) (d : Data r) : r.good 252141 324331 78229 84048 33397 :=
  r.join (g7680_7936_3_4 r d) (g7936_8192_3_3 r d) 252141 324331 (by decide +kernel)
theorem j13651 (r : Rules) (d : Data r) : r.good 301412 324331 72481 84048 66576 :=
  r.join (j13649 r d) (j13650 r d) 301412 324331 (by decide +kernel)
theorem j13652 (r : Rules) (d : Data r) : r.good 301412 319194 61001 84048 132214 :=
  r.join (j13648 r d) (j13651 r d) 301412 319194 (by decide +kernel)
theorem j13653 (r : Rules) (d : Data r) : r.good 309911 319194 38903 84048 259960 :=
  r.join (j13645 r d) (j13652 r d) 309911 319194 (by decide +kernel)
theorem j13654 (r : Rules) (d : Data r) : r.good 310346 318668 4903 84048 454835 :=
  r.join (j13638 r d) (j13653 r d) 310346 318668 (by decide +kernel)
theorem j13655 (r : Rules) (d : Data r) : r.good 269727 336211 84053 89910 33603 :=
  r.join (g8192_8448_3_3 r d) (g8448_8704_3_3 r d) 269727 336211 (by decide +kernel)
theorem j13656 (r : Rules) (d : Data r) : r.good 286851 359667 89917 95618 33794 :=
  r.join (g8704_8960_3_3 r d) (g8960_9216_3_3 r d) 286851 359667 (by decide +kernel)
theorem j13657 (r : Rules) (d : Data r) : r.good 286851 336211 84053 95618 67397 :=
  r.join (j13655 r d) (j13656 r d) 286851 336211 (by decide +kernel)
theorem j13658 (r : Rules) (d : Data r) : r.good 304743 382483 95621 101582 33975 :=
  r.join (g9216_9472_3_3 r d) (g9472_9728_3_3 r d) 304743 382483 (by decide +kernel)
theorem j13659 (r : Rules) (d : Data r) : r.good 215218 406395 101599 107610 34147 :=
  r.join (g9728_9984_2_3 r d) (g9984_10240_2_3 r d) 215218 406395 (by decide +kernel)
theorem j13660 (r : Rules) (d : Data r) : r.good 304743 382483 95621 107610 68122 :=
  r.join (j13658 r d) (j13659 r d) 304743 382483 (by decide +kernel)
theorem j13661 (r : Rules) (d : Data r) : r.good 304743 336211 84053 107610 135519 :=
  r.join (j13657 r d) (j13660 r d) 304743 336211 (by decide +kernel)
theorem j13662 (r : Rules) (d : Data r) : r.good 304743 322862 84053 131544 273671 :=
  r.join (j13661 r d) (j13409 r d) 304743 322862 (by decide +kernel)
theorem j13663 (r : Rules) (d : Data r) : r.good 274966 394682 131561 137484 34893 :=
  r.join (g12288_12544_2_2 r d) (g12544_12800_2_2 r d) 274966 394682 (by decide +kernel)
theorem j13664 (r : Rules) (d : Data r) : r.good 287234 412472 137491 143618 35021 :=
  r.join (g12800_13056_2_2 r d) (g13056_13312_2_2 r d) 287234 412472 (by decide +kernel)
theorem j13665 (r : Rules) (d : Data r) : r.good 287234 394682 131561 143618 69914 :=
  r.join (j13663 r d) (j13664 r d) 287234 394682 (by decide +kernel)
theorem j13666 (r : Rules) (d : Data r) : r.good 299458 430886 143629 149730 35149 :=
  r.join (g13312_13568_2_2 r d) (g13568_13824_2_2 r d) 299458 430886 (by decide +kernel)
theorem j13667 (r : Rules) (d : Data r) : r.good 305342 449192 149731 155720 35267 :=
  r.join (g13824_14080_2_2 r d) (g14080_14336_1_2 r d) 305342 449192 (by decide +kernel)
theorem j13668 (r : Rules) (d : Data r) : r.good 305342 430886 143629 155720 70416 :=
  r.join (j13666 r d) (j13667 r d) 305342 430886 (by decide +kernel)
theorem j13669 (r : Rules) (d : Data r) : r.good 305342 394682 131561 155720 140330 :=
  r.join (j13665 r d) (j13668 r d) 305342 394682 (by decide +kernel)
theorem j13670 (r : Rules) (d : Data r) : r.good 161971 467168 155723 161972 35383 :=
  r.join (g14336_14592_1_2 r d) (g14592_14848_1_2 r d) 161971 467168 (by decide +kernel)
theorem j13671 (r : Rules) (d : Data r) : r.good 168293 323953 155723 168294 70881 :=
  r.join (j13670 r d) (j12258 r d) 168293 323953 (by decide +kernel)
theorem j13672 (r : Rules) (d : Data r) : r.good 180511 323953 155723 180512 142201 :=
  r.join (j13671 r d) (j12404 r d) 180511 323953 (by decide +kernel)
theorem j13673 (r : Rules) (d : Data r) : r.good 305342 323953 131561 180512 282531 :=
  r.join (j13669 r d) (j13672 r d) 305342 323953 (by decide +kernel)
theorem j13674 (r : Rules) (d : Data r) : r.good 305342 322862 84053 180512 556202 :=
  r.join (j13662 r d) (j13673 r d) 305342 322862 (by decide +kernel)
theorem j13675 (r : Rules) (d : Data r) : r.good 310346 318668 4903 180512 1011037 :=
  r.join (j13654 r d) (j13674 r d) 310346 318668 (by decide +kernel)
theorem j13676 (r : Rules) (d : Data r) : r.good 268897 525301 262651 268898 36904 :=
  r.join (g23040_23296_1_1 r d) (g23296_23552_1_1 r d) 268897 525301 (by decide +kernel)
theorem j13677 (r : Rules) (d : Data r) : r.good 268897 512097 256049 268898 73735 :=
  r.join (j13413 r d) (j13676 r d) 268897 512097 (by decide +kernel)
theorem j13678 (r : Rules) (d : Data r) : r.good 275339 537817 268909 275340 36973 :=
  r.join (g23552_23808_1_1 r d) (g23808_24064_1_1 r d) 275339 537817 (by decide +kernel)
theorem j13679 (r : Rules) (d : Data r) : r.good 281719 550713 275357 281720 37042 :=
  r.join (g24064_24320_1_1 r d) (g24320_24576_1_1 r d) 281719 550713 (by decide +kernel)
theorem j13680 (r : Rules) (d : Data r) : r.good 281719 537817 268909 281720 74015 :=
  r.join (j13678 r d) (j13679 r d) 281719 537817 (by decide +kernel)
theorem j13681 (r : Rules) (d : Data r) : r.good 281719 512097 256049 281720 147750 :=
  r.join (j13677 r d) (j13680 r d) 281719 512097 (by decide +kernel)
theorem j13682 (r : Rules) (d : Data r) : r.good 281719 460957 230479 281720 294320 :=
  r.join (j13364 r d) (j13681 r d) 281719 460957 (by decide +kernel)
theorem j13683 (r : Rules) (d : Data r) : r.good 281719 361065 180533 281720 583417 :=
  r.join (j13036 r d) (j13682 r d) 281719 361065 (by decide +kernel)
theorem j13684 (r : Rules) (d : Data r) : r.good 288361 563473 281737 288362 37109 :=
  r.join (g24576_24832_1_1 r d) (g24832_25088_1_1 r d) 288361 563473 (by decide +kernel)
theorem j13685 (r : Rules) (d : Data r) : r.good 294821 576765 288383 294822 37177 :=
  r.join (g25088_25344_1_1 r d) (g25344_25600_1_1 r d) 294821 576765 (by decide +kernel)
theorem j13686 (r : Rules) (d : Data r) : r.good 294821 563473 281737 294822 74286 :=
  r.join (j13684 r d) (j13685 r d) 294821 563473 (by decide +kernel)
theorem j13687 (r : Rules) (d : Data r) : r.good 301403 589657 294829 301404 37243 :=
  r.join (g25600_25856_1_1 r d) (g25856_26112_1_1 r d) 301403 589657 (by decide +kernel)
theorem j13688 (r : Rules) (d : Data r) : r.good 307651 602817 301409 307652 37306 :=
  r.join (g26112_26368_1_1 r d) (g26368_26624_1_1 r d) 307651 602817 (by decide +kernel)
theorem j13689 (r : Rules) (d : Data r) : r.good 307651 589657 294829 307652 74549 :=
  r.join (j13687 r d) (j13688 r d) 307651 589657 (by decide +kernel)
theorem j13690 (r : Rules) (d : Data r) : r.good 307651 563473 281737 307652 148835 :=
  r.join (j13686 r d) (j13689 r d) 307651 563473 (by decide +kernel)
theorem j13691 (r : Rules) (d : Data r) : r.good 310507 563473 281737 310508 164519 :=
  r.join (j13690 r d) (g26624_26839_1_1 r d) 310507 563473 (by decide +kernel)
theorem j13692 (r : Rules) (d : Data r) : r.good 310507 361065 180533 310508 747936 :=
  r.join (j13683 r d) (j13691 r d) 310507 361065 (by decide +kernel)
theorem j13693 (r : Rules) (d : Data r) : r.good 310507 318668 4903 310508 1758973 :=
  r.join (j13675 r d) (j13692 r d) 310507 318668 (by decide +kernel)
theorem block354 (r : Rules) (d : Data r) : r.cover 310509 318308 :=
  r.finish (j13693 r d) 310509 318308 59 (by decide +kernel)
theorem j13694 (r : Rules) (d : Data r) : r.good 317378 326364 5021 5234 1183 :=
  r.join (g671_684_62_64 r d) (g684_695_60_63 r d) 317378 326364 (by decide +kernel)
theorem j13695 (r : Rules) (d : Data r) : r.good 317318 326166 5237 5472 1238 :=
  r.join (g695_705_59_62 r d) (g705_721_58_60 r d) 317318 326166 (by decide +kernel)
theorem j13696 (r : Rules) (d : Data r) : r.good 316904 328619 5477 5852 2293 :=
  r.join (g721_745_56_59 r d) (g745_768_54_57 r d) 316904 328619 (by decide +kernel)
theorem j13697 (r : Rules) (d : Data r) : r.good 317318 326166 5237 5852 3531 :=
  r.join (j13695 r d) (j13696 r d) 317318 326166 (by decide +kernel)
theorem j13698 (r : Rules) (d : Data r) : r.good 317378 326166 5021 5852 4714 :=
  r.join (j13694 r d) (j13697 r d) 317378 326166 (by decide +kernel)
theorem j13699 (r : Rules) (d : Data r) : r.good 312783 327991 5857 6134 1404 :=
  r.join (g768_784_52_55 r d) (g784_799_51_54 r d) 312783 327991 (by decide +kernel)
theorem j13700 (r : Rules) (d : Data r) : r.good 318050 327991 5857 6362 2867 :=
  r.join (j13699 r d) (g799_828_50_53 r d) 318050 327991 (by decide +kernel)
theorem j13701 (r : Rules) (d : Data r) : r.good 317136 330949 6367 6804 2333 :=
  r.join (g828_853_48_51 r d) (g853_875_46_49 r d) 317136 330949 (by decide +kernel)
theorem j13702 (r : Rules) (d : Data r) : r.good 318050 327991 5857 6804 5200 :=
  r.join (j13700 r d) (j13701 r d) 318050 327991 (by decide +kernel)
theorem j13703 (r : Rules) (d : Data r) : r.good 313676 327503 6823 7434 3325 :=
  r.join (g875_913_44_47 r d) (g913_941_42_45 r d) 313676 327503 (by decide +kernel)
theorem j13704 (r : Rules) (d : Data r) : r.good 318040 326482 7759 8168 2073 :=
  r.join (g983_1004_40_42 r d) (g1004_1024_38_40 r d) 318040 326482 (by decide +kernel)
theorem j13705 (r : Rules) (d : Data r) : r.good 318040 326482 7451 8168 4238 :=
  r.join (g941_983_41_43 r d) (j13704 r d) 318040 326482 (by decide +kernel)
theorem j13706 (r : Rules) (d : Data r) : r.good 318040 326482 6823 8168 7563 :=
  r.join (j13703 r d) (j13705 r d) 318040 326482 (by decide +kernel)
theorem j13707 (r : Rules) (d : Data r) : r.good 318050 326482 5857 8168 12763 :=
  r.join (j13702 r d) (j13706 r d) 318050 326482 (by decide +kernel)
theorem j13708 (r : Rules) (d : Data r) : r.good 318050 326166 5021 8168 17477 :=
  r.join (j13698 r d) (j13707 r d) 318050 326166 (by decide +kernel)
theorem j13709 (r : Rules) (d : Data r) : r.good 314532 326839 8171 9174 5859 :=
  r.join (g1024_1088_36_39 r d) (g1088_1136_34_37 r d) 314532 326839 (by decide +kernel)
theorem j13710 (r : Rules) (d : Data r) : r.good 313890 330515 9181 10464 7583 :=
  r.join (g1136_1208_32_35 r d) (g1208_1280_30_33 r d) 313890 330515 (by decide +kernel)
theorem j13711 (r : Rules) (d : Data r) : r.good 314532 326839 8171 10464 13442 :=
  r.join (j13709 r d) (j13710 r d) 314532 326839 (by decide +kernel)
theorem j13712 (r : Rules) (d : Data r) : r.good 312962 333389 11113 12912 10407 :=
  r.join (g1344_1440_26_29 r d) (g1440_1536_24_27 r d) 312962 333389 (by decide +kernel)
theorem j13713 (r : Rules) (d : Data r) : r.good 312962 333389 10477 12912 13836 :=
  r.join (g1280_1344_28_31 r d) (j13712 r d) 312962 333389 (by decide +kernel)
theorem j13714 (r : Rules) (d : Data r) : r.good 314532 326839 8171 12912 27278 :=
  r.join (j13711 r d) (j13713 r d) 314532 326839 (by decide +kernel)
theorem j13715 (r : Rules) (d : Data r) : r.good 311278 335841 12917 15350 14006 :=
  r.join (g1536_1664_22_25 r d) (g1664_1792_20_23 r d) 311278 335841 (by decide +kernel)
theorem j13716 (r : Rules) (d : Data r) : r.good 315533 332379 15359 17882 14297 :=
  r.join (g1792_1920_19_21 r d) (g1920_2048_17_19 r d) 315533 332379 (by decide +kernel)
theorem j13717 (r : Rules) (d : Data r) : r.good 315533 332379 12917 17882 28303 :=
  r.join (j13715 r d) (j13716 r d) 315533 332379 (by decide +kernel)
theorem j13718 (r : Rules) (d : Data r) : r.good 315533 326839 8171 17882 55581 :=
  r.join (j13714 r d) (j13717 r d) 315533 326839 (by decide +kernel)
theorem j13719 (r : Rules) (d : Data r) : r.good 318050 326166 5021 17882 73058 :=
  r.join (j13708 r d) (j13718 r d) 318050 326166 (by decide +kernel)
theorem j13720 (r : Rules) (d : Data r) : r.good 305985 326511 17891 22962 29314 :=
  r.join (g2048_2304_15_18 r d) (g2304_2560_13_15 r d) 305985 326511 (by decide +kernel)
theorem j13721 (r : Rules) (d : Data r) : r.good 310013 332656 22963 28184 29921 :=
  r.join (g2560_2816_12_14 r d) (g2816_3072_11_12 r d) 310013 332656 (by decide +kernel)
theorem j13722 (r : Rules) (d : Data r) : r.good 310013 326511 17891 28184 59235 :=
  r.join (j13720 r d) (j13721 r d) 310013 326511 (by decide +kernel)
theorem j13723 (r : Rules) (d : Data r) : r.good 311128 334929 33493 38892 31007 :=
  r.join (g3584_3840_8_9 r d) (g3840_4096_8_9 r d) 311128 334929 (by decide +kernel)
theorem j13724 (r : Rules) (d : Data r) : r.good 311128 334929 28201 38892 61545 :=
  r.join (j13634 r d) (j13723 r d) 311128 334929 (by decide +kernel)
theorem j13725 (r : Rules) (d : Data r) : r.good 311128 326511 17891 38892 120780 :=
  r.join (j13722 r d) (j13724 r d) 311128 326511 (by decide +kernel)
theorem j13726 (r : Rules) (d : Data r) : r.good 318050 326166 5021 38892 193838 :=
  r.join (j13719 r d) (j13725 r d) 318050 326166 (by decide +kernel)
theorem j13727 (r : Rules) (d : Data r) : r.good 316038 349138 49877 55502 32120 :=
  r.join (g5120_5376_6_6 r d) (g5376_5632_5_6 r d) 316038 349138 (by decide +kernel)
theorem j13728 (r : Rules) (d : Data r) : r.good 316038 333065 49877 60962 64535 :=
  r.join (j13727 r d) (j13643 r d) 316038 333065 (by decide +kernel)
theorem j13729 (r : Rules) (d : Data r) : r.good 316038 330042 38903 60962 127746 :=
  r.join (j13641 r d) (j13728 r d) 316038 330042 (by decide +kernel)
theorem j13730 (r : Rules) (d : Data r) : r.good 267188 366005 61001 66798 32692 :=
  r.join (g6144_6400_4_5 r d) (g6400_6656_4_5 r d) 267188 366005 (by decide +kernel)
theorem j13731 (r : Rules) (d : Data r) : r.good 289876 334044 61001 72470 65638 :=
  r.join (j13730 r d) (j13647 r d) 289876 334044 (by decide +kernel)
theorem j13732 (r : Rules) (d : Data r) : r.good 312812 362404 72481 78204 33179 :=
  r.join (g7168_7424_4_4 r d) (g7424_7680_4_4 r d) 312812 362404 (by decide +kernel)
theorem j13733 (r : Rules) (d : Data r) : r.good 252141 391144 78229 84048 33397 :=
  r.join (g7680_7936_3_4 r d) (g7936_8192_3_4 r d) 252141 391144 (by decide +kernel)
theorem j13734 (r : Rules) (d : Data r) : r.good 312812 362404 72481 84048 66576 :=
  r.join (j13732 r d) (j13733 r d) 312812 362404 (by decide +kernel)
theorem j13735 (r : Rules) (d : Data r) : r.good 312812 334044 61001 84048 132214 :=
  r.join (j13731 r d) (j13734 r d) 312812 334044 (by decide +kernel)
theorem j13736 (r : Rules) (d : Data r) : r.good 316038 330042 38903 84048 259960 :=
  r.join (j13729 r d) (j13735 r d) 316038 330042 (by decide +kernel)
theorem j13737 (r : Rules) (d : Data r) : r.good 318050 326166 5021 84048 453798 :=
  r.join (j13726 r d) (j13736 r d) 318050 326166 (by decide +kernel)
theorem j13738 (r : Rules) (d : Data r) : r.good 313779 406395 101599 107610 34147 :=
  r.join (g9728_9984_3_3 r d) (g9984_10240_2_3 r d) 313779 406395 (by decide +kernel)
theorem j13739 (r : Rules) (d : Data r) : r.good 313779 382483 95621 107610 68122 :=
  r.join (j13658 r d) (j13738 r d) 313779 382483 (by decide +kernel)
theorem j13740 (r : Rules) (d : Data r) : r.good 313779 336211 84053 107610 135519 :=
  r.join (j13657 r d) (j13739 r d) 313779 336211 (by decide +kernel)
theorem j13741 (r : Rules) (d : Data r) : r.good 227074 331742 107621 113538 34312 :=
  r.join (g10240_10496_2_3 r d) (g10496_10752_2_2 r d) 227074 331742 (by decide +kernel)
theorem j13742 (r : Rules) (d : Data r) : r.good 239266 331742 107621 119634 68780 :=
  r.join (j13741 r d) (j13115 r d) 239266 331742 (by decide +kernel)
theorem j13743 (r : Rules) (d : Data r) : r.good 263086 331742 107621 131544 138152 :=
  r.join (j13742 r d) (j13408 r d) 263086 331742 (by decide +kernel)
theorem j13744 (r : Rules) (d : Data r) : r.good 313779 331742 84053 131544 273671 :=
  r.join (j13740 r d) (j13743 r d) 313779 331742 (by decide +kernel)
theorem j13745 (r : Rules) (d : Data r) : r.good 311438 449192 149731 155720 35267 :=
  r.join (g13824_14080_2_2 r d) (g14080_14336_2_2 r d) 311438 449192 (by decide +kernel)
theorem j13746 (r : Rules) (d : Data r) : r.good 311438 430886 143629 155720 70416 :=
  r.join (j13666 r d) (j13745 r d) 311438 430886 (by decide +kernel)
theorem j13747 (r : Rules) (d : Data r) : r.good 311438 394682 131561 155720 140330 :=
  r.join (j13665 r d) (j13746 r d) 311438 394682 (by decide +kernel)
theorem j13748 (r : Rules) (d : Data r) : r.good 317846 467168 155723 161972 35383 :=
  r.join (g14336_14592_2_2 r d) (g14592_14848_1_2 r d) 317846 467168 (by decide +kernel)
theorem j13749 (r : Rules) (d : Data r) : r.good 168293 330345 161977 168294 35498 :=
  r.join (g14848_15104_1_2 r d) (g15104_15360_1_1 r d) 168293 330345 (by decide +kernel)
theorem j13750 (r : Rules) (d : Data r) : r.good 317846 330345 155723 168294 70881 :=
  r.join (j13748 r d) (j13749 r d) 317846 330345 (by decide +kernel)
theorem j13751 (r : Rules) (d : Data r) : r.good 317846 330345 155723 180512 142201 :=
  r.join (j13750 r d) (j12404 r d) 317846 330345 (by decide +kernel)
theorem j13752 (r : Rules) (d : Data r) : r.good 317846 330345 131561 180512 282531 :=
  r.join (j13747 r d) (j13751 r d) 317846 330345 (by decide +kernel)
theorem j13753 (r : Rules) (d : Data r) : r.good 317846 330345 84053 180512 556202 :=
  r.join (j13744 r d) (j13752 r d) 317846 330345 (by decide +kernel)
theorem j13754 (r : Rules) (d : Data r) : r.good 318050 326166 5021 180512 1010000 :=
  r.join (j13737 r d) (j13753 r d) 318050 326166 (by decide +kernel)
theorem j13755 (r : Rules) (d : Data r) : r.good 314227 615337 307669 314228 37368 :=
  r.join (g26624_26880_1_1 r d) (g26880_27136_1_1 r d) 314227 615337 (by decide +kernel)
theorem j13756 (r : Rules) (d : Data r) : r.good 318301 628465 314233 318302 24117 :=
  r.join (g27136_27392_1_1 r d) (g27392_27466_1_1 r d) 318301 628465 (by decide +kernel)
theorem j13757 (r : Rules) (d : Data r) : r.good 318301 615337 307669 318302 61485 :=
  r.join (j13755 r d) (j13756 r d) 318301 615337 (by decide +kernel)
theorem j13758 (r : Rules) (d : Data r) : r.good 318301 563473 281737 318302 210320 :=
  r.join (j13690 r d) (j13757 r d) 318301 563473 (by decide +kernel)
theorem j13759 (r : Rules) (d : Data r) : r.good 318301 361065 180533 318302 793737 :=
  r.join (j13683 r d) (j13758 r d) 318301 361065 (by decide +kernel)
theorem j13760 (r : Rules) (d : Data r) : r.good 318301 326166 5021 318302 1803737 :=
  r.join (j13754 r d) (j13759 r d) 318301 326166 (by decide +kernel)
theorem block355 (r : Rules) (d : Data r) : r.cover 318309 326109 :=
  r.finish (j13760 r d) 318309 326109 59 (by decide +kernel)
theorem j13761 (r : Rules) (d : Data r) : r.good 325313 334554 5147 5472 1781 :=
  r.join (g684_705_61_64 r d) (g705_721_59_62 r d) 325313 334554 (by decide +kernel)
theorem j13762 (r : Rules) (d : Data r) : r.good 322563 334096 5477 5852 2193 :=
  r.join (g721_745_57_60 r d) (g745_768_55_58 r d) 322563 334096 (by decide +kernel)
theorem j13763 (r : Rules) (d : Data r) : r.good 325313 334096 5147 5852 3974 :=
  r.join (j13761 r d) (j13762 r d) 325313 334096 (by decide +kernel)
theorem j13764 (r : Rules) (d : Data r) : r.good 325988 337623 5857 6270 2160 :=
  r.join (g768_784_54_57 r d) (g784_814_52_55 r d) 325988 337623 (by decide +kernel)
theorem j13765 (r : Rules) (d : Data r) : r.good 324550 338633 6271 6704 2480 :=
  r.join (g814_841_50_53 r d) (g841_864_48_51 r d) 324550 338633 (by decide +kernel)
theorem j13766 (r : Rules) (d : Data r) : r.good 325988 337623 5857 6704 4640 :=
  r.join (j13764 r d) (j13765 r d) 325988 337623 (by decide +kernel)
theorem j13767 (r : Rules) (d : Data r) : r.good 323794 335449 6709 7334 3474 :=
  r.join (g864_904_46_49 r d) (g904_934_44_47 r d) 323794 335449 (by decide +kernel)
theorem j13768 (r : Rules) (d : Data r) : r.good 325417 339987 7727 8168 2228 :=
  r.join (g979_1002_41_43 r d) (g1002_1024_39_42 r d) 325417 339987 (by decide +kernel)
theorem j13769 (r : Rules) (d : Data r) : r.good 325417 338053 7349 8168 4546 :=
  r.join (g934_979_42_45 r d) (j13768 r d) 325417 338053 (by decide +kernel)
theorem j13770 (r : Rules) (d : Data r) : r.good 325417 335449 6709 8168 8020 :=
  r.join (j13767 r d) (j13769 r d) 325417 335449 (by decide +kernel)
theorem j13771 (r : Rules) (d : Data r) : r.good 325988 335449 5857 8168 12660 :=
  r.join (j13766 r d) (j13770 r d) 325988 335449 (by decide +kernel)
theorem j13772 (r : Rules) (d : Data r) : r.good 325988 334096 5147 8168 16634 :=
  r.join (j13763 r d) (j13771 r d) 325988 334096 (by decide +kernel)
theorem j13773 (r : Rules) (d : Data r) : r.good 323269 335010 8171 9174 5859 :=
  r.join (g1024_1088_37_40 r d) (g1088_1136_35_38 r d) 323269 335010 (by decide +kernel)
theorem j13774 (r : Rules) (d : Data r) : r.good 324353 339696 9181 10464 7583 :=
  r.join (g1136_1208_33_36 r d) (g1208_1280_31_34 r d) 324353 339696 (by decide +kernel)
theorem j13775 (r : Rules) (d : Data r) : r.good 324353 335010 8171 10464 13442 :=
  r.join (j13773 r d) (j13774 r d) 324353 335010 (by decide +kernel)
theorem j13776 (r : Rules) (d : Data r) : r.good 324999 337147 11113 12912 10407 :=
  r.join (g1344_1440_27_30 r d) (g1440_1536_25_27 r d) 324999 337147 (by decide +kernel)
theorem j13777 (r : Rules) (d : Data r) : r.good 324999 335263 10477 12912 13836 :=
  r.join (g1280_1344_29_31 r d) (j13776 r d) 324999 335263 (by decide +kernel)
theorem j13778 (r : Rules) (d : Data r) : r.good 324999 335010 8171 12912 27278 :=
  r.join (j13775 r d) (j13777 r d) 324999 335010 (by decide +kernel)
theorem j13779 (r : Rules) (d : Data r) : r.good 325427 335841 12917 15350 14006 :=
  r.join (g1536_1664_23_25 r d) (g1664_1792_21_23 r d) 325427 335841 (by decide +kernel)
theorem j13780 (r : Rules) (d : Data r) : r.good 325427 335841 12917 17882 28303 :=
  r.join (j13779 r d) (g1792_2048_18_21 r d) 325427 335841 (by decide +kernel)
theorem j13781 (r : Rules) (d : Data r) : r.good 325427 335010 8171 17882 55581 :=
  r.join (j13778 r d) (j13780 r d) 325427 335010 (by decide +kernel)
theorem j13782 (r : Rules) (d : Data r) : r.good 325988 334096 5147 17882 72215 :=
  r.join (j13772 r d) (j13781 r d) 325988 334096 (by decide +kernel)
theorem j13783 (r : Rules) (d : Data r) : r.good 321454 339928 17891 22962 29314 :=
  r.join (g2048_2304_15_18 r d) (g2304_2560_14_16 r d) 321454 339928 (by decide +kernel)
theorem j13784 (r : Rules) (d : Data r) : r.good 310013 344444 22963 28184 29921 :=
  r.join (g2560_2816_12_14 r d) (g2816_3072_11_13 r d) 310013 344444 (by decide +kernel)
theorem j13785 (r : Rules) (d : Data r) : r.good 321454 339928 17891 28184 59235 :=
  r.join (j13783 r d) (j13784 r d) 321454 339928 (by decide +kernel)
theorem j13786 (r : Rules) (d : Data r) : r.good 325683 334929 33493 38892 31007 :=
  r.join (g3584_3840_9_9 r d) (g3840_4096_8_9 r d) 325683 334929 (by decide +kernel)
theorem j13787 (r : Rules) (d : Data r) : r.good 325683 334929 28201 38892 61545 :=
  r.join (j13634 r d) (j13786 r d) 325683 334929 (by decide +kernel)
theorem j13788 (r : Rules) (d : Data r) : r.good 325683 334929 17891 38892 120780 :=
  r.join (j13785 r d) (j13787 r d) 325683 334929 (by decide +kernel)
theorem j13789 (r : Rules) (d : Data r) : r.good 325988 334096 5147 38892 192995 :=
  r.join (j13782 r d) (j13788 r d) 325988 334096 (by decide +kernel)
theorem j13790 (r : Rules) (d : Data r) : r.good 309911 350126 38903 44274 31421 :=
  r.join (g4096_4352_7_8 r d) (g4352_4608_7_8 r d) 309911 350126 (by decide +kernel)
theorem j13791 (r : Rules) (d : Data r) : r.good 299226 354231 44279 49872 31790 :=
  r.join (g4608_4864_6_7 r d) (g4864_5120_6_7 r d) 299226 354231 (by decide +kernel)
theorem j13792 (r : Rules) (d : Data r) : r.good 309911 350126 38903 49872 63211 :=
  r.join (j13790 r d) (j13791 r d) 309911 350126 (by decide +kernel)
theorem j13793 (r : Rules) (d : Data r) : r.good 304805 349013 55511 60962 32415 :=
  r.join (g5632_5888_5_6 r d) (g5888_6144_5_5 r d) 304805 349013 (by decide +kernel)
theorem j13794 (r : Rules) (d : Data r) : r.good 316038 349013 49877 60962 64535 :=
  r.join (j13727 r d) (j13793 r d) 316038 349013 (by decide +kernel)
theorem j13795 (r : Rules) (d : Data r) : r.good 316038 349013 38903 60962 127746 :=
  r.join (j13792 r d) (j13794 r d) 316038 349013 (by decide +kernel)
theorem j13796 (r : Rules) (d : Data r) : r.good 319115 366005 61001 66798 32692 :=
  r.join (g6144_6400_5_5 r d) (g6400_6656_4_5 r d) 319115 366005 (by decide +kernel)
theorem j13797 (r : Rules) (d : Data r) : r.good 319115 334044 61001 72470 65638 :=
  r.join (j13796 r d) (j13647 r d) 319115 334044 (by decide +kernel)
theorem j13798 (r : Rules) (d : Data r) : r.good 324308 391144 78229 84048 33397 :=
  r.join (g7680_7936_4_4 r d) (g7936_8192_3_4 r d) 324308 391144 (by decide +kernel)
theorem j13799 (r : Rules) (d : Data r) : r.good 324308 362404 72481 84048 66576 :=
  r.join (j13732 r d) (j13798 r d) 324308 362404 (by decide +kernel)
theorem j13800 (r : Rules) (d : Data r) : r.good 324308 334044 61001 84048 132214 :=
  r.join (j13797 r d) (j13799 r d) 324308 334044 (by decide +kernel)
theorem j13801 (r : Rules) (d : Data r) : r.good 324308 334044 38903 84048 259960 :=
  r.join (j13795 r d) (j13800 r d) 324308 334044 (by decide +kernel)
theorem j13802 (r : Rules) (d : Data r) : r.good 325988 334044 5147 84048 452955 :=
  r.join (j13789 r d) (j13801 r d) 325988 334044 (by decide +kernel)
theorem j13803 (r : Rules) (d : Data r) : r.good 322827 406395 101599 107610 34147 :=
  r.join (g9728_9984_3_3 r d) (g9984_10240_3_3 r d) 322827 406395 (by decide +kernel)
theorem j13804 (r : Rules) (d : Data r) : r.good 322827 382483 95621 107610 68122 :=
  r.join (j13658 r d) (j13803 r d) 322827 382483 (by decide +kernel)
theorem j13805 (r : Rules) (d : Data r) : r.good 322827 336211 84053 107610 135519 :=
  r.join (j13657 r d) (j13804 r d) 322827 336211 (by decide +kernel)
theorem j13806 (r : Rules) (d : Data r) : r.good 227074 430483 107621 113538 34312 :=
  r.join (g10240_10496_2_3 r d) (g10496_10752_2_3 r d) 227074 430483 (by decide +kernel)
theorem j13807 (r : Rules) (d : Data r) : r.good 239266 340616 107621 119634 68780 :=
  r.join (j13806 r d) (j13115 r d) 239266 340616 (by decide +kernel)
theorem j13808 (r : Rules) (d : Data r) : r.good 263086 340616 107621 131544 138152 :=
  r.join (j13807 r d) (j13408 r d) 263086 340616 (by decide +kernel)
theorem j13809 (r : Rules) (d : Data r) : r.good 322827 336211 84053 131544 273671 :=
  r.join (j13805 r d) (j13808 r d) 322827 336211 (by decide +kernel)
theorem j13810 (r : Rules) (d : Data r) : r.good 323942 467168 155723 161972 35383 :=
  r.join (g14336_14592_2_2 r d) (g14592_14848_2_2 r d) 323942 467168 (by decide +kernel)
theorem j13811 (r : Rules) (d : Data r) : r.good 168293 485930 161977 168294 35498 :=
  r.join (g14848_15104_1_2 r d) (g15104_15360_1_2 r d) 168293 485930 (by decide +kernel)
theorem j13812 (r : Rules) (d : Data r) : r.good 323942 467168 155723 168294 70881 :=
  r.join (j13810 r d) (j13811 r d) 323942 467168 (by decide +kernel)
theorem j13813 (r : Rules) (d : Data r) : r.good 323942 336645 155723 180512 142201 :=
  r.join (j13812 r d) (j12404 r d) 323942 336645 (by decide +kernel)
theorem j13814 (r : Rules) (d : Data r) : r.good 323942 336645 131561 180512 282531 :=
  r.join (j13747 r d) (j13813 r d) 323942 336645 (by decide +kernel)
theorem j13815 (r : Rules) (d : Data r) : r.good 323942 336211 84053 180512 556202 :=
  r.join (j13809 r d) (j13814 r d) 323942 336211 (by decide +kernel)
theorem j13816 (r : Rules) (d : Data r) : r.good 325988 334044 5147 180512 1009157 :=
  r.join (j13802 r d) (j13815 r d) 325988 334044 (by decide +kernel)
theorem j13817 (r : Rules) (d : Data r) : r.good 320471 628465 314233 320472 37428 :=
  r.join (g27136_27392_1_1 r d) (g27392_27648_1_1 r d) 320471 628465 (by decide +kernel)
theorem j13818 (r : Rules) (d : Data r) : r.good 320471 615337 307669 320472 74796 :=
  r.join (j13755 r d) (j13817 r d) 320471 615337 (by decide +kernel)
theorem j13819 (r : Rules) (d : Data r) : r.good 326101 640953 320477 326102 32871 :=
  r.join (g27648_27904_1_1 r d) (g27904_28097_1_1 r d) 326101 640953 (by decide +kernel)
theorem j13820 (r : Rules) (d : Data r) : r.good 326101 615337 307669 326102 107667 :=
  r.join (j13818 r d) (j13819 r d) 326101 615337 (by decide +kernel)
theorem j13821 (r : Rules) (d : Data r) : r.good 326101 563473 281737 326102 256502 :=
  r.join (j13690 r d) (j13820 r d) 326101 563473 (by decide +kernel)
theorem j13822 (r : Rules) (d : Data r) : r.good 326101 361065 180533 326102 839919 :=
  r.join (j13683 r d) (j13821 r d) 326101 361065 (by decide +kernel)
theorem j13823 (r : Rules) (d : Data r) : r.good 326101 334044 5147 326102 1849076 :=
  r.join (j13816 r d) (j13822 r d) 326101 334044 (by decide +kernel)
theorem block356 (r : Rules) (d : Data r) : r.cover 326110 333909 :=
  r.finish (j13823 r d) 326110 333909 60 (by decide +kernel)
theorem j13824 (r : Rules) (d : Data r) : r.good 331140 341964 5261 5520 1486 :=
  r.join (g696_714_61_64 r d) (g714_728_60_63 r d) 331140 341964 (by decide +kernel)
theorem j13825 (r : Rules) (d : Data r) : r.good 333507 342301 5521 5852 1945 :=
  r.join (g728_748_58_61 r d) (g748_768_57_60 r d) 333507 342301 (by decide +kernel)
theorem j13826 (r : Rules) (d : Data r) : r.good 333507 341964 5261 5852 3431 :=
  r.join (j13824 r d) (j13825 r d) 333507 341964 (by decide +kernel)
theorem j13827 (r : Rules) (d : Data r) : r.good 332257 343652 5857 6270 2261 :=
  r.join (g768_784_55_58 r d) (g784_814_53_56 r d) 332257 343652 (by decide +kernel)
theorem j13828 (r : Rules) (d : Data r) : r.good 331041 344904 6271 6704 2480 :=
  r.join (g814_841_51_54 r d) (g841_864_49_52 r d) 331041 344904 (by decide +kernel)
theorem j13829 (r : Rules) (d : Data r) : r.good 332257 343652 5857 6704 4741 :=
  r.join (j13827 r d) (j13828 r d) 332257 343652 (by decide +kernel)
theorem j13830 (r : Rules) (d : Data r) : r.good 330833 342158 6709 7334 3474 :=
  r.join (g864_904_47_50 r d) (g904_934_45_48 r d) 330833 342158 (by decide +kernel)
theorem j13831 (r : Rules) (d : Data r) : r.good 333354 341806 7727 8168 2280 :=
  r.join (g979_1002_42_44 r d) (g1002_1024_40_42 r d) 333354 341806 (by decide +kernel)
theorem j13832 (r : Rules) (d : Data r) : r.good 333354 341806 7349 8168 4598 :=
  r.join (g934_979_43_46 r d) (j13831 r d) 333354 341806 (by decide +kernel)
theorem j13833 (r : Rules) (d : Data r) : r.good 333354 341806 6709 8168 8072 :=
  r.join (j13830 r d) (j13832 r d) 333354 341806 (by decide +kernel)
theorem j13834 (r : Rules) (d : Data r) : r.good 333354 341806 5857 8168 12813 :=
  r.join (j13829 r d) (j13833 r d) 333354 341806 (by decide +kernel)
theorem j13835 (r : Rules) (d : Data r) : r.good 333507 341806 5261 8168 16244 :=
  r.join (j13826 r d) (j13834 r d) 333507 341806 (by decide +kernel)
theorem j13836 (r : Rules) (d : Data r) : r.good 332006 343181 8171 9174 5859 :=
  r.join (g1024_1088_38_41 r d) (g1088_1136_36_39 r d) 332006 343181 (by decide +kernel)
theorem j13837 (r : Rules) (d : Data r) : r.good 333302 343384 9181 10464 7583 :=
  r.join (g1136_1208_34_37 r d) (g1208_1280_31_34 r d) 333302 343384 (by decide +kernel)
theorem j13838 (r : Rules) (d : Data r) : r.good 333302 343181 8171 10464 13442 :=
  r.join (j13836 r d) (j13837 r d) 333302 343181 (by decide +kernel)
theorem j13839 (r : Rules) (d : Data r) : r.good 324999 344502 11113 12912 10407 :=
  r.join (g1344_1440_27_30 r d) (g1440_1536_25_28 r d) 324999 344502 (by decide +kernel)
theorem j13840 (r : Rules) (d : Data r) : r.good 332790 344502 10477 12912 13836 :=
  r.join (g1280_1344_30_32 r d) (j13839 r d) 332790 344502 (by decide +kernel)
theorem j13841 (r : Rules) (d : Data r) : r.good 333302 343181 8171 12912 27278 :=
  r.join (j13838 r d) (j13840 r d) 333302 343181 (by decide +kernel)
theorem j13842 (r : Rules) (d : Data r) : r.good 325427 348758 12917 15350 14006 :=
  r.join (g1536_1664_23_26 r d) (g1664_1792_21_24 r d) 325427 348758 (by decide +kernel)
theorem j13843 (r : Rules) (d : Data r) : r.good 332140 348998 15359 17882 14297 :=
  r.join (g1792_1920_20_22 r d) (g1920_2048_18_20 r d) 332140 348998 (by decide +kernel)
theorem j13844 (r : Rules) (d : Data r) : r.good 332140 348758 12917 17882 28303 :=
  r.join (j13842 r d) (j13843 r d) 332140 348758 (by decide +kernel)
theorem j13845 (r : Rules) (d : Data r) : r.good 333302 343181 8171 17882 55581 :=
  r.join (j13841 r d) (j13844 r d) 333302 343181 (by decide +kernel)
theorem j13846 (r : Rules) (d : Data r) : r.good 333507 341806 5261 17882 71825 :=
  r.join (j13835 r d) (j13845 r d) 333507 341806 (by decide +kernel)
theorem j13847 (r : Rules) (d : Data r) : r.good 326384 346918 17891 22962 29314 :=
  r.join (g2048_2304_16_19 r d) (g2304_2560_14_16 r d) 326384 346918 (by decide +kernel)
theorem j13848 (r : Rules) (d : Data r) : r.good 332579 344444 22963 28184 29921 :=
  r.join (g2560_2816_13_14 r d) (g2816_3072_11_13 r d) 332579 344444 (by decide +kernel)
theorem j13849 (r : Rules) (d : Data r) : r.good 332579 344444 17891 28184 59235 :=
  r.join (j13847 r d) (j13848 r d) 332579 344444 (by decide +kernel)
theorem j13850 (r : Rules) (d : Data r) : r.good 308690 366612 28201 33488 30538 :=
  r.join (g3072_3328_10_12 r d) (g3328_3584_9_11 r d) 308690 366612 (by decide +kernel)
theorem j13851 (r : Rules) (d : Data r) : r.good 325683 361909 33493 38892 31007 :=
  r.join (g3584_3840_9_10 r d) (g3840_4096_8_9 r d) 325683 361909 (by decide +kernel)
theorem j13852 (r : Rules) (d : Data r) : r.good 325683 361909 28201 38892 61545 :=
  r.join (j13850 r d) (j13851 r d) 325683 361909 (by decide +kernel)
theorem j13853 (r : Rules) (d : Data r) : r.good 332579 344444 17891 38892 120780 :=
  r.join (j13849 r d) (j13852 r d) 332579 344444 (by decide +kernel)
theorem j13854 (r : Rules) (d : Data r) : r.good 333507 341806 5261 38892 192605 :=
  r.join (j13846 r d) (j13853 r d) 333507 341806 (by decide +kernel)
theorem j13855 (r : Rules) (d : Data r) : r.good 332936 350126 38903 44274 31421 :=
  r.join (g4096_4352_8_8 r d) (g4352_4608_7_8 r d) 332936 350126 (by decide +kernel)
theorem j13856 (r : Rules) (d : Data r) : r.good 330029 354231 44279 49872 31790 :=
  r.join (g4608_4864_7_7 r d) (g4864_5120_6_7 r d) 330029 354231 (by decide +kernel)
theorem j13857 (r : Rules) (d : Data r) : r.good 332936 350126 38903 49872 63211 :=
  r.join (j13855 r d) (j13856 r d) 332936 350126 (by decide +kernel)
theorem j13858 (r : Rules) (d : Data r) : r.good 333006 349138 49877 55502 32120 :=
  r.join (g5120_5376_6_6 r d) (g5376_5632_6_6 r d) 333006 349138 (by decide +kernel)
theorem j13859 (r : Rules) (d : Data r) : r.good 333006 349013 49877 60962 64535 :=
  r.join (j13858 r d) (j13793 r d) 333006 349013 (by decide +kernel)
theorem j13860 (r : Rules) (d : Data r) : r.good 333006 349013 38903 60962 127746 :=
  r.join (j13857 r d) (j13859 r d) 333006 349013 (by decide +kernel)
theorem j13861 (r : Rules) (d : Data r) : r.good 289876 348694 66809 72470 32946 :=
  r.join (g6656_6912_4_5 r d) (g6912_7168_4_4 r d) 289876 348694 (by decide +kernel)
theorem j13862 (r : Rules) (d : Data r) : r.good 319115 348694 61001 72470 65638 :=
  r.join (j13796 r d) (j13861 r d) 319115 348694 (by decide +kernel)
theorem j13863 (r : Rules) (d : Data r) : r.good 324308 348694 61001 84048 132214 :=
  r.join (j13862 r d) (j13799 r d) 324308 348694 (by decide +kernel)
theorem j13864 (r : Rules) (d : Data r) : r.good 333006 348694 38903 84048 259960 :=
  r.join (j13860 r d) (j13863 r d) 333006 348694 (by decide +kernel)
theorem j13865 (r : Rules) (d : Data r) : r.good 333507 341806 5261 84048 452565 :=
  r.join (j13854 r d) (j13864 r d) 333507 341806 (by decide +kernel)
theorem j13866 (r : Rules) (d : Data r) : r.good 269727 347971 84053 89910 33603 :=
  r.join (g8192_8448_3_4 r d) (g8448_8704_3_3 r d) 269727 347971 (by decide +kernel)
theorem j13867 (r : Rules) (d : Data r) : r.good 286851 347971 84053 95618 67397 :=
  r.join (j13866 r d) (j13656 r d) 286851 347971 (by decide +kernel)
theorem j13868 (r : Rules) (d : Data r) : r.good 322827 347971 84053 107610 135519 :=
  r.join (j13867 r d) (j13804 r d) 322827 347971 (by decide +kernel)
theorem j13869 (r : Rules) (d : Data r) : r.good 331719 430483 107621 113538 34312 :=
  r.join (g10240_10496_3_3 r d) (g10496_10752_2_3 r d) 331719 430483 (by decide +kernel)
theorem j13870 (r : Rules) (d : Data r) : r.good 239266 349646 113539 119634 34468 :=
  r.join (g10752_11008_2_3 r d) (g11008_11264_2_2 r d) 239266 349646 (by decide +kernel)
theorem j13871 (r : Rules) (d : Data r) : r.good 331719 349646 107621 119634 68780 :=
  r.join (j13869 r d) (j13870 r d) 331719 349646 (by decide +kernel)
theorem j13872 (r : Rules) (d : Data r) : r.good 331719 349646 107621 131544 138152 :=
  r.join (j13871 r d) (j13408 r d) 331719 349646 (by decide +kernel)
theorem j13873 (r : Rules) (d : Data r) : r.good 331719 347971 84053 131544 273671 :=
  r.join (j13868 r d) (j13872 r d) 331719 347971 (by decide +kernel)
theorem j13874 (r : Rules) (d : Data r) : r.good 330322 485930 161977 168294 35498 :=
  r.join (g14848_15104_2_2 r d) (g15104_15360_1_2 r d) 330322 485930 (by decide +kernel)
theorem j13875 (r : Rules) (d : Data r) : r.good 330322 467168 155723 168294 70881 :=
  r.join (j13810 r d) (j13874 r d) 330322 467168 (by decide +kernel)
theorem j13876 (r : Rules) (d : Data r) : r.good 174467 342897 168323 174468 35608 :=
  r.join (g15360_15616_1_2 r d) (g15616_15872_1_1 r d) 174467 342897 (by decide +kernel)
theorem j13877 (r : Rules) (d : Data r) : r.good 180511 342897 168323 180512 71320 :=
  r.join (j13876 r d) (j12403 r d) 180511 342897 (by decide +kernel)
theorem j13878 (r : Rules) (d : Data r) : r.good 330322 342897 155723 180512 142201 :=
  r.join (j13875 r d) (j13877 r d) 330322 342897 (by decide +kernel)
theorem j13879 (r : Rules) (d : Data r) : r.good 330322 342897 131561 180512 282531 :=
  r.join (j13747 r d) (j13878 r d) 330322 342897 (by decide +kernel)
theorem j13880 (r : Rules) (d : Data r) : r.good 331719 342897 84053 180512 556202 :=
  r.join (j13873 r d) (j13879 r d) 331719 342897 (by decide +kernel)
theorem j13881 (r : Rules) (d : Data r) : r.good 333507 341806 5261 180512 1008767 :=
  r.join (j13865 r d) (j13880 r d) 333507 341806 (by decide +kernel)
theorem j13882 (r : Rules) (d : Data r) : r.good 326951 640953 320477 326952 37487 :=
  r.join (g27648_27904_1_1 r d) (g27904_28160_1_1 r d) 326951 640953 (by decide +kernel)
theorem j13883 (r : Rules) (d : Data r) : r.good 333427 653965 326983 333428 37544 :=
  r.join (g28160_28416_1_1 r d) (g28416_28672_1_1 r d) 333427 653965 (by decide +kernel)
theorem j13884 (r : Rules) (d : Data r) : r.good 333427 640953 320477 333428 75031 :=
  r.join (j13882 r d) (j13883 r d) 333427 640953 (by decide +kernel)
theorem j13885 (r : Rules) (d : Data r) : r.good 333427 615337 307669 333428 149827 :=
  r.join (j13818 r d) (j13884 r d) 333427 615337 (by decide +kernel)
theorem j13886 (r : Rules) (d : Data r) : r.good 333427 563473 281737 333428 298662 :=
  r.join (j13690 r d) (j13885 r d) 333427 563473 (by decide +kernel)
theorem j13887 (r : Rules) (d : Data r) : r.good 333871 563473 281737 333872 301450 :=
  r.join (j13886 r d) (g28672_28710_1_1 r d) 333871 563473 (by decide +kernel)
theorem j13888 (r : Rules) (d : Data r) : r.good 333871 361065 180533 333872 884867 :=
  r.join (j13683 r d) (j13887 r d) 333871 361065 (by decide +kernel)
theorem j13889 (r : Rules) (d : Data r) : r.good 333871 341806 5261 333872 1893634 :=
  r.join (j13881 r d) (j13888 r d) 333871 341806 (by decide +kernel)
theorem block357 (r : Rules) (d : Data r) : r.cover 333910 341709 :=
  r.finish (j13889 r d) 333910 341709 60 (by decide +kernel)
theorem j13890 (r : Rules) (d : Data r) : r.good 340140 350911 5483 5852 2144 :=
  r.join (g723_746_60_63 r d) (g746_768_58_61 r d) 340140 350911 (by decide +kernel)
theorem j13891 (r : Rules) (d : Data r) : r.good 340140 349764 5381 5852 2937 :=
  r.join (g707_723_62_64 r d) (j13890 r d) 340140 349764 (by decide +kernel)
theorem j13892 (r : Rules) (d : Data r) : r.good 338526 349681 5857 6270 2261 :=
  r.join (g768_784_56_59 r d) (g784_814_54_57 r d) 338526 349681 (by decide +kernel)
theorem j13893 (r : Rules) (d : Data r) : r.good 336679 352133 6521 6872 2134 :=
  r.join (g841_864_50_53 r d) (g864_884_49_52 r d) 336679 352133 (by decide +kernel)
theorem j13894 (r : Rules) (d : Data r) : r.good 337532 351175 6271 6872 3498 :=
  r.join (g814_841_52_55 r d) (j13893 r d) 337532 351175 (by decide +kernel)
theorem j13895 (r : Rules) (d : Data r) : r.good 338526 349681 5857 6872 5759 :=
  r.join (j13892 r d) (j13894 r d) 338526 349681 (by decide +kernel)
theorem j13896 (r : Rules) (d : Data r) : r.good 338729 351032 6883 7482 3073 :=
  r.join (g884_919_47_50 r d) (g919_946_45_48 r d) 338729 351032 (by decide +kernel)
theorem j13897 (r : Rules) (d : Data r) : r.good 334927 350684 7487 8168 3981 :=
  r.join (g946_985_43_46 r d) (g985_1024_41_44 r d) 334927 350684 (by decide +kernel)
theorem j13898 (r : Rules) (d : Data r) : r.good 338729 350684 6883 8168 7054 :=
  r.join (j13896 r d) (j13897 r d) 338729 350684 (by decide +kernel)
theorem j13899 (r : Rules) (d : Data r) : r.good 338729 349681 5857 8168 12813 :=
  r.join (j13895 r d) (j13898 r d) 338729 349681 (by decide +kernel)
theorem j13900 (r : Rules) (d : Data r) : r.good 340140 349681 5381 8168 15750 :=
  r.join (j13891 r d) (j13899 r d) 340140 349681 (by decide +kernel)
theorem j13901 (r : Rules) (d : Data r) : r.good 340743 349639 8171 9174 5859 :=
  r.join (g1024_1088_39_42 r d) (g1088_1136_37_39 r d) 340743 349639 (by decide +kernel)
theorem j13902 (r : Rules) (d : Data r) : r.good 338266 350500 9473 10464 5684 :=
  r.join (g1172_1226_34_36 r d) (g1226_1280_32_35 r d) 338266 350500 (by decide +kernel)
theorem j13903 (r : Rules) (d : Data r) : r.good 340812 350500 9181 10464 7583 :=
  r.join (g1136_1172_36_38 r d) (j13902 r d) 340812 350500 (by decide +kernel)
theorem j13904 (r : Rules) (d : Data r) : r.good 340812 349639 8171 10464 13442 :=
  r.join (j13901 r d) (j13903 r d) 340812 349639 (by decide +kernel)
theorem j13905 (r : Rules) (d : Data r) : r.good 337036 355615 11113 12912 10407 :=
  r.join (g1344_1440_28_31 r d) (g1440_1536_26_29 r d) 337036 355615 (by decide +kernel)
theorem j13906 (r : Rules) (d : Data r) : r.good 337036 355615 10477 12912 13783 :=
  r.join (g1280_1344_30_33 r d) (j13905 r d) 337036 355615 (by decide +kernel)
theorem j13907 (r : Rules) (d : Data r) : r.good 340812 349639 8171 12912 27225 :=
  r.join (j13904 r d) (j13906 r d) 340812 349639 (by decide +kernel)
theorem j13908 (r : Rules) (d : Data r) : r.good 339576 353824 12917 15350 14006 :=
  r.join (g1536_1664_24_27 r d) (g1664_1792_22_24 r d) 339576 353824 (by decide +kernel)
theorem j13909 (r : Rules) (d : Data r) : r.good 339739 353256 12917 17882 28247 :=
  r.join (j13908 r d) (g1792_2048_19_22 r d) 339739 353256 (by decide +kernel)
theorem j13910 (r : Rules) (d : Data r) : r.good 340812 349639 8171 17882 55472 :=
  r.join (j13907 r d) (j13909 r d) 340812 349639 (by decide +kernel)
theorem j13911 (r : Rules) (d : Data r) : r.good 340812 349639 5381 17882 71222 :=
  r.join (j13900 r d) (j13910 r d) 340812 349639 (by decide +kernel)
theorem j13912 (r : Rules) (d : Data r) : r.good 326384 357819 17891 22962 29314 :=
  r.join (g2048_2304_16_19 r d) (g2304_2560_14_17 r d) 326384 357819 (by decide +kernel)
theorem j13913 (r : Rules) (d : Data r) : r.good 338196 358245 22963 28184 29921 :=
  r.join (g2560_2816_13_15 r d) (g2816_3072_12_13 r d) 338196 358245 (by decide +kernel)
theorem j13914 (r : Rules) (d : Data r) : r.good 338196 357819 17891 28184 59235 :=
  r.join (j13912 r d) (j13913 r d) 338196 357819 (by decide +kernel)
theorem j13915 (r : Rules) (d : Data r) : r.good 339559 366612 28201 33488 30538 :=
  r.join (g3072_3328_11_12 r d) (g3328_3584_10_11 r d) 339559 366612 (by decide +kernel)
theorem j13916 (r : Rules) (d : Data r) : r.good 339559 361909 28201 38892 61545 :=
  r.join (j13915 r d) (j13851 r d) 339559 361909 (by decide +kernel)
theorem j13917 (r : Rules) (d : Data r) : r.good 339559 357819 17891 38892 120780 :=
  r.join (j13914 r d) (j13916 r d) 339559 357819 (by decide +kernel)
theorem j13918 (r : Rules) (d : Data r) : r.good 340812 349639 5381 38892 192002 :=
  r.join (j13911 r d) (j13917 r d) 340812 349639 (by decide +kernel)
theorem j13919 (r : Rules) (d : Data r) : r.good 333006 368836 49877 55502 32120 :=
  r.join (g5120_5376_6_7 r d) (g5376_5632_6_6 r d) 333006 368836 (by decide +kernel)
theorem j13920 (r : Rules) (d : Data r) : r.good 304805 388576 55511 60962 32415 :=
  r.join (g5632_5888_5_6 r d) (g5888_6144_5_6 r d) 304805 388576 (by decide +kernel)
theorem j13921 (r : Rules) (d : Data r) : r.good 333006 368836 49877 60962 64535 :=
  r.join (j13919 r d) (j13920 r d) 333006 368836 (by decide +kernel)
theorem j13922 (r : Rules) (d : Data r) : r.good 333006 350126 38903 60962 127746 :=
  r.join (j13857 r d) (j13921 r d) 333006 350126 (by decide +kernel)
theorem j13923 (r : Rules) (d : Data r) : r.good 333985 366005 61001 66798 32692 :=
  r.join (g6144_6400_5_5 r d) (g6400_6656_5_5 r d) 333985 366005 (by decide +kernel)
theorem j13924 (r : Rules) (d : Data r) : r.good 289876 400853 66809 72470 32946 :=
  r.join (g6656_6912_4_5 r d) (g6912_7168_4_5 r d) 289876 400853 (by decide +kernel)
theorem j13925 (r : Rules) (d : Data r) : r.good 333985 366005 61001 72470 65638 :=
  r.join (j13923 r d) (j13924 r d) 333985 366005 (by decide +kernel)
theorem j13926 (r : Rules) (d : Data r) : r.good 336188 391144 78229 84048 33397 :=
  r.join (g7680_7936_4_4 r d) (g7936_8192_4_4 r d) 336188 391144 (by decide +kernel)
theorem j13927 (r : Rules) (d : Data r) : r.good 336188 362404 72481 84048 66576 :=
  r.join (j13732 r d) (j13926 r d) 336188 362404 (by decide +kernel)
theorem j13928 (r : Rules) (d : Data r) : r.good 336188 362404 61001 84048 132214 :=
  r.join (j13925 r d) (j13927 r d) 336188 362404 (by decide +kernel)
theorem j13929 (r : Rules) (d : Data r) : r.good 336188 350126 38903 84048 259960 :=
  r.join (j13922 r d) (j13928 r d) 336188 350126 (by decide +kernel)
theorem j13930 (r : Rules) (d : Data r) : r.good 340812 349639 5381 84048 451962 :=
  r.join (j13918 r d) (j13929 r d) 340812 349639 (by decide +kernel)
theorem j13931 (r : Rules) (d : Data r) : r.good 269727 420264 84053 89910 33603 :=
  r.join (g8192_8448_3_4 r d) (g8448_8704_3_4 r d) 269727 420264 (by decide +kernel)
theorem j13932 (r : Rules) (d : Data r) : r.good 286851 359667 84053 95618 67397 :=
  r.join (j13931 r d) (j13656 r d) 286851 359667 (by decide +kernel)
theorem j13933 (r : Rules) (d : Data r) : r.good 322827 359667 84053 107610 135519 :=
  r.join (j13932 r d) (j13804 r d) 322827 359667 (by decide +kernel)
theorem j13934 (r : Rules) (d : Data r) : r.good 340611 430483 107621 113538 34312 :=
  r.join (g10240_10496_3_3 r d) (g10496_10752_3_3 r d) 340611 430483 (by decide +kernel)
theorem j13935 (r : Rules) (d : Data r) : r.good 340611 349646 107621 119634 68780 :=
  r.join (j13934 r d) (j13870 r d) 340611 349646 (by decide +kernel)
theorem j13936 (r : Rules) (d : Data r) : r.good 340611 349646 107621 131544 138152 :=
  r.join (j13935 r d) (j13408 r d) 340611 349646 (by decide +kernel)
theorem j13937 (r : Rules) (d : Data r) : r.good 340611 349646 84053 131544 273671 :=
  r.join (j13933 r d) (j13936 r d) 340611 349646 (by decide +kernel)
theorem j13938 (r : Rules) (d : Data r) : r.good 336586 485930 161977 168294 35498 :=
  r.join (g14848_15104_2_2 r d) (g15104_15360_2_2 r d) 336586 485930 (by decide +kernel)
theorem j13939 (r : Rules) (d : Data r) : r.good 336586 467168 155723 168294 70881 :=
  r.join (j13810 r d) (j13938 r d) 336586 467168 (by decide +kernel)
theorem j13940 (r : Rules) (d : Data r) : r.good 174467 504968 168323 174468 35608 :=
  r.join (g15360_15616_1_2 r d) (g15616_15872_1_2 r d) 174467 504968 (by decide +kernel)
theorem j13941 (r : Rules) (d : Data r) : r.good 180511 355201 174469 180512 35712 :=
  r.join (g15872_16128_1_2 r d) (g16128_16384_1_1 r d) 180511 355201 (by decide +kernel)
theorem j13942 (r : Rules) (d : Data r) : r.good 180511 355201 168323 180512 71320 :=
  r.join (j13940 r d) (j13941 r d) 180511 355201 (by decide +kernel)
theorem j13943 (r : Rules) (d : Data r) : r.good 336586 355201 155723 180512 142201 :=
  r.join (j13939 r d) (j13942 r d) 336586 355201 (by decide +kernel)
theorem j13944 (r : Rules) (d : Data r) : r.good 336586 355201 131561 180512 282531 :=
  r.join (j13747 r d) (j13943 r d) 336586 355201 (by decide +kernel)
theorem j13945 (r : Rules) (d : Data r) : r.good 340611 349646 84053 180512 556202 :=
  r.join (j13937 r d) (j13944 r d) 340611 349646 (by decide +kernel)
theorem j13946 (r : Rules) (d : Data r) : r.good 340812 349639 5381 180512 1008164 :=
  r.join (j13930 r d) (j13945 r d) 340812 349639 (by decide +kernel)
theorem j13947 (r : Rules) (d : Data r) : r.good 340031 666865 333433 340032 37602 :=
  r.join (g28672_28928_1_1 r d) (g28928_29184_1_1 r d) 340031 666865 (by decide +kernel)
theorem j13948 (r : Rules) (d : Data r) : r.good 341701 666865 333433 341702 47600 :=
  r.join (j13947 r d) (g29184_29320_1_1 r d) 341701 666865 (by decide +kernel)
theorem j13949 (r : Rules) (d : Data r) : r.good 341701 563473 281737 341702 346262 :=
  r.join (j13886 r d) (j13948 r d) 341701 563473 (by decide +kernel)
theorem j13950 (r : Rules) (d : Data r) : r.good 341701 361065 180533 341702 929679 :=
  r.join (j13683 r d) (j13949 r d) 341701 361065 (by decide +kernel)
theorem j13951 (r : Rules) (d : Data r) : r.good 341701 349639 5381 341702 1937843 :=
  r.join (j13946 r d) (j13950 r d) 341701 349639 (by decide +kernel)
theorem block358 (r : Rules) (d : Data r) : r.cover 341710 349509 :=
  r.finish (j13951 r d) 341710 349509 60 (by decide +kernel)
theorem j13952 (r : Rules) (d : Data r) : r.good 345809 357564 5501 5852 2144 :=
  r.join (g724_746_61_64 r d) (g746_768_59_62 r d) 345809 357564 (by decide +kernel)
theorem j13953 (r : Rules) (d : Data r) : r.good 348638 361739 5857 6134 1505 :=
  r.join (g768_784_58_61 r d) (g784_799_56_59 r d) 348638 361739 (by decide +kernel)
theorem j13954 (r : Rules) (d : Data r) : r.good 348638 361739 5857 6270 2261 :=
  r.join (j13953 r d) (g799_814_55_58 r d) 348638 361739 (by decide +kernel)
theorem j13955 (r : Rules) (d : Data r) : r.good 348556 358654 6521 6872 2134 :=
  r.join (g841_864_52_54 r d) (g864_884_50_53 r d) 348556 358654 (by decide +kernel)
theorem j13956 (r : Rules) (d : Data r) : r.good 348556 357446 6271 6872 3498 :=
  r.join (g814_841_53_56 r d) (j13955 r d) 348556 357446 (by decide +kernel)
theorem j13957 (r : Rules) (d : Data r) : r.good 348638 357446 5857 6872 5759 :=
  r.join (j13954 r d) (j13956 r d) 348638 357446 (by decide +kernel)
theorem j13958 (r : Rules) (d : Data r) : r.good 345936 357915 6883 7482 3073 :=
  r.join (g884_919_48_51 r d) (g919_946_46_49 r d) 345936 357915 (by decide +kernel)
theorem j13959 (r : Rules) (d : Data r) : r.good 343014 358477 7487 8168 4033 :=
  r.join (g946_985_44_47 r d) (g985_1024_42_45 r d) 343014 358477 (by decide +kernel)
theorem j13960 (r : Rules) (d : Data r) : r.good 345936 357915 6883 8168 7106 :=
  r.join (j13958 r d) (j13959 r d) 345936 357915 (by decide +kernel)
theorem j13961 (r : Rules) (d : Data r) : r.good 348638 357446 5857 8168 12865 :=
  r.join (j13957 r d) (j13960 r d) 348638 357446 (by decide +kernel)
theorem j13962 (r : Rules) (d : Data r) : r.good 348638 357446 5501 8168 15009 :=
  r.join (j13952 r d) (j13961 r d) 348638 357446 (by decide +kernel)
theorem j13963 (r : Rules) (d : Data r) : r.good 349480 358380 8171 9174 5859 :=
  r.join (g1024_1088_40_43 r d) (g1088_1136_38_40 r d) 349480 358380 (by decide +kernel)
theorem j13964 (r : Rules) (d : Data r) : r.good 345279 358058 9181 10464 7583 :=
  r.join (g1136_1208_35_38 r d) (g1208_1280_33_36 r d) 345279 358058 (by decide +kernel)
theorem j13965 (r : Rules) (d : Data r) : r.good 349480 358058 8171 10464 13442 :=
  r.join (j13963 r d) (j13964 r d) 349480 358058 (by decide +kernel)
theorem j13966 (r : Rules) (d : Data r) : r.good 349073 361229 11113 12912 10407 :=
  r.join (g1344_1440_29_32 r d) (g1440_1536_27_29 r d) 349073 361229 (by decide +kernel)
theorem j13967 (r : Rules) (d : Data r) : r.good 349073 361229 10477 12912 13783 :=
  r.join (g1280_1344_31_34 r d) (j13966 r d) 349073 361229 (by decide +kernel)
theorem j13968 (r : Rules) (d : Data r) : r.good 349480 358058 8171 12912 27225 :=
  r.join (j13965 r d) (j13967 r d) 349480 358058 (by decide +kernel)
theorem j13969 (r : Rules) (d : Data r) : r.good 339576 361675 12917 15350 14006 :=
  r.join (g1536_1664_24_27 r d) (g1664_1792_22_25 r d) 339576 361675 (by decide +kernel)
theorem j13970 (r : Rules) (d : Data r) : r.good 348747 365617 15359 17882 14297 :=
  r.join (g1792_1920_21_23 r d) (g1920_2048_19_21 r d) 348747 365617 (by decide +kernel)
theorem j13971 (r : Rules) (d : Data r) : r.good 348747 361675 12917 17882 28303 :=
  r.join (j13969 r d) (j13970 r d) 348747 361675 (by decide +kernel)
theorem j13972 (r : Rules) (d : Data r) : r.good 349480 358058 8171 17882 55528 :=
  r.join (j13968 r d) (j13971 r d) 349480 358058 (by decide +kernel)
theorem j13973 (r : Rules) (d : Data r) : r.good 349480 357446 5501 17882 70537 :=
  r.join (j13962 r d) (j13972 r d) 349480 357446 (by decide +kernel)
theorem j13974 (r : Rules) (d : Data r) : r.good 346783 357819 17891 22962 29314 :=
  r.join (g2048_2304_17_19 r d) (g2304_2560_15_17 r d) 346783 357819 (by decide +kernel)
theorem j13975 (r : Rules) (d : Data r) : r.good 346783 357819 17891 28184 59235 :=
  r.join (j13974 r d) (j13913 r d) 346783 357819 (by decide +kernel)
theorem j13976 (r : Rules) (d : Data r) : r.good 346783 357819 17891 38892 120780 :=
  r.join (j13975 r d) (j13916 r d) 346783 357819 (by decide +kernel)
theorem j13977 (r : Rules) (d : Data r) : r.good 349480 357446 5501 38892 191317 :=
  r.join (j13973 r d) (j13976 r d) 349480 357446 (by decide +kernel)
theorem j13978 (r : Rules) (d : Data r) : r.good 332936 374588 38903 44274 31421 :=
  r.join (g4096_4352_8_9 r d) (g4352_4608_7_8 r d) 332936 374588 (by decide +kernel)
theorem j13979 (r : Rules) (d : Data r) : r.good 349097 377191 44279 49872 31790 :=
  r.join (g4608_4864_7_8 r d) (g4864_5120_7_7 r d) 349097 377191 (by decide +kernel)
theorem j13980 (r : Rules) (d : Data r) : r.good 349097 374588 38903 49872 63211 :=
  r.join (j13978 r d) (j13979 r d) 349097 374588 (by decide +kernel)
theorem j13981 (r : Rules) (d : Data r) : r.good 348918 388576 55511 60962 32415 :=
  r.join (g5632_5888_6_6 r d) (g5888_6144_5_6 r d) 348918 388576 (by decide +kernel)
theorem j13982 (r : Rules) (d : Data r) : r.good 348918 368836 49877 60962 64535 :=
  r.join (j13919 r d) (j13981 r d) 348918 368836 (by decide +kernel)
theorem j13983 (r : Rules) (d : Data r) : r.good 349097 368836 38903 60962 127746 :=
  r.join (j13980 r d) (j13982 r d) 349097 368836 (by decide +kernel)
theorem j13984 (r : Rules) (d : Data r) : r.good 348685 400853 66809 72470 32946 :=
  r.join (g6656_6912_5_5 r d) (g6912_7168_4_5 r d) 348685 400853 (by decide +kernel)
theorem j13985 (r : Rules) (d : Data r) : r.good 348685 366005 61001 72470 65638 :=
  r.join (j13923 r d) (j13984 r d) 348685 366005 (by decide +kernel)
theorem j13986 (r : Rules) (d : Data r) : r.good 348685 362404 61001 84048 132214 :=
  r.join (j13985 r d) (j13927 r d) 348685 362404 (by decide +kernel)
theorem j13987 (r : Rules) (d : Data r) : r.good 349097 362404 38903 84048 259960 :=
  r.join (j13983 r d) (j13986 r d) 349097 362404 (by decide +kernel)
theorem j13988 (r : Rules) (d : Data r) : r.good 349480 357446 5501 84048 451277 :=
  r.join (j13977 r d) (j13987 r d) 349480 357446 (by decide +kernel)
theorem j13989 (r : Rules) (d : Data r) : r.good 347924 420264 84053 89910 33603 :=
  r.join (g8192_8448_4_4 r d) (g8448_8704_3_4 r d) 347924 420264 (by decide +kernel)
theorem j13990 (r : Rules) (d : Data r) : r.good 347924 359667 84053 95618 67397 :=
  r.join (j13989 r d) (j13656 r d) 347924 359667 (by decide +kernel)
theorem j13991 (r : Rules) (d : Data r) : r.good 347924 359667 84053 107610 135519 :=
  r.join (j13990 r d) (j13804 r d) 347924 359667 (by decide +kernel)
theorem j13992 (r : Rules) (d : Data r) : r.good 239266 454155 113539 119634 34468 :=
  r.join (g10752_11008_2_3 r d) (g11008_11264_2_3 r d) 239266 454155 (by decide +kernel)
theorem j13993 (r : Rules) (d : Data r) : r.good 340611 430483 107621 119634 68780 :=
  r.join (j13934 r d) (j13992 r d) 340611 430483 (by decide +kernel)
theorem j13994 (r : Rules) (d : Data r) : r.good 340611 358958 107621 131544 138152 :=
  r.join (j13993 r d) (j13408 r d) 340611 358958 (by decide +kernel)
theorem j13995 (r : Rules) (d : Data r) : r.good 347924 358958 84053 131544 273671 :=
  r.join (j13991 r d) (j13994 r d) 347924 358958 (by decide +kernel)
theorem j13996 (r : Rules) (d : Data r) : r.good 348934 504968 168323 174468 35608 :=
  r.join (g15360_15616_2_2 r d) (g15616_15872_2_2 r d) 348934 504968 (by decide +kernel)
theorem j13997 (r : Rules) (d : Data r) : r.good 180511 523406 174469 180512 35712 :=
  r.join (g15872_16128_1_2 r d) (g16128_16384_1_2 r d) 180511 523406 (by decide +kernel)
theorem j13998 (r : Rules) (d : Data r) : r.good 348934 504968 168323 180512 71320 :=
  r.join (j13996 r d) (j13997 r d) 348934 504968 (by decide +kernel)
theorem j13999 (r : Rules) (d : Data r) : r.good 348934 467168 155723 180512 142201 :=
  r.join (j13939 r d) (j13998 r d) 348934 467168 (by decide +kernel)
theorem j14000 (r : Rules) (d : Data r) : r.good 348934 394682 131561 180512 282531 :=
  r.join (j13747 r d) (j13999 r d) 348934 394682 (by decide +kernel)
theorem j14001 (r : Rules) (d : Data r) : r.good 348934 358958 84053 180512 556202 :=
  r.join (j13995 r d) (j14000 r d) 348934 358958 (by decide +kernel)
theorem j14002 (r : Rules) (d : Data r) : r.good 349480 357446 5501 180512 1007479 :=
  r.join (j13988 r d) (j14001 r d) 349480 357446 (by decide +kernel)
theorem j14003 (r : Rules) (d : Data r) : r.good 346441 680073 340037 346442 37660 :=
  r.join (g29184_29440_1_1 r d) (g29440_29696_1_1 r d) 346441 680073 (by decide +kernel)
theorem j14004 (r : Rules) (d : Data r) : r.good 346441 666865 333433 346442 75262 :=
  r.join (j13947 r d) (j14003 r d) 346441 666865 (by decide +kernel)
theorem j14005 (r : Rules) (d : Data r) : r.good 349507 666865 333433 349508 93008 :=
  r.join (j14004 r d) (g29696_29937_1_1 r d) 349507 666865 (by decide +kernel)
theorem j14006 (r : Rules) (d : Data r) : r.good 349507 563473 281737 349508 391670 :=
  r.join (j13886 r d) (j14005 r d) 349507 563473 (by decide +kernel)
theorem j14007 (r : Rules) (d : Data r) : r.good 349507 361065 180533 349508 975087 :=
  r.join (j13683 r d) (j14006 r d) 349507 361065 (by decide +kernel)
theorem j14008 (r : Rules) (d : Data r) : r.good 349507 357446 5501 349508 1982566 :=
  r.join (j14002 r d) (j14007 r d) 349507 357446 (by decide +kernel)
theorem block359 (r : Rules) (d : Data r) : r.cover 349510 357309 :=
  r.finish (j14008 r d) 349510 357309 60 (by decide +kernel)
theorem j14009 (r : Rules) (d : Data r) : r.good 355714 367768 5857 6134 1454 :=
  r.join (g768_784_59_62 r d) (g784_799_58_60 r d) 355714 367768 (by decide +kernel)
theorem j14010 (r : Rules) (d : Data r) : r.good 356216 367768 5857 6362 2917 :=
  r.join (j14009 r d) (g799_828_56_59 r d) 356216 367768 (by decide +kernel)
theorem j14011 (r : Rules) (d : Data r) : r.good 356778 369285 6367 6804 2384 :=
  r.join (g828_853_54_57 r d) (g853_875_52_55 r d) 356778 369285 (by decide +kernel)
theorem j14012 (r : Rules) (d : Data r) : r.good 356778 367768 5857 6804 5301 :=
  r.join (j14010 r d) (j14011 r d) 356778 367768 (by decide +kernel)
theorem j14013 (r : Rules) (d : Data r) : r.good 356784 368441 6823 7434 3325 :=
  r.join (g875_913_50_53 r d) (g913_941_48_51 r d) 356784 368441 (by decide +kernel)
theorem j14014 (r : Rules) (d : Data r) : r.good 351181 366297 7759 8168 2125 :=
  r.join (g983_1004_44_47 r d) (g1004_1024_43_45 r d) 351181 366297 (by decide +kernel)
theorem j14015 (r : Rules) (d : Data r) : r.good 356822 366297 7451 8168 4290 :=
  r.join (g941_983_46_49 r d) (j14014 r d) 356822 366297 (by decide +kernel)
theorem j14016 (r : Rules) (d : Data r) : r.good 356822 366297 6823 8168 7615 :=
  r.join (j14013 r d) (j14015 r d) 356822 366297 (by decide +kernel)
theorem j14017 (r : Rules) (d : Data r) : r.good 356822 366297 5857 8168 12916 :=
  r.join (j14012 r d) (j14016 r d) 356822 366297 (by decide +kernel)
theorem j14018 (r : Rules) (d : Data r) : r.good 356911 365494 5623 8168 14464 :=
  r.join (g737_768_61_64 r d) (j14017 r d) 356911 365494 (by decide +kernel)
theorem j14019 (r : Rules) (d : Data r) : r.good 356987 367694 8171 8708 3129 :=
  r.join (g1024_1056_42_44 r d) (g1056_1084_41_43 r d) 356987 367694 (by decide +kernel)
theorem j14020 (r : Rules) (d : Data r) : r.good 356987 365945 8171 9152 5701 :=
  r.join (j14019 r d) (g1084_1133_39_41 r d) 356987 365945 (by decide +kernel)
theorem j14021 (r : Rules) (d : Data r) : r.good 355742 366279 9157 10464 7741 :=
  r.join (g1133_1207_36_39 r d) (g1207_1280_34_37 r d) 355742 366279 (by decide +kernel)
theorem j14022 (r : Rules) (d : Data r) : r.good 356987 365945 8171 10464 13442 :=
  r.join (j14020 r d) (j14021 r d) 356987 365945 (by decide +kernel)
theorem j14023 (r : Rules) (d : Data r) : r.good 349073 366728 11113 12912 10407 :=
  r.join (g1344_1440_29_32 r d) (g1440_1536_27_30 r d) 349073 366728 (by decide +kernel)
theorem j14024 (r : Rules) (d : Data r) : r.good 354976 366694 10477 12912 13783 :=
  r.join (g1280_1344_32_34 r d) (j14023 r d) 354976 366694 (by decide +kernel)
theorem j14025 (r : Rules) (d : Data r) : r.good 356987 365945 8171 12912 27225 :=
  r.join (j14022 r d) (j14024 r d) 356987 365945 (by decide +kernel)
theorem j14026 (r : Rules) (d : Data r) : r.good 353725 367977 12917 15350 14006 :=
  r.join (g1536_1664_25_28 r d) (g1664_1792_23_25 r d) 353725 367977 (by decide +kernel)
theorem j14027 (r : Rules) (d : Data r) : r.good 353725 365617 12917 17882 28303 :=
  r.join (j14026 r d) (j13970 r d) 353725 365617 (by decide +kernel)
theorem j14028 (r : Rules) (d : Data r) : r.good 356987 365617 8171 17882 55528 :=
  r.join (j14025 r d) (j14027 r d) 356987 365617 (by decide +kernel)
theorem j14029 (r : Rules) (d : Data r) : r.good 356987 365494 5623 17882 69992 :=
  r.join (j14018 r d) (j14028 r d) 356987 365494 (by decide +kernel)
theorem j14030 (r : Rules) (d : Data r) : r.good 346783 367325 17891 22962 29257 :=
  r.join (g2048_2304_17_20 r d) (g2304_2560_15_17 r d) 346783 367325 (by decide +kernel)
theorem j14031 (r : Rules) (d : Data r) : r.good 338196 367407 22963 28184 29921 :=
  r.join (g2560_2816_13_15 r d) (g2816_3072_12_14 r d) 338196 367407 (by decide +kernel)
theorem j14032 (r : Rules) (d : Data r) : r.good 346783 367325 17891 28184 59178 :=
  r.join (j14030 r d) (j14031 r d) 346783 367325 (by decide +kernel)
theorem j14033 (r : Rules) (d : Data r) : r.good 350019 368422 33493 38892 31007 :=
  r.join (g3584_3840_9_10 r d) (g3840_4096_9_10 r d) 350019 368422 (by decide +kernel)
theorem j14034 (r : Rules) (d : Data r) : r.good 350019 366612 28201 38892 61545 :=
  r.join (j13915 r d) (j14033 r d) 350019 366612 (by decide +kernel)
theorem j14035 (r : Rules) (d : Data r) : r.good 350019 366612 17891 38892 120723 :=
  r.join (j14032 r d) (j14034 r d) 350019 366612 (by decide +kernel)
theorem j14036 (r : Rules) (d : Data r) : r.good 356987 365494 5623 38892 190715 :=
  r.join (j14029 r d) (j14035 r d) 356987 365494 (by decide +kernel)
theorem j14037 (r : Rules) (d : Data r) : r.good 354184 374588 38903 44274 31421 :=
  r.join (g4096_4352_8_9 r d) (g4352_4608_8_8 r d) 354184 374588 (by decide +kernel)
theorem j14038 (r : Rules) (d : Data r) : r.good 354184 374588 38903 49872 63211 :=
  r.join (j14037 r d) (j13979 r d) 354184 374588 (by decide +kernel)
theorem j14039 (r : Rules) (d : Data r) : r.good 354184 368836 38903 60962 127746 :=
  r.join (j14038 r d) (j13982 r d) 354184 368836 (by decide +kernel)
theorem j14040 (r : Rules) (d : Data r) : r.good 312812 376834 72481 78204 33179 :=
  r.join (g7168_7424_4_5 r d) (g7424_7680_4_4 r d) 312812 376834 (by decide +kernel)
end PiIntegral.Bulk

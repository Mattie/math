module

public import classify.finite.GeneratedJoin0

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j592 (r : Rules) (d : Data r) : r.good 6542 6597 3121 3674 3237 :=
  r.join (g443_461_2_2 r d) (g461_512_1_1 r d) 6542 6597 (by decide +kernel)
theorem j593 (r : Rules) (d : Data r) : r.good 6542 6597 2203 3674 8553 :=
  r.join (j591 r d) (j592 r d) 6542 6597 (by decide +kernel)
theorem j594 (r : Rules) (d : Data r) : r.good 6542 6597 1627 3674 11601 :=
  r.join (j590 r d) (j593 r d) 6542 6597 (by decide +kernel)
theorem j595 (r : Rules) (d : Data r) : r.good 6544 6553 101 3674 19976 :=
  r.join (j586 r d) (j594 r d) 6544 6553 (by decide +kernel)
theorem j596 (r : Rules) (d : Data r) : r.good 6544 6553 101 6530 36252 :=
  r.join (j595 r d) (j538 r d) 6544 6553 (by decide +kernel)
theorem block9 (r : Rules) (d : Data r) : r.cover 6544 6551 :=
  r.finish (j596 r d) 6544 6551 43 (by decide +kernel)
theorem j597 (r : Rules) (d : Data r) : r.good 6477 6603 113 128 27 :=
  r.join (g28_29_57_58 r d) (g29_30_51_51 r d) 6477 6603 (by decide +kernel)
theorem j598 (r : Rules) (d : Data r) : r.good 6550 6603 113 132 55 :=
  r.join (j597 r d) (g30_31_50_50 r d) 6550 6603 (by decide +kernel)
theorem j599 (r : Rules) (d : Data r) : r.good 6550 6564 101 132 134 :=
  r.join (j541 r d) (j598 r d) 6550 6564 (by decide +kernel)
theorem j600 (r : Rules) (d : Data r) : r.good 6493 6643 149 152 56 :=
  r.join (g33_34_43_44 r d) (g34_35_43_43 r d) 6493 6643 (by decide +kernel)
theorem j601 (r : Rules) (d : Data r) : r.good 6533 6575 137 152 112 :=
  r.join (g31_33_47_47 r d) (j600 r d) 6533 6575 (by decide +kernel)
theorem j602 (r : Rules) (d : Data r) : r.good 6533 6575 137 168 199 :=
  r.join (j601 r d) (j545 r d) 6533 6575 (by decide +kernel)
theorem j603 (r : Rules) (d : Data r) : r.good 6541 6561 137 212 377 :=
  r.join (j602 r d) (j551 r d) 6541 6561 (by decide +kernel)
theorem j604 (r : Rules) (d : Data r) : r.good 6541 6561 137 312 789 :=
  r.join (j603 r d) (j560 r d) 6541 6561 (by decide +kernel)
theorem j605 (r : Rules) (d : Data r) : r.good 6550 6561 101 312 923 :=
  r.join (j599 r d) (j604 r d) 6550 6561 (by decide +kernel)
theorem j606 (r : Rules) (d : Data r) : r.good 6550 6561 101 728 3177 :=
  r.join (j605 r d) (j576 r d) 6550 6561 (by decide +kernel)
theorem j607 (r : Rules) (d : Data r) : r.good 6503 7351 919 938 117 :=
  r.join (g155_157_7_7 r d) (g157_158_6_7 r d) 6503 7351 (by decide +kernel)
theorem j608 (r : Rules) (d : Data r) : r.good 6503 6567 821 938 701 :=
  r.join (g140_155_7_7 r d) (j607 r d) 6503 6567 (by decide +kernel)
theorem j609 (r : Rules) (d : Data r) : r.good 6503 6567 733 938 1160 :=
  r.join (j515 r d) (j608 r d) 6503 6567 (by decide +kernel)
theorem j610 (r : Rules) (d : Data r) : r.good 6366 6586 941 1062 756 :=
  r.join (g158_171_6_6 r d) (g171_177_6_6 r d) 6366 6586 (by decide +kernel)
theorem j611 (r : Rules) (d : Data r) : r.good 6546 7636 1091 1094 80 :=
  r.join (g180_181_6_6 r d) (g181_182_5_6 r d) 6546 7636 (by decide +kernel)
theorem j612 (r : Rules) (d : Data r) : r.good 6546 7440 1063 1094 200 :=
  r.join (g177_180_6_6 r d) (j611 r d) 6546 7440 (by decide +kernel)
theorem j613 (r : Rules) (d : Data r) : r.good 6546 6586 941 1094 956 :=
  r.join (j610 r d) (j612 r d) 6546 6586 (by decide +kernel)
theorem j614 (r : Rules) (d : Data r) : r.good 6546 6567 733 1094 2116 :=
  r.join (j609 r d) (j613 r d) 6546 6567 (by decide +kernel)
theorem j615 (r : Rules) (d : Data r) : r.good 6445 6581 1097 1290 1062 :=
  r.join (g182_201_5_5 r d) (g201_208_5_5 r d) 6445 6581 (by decide +kernel)
theorem j616 (r : Rules) (d : Data r) : r.good 6535 7745 1291 1308 206 :=
  r.join (g208_211_5_5 r d) (g211_213_5_5 r d) 6535 7745 (by decide +kernel)
theorem j617 (r : Rules) (d : Data r) : r.good 6535 6594 1291 1622 2018 :=
  r.join (j616 r d) (g213_256_4_4 r d) 6535 6594 (by decide +kernel)
theorem j618 (r : Rules) (d : Data r) : r.good 6535 6581 1097 1622 3080 :=
  r.join (j615 r d) (j617 r d) 6535 6581 (by decide +kernel)
theorem j619 (r : Rules) (d : Data r) : r.good 6546 6567 733 1622 5196 :=
  r.join (j614 r d) (j618 r d) 6546 6567 (by decide +kernel)
theorem j620 (r : Rules) (d : Data r) : r.good 6550 6561 101 1622 8373 :=
  r.join (j606 r d) (j619 r d) 6550 6561 (by decide +kernel)
theorem j621 (r : Rules) (d : Data r) : r.good 6548 6627 1627 2180 3049 :=
  r.join (g256_258_4_4 r d) (j589 r d) 6548 6627 (by decide +kernel)
theorem j622 (r : Rules) (d : Data r) : r.good 6548 6597 1627 3674 11602 :=
  r.join (j621 r d) (j593 r d) 6548 6597 (by decide +kernel)
theorem j623 (r : Rules) (d : Data r) : r.good 6550 6561 101 3674 19975 :=
  r.join (j620 r d) (j622 r d) 6550 6561 (by decide +kernel)
theorem j624 (r : Rules) (d : Data r) : r.good 6551 7353 3677 6552 16377 :=
  r.join (g512_768_1_1 r d) (g768_845_1_1 r d) 6551 7353 (by decide +kernel)
theorem j625 (r : Rules) (d : Data r) : r.good 6551 6561 101 6552 36352 :=
  r.join (j623 r d) (j624 r d) 6551 6561 (by decide +kernel)
theorem block10 (r : Rules) (d : Data r) : r.cover 6552 6559 :=
  r.finish (j625 r d) 6552 6559 43 (by decide +kernel)
theorem j626 (r : Rules) (d : Data r) : r.good 6540 6591 103 110 53 :=
  r.join (g25_26_63_63 r d) (j540 r d) 6540 6591 (by decide +kernel)
theorem j627 (r : Rules) (d : Data r) : r.good 6554 6603 113 128 27 :=
  r.join (g28_29_58_58 r d) (g29_30_51_51 r d) 6554 6603 (by decide +kernel)
theorem j628 (r : Rules) (d : Data r) : r.good 6554 6603 113 132 55 :=
  r.join (j627 r d) (g30_31_50_50 r d) 6554 6603 (by decide +kernel)
theorem j629 (r : Rules) (d : Data r) : r.good 6554 6591 103 132 108 :=
  r.join (j626 r d) (j628 r d) 6554 6591 (by decide +kernel)
theorem j630 (r : Rules) (d : Data r) : r.good 6556 6643 149 152 56 :=
  r.join (g33_34_44_44 r d) (g34_35_43_43 r d) 6556 6643 (by decide +kernel)
theorem j631 (r : Rules) (d : Data r) : r.good 6556 6575 137 152 112 :=
  r.join (g31_33_47_47 r d) (j630 r d) 6556 6575 (by decide +kernel)
theorem j632 (r : Rules) (d : Data r) : r.good 6556 6575 137 168 199 :=
  r.join (j631 r d) (j545 r d) 6556 6575 (by decide +kernel)
theorem j633 (r : Rules) (d : Data r) : r.good 6494 6684 191 194 30 :=
  r.join (g41_42_34_34 r d) (g42_43_33_34 r d) 6494 6684 (by decide +kernel)
theorem j634 (r : Rules) (d : Data r) : r.good 6516 6622 179 194 59 :=
  r.join (g39_41_36_36 r d) (j633 r d) 6516 6622 (by decide +kernel)
theorem j635 (r : Rules) (d : Data r) : r.good 6541 6751 199 212 60 :=
  r.join (g44_45_32_33 r d) (g45_46_31_31 r d) 6541 6751 (by decide +kernel)
theorem j636 (r : Rules) (d : Data r) : r.good 6541 6697 197 212 90 :=
  r.join (g43_44_33_33 r d) (j635 r d) 6541 6697 (by decide +kernel)
theorem j637 (r : Rules) (d : Data r) : r.good 6541 6622 179 212 149 :=
  r.join (j634 r d) (j636 r d) 6541 6622 (by decide +kernel)
theorem j638 (r : Rules) (d : Data r) : r.good 6541 6622 173 212 178 :=
  r.join (g38_39_37_38 r d) (j637 r d) 6541 6622 (by decide +kernel)
theorem j639 (r : Rules) (d : Data r) : r.good 6556 6575 137 212 377 :=
  r.join (j632 r d) (j638 r d) 6556 6575 (by decide +kernel)
theorem j640 (r : Rules) (d : Data r) : r.good 6531 6753 307 314 66 :=
  r.join (g61_63_21_21 r d) (g63_64_20_21 r d) 6531 6753 (by decide +kernel)
theorem j641 (r : Rules) (d : Data r) : r.good 6531 6738 293 314 98 :=
  r.join (g60_61_22_22 r d) (j640 r d) 6531 6738 (by decide +kernel)
theorem j642 (r : Rules) (d : Data r) : r.good 6531 6647 271 314 226 :=
  r.join (j427 r d) (j641 r d) 6531 6647 (by decide +kernel)
theorem j643 (r : Rules) (d : Data r) : r.good 6531 6574 227 314 414 :=
  r.join (j490 r d) (j642 r d) 6531 6574 (by decide +kernel)
theorem j644 (r : Rules) (d : Data r) : r.good 6531 6574 223 314 445 :=
  r.join (g46_47_29_29 r d) (j643 r d) 6531 6574 (by decide +kernel)
theorem j645 (r : Rules) (d : Data r) : r.good 6556 6574 137 314 822 :=
  r.join (j639 r d) (j644 r d) 6556 6574 (by decide +kernel)
theorem j646 (r : Rules) (d : Data r) : r.good 6556 6574 103 314 930 :=
  r.join (j629 r d) (j645 r d) 6556 6574 (by decide +kernel)
theorem j647 (r : Rules) (d : Data r) : r.good 6511 6605 367 384 136 :=
  r.join (g71_74_17_17 r d) (g74_75_17_17 r d) 6511 6605 (by decide +kernel)
theorem j648 (r : Rules) (d : Data r) : r.good 6544 6605 367 410 239 :=
  r.join (j647 r d) (j563 r d) 6544 6605 (by decide +kernel)
theorem j649 (r : Rules) (d : Data r) : r.good 6544 6592 317 410 473 :=
  r.join (j353 r d) (j648 r d) 6544 6592 (by decide +kernel)
theorem j650 (r : Rules) (d : Data r) : r.good 6539 6584 419 504 527 :=
  r.join (j566 r d) (j570 r d) 6539 6584 (by decide +kernel)
theorem j651 (r : Rules) (d : Data r) : r.good 6544 6584 317 504 1000 :=
  r.join (j649 r d) (j650 r d) 6544 6584 (by decide +kernel)
theorem j652 (r : Rules) (d : Data r) : r.good 6347 6683 547 578 218 :=
  r.join (g99_100_11_12 r d) (g100_105_11_11 r d) 6347 6683 (by decide +kernel)
theorem j653 (r : Rules) (d : Data r) : r.good 6492 6616 509 578 362 :=
  r.join (j505 r d) (j652 r d) 6492 6616 (by decide +kernel)
theorem j654 (r : Rules) (d : Data r) : r.good 6543 6588 587 728 858 :=
  r.join (g105_107_11_11 r d) (j573 r d) 6543 6588 (by decide +kernel)
theorem j655 (r : Rules) (d : Data r) : r.good 6543 6588 509 728 1220 :=
  r.join (j653 r d) (j654 r d) 6543 6588 (by decide +kernel)
theorem j656 (r : Rules) (d : Data r) : r.good 6544 6584 317 728 2220 :=
  r.join (j651 r d) (j655 r d) 6544 6584 (by decide +kernel)
theorem j657 (r : Rules) (d : Data r) : r.good 6556 6574 103 728 3150 :=
  r.join (j646 r d) (j656 r d) 6556 6574 (by decide +kernel)
theorem j658 (r : Rules) (d : Data r) : r.good 6488 7082 787 822 192 :=
  r.join (g136_140_8_8 r d) (g140_141_7_8 r d) 6488 7082 (by decide +kernel)
theorem j659 (r : Rules) (d : Data r) : r.good 6488 6596 733 822 497 :=
  r.join (g128_136_8_8 r d) (j658 r d) 6488 6596 (by decide +kernel)
theorem j660 (r : Rules) (d : Data r) : r.good 6559 6583 823 938 663 :=
  r.join (g141_156_7_7 r d) (g156_158_7_7 r d) 6559 6583 (by decide +kernel)
theorem j661 (r : Rules) (d : Data r) : r.good 6559 6583 733 938 1160 :=
  r.join (j659 r d) (j660 r d) 6559 6583 (by decide +kernel)
theorem j662 (r : Rules) (d : Data r) : r.good 6558 6586 941 1094 958 :=
  r.join (g158_171_6_6 r d) (g171_182_6_6 r d) 6558 6586 (by decide +kernel)
theorem j663 (r : Rules) (d : Data r) : r.good 6559 6583 733 1094 2118 :=
  r.join (j661 r d) (j662 r d) 6559 6583 (by decide +kernel)
theorem j664 (r : Rules) (d : Data r) : r.good 6559 6581 733 1622 5198 :=
  r.join (j663 r d) (j618 r d) 6559 6581 (by decide +kernel)
theorem j665 (r : Rules) (d : Data r) : r.good 6559 6574 103 1622 8348 :=
  r.join (j657 r d) (j664 r d) 6559 6574 (by decide +kernel)
theorem j666 (r : Rules) (d : Data r) : r.good 6559 6574 103 3674 19950 :=
  r.join (j665 r d) (j622 r d) 6559 6574 (by decide +kernel)
theorem j667 (r : Rules) (d : Data r) : r.good 6553 7353 3677 6554 16428 :=
  r.join (g512_768_1_1 r d) (g768_846_1_1 r d) 6553 7353 (by decide +kernel)
theorem j668 (r : Rules) (d : Data r) : r.good 6559 6574 103 6554 36378 :=
  r.join (j666 r d) (j667 r d) 6559 6574 (by decide +kernel)
theorem block11 (r : Rules) (d : Data r) : r.cover 6560 6574 :=
  r.finish (j668 r d) 6560 6574 43 (by decide +kernel)
theorem j669 (r : Rules) (d : Data r) : r.good 6550 6680 131 138 56 :=
  r.join (g30_31_50_50 r d) (g31_32_47_48 r d) 6550 6680 (by decide +kernel)
theorem j670 (r : Rules) (d : Data r) : r.good 6554 6603 113 138 83 :=
  r.join (j627 r d) (j669 r d) 6554 6603 (by decide +kernel)
theorem j671 (r : Rules) (d : Data r) : r.good 6554 6591 103 138 136 :=
  r.join (j626 r d) (j670 r d) 6554 6591 (by decide +kernel)
theorem j672 (r : Rules) (d : Data r) : r.good 6556 6671 139 150 56 :=
  r.join (g32_33_47_47 r d) (g33_34_44_44 r d) 6556 6671 (by decide +kernel)
theorem j673 (r : Rules) (d : Data r) : r.good 6493 6593 151 158 57 :=
  r.join (g34_35_43_43 r d) (g35_36_41_41 r d) 6493 6593 (by decide +kernel)
theorem j674 (r : Rules) (d : Data r) : r.good 6556 6593 139 158 113 :=
  r.join (j672 r d) (j673 r d) 6556 6593 (by decide +kernel)
theorem j675 (r : Rules) (d : Data r) : r.good 6574 6679 163 174 87 :=
  r.join (j477 r d) (g38_39_38_38 r d) 6574 6679 (by decide +kernel)
theorem j676 (r : Rules) (d : Data r) : r.good 6574 6593 139 174 200 :=
  r.join (j674 r d) (j675 r d) 6574 6593 (by decide +kernel)
theorem j677 (r : Rules) (d : Data r) : r.good 6567 6684 191 200 91 :=
  r.join (g41_43_34_34 r d) (g43_45_33_33 r d) 6567 6684 (by decide +kernel)
theorem j678 (r : Rules) (d : Data r) : r.good 6567 6622 179 200 120 :=
  r.join (g39_41_36_36 r d) (j677 r d) 6567 6622 (by decide +kernel)
theorem j679 (r : Rules) (d : Data r) : r.good 6467 6689 223 228 62 :=
  r.join (g46_47_29_29 r d) (g47_48_28_29 r d) 6467 6689 (by decide +kernel)
theorem j680 (r : Rules) (d : Data r) : r.good 6541 6689 211 228 92 :=
  r.join (g45_46_31_31 r d) (j679 r d) 6541 6689 (by decide +kernel)
theorem j681 (r : Rules) (d : Data r) : r.good 6567 6622 179 228 212 :=
  r.join (j678 r d) (j680 r d) 6567 6622 (by decide +kernel)
theorem j682 (r : Rules) (d : Data r) : r.good 6574 6593 139 228 412 :=
  r.join (j676 r d) (j681 r d) 6574 6593 (by decide +kernel)
theorem j683 (r : Rules) (d : Data r) : r.good 6524 6640 229 242 93 :=
  r.join (g48_50_28_28 r d) (g50_52_27_27 r d) 6524 6640 (by decide +kernel)
theorem j684 (r : Rules) (d : Data r) : r.good 6575 6681 251 264 64 :=
  r.join (g52_53_26_26 r d) (g53_55_25_25 r d) 6575 6681 (by decide +kernel)
theorem j685 (r : Rules) (d : Data r) : r.good 6575 6640 229 264 157 :=
  r.join (j683 r d) (j684 r d) 6575 6640 (by decide +kernel)
theorem j686 (r : Rules) (d : Data r) : r.good 6509 6647 269 284 160 :=
  r.join (g55_57_24_24 r d) (j426 r d) 6509 6647 (by decide +kernel)
theorem j687 (r : Rules) (d : Data r) : r.good 6573 6753 307 314 66 :=
  r.join (g61_63_21_21 r d) (g63_64_21_21 r d) 6573 6753 (by decide +kernel)
theorem j688 (r : Rules) (d : Data r) : r.good 6573 6738 293 314 98 :=
  r.join (g60_61_22_22 r d) (j687 r d) 6573 6738 (by decide +kernel)
theorem j689 (r : Rules) (d : Data r) : r.good 6573 6647 269 314 258 :=
  r.join (j686 r d) (j688 r d) 6573 6647 (by decide +kernel)
theorem j690 (r : Rules) (d : Data r) : r.good 6575 6640 229 314 415 :=
  r.join (j685 r d) (j689 r d) 6575 6640 (by decide +kernel)
theorem j691 (r : Rules) (d : Data r) : r.good 6575 6593 139 314 827 :=
  r.join (j682 r d) (j690 r d) 6575 6593 (by decide +kernel)
theorem j692 (r : Rules) (d : Data r) : r.good 6575 6591 103 314 963 :=
  r.join (j671 r d) (j691 r d) 6575 6591 (by decide +kernel)
theorem j693 (r : Rules) (d : Data r) : r.good 6495 6927 433 440 70 :=
  r.join (g82_83_15_15 r d) (g83_84_14_15 r d) 6495 6927 (by decide +kernel)
theorem j694 (r : Rules) (d : Data r) : r.good 6495 6703 419 440 174 :=
  r.join (g79_82_15_15 r d) (j693 r d) 6495 6703 (by decide +kernel)
theorem j695 (r : Rules) (d : Data r) : r.good 6539 6644 443 504 354 :=
  r.join (g84_90_14_14 r d) (j569 r d) 6539 6644 (by decide +kernel)
theorem j696 (r : Rules) (d : Data r) : r.good 6539 6644 419 504 528 :=
  r.join (j694 r d) (j695 r d) 6539 6644 (by decide +kernel)
theorem j697 (r : Rules) (d : Data r) : r.good 6544 6592 317 504 1001 :=
  r.join (j649 r d) (j696 r d) 6544 6592 (by decide +kernel)
theorem j698 (r : Rules) (d : Data r) : r.good 6564 6616 509 548 180 :=
  r.join (g95_98_12_12 r d) (g98_100_12_12 r d) 6564 6616 (by decide +kernel)
theorem j699 (r : Rules) (d : Data r) : r.good 6523 6683 557 594 255 :=
  r.join (g100_105_11_11 r d) (g105_107_11_11 r d) 6523 6683 (by decide +kernel)
theorem j700 (r : Rules) (d : Data r) : r.good 6564 6616 509 594 435 :=
  r.join (j698 r d) (j699 r d) 6564 6616 (by decide +kernel)
theorem j701 (r : Rules) (d : Data r) : r.good 6543 6589 601 728 748 :=
  r.join (g108_118_10_10 r d) (j572 r d) 6543 6589 (by decide +kernel)
theorem j702 (r : Rules) (d : Data r) : r.good 6543 6589 599 728 784 :=
  r.join (g107_108_10_11 r d) (j701 r d) 6543 6589 (by decide +kernel)
theorem j703 (r : Rules) (d : Data r) : r.good 6564 6589 509 728 1219 :=
  r.join (j700 r d) (j702 r d) 6564 6589 (by decide +kernel)
theorem j704 (r : Rules) (d : Data r) : r.good 6564 6589 317 728 2220 :=
  r.join (j697 r d) (j703 r d) 6564 6589 (by decide +kernel)
theorem j705 (r : Rules) (d : Data r) : r.good 6575 6589 103 728 3183 :=
  r.join (j692 r d) (j704 r d) 6575 6589 (by decide +kernel)
theorem j706 (r : Rules) (d : Data r) : r.good 6568 7388 821 824 76 :=
  r.join (g140_141_8_8 r d) (g141_142_7_8 r d) 6568 7388 (by decide +kernel)
theorem j707 (r : Rules) (d : Data r) : r.good 6568 7082 787 824 230 :=
  r.join (g136_140_8_8 r d) (j706 r d) 6568 7082 (by decide +kernel)
theorem j708 (r : Rules) (d : Data r) : r.good 6568 6596 733 824 535 :=
  r.join (g128_136_8_8 r d) (j707 r d) 6568 6596 (by decide +kernel)
theorem j709 (r : Rules) (d : Data r) : r.good 6559 7495 937 942 78 :=
  r.join (g157_158_7_7 r d) (g158_159_6_7 r d) 6559 7495 (by decide +kernel)
theorem j710 (r : Rules) (d : Data r) : r.good 6559 6615 827 942 664 :=
  r.join (g142_157_7_7 r d) (j709 r d) 6559 6615 (by decide +kernel)
theorem j711 (r : Rules) (d : Data r) : r.good 6568 6596 733 942 1199 :=
  r.join (j708 r d) (j710 r d) 6568 6596 (by decide +kernel)
theorem j712 (r : Rules) (d : Data r) : r.good 6378 6628 947 1064 757 :=
  r.join (g159_172_6_6 r d) (g172_178_6_6 r d) 6378 6628 (by decide +kernel)
theorem j713 (r : Rules) (d : Data r) : r.good 6558 7650 1093 1098 80 :=
  r.join (g181_182_6_6 r d) (g182_183_5_6 r d) 6558 7650 (by decide +kernel)
theorem j714 (r : Rules) (d : Data r) : r.good 6558 7482 1069 1098 200 :=
  r.join (g178_181_6_6 r d) (j713 r d) 6558 7482 (by decide +kernel)
theorem j715 (r : Rules) (d : Data r) : r.good 6558 6628 947 1098 957 :=
  r.join (j712 r d) (j714 r d) 6558 6628 (by decide +kernel)
theorem j716 (r : Rules) (d : Data r) : r.good 6568 6596 733 1098 2156 :=
  r.join (j711 r d) (j715 r d) 6568 6596 (by decide +kernel)
theorem j717 (r : Rules) (d : Data r) : r.good 6455 6617 1103 1292 1063 :=
  r.join (g183_202_5_5 r d) (g202_209_5_5 r d) 6455 6617 (by decide +kernel)
theorem j718 (r : Rules) (d : Data r) : r.good 6535 7781 1297 1308 165 :=
  r.join (g209_212_5_5 r d) (g212_213_5_5 r d) 6535 7781 (by decide +kernel)
theorem j719 (r : Rules) (d : Data r) : r.good 6535 6594 1297 1622 1977 :=
  r.join (j718 r d) (g213_256_4_4 r d) 6535 6594 (by decide +kernel)
theorem j720 (r : Rules) (d : Data r) : r.good 6535 6594 1103 1622 3040 :=
  r.join (j717 r d) (j719 r d) 6535 6594 (by decide +kernel)
theorem j721 (r : Rules) (d : Data r) : r.good 6568 6594 733 1622 5196 :=
  r.join (j716 r d) (j720 r d) 6568 6594 (by decide +kernel)
theorem j722 (r : Rules) (d : Data r) : r.good 6575 6589 103 1622 8379 :=
  r.join (j705 r d) (j721 r d) 6575 6589 (by decide +kernel)
theorem j723 (r : Rules) (d : Data r) : r.good 6575 6589 103 3674 19981 :=
  r.join (j722 r d) (j622 r d) 6575 6589 (by decide +kernel)
theorem j724 (r : Rules) (d : Data r) : r.good 6571 7353 3677 6572 16580 :=
  r.join (g512_768_1_1 r d) (g768_849_1_1 r d) 6571 7353 (by decide +kernel)
theorem j725 (r : Rules) (d : Data r) : r.good 6575 6589 103 6572 36561 :=
  r.join (j723 r d) (j724 r d) 6575 6589 (by decide +kernel)
theorem block12 (r : Rules) (d : Data r) : r.cover 6575 6589 :=
  r.finish (j725 r d) 6575 6589 43 (by decide +kernel)
theorem j726 (r : Rules) (d : Data r) : r.good 6540 6633 103 110 27 :=
  r.join (g25_26_63_64 r d) (j540 r d) 6540 6633 (by decide +kernel)
theorem j727 (r : Rules) (d : Data r) : r.good 6554 6666 113 128 27 :=
  r.join (g28_29_58_58 r d) (g29_30_51_52 r d) 6554 6666 (by decide +kernel)
theorem j728 (r : Rules) (d : Data r) : r.good 6576 6680 131 138 56 :=
  r.join (g30_31_50_50 r d) (g31_32_48_48 r d) 6576 6680 (by decide +kernel)
theorem j729 (r : Rules) (d : Data r) : r.good 6576 6666 113 138 83 :=
  r.join (j727 r d) (j728 r d) 6576 6666 (by decide +kernel)
theorem j730 (r : Rules) (d : Data r) : r.good 6576 6633 103 138 110 :=
  r.join (j726 r d) (j729 r d) 6576 6633 (by decide +kernel)
theorem j731 (r : Rules) (d : Data r) : r.good 6493 6643 151 158 57 :=
  r.join (g34_35_43_43 r d) (g35_36_41_42 r d) 6493 6643 (by decide +kernel)
theorem j732 (r : Rules) (d : Data r) : r.good 6556 6643 139 158 113 :=
  r.join (j672 r d) (j731 r d) 6556 6643 (by decide +kernel)
theorem j733 (r : Rules) (d : Data r) : r.good 6574 6643 139 174 200 :=
  r.join (j732 r d) (j675 r d) 6574 6643 (by decide +kernel)
theorem j734 (r : Rules) (d : Data r) : r.good 6562 6622 179 194 59 :=
  r.join (g39_41_36_36 r d) (g41_43_34_34 r d) 6562 6622 (by decide +kernel)
theorem j735 (r : Rules) (d : Data r) : r.good 6583 6689 211 228 92 :=
  r.join (g45_46_31_31 r d) (g46_48_29_29 r d) 6583 6689 (by decide +kernel)
theorem j736 (r : Rules) (d : Data r) : r.good 6583 6689 197 228 153 :=
  r.join (g43_45_33_33 r d) (j735 r d) 6583 6689 (by decide +kernel)
theorem j737 (r : Rules) (d : Data r) : r.good 6583 6622 179 228 212 :=
  r.join (j734 r d) (j736 r d) 6583 6622 (by decide +kernel)
theorem j738 (r : Rules) (d : Data r) : r.good 6583 6622 139 228 412 :=
  r.join (j733 r d) (j737 r d) 6583 6622 (by decide +kernel)
theorem j739 (r : Rules) (d : Data r) : r.good 6583 6622 139 314 827 :=
  r.join (j738 r d) (j690 r d) 6583 6622 (by decide +kernel)
theorem j740 (r : Rules) (d : Data r) : r.good 6583 6622 103 314 937 :=
  r.join (j730 r d) (j739 r d) 6583 6622 (by decide +kernel)
theorem j741 (r : Rules) (d : Data r) : r.good 6403 6619 331 348 100 :=
  r.join (g65_67_19_19 r d) (g67_68_18_19 r d) 6403 6619 (by decide +kernel)
theorem j742 (r : Rules) (d : Data r) : r.good 6403 6619 317 348 133 :=
  r.join (g64_65_20_20 r d) (j741 r d) 6403 6619 (by decide +kernel)
theorem j743 (r : Rules) (d : Data r) : r.good 6462 6619 317 360 234 :=
  r.join (j742 r d) (g68_71_18_18 r d) 6462 6619 (by decide +kernel)
theorem j744 (r : Rules) (d : Data r) : r.good 6544 6605 317 410 473 :=
  r.join (j743 r d) (j648 r d) 6544 6605 (by decide +kernel)
theorem j745 (r : Rules) (d : Data r) : r.good 6585 6703 419 440 174 :=
  r.join (g79_82_15_15 r d) (g82_84_15_15 r d) 6585 6703 (by decide +kernel)
theorem j746 (r : Rules) (d : Data r) : r.good 6585 6644 419 504 528 :=
  r.join (j745 r d) (j695 r d) 6585 6644 (by decide +kernel)
theorem j747 (r : Rules) (d : Data r) : r.good 6585 6605 317 504 1001 :=
  r.join (j744 r d) (j746 r d) 6585 6605 (by decide +kernel)
theorem j748 (r : Rules) (d : Data r) : r.good 6564 6683 541 578 254 :=
  r.join (g98_100_12_12 r d) (g100_105_11_11 r d) 6564 6683 (by decide +kernel)
theorem j749 (r : Rules) (d : Data r) : r.good 6564 6616 509 578 362 :=
  r.join (g95_98_12_12 r d) (j748 r d) 6564 6616 (by decide +kernel)
theorem j750 (r : Rules) (d : Data r) : r.good 6590 6609 659 728 376 :=
  r.join (g118_119_10_10 r d) (g119_128_9_9 r d) 6590 6609 (by decide +kernel)
theorem j751 (r : Rules) (d : Data r) : r.good 6590 6609 601 728 747 :=
  r.join (g108_118_10_10 r d) (j750 r d) 6590 6609 (by decide +kernel)
theorem j752 (r : Rules) (d : Data r) : r.good 6590 6609 587 728 857 :=
  r.join (g105_108_11_11 r d) (j751 r d) 6590 6609 (by decide +kernel)
theorem j753 (r : Rules) (d : Data r) : r.good 6590 6609 509 728 1219 :=
  r.join (j749 r d) (j752 r d) 6590 6609 (by decide +kernel)
theorem j754 (r : Rules) (d : Data r) : r.good 6590 6605 317 728 2220 :=
  r.join (j747 r d) (j753 r d) 6590 6605 (by decide +kernel)
theorem j755 (r : Rules) (d : Data r) : r.good 6590 6605 103 728 3157 :=
  r.join (j740 r d) (j754 r d) 6590 6605 (by decide +kernel)
theorem j756 (r : Rules) (d : Data r) : r.good 6584 7172 797 824 192 :=
  r.join (g137_141_8_8 r d) (g141_142_8_8 r d) 6584 7172 (by decide +kernel)
theorem j757 (r : Rules) (d : Data r) : r.good 6584 6650 739 824 498 :=
  r.join (g129_137_8_8 r d) (j756 r d) 6584 6650 (by decide +kernel)
theorem j758 (r : Rules) (d : Data r) : r.good 6584 6650 733 824 536 :=
  r.join (g128_129_8_9 r d) (j757 r d) 6584 6650 (by decide +kernel)
theorem j759 (r : Rules) (d : Data r) : r.good 6587 6615 827 942 664 :=
  r.join (g142_157_7_7 r d) (g157_159_7_7 r d) 6587 6615 (by decide +kernel)
theorem j760 (r : Rules) (d : Data r) : r.good 6587 6615 733 942 1200 :=
  r.join (j758 r d) (j759 r d) 6587 6615 (by decide +kernel)
theorem j761 (r : Rules) (d : Data r) : r.good 6582 6628 947 1098 959 :=
  r.join (g159_172_6_6 r d) (g172_183_6_6 r d) 6582 6628 (by decide +kernel)
theorem j762 (r : Rules) (d : Data r) : r.good 6587 6615 733 1098 2159 :=
  r.join (j760 r d) (j761 r d) 6587 6615 (by decide +kernel)
theorem j763 (r : Rules) (d : Data r) : r.good 6515 7493 1249 1304 412 :=
  r.join (g202_209_5_5 r d) (g209_212_5_5 r d) 6515 7493 (by decide +kernel)
theorem j764 (r : Rules) (d : Data r) : r.good 6515 6617 1103 1304 1187 :=
  r.join (g183_202_5_5 r d) (j763 r d) 6515 6617 (by decide +kernel)
theorem j765 (r : Rules) (d : Data r) : r.good 6535 7841 1307 1320 82 :=
  r.join (g212_213_5_5 r d) (g213_214_4_5 r d) 6535 7841 (by decide +kernel)
theorem j766 (r : Rules) (d : Data r) : r.good 6535 6604 1307 1622 1852 :=
  r.join (j765 r d) (g214_256_4_4 r d) 6535 6604 (by decide +kernel)
theorem j767 (r : Rules) (d : Data r) : r.good 6535 6604 1103 1622 3039 :=
  r.join (j764 r d) (j766 r d) 6535 6604 (by decide +kernel)
theorem j768 (r : Rules) (d : Data r) : r.good 6587 6604 733 1622 5198 :=
  r.join (j762 r d) (j767 r d) 6587 6604 (by decide +kernel)
theorem j769 (r : Rules) (d : Data r) : r.good 6590 6604 103 1622 8355 :=
  r.join (j755 r d) (j768 r d) 6590 6604 (by decide +kernel)
theorem j770 (r : Rules) (d : Data r) : r.good 6542 8726 2909 3272 1947 :=
  r.join (g419_443_2_2 r d) (g443_461_2_2 r d) 6542 8726 (by decide +kernel)
theorem j771 (r : Rules) (d : Data r) : r.good 6542 6608 2203 3272 6154 :=
  r.join (g326_419_2_2 r d) (j770 r d) 6542 6608 (by decide +kernel)
theorem j772 (r : Rules) (d : Data r) : r.good 3301 9896 3299 3302 92 :=
  r.join (g461_462_1_2 r d) (g462_463_1_2 r d) 3301 9896 (by decide +kernel)
theorem j773 (r : Rules) (d : Data r) : r.good 3673 6613 3299 3674 2398 :=
  r.join (j772 r d) (g463_512_1_1 r d) 3673 6613 (by decide +kernel)
theorem j774 (r : Rules) (d : Data r) : r.good 6542 6608 2203 3674 8552 :=
  r.join (j771 r d) (j773 r d) 6542 6608 (by decide +kernel)
theorem j775 (r : Rules) (d : Data r) : r.good 6548 6608 1627 3674 11601 :=
  r.join (j621 r d) (j774 r d) 6548 6608 (by decide +kernel)
theorem j776 (r : Rules) (d : Data r) : r.good 6590 6604 103 3674 19956 :=
  r.join (j769 r d) (j775 r d) 6590 6604 (by decide +kernel)
theorem j777 (r : Rules) (d : Data r) : r.good 6581 7353 3677 6582 16682 :=
  r.join (g512_768_1_1 r d) (g768_851_1_1 r d) 6581 7353 (by decide +kernel)
theorem j778 (r : Rules) (d : Data r) : r.good 6590 6604 103 6582 36638 :=
  r.join (j776 r d) (j777 r d) 6590 6604 (by decide +kernel)
theorem block13 (r : Rules) (d : Data r) : r.cover 6590 6604 :=
  r.finish (j778 r d) 6590 6604 43 (by decide +kernel)
theorem j779 (r : Rules) (d : Data r) : r.good 6592 6633 103 110 27 :=
  r.join (g25_26_64_64 r d) (j540 r d) 6592 6633 (by decide +kernel)
theorem j780 (r : Rules) (d : Data r) : r.good 6604 6666 113 128 27 :=
  r.join (g28_29_58_58 r d) (g29_30_52_52 r d) 6604 6666 (by decide +kernel)
theorem j781 (r : Rules) (d : Data r) : r.good 6604 6666 113 138 83 :=
  r.join (j780 r d) (j728 r d) 6604 6666 (by decide +kernel)
theorem j782 (r : Rules) (d : Data r) : r.good 6604 6633 103 138 110 :=
  r.join (j779 r d) (j781 r d) 6604 6633 (by decide +kernel)
theorem j783 (r : Rules) (d : Data r) : r.good 6594 6643 151 158 57 :=
  r.join (g34_35_43_43 r d) (g35_36_42_42 r d) 6594 6643 (by decide +kernel)
theorem j784 (r : Rules) (d : Data r) : r.good 6594 6643 139 158 113 :=
  r.join (j672 r d) (j783 r d) 6594 6643 (by decide +kernel)
theorem j785 (r : Rules) (d : Data r) : r.good 6594 6643 139 174 200 :=
  r.join (j784 r d) (j675 r d) 6594 6643 (by decide +kernel)
theorem j786 (r : Rules) (d : Data r) : r.good 6594 6622 139 228 412 :=
  r.join (j785 r d) (j737 r d) 6594 6622 (by decide +kernel)
theorem j787 (r : Rules) (d : Data r) : r.good 6594 6622 139 314 827 :=
  r.join (j786 r d) (j690 r d) 6594 6622 (by decide +kernel)
theorem j788 (r : Rules) (d : Data r) : r.good 6604 6622 103 314 937 :=
  r.join (j782 r d) (j787 r d) 6604 6622 (by decide +kernel)
theorem j789 (r : Rules) (d : Data r) : r.good 6340 6656 317 332 66 :=
  r.join (g64_65_20_20 r d) (g65_66_19_20 r d) 6340 6656 (by decide +kernel)
theorem j790 (r : Rules) (d : Data r) : r.good 6593 6656 317 348 133 :=
  r.join (j789 r d) (g66_68_19_19 r d) 6593 6656 (by decide +kernel)
theorem j791 (r : Rules) (d : Data r) : r.good 6462 6630 349 368 135 :=
  r.join (g68_71_18_18 r d) (g71_72_17_18 r d) 6462 6630 (by decide +kernel)
theorem j792 (r : Rules) (d : Data r) : r.good 6593 6630 317 368 268 :=
  r.join (j790 r d) (j791 r d) 6593 6630 (by decide +kernel)
theorem j793 (r : Rules) (d : Data r) : r.good 6511 6713 373 390 102 :=
  r.join (g72_75_17_17 r d) (g75_76_16_17 r d) 6511 6713 (by decide +kernel)
theorem j794 (r : Rules) (d : Data r) : r.good 6544 6713 373 410 171 :=
  r.join (j793 r d) (g76_79_16_16 r d) 6544 6713 (by decide +kernel)
theorem j795 (r : Rules) (d : Data r) : r.good 6593 6630 317 410 439 :=
  r.join (j792 r d) (j794 r d) 6593 6630 (by decide +kernel)
theorem j796 (r : Rules) (d : Data r) : r.good 6585 6644 433 468 282 :=
  r.join (g82_84_15_15 r d) (g84_90_14_14 r d) 6585 6644 (by decide +kernel)
theorem j797 (r : Rules) (d : Data r) : r.good 6585 6644 419 468 386 :=
  r.join (g79_82_15_15 r d) (j796 r d) 6585 6644 (by decide +kernel)
theorem j798 (r : Rules) (d : Data r) : r.good 6539 6985 499 510 106 :=
  r.join (g93_95_13_13 r d) (g95_96_12_13 r d) 6539 6985 (by decide +kernel)
theorem j799 (r : Rules) (d : Data r) : r.good 6539 6705 479 510 177 :=
  r.join (g90_93_13_13 r d) (j798 r d) 6539 6705 (by decide +kernel)
theorem j800 (r : Rules) (d : Data r) : r.good 6585 6644 419 510 563 :=
  r.join (j797 r d) (j799 r d) 6585 6644 (by decide +kernel)
theorem j801 (r : Rules) (d : Data r) : r.good 6593 6630 317 510 1002 :=
  r.join (j795 r d) (j800 r d) 6593 6630 (by decide +kernel)
theorem j802 (r : Rules) (d : Data r) : r.good 6564 6772 521 548 144 :=
  r.join (g96_99_12_12 r d) (g99_100_12_12 r d) 6564 6772 (by decide +kernel)
theorem j803 (r : Rules) (d : Data r) : r.good 6589 7043 587 602 146 :=
  r.join (g105_108_11_11 r d) (g108_109_10_11 r d) 6589 7043 (by decide +kernel)
theorem j804 (r : Rules) (d : Data r) : r.good 6589 6683 557 602 328 :=
  r.join (g100_105_11_11 r d) (j803 r d) 6589 6683 (by decide +kernel)
theorem j805 (r : Rules) (d : Data r) : r.good 6589 6683 521 602 472 :=
  r.join (j802 r d) (j804 r d) 6589 6683 (by decide +kernel)
theorem j806 (r : Rules) (d : Data r) : r.good 6590 6676 607 662 409 :=
  r.join (g109_119_10_10 r d) (g119_120_9_10 r d) 6590 6676 (by decide +kernel)
theorem j807 (r : Rules) (d : Data r) : r.good 6590 6676 521 662 881 :=
  r.join (j805 r d) (j806 r d) 6590 6676 (by decide +kernel)
theorem j808 (r : Rules) (d : Data r) : r.good 6593 6630 317 662 1883 :=
  r.join (j801 r d) (j807 r d) 6593 6630 (by decide +kernel)
theorem j809 (r : Rules) (d : Data r) : r.good 6604 6622 103 662 2820 :=
  r.join (j788 r d) (j808 r d) 6604 6622 (by decide +kernel)
theorem j810 (r : Rules) (d : Data r) : r.good 6568 6650 739 822 460 :=
  r.join (g129_137_8_8 r d) (g137_141_8_8 r d) 6568 6650 (by decide +kernel)
theorem j811 (r : Rules) (d : Data r) : r.good 6597 6650 673 822 800 :=
  r.join (g120_129_9_9 r d) (j810 r d) 6597 6650 (by decide +kernel)
theorem j812 (r : Rules) (d : Data r) : r.good 6584 7406 823 828 76 :=
  r.join (g141_142_8_8 r d) (g142_143_7_8 r d) 6584 7406 (by decide +kernel)
theorem j813 (r : Rules) (d : Data r) : r.good 6587 6631 829 942 626 :=
  r.join (g143_158_7_7 r d) (g158_159_7_7 r d) 6587 6631 (by decide +kernel)
theorem j814 (r : Rules) (d : Data r) : r.good 6587 6631 823 942 702 :=
  r.join (j812 r d) (j813 r d) 6587 6631 (by decide +kernel)
theorem j815 (r : Rules) (d : Data r) : r.good 6597 6631 673 942 1502 :=
  r.join (j811 r d) (j814 r d) 6597 6631 (by decide +kernel)
theorem j816 (r : Rules) (d : Data r) : r.good 6582 7230 1033 1104 482 :=
  r.join (g172_183_6_6 r d) (g183_184_5_6 r d) 6582 7230 (by decide +kernel)
theorem j817 (r : Rules) (d : Data r) : r.good 6582 6628 947 1104 999 :=
  r.join (g159_172_6_6 r d) (j816 r d) 6582 6628 (by decide +kernel)
theorem j818 (r : Rules) (d : Data r) : r.good 6455 6653 1109 1292 1022 :=
  r.join (g184_202_5_5 r d) (g202_209_5_5 r d) 6455 6653 (by decide +kernel)
theorem j819 (r : Rules) (d : Data r) : r.good 6605 6634 1297 1622 1977 :=
  r.join (g209_215_5_5 r d) (g215_256_4_4 r d) 6605 6634 (by decide +kernel)
theorem j820 (r : Rules) (d : Data r) : r.good 6605 6634 1109 1622 2999 :=
  r.join (j818 r d) (j819 r d) 6605 6634 (by decide +kernel)
theorem j821 (r : Rules) (d : Data r) : r.good 6605 6628 947 1622 3998 :=
  r.join (j817 r d) (j820 r d) 6605 6628 (by decide +kernel)
theorem j822 (r : Rules) (d : Data r) : r.good 6605 6628 673 1622 5500 :=
  r.join (j815 r d) (j821 r d) 6605 6628 (by decide +kernel)
theorem j823 (r : Rules) (d : Data r) : r.good 6605 6622 103 1622 8320 :=
  r.join (j809 r d) (j822 r d) 6605 6622 (by decide +kernel)
theorem j824 (r : Rules) (d : Data r) : r.good 6483 6627 1657 2162 2920 :=
  r.join (g258_322_3_3 r d) (g322_325_3_3 r d) 6483 6627 (by decide +kernel)
theorem j825 (r : Rules) (d : Data r) : r.good 6537 8715 2179 2204 88 :=
  r.join (g325_326_3_3 r d) (g326_327_2_3 r d) 6537 8715 (by decide +kernel)
theorem j826 (r : Rules) (d : Data r) : r.good 6537 6627 1657 2204 3008 :=
  r.join (j824 r d) (j825 r d) 6537 6627 (by decide +kernel)
theorem j827 (r : Rules) (d : Data r) : r.good 6548 6627 1627 2204 3093 :=
  r.join (g256_258_4_4 r d) (j826 r d) 6548 6627 (by decide +kernel)
theorem j828 (r : Rules) (d : Data r) : r.good 6542 8750 2917 3272 1901 :=
  r.join (g420_443_2_2 r d) (g443_461_2_2 r d) 6542 8750 (by decide +kernel)
theorem j829 (r : Rules) (d : Data r) : r.good 6542 6620 2207 3272 6110 :=
  r.join (g327_420_2_2 r d) (j828 r d) 6542 6620 (by decide +kernel)
theorem j830 (r : Rules) (d : Data r) : r.good 6602 9896 3299 3308 139 :=
  r.join (g461_463_2_2 r d) (g463_464_1_2 r d) 6602 9896 (by decide +kernel)
theorem j831 (r : Rules) (d : Data r) : r.good 6602 6625 3299 3674 2398 :=
  r.join (j830 r d) (g464_512_1_1 r d) 6602 6625 (by decide +kernel)
theorem j832 (r : Rules) (d : Data r) : r.good 6602 6620 2207 3674 8508 :=
  r.join (j829 r d) (j831 r d) 6602 6620 (by decide +kernel)
theorem j833 (r : Rules) (d : Data r) : r.good 6602 6620 1627 3674 11601 :=
  r.join (j827 r d) (j832 r d) 6602 6620 (by decide +kernel)
theorem j834 (r : Rules) (d : Data r) : r.good 6605 6620 103 3674 19921 :=
  r.join (j823 r d) (j833 r d) 6605 6620 (by decide +kernel)
theorem j835 (r : Rules) (d : Data r) : r.good 6599 7353 3677 6600 16732 :=
  r.join (g512_768_1_1 r d) (g768_852_1_1 r d) 6599 7353 (by decide +kernel)
theorem j836 (r : Rules) (d : Data r) : r.good 6605 6620 103 6600 36653 :=
  r.join (j834 r d) (j835 r d) 6605 6620 (by decide +kernel)
theorem block14 (r : Rules) (d : Data r) : r.cover 6605 6620 :=
  r.finish (j836 r d) 6605 6620 43 (by decide +kernel)
theorem j837 (r : Rules) (d : Data r) : r.good 6540 6648 107 110 27 :=
  r.join (g26_27_61_62 r d) (g27_28_60_60 r d) 6540 6648 (by decide +kernel)
theorem j838 (r : Rules) (d : Data r) : r.good 6592 6648 103 110 27 :=
  r.join (g25_26_64_64 r d) (j837 r d) 6592 6648 (by decide +kernel)
theorem j839 (r : Rules) (d : Data r) : r.good 6604 6648 103 138 110 :=
  r.join (j838 r d) (j781 r d) 6604 6648 (by decide +kernel)
theorem j840 (r : Rules) (d : Data r) : r.good 6574 6746 173 180 29 :=
  r.join (g38_39_38_38 r d) (g39_40_36_37 r d) 6574 6746 (by decide +kernel)
theorem j841 (r : Rules) (d : Data r) : r.good 6574 6679 163 180 87 :=
  r.join (j477 r d) (j840 r d) 6574 6679 (by decide +kernel)
theorem j842 (r : Rules) (d : Data r) : r.good 6594 6643 139 180 200 :=
  r.join (j784 r d) (j841 r d) 6594 6643 (by decide +kernel)
theorem j843 (r : Rules) (d : Data r) : r.good 6562 6684 181 194 59 :=
  r.join (g40_41_36_36 r d) (g41_43_34_34 r d) 6562 6684 (by decide +kernel)
theorem j844 (r : Rules) (d : Data r) : r.good 6583 6684 181 228 212 :=
  r.join (j843 r d) (j736 r d) 6583 6684 (by decide +kernel)
theorem j845 (r : Rules) (d : Data r) : r.good 6594 6643 139 228 412 :=
  r.join (j842 r d) (j844 r d) 6594 6643 (by decide +kernel)
theorem j846 (r : Rules) (d : Data r) : r.good 6594 6640 139 314 827 :=
  r.join (j845 r d) (j690 r d) 6594 6640 (by decide +kernel)
theorem j847 (r : Rules) (d : Data r) : r.good 6604 6640 103 314 937 :=
  r.join (j839 r d) (j846 r d) 6604 6640 (by decide +kernel)
theorem j848 (r : Rules) (d : Data r) : r.good 6620 6656 317 348 133 :=
  r.join (g64_66_20_20 r d) (g66_68_19_19 r d) 6620 6656 (by decide +kernel)
theorem j849 (r : Rules) (d : Data r) : r.good 6606 6706 349 368 134 :=
  r.join (g68_69_18_19 r d) (g69_72_18_18 r d) 6606 6706 (by decide +kernel)
theorem j850 (r : Rules) (d : Data r) : r.good 6620 6656 317 368 267 :=
  r.join (j848 r d) (j849 r d) 6620 6656 (by decide +kernel)
theorem j851 (r : Rules) (d : Data r) : r.good 6613 6713 373 390 102 :=
  r.join (g72_75_17_17 r d) (g75_76_17_17 r d) 6613 6713 (by decide +kernel)
theorem j852 (r : Rules) (d : Data r) : r.good 6613 6713 373 410 171 :=
  r.join (j851 r d) (g76_79_16_16 r d) 6613 6713 (by decide +kernel)
theorem j853 (r : Rules) (d : Data r) : r.good 6620 6656 317 410 438 :=
  r.join (j850 r d) (j852 r d) 6620 6656 (by decide +kernel)
theorem j854 (r : Rules) (d : Data r) : r.good 6617 6644 443 510 391 :=
  r.join (g84_90_14_14 r d) (g90_96_13_13 r d) 6617 6644 (by decide +kernel)
theorem j855 (r : Rules) (d : Data r) : r.good 6617 6644 419 510 565 :=
  r.join (j745 r d) (j854 r d) 6617 6644 (by decide +kernel)
theorem j856 (r : Rules) (d : Data r) : r.good 6620 6644 317 510 1003 :=
  r.join (j853 r d) (j855 r d) 6620 6644 (by decide +kernel)
theorem j857 (r : Rules) (d : Data r) : r.good 6611 7043 587 602 146 :=
  r.join (g105_108_11_11 r d) (g108_109_11_11 r d) 6611 7043 (by decide +kernel)
theorem j858 (r : Rules) (d : Data r) : r.good 6611 6683 557 602 328 :=
  r.join (g100_105_11_11 r d) (j857 r d) 6611 6683 (by decide +kernel)
theorem j859 (r : Rules) (d : Data r) : r.good 6611 6683 521 602 472 :=
  r.join (j802 r d) (j858 r d) 6611 6683 (by decide +kernel)
theorem j860 (r : Rules) (d : Data r) : r.good 6610 6676 607 662 409 :=
  r.join (g109_119_10_10 r d) (g119_120_10_10 r d) 6610 6676 (by decide +kernel)
theorem j861 (r : Rules) (d : Data r) : r.good 6611 6676 521 662 881 :=
  r.join (j859 r d) (j860 r d) 6611 6676 (by decide +kernel)
theorem j862 (r : Rules) (d : Data r) : r.good 6620 6644 317 662 1884 :=
  r.join (j856 r d) (j861 r d) 6620 6644 (by decide +kernel)
theorem j863 (r : Rules) (d : Data r) : r.good 6620 6640 103 662 2821 :=
  r.join (j847 r d) (j862 r d) 6620 6640 (by decide +kernel)
theorem j864 (r : Rules) (d : Data r) : r.good 6616 7406 823 830 115 :=
  r.join (g141_143_8_8 r d) (g143_144_7_8 r d) 6616 7406 (by decide +kernel)
theorem j865 (r : Rules) (d : Data r) : r.good 6587 6711 839 942 587 :=
  r.join (g144_158_7_7 r d) (g158_159_7_7 r d) 6587 6711 (by decide +kernel)
theorem j866 (r : Rules) (d : Data r) : r.good 6616 6711 823 942 702 :=
  r.join (j864 r d) (j865 r d) 6616 6711 (by decide +kernel)
theorem j867 (r : Rules) (d : Data r) : r.good 6616 6650 673 942 1502 :=
  r.join (j811 r d) (j866 r d) 6616 6650 (by decide +kernel)
theorem j868 (r : Rules) (d : Data r) : r.good 6618 6670 947 1104 999 :=
  r.join (g159_160_6_7 r d) (g160_184_6_6 r d) 6618 6670 (by decide +kernel)
theorem j869 (r : Rules) (d : Data r) : r.good 6605 7781 1297 1328 289 :=
  r.join (g209_215_5_5 r d) (g215_216_4_5 r d) 6605 7781 (by decide +kernel)
theorem j870 (r : Rules) (d : Data r) : r.good 6605 6804 1297 1622 1976 :=
  r.join (j869 r d) (g216_256_4_4 r d) 6605 6804 (by decide +kernel)
theorem j871 (r : Rules) (d : Data r) : r.good 6605 6653 1109 1622 2998 :=
  r.join (j818 r d) (j870 r d) 6605 6653 (by decide +kernel)
theorem j872 (r : Rules) (d : Data r) : r.good 6618 6653 947 1622 3997 :=
  r.join (j868 r d) (j871 r d) 6618 6653 (by decide +kernel)
theorem j873 (r : Rules) (d : Data r) : r.good 6618 6650 673 1622 5499 :=
  r.join (j867 r d) (j872 r d) 6618 6650 (by decide +kernel)
theorem j874 (r : Rules) (d : Data r) : r.good 6620 6640 103 1622 8320 :=
  r.join (j863 r d) (j873 r d) 6620 6640 (by decide +kernel)
theorem j875 (r : Rules) (d : Data r) : r.good 6548 8134 1627 1658 127 :=
  r.join (g256_258_4_4 r d) (g258_259_3_4 r d) 6548 8134 (by decide +kernel)
theorem j876 (r : Rules) (d : Data r) : r.good 6621 8611 2153 2208 220 :=
  r.join (g323_326_3_3 r d) (g326_328_3_3 r d) 6621 8611 (by decide +kernel)
theorem j877 (r : Rules) (d : Data r) : r.good 6621 6651 1663 2208 3009 :=
  r.join (g259_323_3_3 r d) (j876 r d) 6621 6651 (by decide +kernel)
theorem j878 (r : Rules) (d : Data r) : r.good 6621 6651 1627 2208 3136 :=
  r.join (j875 r d) (j877 r d) 6621 6651 (by decide +kernel)
theorem j879 (r : Rules) (d : Data r) : r.good 6542 6638 2213 3272 6065 :=
  r.join (g328_420_2_2 r d) (j828 r d) 6542 6638 (by decide +kernel)
theorem j880 (r : Rules) (d : Data r) : r.good 6614 9896 3299 3308 139 :=
  r.join (g461_463_2_2 r d) (g463_464_2_2 r d) 6614 9896 (by decide +kernel)
theorem j881 (r : Rules) (d : Data r) : r.good 6614 9896 3299 3314 185 :=
  r.join (j880 r d) (g464_465_1_2 r d) 6614 9896 (by decide +kernel)
theorem j882 (r : Rules) (d : Data r) : r.good 6614 6637 3299 3674 2397 :=
  r.join (j881 r d) (g465_512_1_1 r d) 6614 6637 (by decide +kernel)
theorem j883 (r : Rules) (d : Data r) : r.good 6614 6637 2213 3674 8462 :=
  r.join (j879 r d) (j882 r d) 6614 6637 (by decide +kernel)
theorem j884 (r : Rules) (d : Data r) : r.good 6621 6637 1627 3674 11598 :=
  r.join (j878 r d) (j883 r d) 6621 6637 (by decide +kernel)
theorem j885 (r : Rules) (d : Data r) : r.good 6621 6637 103 3674 19918 :=
  r.join (j874 r d) (j884 r d) 6621 6637 (by decide +kernel)
theorem j886 (r : Rules) (d : Data r) : r.good 6619 7353 3677 6620 16834 :=
  r.join (g512_768_1_1 r d) (g768_854_1_1 r d) 6619 7353 (by decide +kernel)
theorem j887 (r : Rules) (d : Data r) : r.good 6621 6637 103 6620 36752 :=
  r.join (j885 r d) (j886 r d) 6621 6637 (by decide +kernel)
theorem block15 (r : Rules) (d : Data r) : r.cover 6621 6635 :=
  r.finish (j887 r d) 6621 6635 43 (by decide +kernel)
theorem j888 (r : Rules) (d : Data r) : r.good 6634 6648 107 110 27 :=
  r.join (g26_27_62_62 r d) (g27_28_60_60 r d) 6634 6648 (by decide +kernel)
theorem j889 (r : Rules) (d : Data r) : r.good 6634 6648 103 110 27 :=
  r.join (g25_26_64_64 r d) (j888 r d) 6634 6648 (by decide +kernel)
theorem j890 (r : Rules) (d : Data r) : r.good 6634 6648 103 138 110 :=
  r.join (j889 r d) (j781 r d) 6634 6648 (by decide +kernel)
theorem j891 (r : Rules) (d : Data r) : r.good 6623 6746 173 180 29 :=
  r.join (g38_39_38_38 r d) (g39_40_37_37 r d) 6623 6746 (by decide +kernel)
theorem j892 (r : Rules) (d : Data r) : r.good 6623 6679 163 180 87 :=
  r.join (j477 r d) (j891 r d) 6623 6679 (by decide +kernel)
theorem j893 (r : Rules) (d : Data r) : r.good 6623 6643 139 180 200 :=
  r.join (j784 r d) (j892 r d) 6623 6643 (by decide +kernel)
theorem j894 (r : Rules) (d : Data r) : r.good 6623 6643 139 228 412 :=
  r.join (j893 r d) (j844 r d) 6623 6643 (by decide +kernel)
theorem j895 (r : Rules) (d : Data r) : r.good 6524 6756 229 234 62 :=
  r.join (g48_49_28_29 r d) (g49_50_28_28 r d) 6524 6756 (by decide +kernel)
theorem j896 (r : Rules) (d : Data r) : r.good 6524 6691 229 242 93 :=
  r.join (j895 r d) (g50_52_27_27 r d) 6524 6691 (by decide +kernel)
theorem j897 (r : Rules) (d : Data r) : r.good 6575 6681 229 264 157 :=
  r.join (j896 r d) (j684 r d) 6575 6681 (by decide +kernel)
theorem j898 (r : Rules) (d : Data r) : r.good 6575 6647 229 314 415 :=
  r.join (j897 r d) (j689 r d) 6575 6647 (by decide +kernel)
theorem j899 (r : Rules) (d : Data r) : r.good 6623 6643 139 314 827 :=
  r.join (j894 r d) (j898 r d) 6623 6643 (by decide +kernel)
theorem j900 (r : Rules) (d : Data r) : r.good 6634 6643 103 314 937 :=
  r.join (j890 r d) (j899 r d) 6634 6643 (by decide +kernel)
theorem j901 (r : Rules) (d : Data r) : r.good 6631 6706 337 368 202 :=
  r.join (g66_69_19_19 r d) (g69_72_18_18 r d) 6631 6706 (by decide +kernel)
theorem j902 (r : Rules) (d : Data r) : r.good 6631 6656 317 368 268 :=
  r.join (g64_66_20_20 r d) (j901 r d) 6631 6656 (by decide +kernel)
theorem j903 (r : Rules) (d : Data r) : r.good 6631 6656 317 410 439 :=
  r.join (j902 r d) (j852 r d) 6631 6656 (by decide +kernel)
theorem j904 (r : Rules) (d : Data r) : r.good 6631 6644 317 510 1004 :=
  r.join (j903 r d) (j855 r d) 6631 6644 (by decide +kernel)
theorem j905 (r : Rules) (d : Data r) : r.good 6631 6644 317 662 1885 :=
  r.join (j904 r d) (j861 r d) 6631 6644 (by decide +kernel)
theorem j906 (r : Rules) (d : Data r) : r.good 6634 6643 103 662 2822 :=
  r.join (j900 r d) (j905 r d) 6634 6643 (by decide +kernel)
theorem j907 (r : Rules) (d : Data r) : r.good 6597 6650 673 788 646 :=
  r.join (g120_129_9_9 r d) (g129_137_8_8 r d) 6597 6650 (by decide +kernel)
theorem j908 (r : Rules) (d : Data r) : r.good 6632 7406 823 830 115 :=
  r.join (g141_143_8_8 r d) (g143_144_8_8 r d) 6632 7406 (by decide +kernel)
theorem j909 (r : Rules) (d : Data r) : r.good 6632 7172 797 830 269 :=
  r.join (g137_141_8_8 r d) (j908 r d) 6632 7172 (by decide +kernel)
theorem j910 (r : Rules) (d : Data r) : r.good 6632 6650 673 830 915 :=
  r.join (j907 r d) (j909 r d) 6632 6650 (by decide +kernel)
theorem j911 (r : Rules) (d : Data r) : r.good 6629 6711 839 948 627 :=
  r.join (g144_158_7_7 r d) (g158_160_7_7 r d) 6629 6711 (by decide +kernel)
theorem j912 (r : Rules) (d : Data r) : r.good 6629 6670 839 1104 1587 :=
  r.join (j911 r d) (g160_184_6_6 r d) 6629 6670 (by decide +kernel)
theorem j913 (r : Rules) (d : Data r) : r.good 6635 6804 1249 1622 2265 :=
  r.join (g202_216_5_5 r d) (g216_256_4_4 r d) 6635 6804 (by decide +kernel)
theorem j914 (r : Rules) (d : Data r) : r.good 6635 6653 1109 1622 2999 :=
  r.join (g184_202_5_5 r d) (j913 r d) 6635 6653 (by decide +kernel)
theorem j915 (r : Rules) (d : Data r) : r.good 6635 6653 839 1622 4586 :=
  r.join (j912 r d) (j914 r d) 6635 6653 (by decide +kernel)
theorem j916 (r : Rules) (d : Data r) : r.good 6635 6650 673 1622 5501 :=
  r.join (j910 r d) (j915 r d) 6635 6650 (by decide +kernel)
theorem j917 (r : Rules) (d : Data r) : r.good 6635 6643 103 1622 8323 :=
  r.join (j906 r d) (j916 r d) 6635 6643 (by decide +kernel)
theorem j918 (r : Rules) (d : Data r) : r.good 6628 8134 1627 1658 127 :=
  r.join (g256_258_4_4 r d) (g258_259_4_4 r d) 6628 8134 (by decide +kernel)
theorem j919 (r : Rules) (d : Data r) : r.good 6537 6651 1663 2180 2921 :=
  r.join (g259_323_3_3 r d) (g323_326_3_3 r d) 6537 6651 (by decide +kernel)
theorem j920 (r : Rules) (d : Data r) : r.good 6621 8811 2203 2214 132 :=
  r.join (g326_328_3_3 r d) (g328_329_2_3 r d) 6621 8811 (by decide +kernel)
theorem j921 (r : Rules) (d : Data r) : r.good 6621 6651 1663 2214 3053 :=
  r.join (j919 r d) (j920 r d) 6621 6651 (by decide +kernel)
theorem j922 (r : Rules) (d : Data r) : r.good 6628 6651 1627 2214 3180 :=
  r.join (j918 r d) (j921 r d) 6628 6651 (by decide +kernel)
theorem j923 (r : Rules) (d : Data r) : r.good 6542 8780 2927 3272 1855 :=
  r.join (g421_444_2_2 r d) (g444_461_2_2 r d) 6542 8780 (by decide +kernel)
theorem j924 (r : Rules) (d : Data r) : r.good 6542 6662 2221 3272 6021 :=
  r.join (g329_421_2_2 r d) (j923 r d) 6542 6662 (by decide +kernel)
theorem j925 (r : Rules) (d : Data r) : r.good 6626 9896 3299 3320 233 :=
  r.join (g461_465_2_2 r d) (g465_466_1_2 r d) 6626 9896 (by decide +kernel)
theorem j926 (r : Rules) (d : Data r) : r.good 6626 6645 3299 3674 2399 :=
  r.join (j925 r d) (g466_512_1_1 r d) 6626 6645 (by decide +kernel)
theorem j927 (r : Rules) (d : Data r) : r.good 6626 6645 2221 3674 8420 :=
  r.join (j924 r d) (j926 r d) 6626 6645 (by decide +kernel)
theorem j928 (r : Rules) (d : Data r) : r.good 6628 6645 1627 3674 11600 :=
  r.join (j922 r d) (j927 r d) 6628 6645 (by decide +kernel)
theorem j929 (r : Rules) (d : Data r) : r.good 6635 6643 103 3674 19923 :=
  r.join (j917 r d) (j928 r d) 6635 6643 (by decide +kernel)
theorem j930 (r : Rules) (d : Data r) : r.good 6635 6643 103 6620 36757 :=
  r.join (j929 r d) (j886 r d) 6635 6643 (by decide +kernel)
theorem block16 (r : Rules) (d : Data r) : r.cover 6636 6643 :=
  r.finish (j930 r d) 6636 6643 43 (by decide +kernel)
theorem j931 (r : Rules) (d : Data r) : r.good 6634 6740 107 110 27 :=
  r.join (g26_27_62_62 r d) (g27_28_60_61 r d) 6634 6740 (by decide +kernel)
theorem j932 (r : Rules) (d : Data r) : r.good 6634 6694 103 110 27 :=
  r.join (g25_26_64_64 r d) (j931 r d) 6634 6694 (by decide +kernel)
theorem j933 (r : Rules) (d : Data r) : r.good 6634 6666 103 138 110 :=
  r.join (j932 r d) (j781 r d) 6634 6666 (by decide +kernel)
theorem j934 (r : Rules) (d : Data r) : r.good 6644 6704 149 158 86 :=
  r.join (g33_35_44_44 r d) (g35_36_42_42 r d) 6644 6704 (by decide +kernel)
theorem j935 (r : Rules) (d : Data r) : r.good 6644 6671 139 158 114 :=
  r.join (g32_33_47_47 r d) (j934 r d) 6644 6671 (by decide +kernel)
theorem j936 (r : Rules) (d : Data r) : r.good 6644 6671 139 180 201 :=
  r.join (j935 r d) (j892 r d) 6644 6671 (by decide +kernel)
theorem j937 (r : Rules) (d : Data r) : r.good 6644 6671 139 228 413 :=
  r.join (j936 r d) (j844 r d) 6644 6671 (by decide +kernel)
theorem j938 (r : Rules) (d : Data r) : r.good 6641 6756 229 234 62 :=
  r.join (g48_49_29_29 r d) (g49_50_28_28 r d) 6641 6756 (by decide +kernel)
theorem j939 (r : Rules) (d : Data r) : r.good 6641 6691 229 242 93 :=
  r.join (j938 r d) (g50_52_27_27 r d) 6641 6691 (by decide +kernel)
theorem j940 (r : Rules) (d : Data r) : r.good 6641 6681 229 264 157 :=
  r.join (j939 r d) (j684 r d) 6641 6681 (by decide +kernel)
theorem j941 (r : Rules) (d : Data r) : r.good 6509 6743 277 284 97 :=
  r.join (g57_58_23_24 r d) (g58_60_23_23 r d) 6509 6743 (by decide +kernel)
theorem j942 (r : Rules) (d : Data r) : r.good 6509 6724 269 284 161 :=
  r.join (g55_57_24_24 r d) (j941 r d) 6509 6724 (by decide +kernel)
theorem j943 (r : Rules) (d : Data r) : r.good 6573 6724 269 314 259 :=
  r.join (j942 r d) (j688 r d) 6573 6724 (by decide +kernel)
theorem j944 (r : Rules) (d : Data r) : r.good 6641 6681 229 314 416 :=
  r.join (j940 r d) (j943 r d) 6641 6681 (by decide +kernel)
theorem j945 (r : Rules) (d : Data r) : r.good 6644 6671 139 314 829 :=
  r.join (j937 r d) (j944 r d) 6644 6671 (by decide +kernel)
theorem j946 (r : Rules) (d : Data r) : r.good 6644 6666 103 314 939 :=
  r.join (j933 r d) (j945 r d) 6644 6666 (by decide +kernel)
theorem j947 (r : Rules) (d : Data r) : r.good 6585 6927 433 444 105 :=
  r.join (g82_84_15_15 r d) (g84_85_14_15 r d) 6585 6927 (by decide +kernel)
theorem j948 (r : Rules) (d : Data r) : r.good 6585 6703 419 444 209 :=
  r.join (g79_82_15_15 r d) (j947 r d) 6585 6703 (by decide +kernel)
theorem j949 (r : Rules) (d : Data r) : r.good 6617 6705 463 510 249 :=
  r.join (g88_90_14_14 r d) (g90_96_13_13 r d) 6617 6705 (by decide +kernel)
theorem j950 (r : Rules) (d : Data r) : r.good 6617 6705 449 510 354 :=
  r.join (g85_88_14_14 r d) (j949 r d) 6617 6705 (by decide +kernel)
theorem j951 (r : Rules) (d : Data r) : r.good 6617 6703 419 510 563 :=
  r.join (j948 r d) (j950 r d) 6617 6703 (by decide +kernel)
theorem j952 (r : Rules) (d : Data r) : r.good 6631 6656 317 510 1002 :=
  r.join (j903 r d) (j951 r d) 6631 6656 (by decide +kernel)
theorem j953 (r : Rules) (d : Data r) : r.good 6631 6656 317 662 1883 :=
  r.join (j952 r d) (j861 r d) 6631 6656 (by decide +kernel)
theorem j954 (r : Rules) (d : Data r) : r.good 6644 6656 103 662 2822 :=
  r.join (j946 r d) (j953 r d) 6644 6656 (by decide +kernel)
theorem j955 (r : Rules) (d : Data r) : r.good 6644 6650 103 1622 8323 :=
  r.join (j954 r d) (j916 r d) 6644 6650 (by decide +kernel)
theorem j956 (r : Rules) (d : Data r) : r.good 6639 6651 1663 2214 3055 :=
  r.join (g259_323_3_3 r d) (g323_329_3_3 r d) 6639 6651 (by decide +kernel)
theorem j957 (r : Rules) (d : Data r) : r.good 6639 6651 1627 2214 3182 :=
  r.join (j918 r d) (j956 r d) 6639 6651 (by decide +kernel)
theorem j958 (r : Rules) (d : Data r) : r.good 6638 9956 3319 3324 92 :=
  r.join (g465_466_2_2 r d) (g466_467_1_2 r d) 6638 9956 (by decide +kernel)
theorem j959 (r : Rules) (d : Data r) : r.good 6638 9896 3299 3324 279 :=
  r.join (g461_465_2_2 r d) (j958 r d) 6638 9896 (by decide +kernel)
theorem j960 (r : Rules) (d : Data r) : r.good 6638 6657 3299 3674 2398 :=
  r.join (j959 r d) (g467_512_1_1 r d) 6638 6657 (by decide +kernel)
theorem j961 (r : Rules) (d : Data r) : r.good 6638 6657 2221 3674 8419 :=
  r.join (j924 r d) (j960 r d) 6638 6657 (by decide +kernel)
theorem j962 (r : Rules) (d : Data r) : r.good 6639 6651 1627 3674 11601 :=
  r.join (j957 r d) (j961 r d) 6639 6651 (by decide +kernel)
theorem j963 (r : Rules) (d : Data r) : r.good 6644 6650 103 3674 19924 :=
  r.join (j955 r d) (j962 r d) 6644 6650 (by decide +kernel)
theorem j964 (r : Rules) (d : Data r) : r.good 6637 7353 3677 6638 16885 :=
  r.join (g512_768_1_1 r d) (g768_855_1_1 r d) 6637 7353 (by decide +kernel)
theorem j965 (r : Rules) (d : Data r) : r.good 6644 6650 103 6638 36809 :=
  r.join (j963 r d) (j964 r d) 6644 6650 (by decide +kernel)
theorem block17 (r : Rules) (d : Data r) : r.cover 6644 6650 :=
  r.finish (j965 r d) 6644 6650 43 (by decide +kernel)
theorem j966 (r : Rules) (d : Data r) : r.good 6649 6740 107 110 27 :=
  r.join (g26_27_62_62 r d) (g27_28_61_61 r d) 6649 6740 (by decide +kernel)
theorem j967 (r : Rules) (d : Data r) : r.good 6649 6694 103 110 27 :=
  r.join (g25_26_64_64 r d) (j966 r d) 6649 6694 (by decide +kernel)
theorem j968 (r : Rules) (d : Data r) : r.good 6649 6666 103 138 110 :=
  r.join (j967 r d) (j781 r d) 6649 6666 (by decide +kernel)
theorem j969 (r : Rules) (d : Data r) : r.good 6648 6743 277 284 97 :=
  r.join (g57_58_24_24 r d) (g58_60_23_23 r d) 6648 6743 (by decide +kernel)
theorem j970 (r : Rules) (d : Data r) : r.good 6648 6724 269 284 161 :=
  r.join (g55_57_24_24 r d) (j969 r d) 6648 6724 (by decide +kernel)
theorem j971 (r : Rules) (d : Data r) : r.good 6648 6724 269 314 259 :=
  r.join (j970 r d) (j688 r d) 6648 6724 (by decide +kernel)
theorem j972 (r : Rules) (d : Data r) : r.good 6648 6681 229 314 416 :=
  r.join (j940 r d) (j971 r d) 6648 6681 (by decide +kernel)
theorem j973 (r : Rules) (d : Data r) : r.good 6648 6671 139 314 829 :=
  r.join (j937 r d) (j972 r d) 6648 6671 (by decide +kernel)
theorem j974 (r : Rules) (d : Data r) : r.good 6649 6666 103 314 939 :=
  r.join (j968 r d) (j973 r d) 6649 6666 (by decide +kernel)
theorem j975 (r : Rules) (d : Data r) : r.good 6645 6703 419 462 315 :=
  r.join (g79_85_15_15 r d) (g85_88_14_14 r d) 6645 6703 (by decide +kernel)
theorem j976 (r : Rules) (d : Data r) : r.good 6645 6703 419 510 564 :=
  r.join (j975 r d) (j949 r d) 6645 6703 (by decide +kernel)
theorem j977 (r : Rules) (d : Data r) : r.good 6645 6656 317 510 1003 :=
  r.join (j903 r d) (j976 r d) 6645 6656 (by decide +kernel)
theorem j978 (r : Rules) (d : Data r) : r.good 6645 6656 317 662 1884 :=
  r.join (j977 r d) (j861 r d) 6645 6656 (by decide +kernel)
theorem j979 (r : Rules) (d : Data r) : r.good 6649 6656 103 662 2823 :=
  r.join (j974 r d) (j978 r d) 6649 6656 (by decide +kernel)
theorem j980 (r : Rules) (d : Data r) : r.good 6651 6729 673 740 378 :=
  r.join (g120_129_9_9 r d) (g129_130_9_9 r d) 6651 6729 (by decide +kernel)
theorem j981 (r : Rules) (d : Data r) : r.good 6632 7280 809 830 231 :=
  r.join (g138_142_8_8 r d) (g142_144_8_8 r d) 6632 7280 (by decide +kernel)
theorem j982 (r : Rules) (d : Data r) : r.good 6632 6686 743 830 537 :=
  r.join (g130_138_8_8 r d) (j981 r d) 6632 6686 (by decide +kernel)
theorem j983 (r : Rules) (d : Data r) : r.good 6651 6686 673 830 915 :=
  r.join (j980 r d) (j982 r d) 6651 6686 (by decide +kernel)
theorem j984 (r : Rules) (d : Data r) : r.good 6651 6653 673 1622 5501 :=
  r.join (j983 r d) (j915 r d) 6651 6653 (by decide +kernel)
theorem j985 (r : Rules) (d : Data r) : r.good 6651 6653 103 1622 8324 :=
  r.join (j979 r d) (j984 r d) 6651 6653 (by decide +kernel)
theorem j986 (r : Rules) (d : Data r) : r.good 6628 8284 1657 1664 84 :=
  r.join (g258_259_4_4 r d) (g259_260_3_4 r d) 6628 8284 (by decide +kernel)
theorem j987 (r : Rules) (d : Data r) : r.good 6628 8134 1627 1664 169 :=
  r.join (g256_258_4_4 r d) (j986 r d) 6628 8134 (by decide +kernel)
theorem j988 (r : Rules) (d : Data r) : r.good 6639 6667 1667 2214 3012 :=
  r.join (g260_323_3_3 r d) (g323_329_3_3 r d) 6639 6667 (by decide +kernel)
theorem j989 (r : Rules) (d : Data r) : r.good 6639 6667 1627 2214 3181 :=
  r.join (j987 r d) (j988 r d) 6639 6667 (by decide +kernel)
theorem j990 (r : Rules) (d : Data r) : r.good 6646 6657 2927 3674 4255 :=
  r.join (g421_467_2_2 r d) (g467_512_1_1 r d) 6646 6657 (by decide +kernel)
theorem j991 (r : Rules) (d : Data r) : r.good 6646 6657 2221 3674 8421 :=
  r.join (g329_421_2_2 r d) (j990 r d) 6646 6657 (by decide +kernel)
theorem j992 (r : Rules) (d : Data r) : r.good 6646 6657 1627 3674 11602 :=
  r.join (j989 r d) (j991 r d) 6646 6657 (by decide +kernel)
theorem j993 (r : Rules) (d : Data r) : r.good 6651 6653 103 3674 19926 :=
  r.join (j985 r d) (j992 r d) 6651 6653 (by decide +kernel)
theorem j994 (r : Rules) (d : Data r) : r.good 6651 6653 103 6638 36811 :=
  r.join (j993 r d) (j964 r d) 6651 6653 (by decide +kernel)
theorem block18 (r : Rules) (d : Data r) : r.cover 6651 6652 :=
  r.finish (j994 r d) 6651 6652 43 (by decide +kernel)
theorem j995 (r : Rules) (d : Data r) : r.good 6651 6686 739 798 344 :=
  r.join (g129_130_9_9 r d) (g130_138_8_8 r d) 6651 6686 (by decide +kernel)
theorem j996 (r : Rules) (d : Data r) : r.good 6651 6686 673 798 684 :=
  r.join (g120_129_9_9 r d) (j995 r d) 6651 6686 (by decide +kernel)
theorem j997 (r : Rules) (d : Data r) : r.good 6632 6711 809 938 779 :=
  r.join (j981 r d) (g144_158_7_7 r d) 6632 6711 (by decide +kernel)
theorem j998 (r : Rules) (d : Data r) : r.good 6651 6686 673 938 1463 :=
  r.join (j996 r d) (j997 r d) 6651 6686 (by decide +kernel)
theorem j999 (r : Rules) (d : Data r) : r.good 6618 6670 953 1110 1000 :=
  r.join (g160_184_6_6 r d) (g184_185_5_6 r d) 6618 6670 (by decide +kernel)
theorem j1000 (r : Rules) (d : Data r) : r.good 6629 6670 941 1110 1079 :=
  r.join (g158_160_7_7 r d) (j999 r d) 6629 6670 (by decide +kernel)
theorem j1001 (r : Rules) (d : Data r) : r.good 6485 6701 1117 1298 1024 :=
  r.join (g185_203_5_5 r d) (g203_210_5_5 r d) 6485 6701 (by decide +kernel)
theorem j1002 (r : Rules) (d : Data r) : r.good 6635 6804 1301 1622 1935 :=
  r.join (g210_216_5_5 r d) (g216_256_4_4 r d) 6635 6804 (by decide +kernel)
theorem j1003 (r : Rules) (d : Data r) : r.good 6635 6701 1117 1622 2959 :=
  r.join (j1001 r d) (j1002 r d) 6635 6701 (by decide +kernel)
theorem j1004 (r : Rules) (d : Data r) : r.good 6635 6670 941 1622 4038 :=
  r.join (j1000 r d) (j1003 r d) 6635 6670 (by decide +kernel)
theorem j1005 (r : Rules) (d : Data r) : r.good 6651 6670 673 1622 5501 :=
  r.join (j998 r d) (j1004 r d) 6651 6670 (by decide +kernel)
theorem j1006 (r : Rules) (d : Data r) : r.good 6651 6656 103 1622 8324 :=
  r.join (j979 r d) (j1005 r d) 6651 6656 (by decide +kernel)
theorem j1007 (r : Rules) (d : Data r) : r.good 6652 6667 1627 2214 3182 :=
  r.join (g256_260_4_4 r d) (j988 r d) 6652 6667 (by decide +kernel)
theorem j1008 (r : Rules) (d : Data r) : r.good 6652 6657 1627 3674 11603 :=
  r.join (j1007 r d) (j991 r d) 6652 6657 (by decide +kernel)
theorem j1009 (r : Rules) (d : Data r) : r.good 6652 6656 103 3674 19927 :=
  r.join (j1006 r d) (j1008 r d) 6652 6656 (by decide +kernel)
theorem j1010 (r : Rules) (d : Data r) : r.good 6653 7353 3677 6654 16936 :=
  r.join (g512_768_1_1 r d) (g768_856_1_1 r d) 6653 7353 (by decide +kernel)
theorem j1011 (r : Rules) (d : Data r) : r.good 6653 6656 103 6654 36863 :=
  r.join (j1009 r d) (j1010 r d) 6653 6656 (by decide +kernel)
theorem block19 (r : Rules) (d : Data r) : r.cover 6653 6654 :=
  r.finish (j1011 r d) 6653 6654 43 (by decide +kernel)
theorem j1012 (r : Rules) (d : Data r) : r.good 6620 6950 317 332 66 :=
  r.join (g64_65_20_21 r d) (g65_66_20_20 r d) 6620 6950 (by decide +kernel)
theorem j1013 (r : Rules) (d : Data r) : r.good 6631 6706 317 368 268 :=
  r.join (j1012 r d) (j901 r d) 6631 6706 (by decide +kernel)
theorem j1014 (r : Rules) (d : Data r) : r.good 6631 6706 317 410 439 :=
  r.join (j1013 r d) (j852 r d) 6631 6706 (by decide +kernel)
theorem j1015 (r : Rules) (d : Data r) : r.good 6645 6703 317 510 1003 :=
  r.join (j1014 r d) (j976 r d) 6645 6703 (by decide +kernel)
theorem j1016 (r : Rules) (d : Data r) : r.good 6645 6676 317 662 1884 :=
  r.join (j1015 r d) (j861 r d) 6645 6676 (by decide +kernel)
theorem j1017 (r : Rules) (d : Data r) : r.good 6649 6666 103 662 2823 :=
  r.join (j974 r d) (j1016 r d) 6649 6666 (by decide +kernel)
theorem j1018 (r : Rules) (d : Data r) : r.good 6654 6670 953 1110 1000 :=
  r.join (g160_184_6_6 r d) (g184_185_6_6 r d) 6654 6670 (by decide +kernel)
theorem j1019 (r : Rules) (d : Data r) : r.good 6654 6670 941 1110 1079 :=
  r.join (g158_160_7_7 r d) (j1018 r d) 6654 6670 (by decide +kernel)
theorem j1020 (r : Rules) (d : Data r) : r.good 6654 6670 941 1622 4038 :=
  r.join (j1019 r d) (j1003 r d) 6654 6670 (by decide +kernel)
theorem j1021 (r : Rules) (d : Data r) : r.good 6654 6670 673 1622 5501 :=
  r.join (j998 r d) (j1020 r d) 6654 6670 (by decide +kernel)
theorem j1022 (r : Rules) (d : Data r) : r.good 6654 6666 103 1622 8324 :=
  r.join (j1017 r d) (j1021 r d) 6654 6666 (by decide +kernel)
theorem j1023 (r : Rules) (d : Data r) : r.good 6646 6662 2221 3324 6302 :=
  r.join (g329_421_2_2 r d) (g421_467_2_2 r d) 6646 6662 (by decide +kernel)
theorem j1024 (r : Rules) (d : Data r) : r.good 3673 6661 3329 3674 2118 :=
  r.join (g467_468_1_2 r d) (g468_512_1_1 r d) 3673 6661 (by decide +kernel)
theorem j1025 (r : Rules) (d : Data r) : r.good 6646 6661 2221 3674 8420 :=
  r.join (j1023 r d) (j1024 r d) 6646 6661 (by decide +kernel)
theorem j1026 (r : Rules) (d : Data r) : r.good 6652 6661 1627 3674 11602 :=
  r.join (j1007 r d) (j1025 r d) 6652 6661 (by decide +kernel)
theorem j1027 (r : Rules) (d : Data r) : r.good 6654 6661 103 3674 19926 :=
  r.join (j1022 r d) (j1026 r d) 6654 6661 (by decide +kernel)
theorem j1028 (r : Rules) (d : Data r) : r.good 6654 6661 103 6654 36862 :=
  r.join (j1027 r d) (j1010 r d) 6654 6661 (by decide +kernel)
theorem block20 (r : Rules) (d : Data r) : r.cover 6655 6658 :=
  r.finish (j1028 r d) 6655 6658 43 (by decide +kernel)
theorem j1029 (r : Rules) (d : Data r) : r.good 6648 6724 269 278 96 :=
  r.join (g55_57_24_24 r d) (g57_58_24_24 r d) 6648 6724 (by decide +kernel)
theorem j1030 (r : Rules) (d : Data r) : r.good 6509 6738 281 294 97 :=
  r.join (g58_60_23_23 r d) (g60_61_22_22 r d) 6509 6738 (by decide +kernel)
theorem j1031 (r : Rules) (d : Data r) : r.good 6648 6724 269 294 193 :=
  r.join (j1029 r d) (j1030 r d) 6648 6724 (by decide +kernel)
theorem j1032 (r : Rules) (d : Data r) : r.good 6648 6681 229 294 350 :=
  r.join (j940 r d) (j1031 r d) 6648 6681 (by decide +kernel)
theorem j1033 (r : Rules) (d : Data r) : r.good 6648 6671 139 294 763 :=
  r.join (j937 r d) (j1032 r d) 6648 6671 (by decide +kernel)
theorem j1034 (r : Rules) (d : Data r) : r.good 6649 6666 103 294 873 :=
  r.join (j968 r d) (j1033 r d) 6649 6666 (by decide +kernel)
theorem j1035 (r : Rules) (d : Data r) : r.good 6657 6753 307 332 132 :=
  r.join (g61_65_21_21 r d) (g65_66_20_20 r d) 6657 6753 (by decide +kernel)
theorem j1036 (r : Rules) (d : Data r) : r.good 6657 6706 307 368 334 :=
  r.join (j1035 r d) (j901 r d) 6657 6706 (by decide +kernel)
theorem j1037 (r : Rules) (d : Data r) : r.good 6645 6703 373 462 486 :=
  r.join (j852 r d) (j975 r d) 6645 6703 (by decide +kernel)
theorem j1038 (r : Rules) (d : Data r) : r.good 6657 6703 307 462 820 :=
  r.join (j1036 r d) (j1037 r d) 6657 6703 (by decide +kernel)
theorem j1039 (r : Rules) (d : Data r) : r.good 6617 6676 463 662 1130 :=
  r.join (j949 r d) (j861 r d) 6617 6676 (by decide +kernel)
theorem j1040 (r : Rules) (d : Data r) : r.good 6657 6676 307 662 1950 :=
  r.join (j1038 r d) (j1039 r d) 6657 6676 (by decide +kernel)
theorem j1041 (r : Rules) (d : Data r) : r.good 6657 6666 103 662 2823 :=
  r.join (j1034 r d) (j1040 r d) 6657 6666 (by decide +kernel)
theorem j1042 (r : Rules) (d : Data r) : r.good 6657 6666 103 1622 8324 :=
  r.join (j1041 r d) (j1021 r d) 6657 6666 (by decide +kernel)
theorem j1043 (r : Rules) (d : Data r) : r.good 6639 8611 2153 2222 310 :=
  r.join (g323_329_3_3 r d) (g329_330_2_3 r d) 6639 8611 (by decide +kernel)
theorem j1044 (r : Rules) (d : Data r) : r.good 6639 6667 1667 2222 3056 :=
  r.join (g260_323_3_3 r d) (j1043 r d) 6639 6667 (by decide +kernel)
theorem j1045 (r : Rules) (d : Data r) : r.good 6652 6667 1627 2222 3226 :=
  r.join (g256_260_4_4 r d) (j1044 r d) 6652 6667 (by decide +kernel)
theorem j1046 (r : Rules) (d : Data r) : r.good 6646 6710 2237 3324 6258 :=
  r.join (g330_421_2_2 r d) (g421_467_2_2 r d) 6646 6710 (by decide +kernel)
theorem j1047 (r : Rules) (d : Data r) : r.good 6658 9986 3329 3332 92 :=
  r.join (g467_468_2_2 r d) (g468_469_1_2 r d) 6658 9986 (by decide +kernel)
theorem j1048 (r : Rules) (d : Data r) : r.good 6658 6685 3329 3674 2117 :=
  r.join (j1047 r d) (g469_512_1_1 r d) 6658 6685 (by decide +kernel)
theorem j1049 (r : Rules) (d : Data r) : r.good 6658 6685 2237 3674 8375 :=
  r.join (j1046 r d) (j1048 r d) 6658 6685 (by decide +kernel)
theorem j1050 (r : Rules) (d : Data r) : r.good 6658 6667 1627 3674 11601 :=
  r.join (j1045 r d) (j1049 r d) 6658 6667 (by decide +kernel)
theorem j1051 (r : Rules) (d : Data r) : r.good 6658 6666 103 3674 19925 :=
  r.join (j1042 r d) (j1050 r d) 6658 6666 (by decide +kernel)
theorem j1052 (r : Rules) (d : Data r) : r.good 6659 7353 3677 6660 16986 :=
  r.join (g512_768_1_1 r d) (g768_857_1_1 r d) 6659 7353 (by decide +kernel)
theorem j1053 (r : Rules) (d : Data r) : r.good 6659 6666 103 6660 36911 :=
  r.join (j1051 r d) (j1052 r d) 6659 6666 (by decide +kernel)
theorem block21 (r : Rules) (d : Data r) : r.cover 6659 6665 :=
  r.finish (j1053 r d) 6659 6665 43 (by decide +kernel)
theorem j1054 (r : Rules) (d : Data r) : r.good 6604 6730 113 128 27 :=
  r.join (g28_29_58_59 r d) (g29_30_52_52 r d) 6604 6730 (by decide +kernel)
theorem j1055 (r : Rules) (d : Data r) : r.good 6604 6680 113 138 83 :=
  r.join (j1054 r d) (j728 r d) 6604 6680 (by decide +kernel)
theorem j1056 (r : Rules) (d : Data r) : r.good 6649 6680 103 138 110 :=
  r.join (j967 r d) (j1055 r d) 6649 6680 (by decide +kernel)
theorem j1057 (r : Rules) (d : Data r) : r.good 6644 6704 139 158 114 :=
  r.join (g32_33_47_48 r d) (j934 r d) 6644 6704 (by decide +kernel)
theorem j1058 (r : Rules) (d : Data r) : r.good 6644 6679 139 180 201 :=
  r.join (j1057 r d) (j892 r d) 6644 6679 (by decide +kernel)
theorem j1059 (r : Rules) (d : Data r) : r.good 6644 6679 139 228 413 :=
  r.join (j1058 r d) (j844 r d) 6644 6679 (by decide +kernel)
theorem j1060 (r : Rules) (d : Data r) : r.good 6648 6679 139 294 763 :=
  r.join (j1059 r d) (j1032 r d) 6648 6679 (by decide +kernel)
theorem j1061 (r : Rules) (d : Data r) : r.good 6649 6679 103 294 873 :=
  r.join (j1056 r d) (j1060 r d) 6649 6679 (by decide +kernel)
theorem j1062 (r : Rules) (d : Data r) : r.good 6657 6676 103 662 2823 :=
  r.join (j1061 r d) (j1040 r d) 6657 6676 (by decide +kernel)
theorem j1063 (r : Rules) (d : Data r) : r.good 6654 6768 953 1110 1000 :=
  r.join (g160_161_6_7 r d) (g161_185_6_6 r d) 6654 6768 (by decide +kernel)
theorem j1064 (r : Rules) (d : Data r) : r.good 6654 6768 941 1110 1079 :=
  r.join (g158_160_7_7 r d) (j1063 r d) 6654 6768 (by decide +kernel)
theorem j1065 (r : Rules) (d : Data r) : r.good 6654 6701 941 1622 4038 :=
  r.join (j1064 r d) (j1003 r d) 6654 6701 (by decide +kernel)
theorem j1066 (r : Rules) (d : Data r) : r.good 6654 6686 673 1622 5501 :=
  r.join (j998 r d) (j1065 r d) 6654 6686 (by decide +kernel)
theorem j1067 (r : Rules) (d : Data r) : r.good 6657 6676 103 1622 8324 :=
  r.join (j1062 r d) (j1066 r d) 6657 6676 (by decide +kernel)
theorem j1068 (r : Rules) (d : Data r) : r.good 6652 8134 1627 1668 212 :=
  r.join (g256_260_4_4 r d) (g260_261_3_4 r d) 6652 8134 (by decide +kernel)
theorem j1069 (r : Rules) (d : Data r) : r.good 6663 6675 1669 2222 3014 :=
  r.join (g261_324_3_3 r d) (g324_330_3_3 r d) 6663 6675 (by decide +kernel)
theorem j1070 (r : Rules) (d : Data r) : r.good 6663 6675 1627 2222 3226 :=
  r.join (j1068 r d) (j1069 r d) 6663 6675 (by decide +kernel)
theorem j1071 (r : Rules) (d : Data r) : r.good 6662 6685 3329 3674 2118 :=
  r.join (g467_469_2_2 r d) (g469_512_1_1 r d) 6662 6685 (by decide +kernel)
theorem j1072 (r : Rules) (d : Data r) : r.good 6662 6685 2237 3674 8376 :=
  r.join (j1046 r d) (j1071 r d) 6662 6685 (by decide +kernel)
theorem j1073 (r : Rules) (d : Data r) : r.good 6663 6675 1627 3674 11602 :=
  r.join (j1070 r d) (j1072 r d) 6663 6675 (by decide +kernel)
theorem j1074 (r : Rules) (d : Data r) : r.good 6663 6675 103 3674 19926 :=
  r.join (j1067 r d) (j1073 r d) 6663 6675 (by decide +kernel)
theorem j1075 (r : Rules) (d : Data r) : r.good 6661 7353 3677 6662 17037 :=
  r.join (g512_768_1_1 r d) (g768_858_1_1 r d) 6661 7353 (by decide +kernel)
theorem j1076 (r : Rules) (d : Data r) : r.good 6663 6675 103 6662 36963 :=
  r.join (j1074 r d) (j1075 r d) 6663 6675 (by decide +kernel)
theorem block22 (r : Rules) (d : Data r) : r.cover 6666 6673 :=
  r.finish (j1076 r d) 6666 6673 43 (by decide +kernel)
theorem j1077 (r : Rules) (d : Data r) : r.good 6667 6730 113 128 54 :=
  r.join (g28_29_59_59 r d) (g29_30_52_52 r d) 6667 6730 (by decide +kernel)
theorem j1078 (r : Rules) (d : Data r) : r.good 6667 6730 113 132 82 :=
  r.join (j1077 r d) (g30_31_50_51 r d) 6667 6730 (by decide +kernel)
theorem j1079 (r : Rules) (d : Data r) : r.good 6667 6694 103 132 109 :=
  r.join (j967 r d) (j1078 r d) 6667 6694 (by decide +kernel)
theorem j1080 (r : Rules) (d : Data r) : r.good 6672 6704 137 152 113 :=
  r.join (g31_33_48_48 r d) (g33_35_44_44 r d) 6672 6704 (by decide +kernel)
theorem j1081 (r : Rules) (d : Data r) : r.good 6520 6682 163 168 58 :=
  r.join (g36_37_40_40 r d) (g37_38_39_40 r d) 6520 6682 (by decide +kernel)
theorem j1082 (r : Rules) (d : Data r) : r.good 6594 6682 157 168 87 :=
  r.join (g35_36_42_42 r d) (j1081 r d) 6594 6682 (by decide +kernel)
theorem j1083 (r : Rules) (d : Data r) : r.good 6672 6682 137 168 200 :=
  r.join (j1080 r d) (j1082 r d) 6672 6682 (by decide +kernel)
theorem j1084 (r : Rules) (d : Data r) : r.good 6567 6684 181 200 120 :=
  r.join (j843 r d) (g43_45_33_33 r d) 6567 6684 (by decide +kernel)
theorem j1085 (r : Rules) (d : Data r) : r.good 6623 6684 173 200 149 :=
  r.join (j891 r d) (j1084 r d) 6623 6684 (by decide +kernel)
theorem j1086 (r : Rules) (d : Data r) : r.good 6672 6682 137 200 349 :=
  r.join (j1083 r d) (j1085 r d) 6672 6682 (by decide +kernel)
theorem j1087 (r : Rules) (d : Data r) : r.good 6648 6681 211 294 442 :=
  r.join (j735 r d) (j1032 r d) 6648 6681 (by decide +kernel)
theorem j1088 (r : Rules) (d : Data r) : r.good 6672 6681 137 294 791 :=
  r.join (j1086 r d) (j1087 r d) 6672 6681 (by decide +kernel)
theorem j1089 (r : Rules) (d : Data r) : r.good 6672 6681 103 294 900 :=
  r.join (j1079 r d) (j1088 r d) 6672 6681 (by decide +kernel)
theorem j1090 (r : Rules) (d : Data r) : r.good 6589 6683 557 600 292 :=
  r.join (g100_105_11_11 r d) (g105_108_11_11 r d) 6589 6683 (by decide +kernel)
theorem j1091 (r : Rules) (d : Data r) : r.good 6611 7211 601 608 72 :=
  r.join (g108_109_11_11 r d) (g109_110_10_11 r d) 6611 7211 (by decide +kernel)
theorem j1092 (r : Rules) (d : Data r) : r.good 6611 6683 557 608 364 :=
  r.join (j1090 r d) (j1091 r d) 6611 6683 (by decide +kernel)
theorem j1093 (r : Rules) (d : Data r) : r.good 6611 6683 521 608 508 :=
  r.join (j802 r d) (j1092 r d) 6611 6683 (by decide +kernel)
theorem j1094 (r : Rules) (d : Data r) : r.good 6611 6683 521 662 880 :=
  r.join (j1093 r d) (g110_120_10_10 r d) 6611 6683 (by decide +kernel)
theorem j1095 (r : Rules) (d : Data r) : r.good 6617 6683 463 662 1129 :=
  r.join (j949 r d) (j1094 r d) 6617 6683 (by decide +kernel)
theorem j1096 (r : Rules) (d : Data r) : r.good 6657 6683 307 662 1949 :=
  r.join (j1038 r d) (j1095 r d) 6657 6683 (by decide +kernel)
theorem j1097 (r : Rules) (d : Data r) : r.good 6672 6681 103 662 2849 :=
  r.join (j1089 r d) (j1096 r d) 6672 6681 (by decide +kernel)
theorem j1098 (r : Rules) (d : Data r) : r.good 6671 6768 953 1110 1000 :=
  r.join (g160_161_7_7 r d) (g161_185_6_6 r d) 6671 6768 (by decide +kernel)
theorem j1099 (r : Rules) (d : Data r) : r.good 6671 6768 941 1110 1079 :=
  r.join (g158_160_7_7 r d) (j1098 r d) 6671 6768 (by decide +kernel)
theorem j1100 (r : Rules) (d : Data r) : r.good 6671 6701 941 1622 4038 :=
  r.join (j1099 r d) (j1003 r d) 6671 6701 (by decide +kernel)
theorem j1101 (r : Rules) (d : Data r) : r.good 6671 6686 673 1622 5501 :=
  r.join (j998 r d) (j1100 r d) 6671 6686 (by decide +kernel)
theorem j1102 (r : Rules) (d : Data r) : r.good 6672 6681 103 1622 8350 :=
  r.join (j1097 r d) (j1101 r d) 6672 6681 (by decide +kernel)
theorem j1103 (r : Rules) (d : Data r) : r.good 6668 8334 1667 1670 84 :=
  r.join (g260_261_4_4 r d) (g261_262_3_4 r d) 6668 8334 (by decide +kernel)
theorem j1104 (r : Rules) (d : Data r) : r.good 6668 8134 1627 1670 254 :=
  r.join (g256_260_4_4 r d) (j1103 r d) 6668 8134 (by decide +kernel)
theorem j1105 (r : Rules) (d : Data r) : r.good 6663 8715 2179 2222 221 :=
  r.join (g325_328_3_3 r d) (g328_330_3_3 r d) 6663 8715 (by decide +kernel)
theorem j1106 (r : Rules) (d : Data r) : r.good 6663 6771 1693 2222 2970 :=
  r.join (g262_325_3_3 r d) (j1105 r d) 6663 6771 (by decide +kernel)
theorem j1107 (r : Rules) (d : Data r) : r.good 6668 6771 1627 2222 3224 :=
  r.join (j1104 r d) (j1106 r d) 6668 6771 (by decide +kernel)
theorem j1108 (r : Rules) (d : Data r) : r.good 6668 6685 1627 3674 11600 :=
  r.join (j1107 r d) (j1072 r d) 6668 6685 (by decide +kernel)
theorem j1109 (r : Rules) (d : Data r) : r.good 6672 6681 103 3674 19950 :=
  r.join (j1102 r d) (j1108 r d) 6672 6681 (by decide +kernel)
theorem j1110 (r : Rules) (d : Data r) : r.good 6673 7353 3677 6674 17088 :=
  r.join (g512_768_1_1 r d) (g768_859_1_1 r d) 6673 7353 (by decide +kernel)
theorem j1111 (r : Rules) (d : Data r) : r.good 6673 6681 103 6674 37038 :=
  r.join (j1109 r d) (j1110 r d) 6673 6681 (by decide +kernel)
theorem block23 (r : Rules) (d : Data r) : r.cover 6674 6681 :=
  r.finish (j1111 r d) 6674 6681 43 (by decide +kernel)
theorem j1112 (r : Rules) (d : Data r) : r.good 6681 6730 113 132 82 :=
  r.join (j1077 r d) (g30_31_51_51 r d) 6681 6730 (by decide +kernel)
theorem j1113 (r : Rules) (d : Data r) : r.good 6681 6730 107 132 109 :=
  r.join (j966 r d) (j1112 r d) 6681 6730 (by decide +kernel)
theorem j1114 (r : Rules) (d : Data r) : r.good 6680 6845 163 168 29 :=
  r.join (g36_37_40_41 r d) (g37_38_40_40 r d) 6680 6845 (by decide +kernel)
theorem j1115 (r : Rules) (d : Data r) : r.good 6680 6750 157 168 58 :=
  r.join (g35_36_42_42 r d) (j1114 r d) 6680 6750 (by decide +kernel)
theorem j1116 (r : Rules) (d : Data r) : r.good 6680 6704 137 168 171 :=
  r.join (j1080 r d) (j1115 r d) 6680 6704 (by decide +kernel)
theorem j1117 (r : Rules) (d : Data r) : r.good 6516 6696 181 192 29 :=
  r.join (g40_41_36_36 r d) (g41_42_34_35 r d) 6516 6696 (by decide +kernel)
theorem j1118 (r : Rules) (d : Data r) : r.good 6562 6696 181 194 59 :=
  r.join (j1117 r d) (g42_43_34_34 r d) 6562 6696 (by decide +kernel)
theorem j1119 (r : Rules) (d : Data r) : r.good 6567 6696 181 200 120 :=
  r.join (j1118 r d) (g43_45_33_33 r d) 6567 6696 (by decide +kernel)
theorem j1120 (r : Rules) (d : Data r) : r.good 6623 6696 173 200 149 :=
  r.join (j891 r d) (j1119 r d) 6623 6696 (by decide +kernel)
theorem j1121 (r : Rules) (d : Data r) : r.good 6680 6696 137 200 320 :=
  r.join (j1116 r d) (j1120 r d) 6680 6696 (by decide +kernel)
theorem j1122 (r : Rules) (d : Data r) : r.good 6541 6751 211 224 61 :=
  r.join (g45_46_31_31 r d) (g46_47_29_30 r d) 6541 6751 (by decide +kernel)
theorem j1123 (r : Rules) (d : Data r) : r.good 6641 6756 227 234 93 :=
  r.join (g47_49_29_29 r d) (g49_50_28_28 r d) 6641 6756 (by decide +kernel)
theorem j1124 (r : Rules) (d : Data r) : r.good 6507 6747 239 242 31 :=
  r.join (g50_51_27_28 r d) (g51_52_27_27 r d) 6507 6747 (by decide +kernel)
theorem j1125 (r : Rules) (d : Data r) : r.good 6682 6747 239 258 63 :=
  r.join (j1124 r d) (g52_54_26_26 r d) 6682 6747 (by decide +kernel)
theorem j1126 (r : Rules) (d : Data r) : r.good 6682 6747 227 258 156 :=
  r.join (j1123 r d) (j1125 r d) 6682 6747 (by decide +kernel)
theorem j1127 (r : Rules) (d : Data r) : r.good 6648 6724 263 294 225 :=
  r.join (g54_55_25_25 r d) (j1031 r d) 6648 6724 (by decide +kernel)
theorem j1128 (r : Rules) (d : Data r) : r.good 6682 6724 227 294 381 :=
  r.join (j1126 r d) (j1127 r d) 6682 6724 (by decide +kernel)
theorem j1129 (r : Rules) (d : Data r) : r.good 6682 6724 211 294 442 :=
  r.join (j1122 r d) (j1128 r d) 6682 6724 (by decide +kernel)
theorem j1130 (r : Rules) (d : Data r) : r.good 6682 6696 137 294 762 :=
  r.join (j1121 r d) (j1129 r d) 6682 6696 (by decide +kernel)
theorem j1131 (r : Rules) (d : Data r) : r.good 6682 6696 107 294 871 :=
  r.join (j1113 r d) (j1130 r d) 6682 6696 (by decide +kernel)
theorem j1132 (r : Rules) (d : Data r) : r.good 6564 6772 521 558 180 :=
  r.join (j802 r d) (g100_101_11_12 r d) 6564 6772 (by decide +kernel)
theorem j1133 (r : Rules) (d : Data r) : r.good 6677 7115 593 608 146 :=
  r.join (g106_109_11_11 r d) (g109_110_11_11 r d) 6677 7115 (by decide +kernel)
theorem j1134 (r : Rules) (d : Data r) : r.good 6677 6755 563 608 329 :=
  r.join (g101_106_11_11 r d) (j1133 r d) 6677 6755 (by decide +kernel)
theorem j1135 (r : Rules) (d : Data r) : r.good 6677 6755 521 608 509 :=
  r.join (j1132 r d) (j1134 r d) 6677 6755 (by decide +kernel)
theorem j1136 (r : Rules) (d : Data r) : r.good 6677 6742 521 662 881 :=
  r.join (j1135 r d) (g110_120_10_10 r d) 6677 6742 (by decide +kernel)
theorem j1137 (r : Rules) (d : Data r) : r.good 6677 6705 463 662 1130 :=
  r.join (j949 r d) (j1136 r d) 6677 6705 (by decide +kernel)
theorem j1138 (r : Rules) (d : Data r) : r.good 6677 6703 307 662 1950 :=
  r.join (j1038 r d) (j1137 r d) 6677 6703 (by decide +kernel)
theorem j1139 (r : Rules) (d : Data r) : r.good 6682 6696 107 662 2821 :=
  r.join (j1131 r d) (j1138 r d) 6682 6696 (by decide +kernel)
theorem j1140 (r : Rules) (d : Data r) : r.good 6651 7389 739 744 76 :=
  r.join (g129_130_9_9 r d) (g130_131_8_9 r d) 6651 7389 (by decide +kernel)
theorem j1141 (r : Rules) (d : Data r) : r.good 6651 6729 673 744 416 :=
  r.join (g120_129_9_9 r d) (j1140 r d) 6651 6729 (by decide +kernel)
theorem j1142 (r : Rules) (d : Data r) : r.good 6632 7298 811 830 192 :=
  r.join (g139_143_8_8 r d) (g143_144_8_8 r d) 6632 7298 (by decide +kernel)
theorem j1143 (r : Rules) (d : Data r) : r.good 6632 6758 751 830 499 :=
  r.join (g131_139_8_8 r d) (j1142 r d) 6632 6758 (by decide +kernel)
theorem j1144 (r : Rules) (d : Data r) : r.good 6632 6711 751 938 1047 :=
  r.join (j1143 r d) (g144_158_7_7 r d) 6632 6711 (by decide +kernel)
theorem j1145 (r : Rules) (d : Data r) : r.good 6651 6711 673 938 1463 :=
  r.join (j1141 r d) (j1144 r d) 6651 6711 (by decide +kernel)
theorem j1146 (r : Rules) (d : Data r) : r.good 6671 6701 673 1622 5501 :=
  r.join (j1145 r d) (j1100 r d) 6671 6701 (by decide +kernel)
theorem j1147 (r : Rules) (d : Data r) : r.good 6682 6696 107 1622 8322 :=
  r.join (j1139 r d) (j1146 r d) 6682 6696 (by decide +kernel)
theorem j1148 (r : Rules) (d : Data r) : r.good 6676 8134 1627 1670 255 :=
  r.join (g256_260_4_4 r d) (g260_262_4_4 r d) 6676 8134 (by decide +kernel)
theorem j1149 (r : Rules) (d : Data r) : r.good 6676 6771 1627 2222 3225 :=
  r.join (j1148 r d) (j1106 r d) 6676 6771 (by decide +kernel)
theorem j1150 (r : Rules) (d : Data r) : r.good 6662 8780 2927 3332 2229 :=
  r.join (g421_467_2_2 r d) (g467_469_2_2 r d) 6662 8780 (by decide +kernel)
theorem j1151 (r : Rules) (d : Data r) : r.good 6662 6710 2237 3332 6351 :=
  r.join (g330_421_2_2 r d) (j1150 r d) 6662 6710 (by decide +kernel)
theorem j1152 (r : Rules) (d : Data r) : r.good 3347 10028 3343 3348 92 :=
  r.join (g469_470_1_2 r d) (g470_471_1_2 r d) 3347 10028 (by decide +kernel)
theorem j1153 (r : Rules) (d : Data r) : r.good 3673 6717 3343 3674 2024 :=
  r.join (j1152 r d) (g471_512_1_1 r d) 3673 6717 (by decide +kernel)
theorem j1154 (r : Rules) (d : Data r) : r.good 6662 6710 2237 3674 8375 :=
  r.join (j1151 r d) (j1153 r d) 6662 6710 (by decide +kernel)
theorem j1155 (r : Rules) (d : Data r) : r.good 6676 6710 1627 3674 11600 :=
  r.join (j1149 r d) (j1154 r d) 6676 6710 (by decide +kernel)
theorem j1156 (r : Rules) (d : Data r) : r.good 6682 6696 107 3674 19922 :=
  r.join (j1147 r d) (j1155 r d) 6682 6696 (by decide +kernel)
theorem j1157 (r : Rules) (d : Data r) : r.good 6679 7353 3677 6680 17139 :=
  r.join (g512_768_1_1 r d) (g768_860_1_1 r d) 6679 7353 (by decide +kernel)
theorem j1158 (r : Rules) (d : Data r) : r.good 6682 6696 107 6680 37061 :=
  r.join (j1156 r d) (j1157 r d) 6682 6696 (by decide +kernel)
theorem block24 (r : Rules) (d : Data r) : r.cover 6682 6696 :=
  r.finish (j1158 r d) 6682 6696 43 (by decide +kernel)
theorem j1159 (r : Rules) (d : Data r) : r.good 6681 6730 113 132 83 :=
  r.join (g28_29_59_59 r d) (g29_31_51_52 r d) 6681 6730 (by decide +kernel)
theorem j1160 (r : Rules) (d : Data r) : r.good 6681 6730 107 132 110 :=
  r.join (g26_28_61_62 r d) (j1159 r d) 6681 6730 (by decide +kernel)
theorem j1161 (r : Rules) (d : Data r) : r.good 6683 6750 149 164 86 :=
  r.join (g33_35_44_45 r d) (g35_37_41_42 r d) 6683 6750 (by decide +kernel)
theorem j1162 (r : Rules) (d : Data r) : r.good 6683 6712 137 164 142 :=
  r.join (g31_33_48_48 r d) (j1161 r d) 6683 6712 (by decide +kernel)
theorem j1163 (r : Rules) (d : Data r) : r.good 6680 6746 167 180 58 :=
  r.join (g37_38_40_40 r d) (g38_40_37_38 r d) 6680 6746 (by decide +kernel)
theorem j1164 (r : Rules) (d : Data r) : r.good 6697 6875 181 194 59 :=
  r.join (g40_41_37_37 r d) (g41_43_34_35 r d) 6697 6875 (by decide +kernel)
theorem j1165 (r : Rules) (d : Data r) : r.good 6697 6746 167 194 117 :=
  r.join (j1163 r d) (j1164 r d) 6697 6746 (by decide +kernel)
theorem j1166 (r : Rules) (d : Data r) : r.good 6697 6712 137 194 259 :=
  r.join (j1162 r d) (j1165 r d) 6697 6712 (by decide +kernel)
theorem j1167 (r : Rules) (d : Data r) : r.good 6690 6751 197 224 123 :=
  r.join (g43_45_33_34 r d) (g45_47_30_31 r d) 6690 6751 (by decide +kernel)
theorem j1168 (r : Rules) (d : Data r) : r.good 6692 6747 227 252 125 :=
  r.join (g47_51_28_29 r d) (g51_53_26_27 r d) 6692 6747 (by decide +kernel)
theorem j1169 (r : Rules) (d : Data r) : r.good 6463 6724 269 294 194 :=
  r.join (g55_59_23_24 r d) (g59_61_22_23 r d) 6463 6724 (by decide +kernel)
theorem j1170 (r : Rules) (d : Data r) : r.good 6575 6724 257 294 258 :=
  r.join (g53_55_25_26 r d) (j1169 r d) 6575 6724 (by decide +kernel)
theorem j1171 (r : Rules) (d : Data r) : r.good 6692 6724 227 294 383 :=
  r.join (j1168 r d) (j1170 r d) 6692 6724 (by decide +kernel)
theorem j1172 (r : Rules) (d : Data r) : r.good 6692 6724 197 294 506 :=
  r.join (j1167 r d) (j1171 r d) 6692 6724 (by decide +kernel)
theorem j1173 (r : Rules) (d : Data r) : r.good 6697 6712 137 294 765 :=
  r.join (j1166 r d) (j1172 r d) 6697 6712 (by decide +kernel)
theorem j1174 (r : Rules) (d : Data r) : r.good 6697 6712 107 294 875 :=
  r.join (j1160 r d) (j1173 r d) 6697 6712 (by decide +kernel)
theorem j1175 (r : Rules) (d : Data r) : r.good 6657 6753 307 348 199 :=
  r.join (g61_65_21_21 r d) (g65_68_19_20 r d) 6657 6753 (by decide +kernel)
end PiIntegral.Bulk

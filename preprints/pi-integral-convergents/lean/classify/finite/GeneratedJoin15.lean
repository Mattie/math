module

public import classify.finite.GeneratedJoin14

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j8781 (r : Rules) (d : Data r) : r.good 35472 36142 709 824 573 :=
  r.join (g125_130_48_50 r d) (j8780 r d) 35472 36142 (by decide +kernel)
theorem j8782 (r : Rules) (d : Data r) : r.good 35302 36120 827 930 507 :=
  r.join (g142_150_40_43 r d) (g150_157_38_40 r d) 35302 36120 (by decide +kernel)
theorem j8783 (r : Rules) (d : Data r) : r.good 35302 36120 827 978 744 :=
  r.join (j8782 r d) (g157_164_36_38 r d) 35302 36120 (by decide +kernel)
theorem j8784 (r : Rules) (d : Data r) : r.good 35472 36120 709 978 1317 :=
  r.join (j8781 r d) (j8783 r d) 35472 36120 (by decide +kernel)
theorem j8785 (r : Rules) (d : Data r) : r.good 34683 36073 983 1118 842 :=
  r.join (g164_176_33_36 r d) (g176_186_31_33 r d) 34683 36073 (by decide +kernel)
theorem j8786 (r : Rules) (d : Data r) : r.good 35127 37058 1123 1302 983 :=
  r.join (g186_195_29_32 r d) (g195_211_27_30 r d) 35127 37058 (by decide +kernel)
theorem j8787 (r : Rules) (d : Data r) : r.good 35029 36743 1427 1622 1352 :=
  r.join (g223_240_23_25 r d) (g240_256_21_23 r d) 35029 36743 (by decide +kernel)
theorem j8788 (r : Rules) (d : Data r) : r.good 35029 36483 1303 1622 1809 :=
  r.join (g211_223_24_27 r d) (j8787 r d) 35029 36483 (by decide +kernel)
theorem j8789 (r : Rules) (d : Data r) : r.good 35127 36483 1123 1622 2792 :=
  r.join (j8786 r d) (j8788 r d) 35127 36483 (by decide +kernel)
theorem j8790 (r : Rules) (d : Data r) : r.good 35127 36073 983 1622 3634 :=
  r.join (j8785 r d) (j8789 r d) 35127 36073 (by decide +kernel)
theorem j8791 (r : Rules) (d : Data r) : r.good 35472 36073 709 1622 4951 :=
  r.join (j8784 r d) (j8790 r d) 35472 36073 (by decide +kernel)
theorem j8792 (r : Rules) (d : Data r) : r.good 35472 36073 557 1622 5693 :=
  r.join (j8779 r d) (j8791 r d) 35472 36073 (by decide +kernel)
theorem j8793 (r : Rules) (d : Data r) : r.good 35060 36938 1627 2000 1904 :=
  r.join (g256_272_20_22 r d) (g272_302_17_20 r d) 35060 36938 (by decide +kernel)
theorem j8794 (r : Rules) (d : Data r) : r.good 35060 36053 1627 2394 4258 :=
  r.join (j8793 r d) (g302_355_14_17 r d) 35060 36053 (by decide +kernel)
theorem j8795 (r : Rules) (d : Data r) : r.good 35387 38065 2719 3674 5446 :=
  r.join (g395_454_11_13 r d) (g454_512_9_11 r d) 35387 38065 (by decide +kernel)
theorem j8796 (r : Rules) (d : Data r) : r.good 35387 38065 2399 3674 7213 :=
  r.join (g355_395_13_15 r d) (j8795 r d) 35387 38065 (by decide +kernel)
theorem j8797 (r : Rules) (d : Data r) : r.good 35387 36053 1627 3674 11471 :=
  r.join (j8794 r d) (j8796 r d) 35387 36053 (by decide +kernel)
theorem j8798 (r : Rules) (d : Data r) : r.good 35472 36053 557 3674 17164 :=
  r.join (j8792 r d) (j8797 r d) 35472 36053 (by decide +kernel)
theorem j8799 (r : Rules) (d : Data r) : r.good 35106 36769 3677 8168 25571 :=
  r.join (g512_768_6_9 r d) (g768_1024_4_6 r d) 35106 36769 (by decide +kernel)
theorem j8800 (r : Rules) (d : Data r) : r.good 35472 36053 557 8168 42735 :=
  r.join (j8798 r d) (j8799 r d) 35472 36053 (by decide +kernel)
theorem j8801 (r : Rules) (d : Data r) : r.good 35472 36053 557 17882 98538 :=
  r.join (j8800 r d) (j8632 r d) 35472 36053 (by decide +kernel)
theorem j8802 (r : Rules) (d : Data r) : r.good 22961 40813 17891 22962 29314 :=
  r.join (g2048_2304_1_2 r d) (g2304_2560_1_1 r d) 22961 40813 (by decide +kernel)
theorem j8803 (r : Rules) (d : Data r) : r.good 28183 40813 17891 28184 59293 :=
  r.join (j8802 r d) (j8389 r d) 28183 40813 (by decide +kernel)
theorem j8804 (r : Rules) (d : Data r) : r.good 35543 56401 28201 35544 42657 :=
  r.join (j8692 r d) (g3584_3785_1_1 r d) 35543 56401 (by decide +kernel)
theorem j8805 (r : Rules) (d : Data r) : r.good 35543 40813 17891 35544 101950 :=
  r.join (j8803 r d) (j8804 r d) 35543 40813 (by decide +kernel)
theorem j8806 (r : Rules) (d : Data r) : r.good 35543 36053 557 35544 200488 :=
  r.join (j8801 r d) (j8805 r d) 35543 36053 (by decide +kernel)
theorem block220 (r : Rules) (d : Data r) : r.cover 35551 36038 :=
  r.finish (j8806 r d) 35551 36038 50 (by decide +kernel)
theorem j8807 (r : Rules) (d : Data r) : r.good 35807 36594 563 614 220 :=
  r.join (g101_106_61_64 r d) (g106_111_58_61 r d) 35807 36594 (by decide +kernel)
theorem j8808 (r : Rules) (d : Data r) : r.good 35669 36557 647 710 337 :=
  r.join (g116_121_53_56 r d) (g121_126_50_53 r d) 35669 36557 (by decide +kernel)
theorem j8809 (r : Rules) (d : Data r) : r.good 36008 36557 617 710 485 :=
  r.join (g111_116_56_59 r d) (j8808 r d) 36008 36557 (by decide +kernel)
theorem j8810 (r : Rules) (d : Data r) : r.good 36008 36557 563 710 705 :=
  r.join (j8807 r d) (j8809 r d) 36008 36557 (by decide +kernel)
theorem j8811 (r : Rules) (d : Data r) : r.good 35596 36798 751 810 268 :=
  r.join (g131_135_46_48 r d) (g135_139_44_47 r d) 35596 36798 (by decide +kernel)
theorem j8812 (r : Rules) (d : Data r) : r.good 35664 36668 719 810 420 :=
  r.join (g126_131_48_50 r d) (j8811 r d) 35664 36668 (by decide +kernel)
theorem j8813 (r : Rules) (d : Data r) : r.good 35994 36936 811 908 466 :=
  r.join (g139_147_42_45 r d) (g147_154_39_42 r d) 35994 36936 (by decide +kernel)
theorem j8814 (r : Rules) (d : Data r) : r.good 35994 36936 811 954 702 :=
  r.join (j8813 r d) (g154_161_37_40 r d) 35994 36936 (by decide +kernel)
theorem j8815 (r : Rules) (d : Data r) : r.good 35994 36668 719 954 1122 :=
  r.join (j8812 r d) (j8814 r d) 35994 36668 (by decide +kernel)
theorem j8816 (r : Rules) (d : Data r) : r.good 35296 36745 967 1104 840 :=
  r.join (g161_173_34_37 r d) (g173_184_32_35 r d) 35296 36745 (by decide +kernel)
theorem j8817 (r : Rules) (d : Data r) : r.good 35873 36596 1109 1328 1271 :=
  r.join (g184_202_29_32 r d) (g202_216_27_29 r d) 35873 36596 (by decide +kernel)
theorem j8818 (r : Rules) (d : Data r) : r.good 35736 36746 1361 1622 1602 :=
  r.join (g216_236_24_26 r d) (g236_256_22_24 r d) 35736 36746 (by decide +kernel)
theorem j8819 (r : Rules) (d : Data r) : r.good 35873 36596 1109 1622 2873 :=
  r.join (j8817 r d) (j8818 r d) 35873 36596 (by decide +kernel)
theorem j8820 (r : Rules) (d : Data r) : r.good 35873 36596 967 1622 3713 :=
  r.join (j8816 r d) (j8819 r d) 35873 36596 (by decide +kernel)
theorem j8821 (r : Rules) (d : Data r) : r.good 35994 36596 719 1622 4835 :=
  r.join (j8815 r d) (j8820 r d) 35994 36596 (by decide +kernel)
theorem j8822 (r : Rules) (d : Data r) : r.good 36008 36557 563 1622 5540 :=
  r.join (j8810 r d) (j8821 r d) 36008 36557 (by decide +kernel)
theorem j8823 (r : Rules) (d : Data r) : r.good 35701 37420 1627 2100 2520 :=
  r.join (g256_288_19_22 r d) (g288_316_17_19 r d) 35701 37420 (by decide +kernel)
theorem j8824 (r : Rules) (d : Data r) : r.good 35701 37420 1627 2474 4708 :=
  r.join (j8823 r d) (g316_365_14_17 r d) 35701 37420 (by decide +kernel)
theorem j8825 (r : Rules) (d : Data r) : r.good 35701 36995 1627 3674 11518 :=
  r.join (j8824 r d) (j8740 r d) 35701 36995 (by decide +kernel)
theorem j8826 (r : Rules) (d : Data r) : r.good 36008 36557 563 3674 17058 :=
  r.join (j8822 r d) (j8825 r d) 36008 36557 (by decide +kernel)
theorem j8827 (r : Rules) (d : Data r) : r.good 36008 36557 563 8168 42629 :=
  r.join (j8826 r d) (j8799 r d) 36008 36557 (by decide +kernel)
theorem j8828 (r : Rules) (d : Data r) : r.good 35762 38750 12917 17882 28469 :=
  r.join (g1536_1792_2_2 r d) (g1792_2048_2_2 r d) 35762 38750 (by decide +kernel)
theorem j8829 (r : Rules) (d : Data r) : r.good 35762 38750 8171 17882 55803 :=
  r.join (j8631 r d) (j8828 r d) 35762 38750 (by decide +kernel)
theorem j8830 (r : Rules) (d : Data r) : r.good 36008 36557 563 17882 98432 :=
  r.join (j8827 r d) (j8829 r d) 36008 36557 (by decide +kernel)
theorem j8831 (r : Rules) (d : Data r) : r.good 36037 56401 28201 36038 45259 :=
  r.join (j8692 r d) (g3584_3828_1_1 r d) 36037 56401 (by decide +kernel)
theorem j8832 (r : Rules) (d : Data r) : r.good 36037 40813 17891 36038 104552 :=
  r.join (j8803 r d) (j8831 r d) 36037 40813 (by decide +kernel)
theorem j8833 (r : Rules) (d : Data r) : r.good 36037 36557 563 36038 202984 :=
  r.join (j8830 r d) (j8832 r d) 36037 36557 (by decide +kernel)
theorem block221 (r : Rules) (d : Data r) : r.cover 36039 36525 :=
  r.finish (j8833 r d) 36039 36525 50 (by decide +kernel)
theorem j8834 (r : Rules) (d : Data r) : r.good 36394 37114 571 614 183 :=
  r.join (g103_106_62_64 r d) (g106_111_59_62 r d) 36394 37114 (by decide +kernel)
theorem j8835 (r : Rules) (d : Data r) : r.good 36342 37234 647 710 337 :=
  r.join (g116_121_54_57 r d) (g121_126_51_54 r d) 36342 37234 (by decide +kernel)
theorem j8836 (r : Rules) (d : Data r) : r.good 36342 37019 617 710 485 :=
  r.join (g111_116_56_59 r d) (j8835 r d) 36342 37019 (by decide +kernel)
theorem j8837 (r : Rules) (d : Data r) : r.good 36394 37019 571 710 668 :=
  r.join (j8834 r d) (j8836 r d) 36394 37019 (by decide +kernel)
theorem j8838 (r : Rules) (d : Data r) : r.good 36388 37103 751 828 423 :=
  r.join (g131_135_47_49 r d) (g135_143_44_47 r d) 36388 37103 (by decide +kernel)
theorem j8839 (r : Rules) (d : Data r) : r.good 36407 37103 719 828 575 :=
  r.join (g126_131_49_51 r d) (j8838 r d) 36407 37103 (by decide +kernel)
theorem j8840 (r : Rules) (d : Data r) : r.good 36121 37085 829 938 507 :=
  r.join (g143_151_41_44 r d) (g151_158_38_41 r d) 36121 37085 (by decide +kernel)
theorem j8841 (r : Rules) (d : Data r) : r.good 36371 37085 829 984 784 :=
  r.join (j8840 r d) (g158_165_37_39 r d) 36371 37085 (by decide +kernel)
theorem j8842 (r : Rules) (d : Data r) : r.good 36407 37085 719 984 1359 :=
  r.join (j8839 r d) (j8841 r d) 36407 37085 (by decide +kernel)
theorem j8843 (r : Rules) (d : Data r) : r.good 36074 37204 991 1124 843 :=
  r.join (g165_177_34_37 r d) (g177_187_32_34 r d) 36074 37204 (by decide +kernel)
theorem j8844 (r : Rules) (d : Data r) : r.good 36428 37256 1129 1302 942 :=
  r.join (g187_196_30_32 r d) (g196_211_28_30 r d) 36428 37256 (by decide +kernel)
theorem j8845 (r : Rules) (d : Data r) : r.good 35662 37101 1303 1622 1767 :=
  r.join (g211_223_25_28 r d) (g223_256_22_25 r d) 35662 37101 (by decide +kernel)
theorem j8846 (r : Rules) (d : Data r) : r.good 36428 37101 1129 1622 2709 :=
  r.join (j8844 r d) (j8845 r d) 36428 37101 (by decide +kernel)
theorem j8847 (r : Rules) (d : Data r) : r.good 36428 37101 991 1622 3552 :=
  r.join (j8843 r d) (j8846 r d) 36428 37101 (by decide +kernel)
theorem j8848 (r : Rules) (d : Data r) : r.good 36428 37085 719 1622 4911 :=
  r.join (j8842 r d) (j8847 r d) 36428 37085 (by decide +kernel)
theorem j8849 (r : Rules) (d : Data r) : r.good 36428 37019 571 1622 5579 :=
  r.join (j8837 r d) (j8848 r d) 36428 37019 (by decide +kernel)
theorem j8850 (r : Rules) (d : Data r) : r.good 33869 37154 2477 3674 6810 :=
  r.join (g365_439_11_14 r d) (g439_512_9_12 r d) 33869 37154 (by decide +kernel)
theorem j8851 (r : Rules) (d : Data r) : r.good 35701 37154 1627 3674 11518 :=
  r.join (j8824 r d) (j8850 r d) 35701 37154 (by decide +kernel)
theorem j8852 (r : Rules) (d : Data r) : r.good 36428 37019 571 3674 17097 :=
  r.join (j8849 r d) (j8851 r d) 36428 37019 (by decide +kernel)
theorem j8853 (r : Rules) (d : Data r) : r.good 35106 38263 3677 5852 12497 :=
  r.join (g512_640_7_10 r d) (g640_768_6_7 r d) 35106 38263 (by decide +kernel)
theorem j8854 (r : Rules) (d : Data r) : r.good 35106 38263 3677 8168 25570 :=
  r.join (j8853 r d) (g768_1024_4_6 r d) 35106 38263 (by decide +kernel)
theorem j8855 (r : Rules) (d : Data r) : r.good 36428 37019 571 8168 42667 :=
  r.join (j8852 r d) (j8854 r d) 36428 37019 (by decide +kernel)
theorem j8856 (r : Rules) (d : Data r) : r.good 36428 37019 571 17882 98470 :=
  r.join (j8855 r d) (j8829 r d) 36428 37019 (by decide +kernel)
theorem j8857 (r : Rules) (d : Data r) : r.good 36523 66985 33493 36524 17265 :=
  r.join (g3584_3840_1_1 r d) (g3840_3870_1_1 r d) 36523 66985 (by decide +kernel)
theorem j8858 (r : Rules) (d : Data r) : r.good 36523 56401 28201 36524 47803 :=
  r.join (j8692 r d) (j8857 r d) 36523 56401 (by decide +kernel)
theorem j8859 (r : Rules) (d : Data r) : r.good 36523 40813 17891 36524 107096 :=
  r.join (j8803 r d) (j8858 r d) 36523 40813 (by decide +kernel)
theorem j8860 (r : Rules) (d : Data r) : r.good 36523 37019 571 36524 205566 :=
  r.join (j8856 r d) (j8859 r d) 36523 37019 (by decide +kernel)
theorem block222 (r : Rules) (d : Data r) : r.cover 36526 37013 :=
  r.finish (j8860 r d) 36526 37013 50 (by decide +kernel)
theorem j8861 (r : Rules) (d : Data r) : r.good 36904 37676 641 692 374 :=
  r.join (g114_119_56_58 r d) (g119_124_53_56 r d) 36904 37676 (by decide +kernel)
theorem j8862 (r : Rules) (d : Data r) : r.good 36904 37633 607 692 522 :=
  r.join (g109_114_58_61 r d) (j8861 r d) 36904 37633 (by decide +kernel)
theorem j8863 (r : Rules) (d : Data r) : r.good 36904 37504 577 692 632 :=
  r.join (g104_109_61_64 r d) (j8862 r d) 36904 37504 (by decide +kernel)
theorem j8864 (r : Rules) (d : Data r) : r.good 36989 37688 739 840 538 :=
  r.join (g129_137_47_50 r d) (g137_145_44_47 r d) 36989 37688 (by decide +kernel)
theorem j8865 (r : Rules) (d : Data r) : r.good 36989 37688 701 840 689 :=
  r.join (g124_129_50_53 r d) (j8864 r d) 36989 37688 (by decide +kernel)
theorem j8866 (r : Rules) (d : Data r) : r.good 36699 37531 853 942 509 :=
  r.join (g145_152_41_43 r d) (g152_159_39_42 r d) 36699 37531 (by decide +kernel)
theorem j8867 (r : Rules) (d : Data r) : r.good 36699 37531 853 992 786 :=
  r.join (j8866 r d) (g159_166_37_39 r d) 36699 37531 (by decide +kernel)
theorem j8868 (r : Rules) (d : Data r) : r.good 36989 37531 701 992 1475 :=
  r.join (j8865 r d) (j8867 r d) 36989 37531 (by decide +kernel)
theorem j8869 (r : Rules) (d : Data r) : r.good 36142 37885 997 1130 844 :=
  r.join (g166_178_34_37 r d) (g178_188_32_35 r d) 36142 37885 (by decide +kernel)
theorem j8870 (r : Rules) (d : Data r) : r.good 36484 37726 1151 1304 944 :=
  r.join (g188_197_30_32 r d) (g197_212_28_30 r d) 36484 37726 (by decide +kernel)
theorem j8871 (r : Rules) (d : Data r) : r.good 36552 38274 1427 1622 1352 :=
  r.join (g223_240_24_26 r d) (g240_256_22_24 r d) 36552 38274 (by decide +kernel)
theorem j8872 (r : Rules) (d : Data r) : r.good 36998 37902 1307 1622 1810 :=
  r.join (g212_223_26_28 r d) (j8871 r d) 36998 37902 (by decide +kernel)
theorem j8873 (r : Rules) (d : Data r) : r.good 36998 37726 1151 1622 2754 :=
  r.join (j8870 r d) (j8872 r d) 36998 37726 (by decide +kernel)
theorem j8874 (r : Rules) (d : Data r) : r.good 36998 37726 997 1622 3598 :=
  r.join (j8869 r d) (j8873 r d) 36998 37726 (by decide +kernel)
theorem j8875 (r : Rules) (d : Data r) : r.good 36998 37531 701 1622 5073 :=
  r.join (j8868 r d) (j8874 r d) 36998 37531 (by decide +kernel)
theorem j8876 (r : Rules) (d : Data r) : r.good 36998 37504 577 1622 5705 :=
  r.join (j8863 r d) (j8875 r d) 36998 37504 (by decide +kernel)
theorem j8877 (r : Rules) (d : Data r) : r.good 36813 38697 1627 2000 1904 :=
  r.join (g256_272_21_23 r d) (g272_302_18_21 r d) 36813 38697 (by decide +kernel)
theorem j8878 (r : Rules) (d : Data r) : r.good 36813 38056 1627 2394 4258 :=
  r.join (j8877 r d) (g302_355_15_18 r d) 36813 38056 (by decide +kernel)
theorem j8879 (r : Rules) (d : Data r) : r.good 36730 38383 2399 3674 7214 :=
  r.join (g355_434_12_15 r d) (g434_512_10_12 r d) 36730 38383 (by decide +kernel)
theorem j8880 (r : Rules) (d : Data r) : r.good 36813 38056 1627 3674 11472 :=
  r.join (j8878 r d) (j8879 r d) 36813 38056 (by decide +kernel)
theorem j8881 (r : Rules) (d : Data r) : r.good 36998 37504 577 3674 17177 :=
  r.join (j8876 r d) (j8880 r d) 36998 37504 (by decide +kernel)
theorem j8882 (r : Rules) (d : Data r) : r.good 36998 37504 577 8168 42747 :=
  r.join (j8881 r d) (j8854 r d) 36998 37504 (by decide +kernel)
theorem j8883 (r : Rules) (d : Data r) : r.good 36998 37504 577 17882 98550 :=
  r.join (j8882 r d) (j8829 r d) 36998 37504 (by decide +kernel)
theorem j8884 (r : Rules) (d : Data r) : r.good 37013 66985 33493 37014 20541 :=
  r.join (g3584_3840_1_1 r d) (g3840_3924_1_1 r d) 37013 66985 (by decide +kernel)
theorem j8885 (r : Rules) (d : Data r) : r.good 37013 56401 28201 37014 51079 :=
  r.join (j8692 r d) (j8884 r d) 37013 56401 (by decide +kernel)
theorem j8886 (r : Rules) (d : Data r) : r.good 37013 40813 17891 37014 110372 :=
  r.join (j8803 r d) (j8885 r d) 37013 40813 (by decide +kernel)
theorem j8887 (r : Rules) (d : Data r) : r.good 37013 37504 577 37014 208922 :=
  r.join (j8883 r d) (j8886 r d) 37013 37504 (by decide +kernel)
theorem block223 (r : Rules) (d : Data r) : r.cover 37014 37500 :=
  r.finish (j8887 r d) 37014 37500 50 (by decide +kernel)
theorem j8888 (r : Rules) (d : Data r) : r.good 37153 38360 643 702 374 :=
  r.join (g115_120_56_59 r d) (g120_125_53_56 r d) 37153 38360 (by decide +kernel)
theorem j8889 (r : Rules) (d : Data r) : r.good 37178 38005 613 702 522 :=
  r.join (g110_115_58_61 r d) (j8888 r d) 37178 38005 (by decide +kernel)
theorem j8890 (r : Rules) (d : Data r) : r.good 37178 38005 587 702 632 :=
  r.join (g105_110_61_64 r d) (j8889 r d) 37178 38005 (by decide +kernel)
theorem j8891 (r : Rules) (d : Data r) : r.good 37459 38449 743 798 229 :=
  r.join (g130_134_49_51 r d) (g134_138_47_49 r d) 37459 38449 (by decide +kernel)
theorem j8892 (r : Rules) (d : Data r) : r.good 37459 38285 709 798 381 :=
  r.join (g125_130_50_53 r d) (j8891 r d) 37459 38285 (by decide +kernel)
theorem j8893 (r : Rules) (d : Data r) : r.good 37254 38093 857 948 509 :=
  r.join (g146_153_42_44 r d) (g153_160_39_41 r d) 37254 38093 (by decide +kernel)
theorem j8894 (r : Rules) (d : Data r) : r.good 37254 38022 809 948 780 :=
  r.join (g138_146_43_46 r d) (j8893 r d) 37254 38022 (by decide +kernel)
theorem j8895 (r : Rules) (d : Data r) : r.good 37459 38022 709 948 1161 :=
  r.join (j8892 r d) (j8894 r d) 37459 38022 (by decide +kernel)
theorem j8896 (r : Rules) (d : Data r) : r.good 37298 38119 953 1098 800 :=
  r.join (g160_172_36_39 r d) (g172_183_34_36 r d) 37298 38119 (by decide +kernel)
theorem j8897 (r : Rules) (d : Data r) : r.good 37439 38604 1103 1292 1022 :=
  r.join (g183_193_31_34 r d) (g193_209_29_32 r d) 37439 38604 (by decide +kernel)
theorem j8898 (r : Rules) (d : Data r) : r.good 37283 38042 1297 1622 1807 :=
  r.join (g209_221_26_29 r d) (g221_256_23_26 r d) 37283 38042 (by decide +kernel)
theorem j8899 (r : Rules) (d : Data r) : r.good 37439 38042 1103 1622 2829 :=
  r.join (j8897 r d) (j8898 r d) 37439 38042 (by decide +kernel)
theorem j8900 (r : Rules) (d : Data r) : r.good 37439 38042 953 1622 3629 :=
  r.join (j8896 r d) (j8899 r d) 37439 38042 (by decide +kernel)
theorem j8901 (r : Rules) (d : Data r) : r.good 37459 38022 709 1622 4790 :=
  r.join (j8895 r d) (j8900 r d) 37459 38022 (by decide +kernel)
theorem j8902 (r : Rules) (d : Data r) : r.good 37459 38005 587 1622 5422 :=
  r.join (j8890 r d) (j8901 r d) 37459 38005 (by decide +kernel)
theorem j8903 (r : Rules) (d : Data r) : r.good 37459 38005 587 3674 16894 :=
  r.join (j8902 r d) (j8880 r d) 37459 38005 (by decide +kernel)
theorem j8904 (r : Rules) (d : Data r) : r.good 37459 38005 587 8168 42464 :=
  r.join (j8903 r d) (j8854 r d) 37459 38005 (by decide +kernel)
theorem j8905 (r : Rules) (d : Data r) : r.good 37459 38005 587 17882 98267 :=
  r.join (j8904 r d) (j8829 r d) 37459 38005 (by decide +kernel)
theorem j8906 (r : Rules) (d : Data r) : r.good 37501 66985 33493 37502 23214 :=
  r.join (g3584_3840_1_1 r d) (g3840_3968_1_1 r d) 37501 66985 (by decide +kernel)
theorem j8907 (r : Rules) (d : Data r) : r.good 37501 56401 28201 37502 53752 :=
  r.join (j8692 r d) (j8906 r d) 37501 56401 (by decide +kernel)
theorem j8908 (r : Rules) (d : Data r) : r.good 37501 40813 17891 37502 113045 :=
  r.join (j8803 r d) (j8907 r d) 37501 40813 (by decide +kernel)
theorem j8909 (r : Rules) (d : Data r) : r.good 37501 38005 587 37502 211312 :=
  r.join (j8905 r d) (j8908 r d) 37501 38005 (by decide +kernel)
theorem block224 (r : Rules) (d : Data r) : r.cover 37501 37988 :=
  r.finish (j8909 r d) 37501 37988 50 (by decide +kernel)
theorem j8910 (r : Rules) (d : Data r) : r.good 37688 38588 647 710 375 :=
  r.join (g116_121_56_59 r d) (g121_126_53_56 r d) 37688 38588 (by decide +kernel)
theorem j8911 (r : Rules) (d : Data r) : r.good 37937 38588 617 710 523 :=
  r.join (g111_116_59_62 r d) (j8910 r d) 37937 38588 (by decide +kernel)
theorem j8912 (r : Rules) (d : Data r) : r.good 37937 38544 593 710 670 :=
  r.join (g106_111_61_64 r d) (j8911 r d) 37937 38544 (by decide +kernel)
theorem j8913 (r : Rules) (d : Data r) : r.good 37681 38649 751 810 230 :=
  r.join (g131_135_49_51 r d) (g135_139_46_49 r d) 37681 38649 (by decide +kernel)
theorem j8914 (r : Rules) (d : Data r) : r.good 37893 38649 719 810 420 :=
  r.join (g126_131_51_53 r d) (j8913 r d) 37893 38649 (by decide +kernel)
theorem j8915 (r : Rules) (d : Data r) : r.good 37708 38654 811 908 544 :=
  r.join (g139_147_44_47 r d) (g147_154_41_44 r d) 37708 38654 (by decide +kernel)
theorem j8916 (r : Rules) (d : Data r) : r.good 37708 38654 811 954 780 :=
  r.join (j8915 r d) (g154_161_39_42 r d) 37708 38654 (by decide +kernel)
theorem j8917 (r : Rules) (d : Data r) : r.good 37893 38649 719 954 1200 :=
  r.join (j8914 r d) (j8916 r d) 37893 38649 (by decide +kernel)
theorem j8918 (r : Rules) (d : Data r) : r.good 37502 38679 967 1104 840 :=
  r.join (g161_173_36_39 r d) (g173_184_34_37 r d) 37502 38679 (by decide +kernel)
theorem j8919 (r : Rules) (d : Data r) : r.good 37792 38814 1109 1292 981 :=
  r.join (g184_193_32_34 r d) (g193_209_29_32 r d) 37792 38814 (by decide +kernel)
theorem j8920 (r : Rules) (d : Data r) : r.good 37775 39451 1409 1622 1351 :=
  r.join (g221_239_25_27 r d) (g239_256_23_25 r d) 37775 39451 (by decide +kernel)
theorem j8921 (r : Rules) (d : Data r) : r.good 37775 38909 1297 1622 1849 :=
  r.join (g209_221_27_29 r d) (j8920 r d) 37775 38909 (by decide +kernel)
theorem j8922 (r : Rules) (d : Data r) : r.good 37792 38814 1109 1622 2830 :=
  r.join (j8919 r d) (j8921 r d) 37792 38814 (by decide +kernel)
theorem j8923 (r : Rules) (d : Data r) : r.good 37792 38679 967 1622 3670 :=
  r.join (j8918 r d) (j8922 r d) 37792 38679 (by decide +kernel)
theorem j8924 (r : Rules) (d : Data r) : r.good 37893 38649 719 1622 4870 :=
  r.join (j8917 r d) (j8923 r d) 37893 38649 (by decide +kernel)
theorem j8925 (r : Rules) (d : Data r) : r.good 37937 38544 593 1622 5540 :=
  r.join (j8912 r d) (j8924 r d) 37937 38544 (by decide +kernel)
theorem j8926 (r : Rules) (d : Data r) : r.good 37782 39047 1627 2100 2564 :=
  r.join (g256_288_20_23 r d) (g288_316_18_20 r d) 37782 39047 (by decide +kernel)
theorem j8927 (r : Rules) (d : Data r) : r.good 37782 39047 1627 2474 4752 :=
  r.join (j8926 r d) (g316_365_15_18 r d) 37782 39047 (by decide +kernel)
theorem j8928 (r : Rules) (d : Data r) : r.good 36948 39631 2477 3674 6764 :=
  r.join (g365_439_12_15 r d) (g439_512_10_12 r d) 36948 39631 (by decide +kernel)
theorem j8929 (r : Rules) (d : Data r) : r.good 37782 39047 1627 3674 11516 :=
  r.join (j8927 r d) (j8928 r d) 37782 39047 (by decide +kernel)
theorem j8930 (r : Rules) (d : Data r) : r.good 37937 38544 593 3674 17056 :=
  r.join (j8925 r d) (j8929 r d) 37937 38544 (by decide +kernel)
theorem j8931 (r : Rules) (d : Data r) : r.good 35106 40446 3677 5852 12497 :=
  r.join (g512_640_7_10 r d) (g640_768_6_8 r d) 35106 40446 (by decide +kernel)
theorem j8932 (r : Rules) (d : Data r) : r.good 35106 40446 3677 8168 25570 :=
  r.join (j8931 r d) (g768_1024_4_6 r d) 35106 40446 (by decide +kernel)
theorem j8933 (r : Rules) (d : Data r) : r.good 37937 38544 593 8168 42626 :=
  r.join (j8930 r d) (j8932 r d) 37937 38544 (by decide +kernel)
theorem j8934 (r : Rules) (d : Data r) : r.good 37937 38544 593 17882 98429 :=
  r.join (j8933 r d) (j8829 r d) 37937 38544 (by decide +kernel)
theorem j8935 (r : Rules) (d : Data r) : r.good 37987 66985 33493 37988 25951 :=
  r.join (g3584_3840_1_1 r d) (g3840_4013_1_1 r d) 37987 66985 (by decide +kernel)
theorem j8936 (r : Rules) (d : Data r) : r.good 37987 56401 28201 37988 56489 :=
  r.join (j8692 r d) (j8935 r d) 37987 56401 (by decide +kernel)
theorem j8937 (r : Rules) (d : Data r) : r.good 37987 40813 17891 37988 115782 :=
  r.join (j8803 r d) (j8936 r d) 37987 40813 (by decide +kernel)
theorem j8938 (r : Rules) (d : Data r) : r.good 37987 38544 593 37988 214211 :=
  r.join (j8934 r d) (j8937 r d) 37987 38544 (by decide +kernel)
theorem block225 (r : Rules) (d : Data r) : r.cover 37989 38476 :=
  r.finish (j8938 r d) 37989 38476 50 (by decide +kernel)
theorem j8939 (r : Rules) (d : Data r) : r.good 38378 39064 601 654 334 :=
  r.join (g108_113_62_64 r d) (g113_118_58_61 r d) 38378 39064 (by decide +kernel)
theorem j8940 (r : Rules) (d : Data r) : r.good 38286 39386 659 710 263 :=
  r.join (g118_123_56_59 r d) (g123_126_54_56 r d) 38286 39386 (by decide +kernel)
theorem j8941 (r : Rules) (d : Data r) : r.good 38378 39064 601 710 597 :=
  r.join (j8939 r d) (j8940 r d) 38378 39064 (by decide +kernel)
theorem j8942 (r : Rules) (d : Data r) : r.good 38450 39051 751 810 230 :=
  r.join (g131_135_50_51 r d) (g135_139_47_50 r d) 38450 39051 (by decide +kernel)
theorem j8943 (r : Rules) (d : Data r) : r.good 38450 39051 719 810 420 :=
  r.join (g126_131_51_54 r d) (j8942 r d) 38450 39051 (by decide +kernel)
theorem j8944 (r : Rules) (d : Data r) : r.good 38094 39513 829 908 389 :=
  r.join (g143_147_44_47 r d) (g147_154_42_45 r d) 38094 39513 (by decide +kernel)
theorem j8945 (r : Rules) (d : Data r) : r.good 38094 39513 811 908 543 :=
  r.join (g139_143_46_48 r d) (j8944 r d) 38094 39513 (by decide +kernel)
theorem j8946 (r : Rules) (d : Data r) : r.good 38120 39172 811 954 779 :=
  r.join (j8945 r d) (g154_161_40_42 r d) 38120 39172 (by decide +kernel)
theorem j8947 (r : Rules) (d : Data r) : r.good 38450 39051 719 954 1199 :=
  r.join (j8943 r d) (j8946 r d) 38450 39051 (by decide +kernel)
theorem j8948 (r : Rules) (d : Data r) : r.good 38221 39481 967 1104 880 :=
  r.join (g161_173_37_40 r d) (g173_184_34_37 r d) 38221 39481 (by decide +kernel)
theorem j8949 (r : Rules) (d : Data r) : r.good 37792 39170 1109 1292 981 :=
  r.join (g184_193_32_35 r d) (g193_209_29_32 r d) 37792 39170 (by decide +kernel)
theorem j8950 (r : Rules) (d : Data r) : r.good 37775 39451 1297 1622 1849 :=
  r.join (g209_221_27_30 r d) (j8920 r d) 37775 39451 (by decide +kernel)
theorem j8951 (r : Rules) (d : Data r) : r.good 37792 39170 1109 1622 2830 :=
  r.join (j8949 r d) (j8950 r d) 37792 39170 (by decide +kernel)
theorem j8952 (r : Rules) (d : Data r) : r.good 38221 39170 967 1622 3710 :=
  r.join (j8948 r d) (j8951 r d) 38221 39170 (by decide +kernel)
theorem j8953 (r : Rules) (d : Data r) : r.good 38450 39051 719 1622 4909 :=
  r.join (j8947 r d) (j8952 r d) 38450 39051 (by decide +kernel)
theorem j8954 (r : Rules) (d : Data r) : r.good 38450 39051 601 1622 5506 :=
  r.join (j8941 r d) (j8953 r d) 38450 39051 (by decide +kernel)
theorem j8955 (r : Rules) (d : Data r) : r.good 38450 39047 601 3674 17022 :=
  r.join (j8954 r d) (j8929 r d) 38450 39047 (by decide +kernel)
theorem j8956 (r : Rules) (d : Data r) : r.good 38072 40446 3677 5852 12497 :=
  r.join (g512_640_8_10 r d) (g640_768_6_8 r d) 38072 40446 (by decide +kernel)
theorem j8957 (r : Rules) (d : Data r) : r.good 38072 40446 3677 8168 25570 :=
  r.join (j8956 r d) (g768_1024_4_6 r d) 38072 40446 (by decide +kernel)
theorem j8958 (r : Rules) (d : Data r) : r.good 38450 39047 601 8168 42592 :=
  r.join (j8955 r d) (j8957 r d) 38450 39047 (by decide +kernel)
theorem j8959 (r : Rules) (d : Data r) : r.good 35762 46076 12917 17882 28469 :=
  r.join (g1536_1792_2_3 r d) (g1792_2048_2_2 r d) 35762 46076 (by decide +kernel)
theorem j8960 (r : Rules) (d : Data r) : r.good 35762 40854 8171 17882 55803 :=
  r.join (j8631 r d) (j8959 r d) 35762 40854 (by decide +kernel)
theorem j8961 (r : Rules) (d : Data r) : r.good 38450 39047 601 17882 98395 :=
  r.join (j8958 r d) (j8960 r d) 38450 39047 (by decide +kernel)
theorem j8962 (r : Rules) (d : Data r) : r.good 38461 66985 33493 38462 28630 :=
  r.join (g3584_3840_1_1 r d) (g3840_4057_1_1 r d) 38461 66985 (by decide +kernel)
theorem j8963 (r : Rules) (d : Data r) : r.good 38461 56401 28201 38462 59168 :=
  r.join (j8692 r d) (j8962 r d) 38461 56401 (by decide +kernel)
theorem j8964 (r : Rules) (d : Data r) : r.good 38461 40813 17891 38462 118461 :=
  r.join (j8803 r d) (j8963 r d) 38461 40813 (by decide +kernel)
theorem j8965 (r : Rules) (d : Data r) : r.good 38461 39047 601 38462 216856 :=
  r.join (j8961 r d) (j8964 r d) 38461 39047 (by decide +kernel)
theorem block226 (r : Rules) (d : Data r) : r.cover 38477 38964 :=
  r.finish (j8965 r d) 38477 38964 50 (by decide +kernel)
theorem j8966 (r : Rules) (d : Data r) : r.good 38881 39659 641 692 336 :=
  r.join (g114_119_59_61 r d) (g119_124_56_59 r d) 38881 39659 (by decide +kernel)
theorem j8967 (r : Rules) (d : Data r) : r.good 38881 39454 607 692 521 :=
  r.join (g109_114_61_64 r d) (j8966 r d) 38881 39454 (by decide +kernel)
theorem j8968 (r : Rules) (d : Data r) : r.good 38607 39571 739 788 229 :=
  r.join (g129_133_51_53 r d) (g133_137_49_51 r d) 38607 39571 (by decide +kernel)
theorem j8969 (r : Rules) (d : Data r) : r.good 38849 39571 701 788 418 :=
  r.join (g124_129_53_56 r d) (j8968 r d) 38849 39571 (by decide +kernel)
theorem j8970 (r : Rules) (d : Data r) : r.good 38852 39914 853 942 509 :=
  r.join (g145_152_44_46 r d) (g152_159_41_44 r d) 38852 39914 (by decide +kernel)
theorem j8971 (r : Rules) (d : Data r) : r.good 38852 39849 797 942 779 :=
  r.join (g137_145_46_49 r d) (j8970 r d) 38852 39849 (by decide +kernel)
theorem j8972 (r : Rules) (d : Data r) : r.good 38852 39571 701 942 1197 :=
  r.join (j8969 r d) (j8971 r d) 38852 39571 (by decide +kernel)
theorem j8973 (r : Rules) (d : Data r) : r.good 38386 39552 997 1130 803 :=
  r.join (g166_178_36_39 r d) (g178_188_34_36 r d) 38386 39552 (by decide +kernel)
theorem j8974 (r : Rules) (d : Data r) : r.good 38649 39552 947 1130 1080 :=
  r.join (g159_166_39_41 r d) (j8973 r d) 38649 39552 (by decide +kernel)
theorem j8975 (r : Rules) (d : Data r) : r.good 38816 40160 1151 1304 902 :=
  r.join (g188_197_32_34 r d) (g197_212_29_32 r d) 38816 40160 (by decide +kernel)
theorem j8976 (r : Rules) (d : Data r) : r.good 38904 39955 1307 1622 1768 :=
  r.join (g212_223_27_30 r d) (g223_256_24_27 r d) 38904 39955 (by decide +kernel)
theorem j8977 (r : Rules) (d : Data r) : r.good 38904 39955 1151 1622 2670 :=
  r.join (j8975 r d) (j8976 r d) 38904 39955 (by decide +kernel)
theorem j8978 (r : Rules) (d : Data r) : r.good 38904 39552 947 1622 3750 :=
  r.join (j8974 r d) (j8977 r d) 38904 39552 (by decide +kernel)
theorem j8979 (r : Rules) (d : Data r) : r.good 38904 39552 701 1622 4947 :=
  r.join (j8972 r d) (j8978 r d) 38904 39552 (by decide +kernel)
theorem j8980 (r : Rules) (d : Data r) : r.good 38904 39454 607 1622 5468 :=
  r.join (j8967 r d) (j8979 r d) 38904 39454 (by decide +kernel)
theorem j8981 (r : Rules) (d : Data r) : r.good 38566 40456 1627 2000 1904 :=
  r.join (g256_272_22_24 r d) (g272_302_19_22 r d) 38566 40456 (by decide +kernel)
theorem j8982 (r : Rules) (d : Data r) : r.good 38566 40059 1627 2394 4258 :=
  r.join (j8981 r d) (g302_355_16_19 r d) 38566 40059 (by decide +kernel)
theorem j8983 (r : Rules) (d : Data r) : r.good 38604 40784 2719 3674 5446 :=
  r.join (g395_454_12_14 r d) (g454_512_10_12 r d) 38604 40784 (by decide +kernel)
theorem j8984 (r : Rules) (d : Data r) : r.good 38604 40782 2399 3674 7213 :=
  r.join (g355_395_14_16 r d) (j8983 r d) 38604 40782 (by decide +kernel)
theorem j8985 (r : Rules) (d : Data r) : r.good 38604 40059 1627 3674 11471 :=
  r.join (j8982 r d) (j8984 r d) 38604 40059 (by decide +kernel)
theorem j8986 (r : Rules) (d : Data r) : r.good 38904 39454 607 3674 16939 :=
  r.join (j8980 r d) (j8985 r d) 38904 39454 (by decide +kernel)
theorem j8987 (r : Rules) (d : Data r) : r.good 38904 39454 607 8168 42509 :=
  r.join (j8986 r d) (j8957 r d) 38904 39454 (by decide +kernel)
theorem j8988 (r : Rules) (d : Data r) : r.good 38733 40854 8171 12912 27334 :=
  r.join (g1024_1280_3_4 r d) (g1280_1536_3_3 r d) 38733 40854 (by decide +kernel)
theorem j8989 (r : Rules) (d : Data r) : r.good 38733 40854 8171 17882 55803 :=
  r.join (j8988 r d) (j8959 r d) 38733 40854 (by decide +kernel)
theorem j8990 (r : Rules) (d : Data r) : r.good 38904 39454 607 17882 98312 :=
  r.join (j8987 r d) (j8989 r d) 38904 39454 (by decide +kernel)
theorem j8991 (r : Rules) (d : Data r) : r.good 38891 66985 33493 38892 31007 :=
  r.join (g3584_3840_1_1 r d) (g3840_4096_1_1 r d) 38891 66985 (by decide +kernel)
theorem j8992 (r : Rules) (d : Data r) : r.good 38891 56401 28201 38892 61545 :=
  r.join (j8692 r d) (j8991 r d) 38891 56401 (by decide +kernel)
theorem j8993 (r : Rules) (d : Data r) : r.good 38891 40813 17891 38892 120838 :=
  r.join (j8803 r d) (j8992 r d) 38891 40813 (by decide +kernel)
theorem j8994 (r : Rules) (d : Data r) : r.good 38904 39454 607 38892 219150 :=
  r.join (j8990 r d) (j8993 r d) 38904 39454 (by decide +kernel)
theorem j8995 (r : Rules) (d : Data r) : r.good 38959 39454 607 38960 219576 :=
  r.join (j8994 r d) (g4096_4103_1_1 r d) 38959 39454 (by decide +kernel)
theorem block227 (r : Rules) (d : Data r) : r.cover 38965 39451 :=
  r.finish (j8995 r d) 38965 39451 50 (by decide +kernel)
theorem j8996 (r : Rules) (d : Data r) : r.good 39034 39942 647 710 338 :=
  r.join (g116_121_58_61 r d) (g121_126_55_58 r d) 39034 39942 (by decide +kernel)
theorem j8997 (r : Rules) (d : Data r) : r.good 39223 39942 617 710 523 :=
  r.join (g111_116_61_64 r d) (j8996 r d) 39223 39942 (by decide +kernel)
theorem j8998 (r : Rules) (d : Data r) : r.good 39219 40195 751 810 230 :=
  r.join (g131_135_51_53 r d) (g135_139_48_51 r d) 39219 40195 (by decide +kernel)
theorem j8999 (r : Rules) (d : Data r) : r.good 39379 40195 719 810 420 :=
  r.join (g126_131_53_55 r d) (j8998 r d) 39379 40195 (by decide +kernel)
theorem j9000 (r : Rules) (d : Data r) : r.good 39422 40372 811 908 544 :=
  r.join (g139_147_46_49 r d) (g147_154_43_46 r d) 39422 40372 (by decide +kernel)
theorem j9001 (r : Rules) (d : Data r) : r.good 39422 40083 811 954 780 :=
  r.join (j9000 r d) (g154_161_41_43 r d) 39422 40083 (by decide +kernel)
theorem j9002 (r : Rules) (d : Data r) : r.good 39422 40083 719 954 1200 :=
  r.join (j8999 r d) (j9001 r d) 39422 40083 (by decide +kernel)
theorem j9003 (r : Rules) (d : Data r) : r.good 39254 40520 967 1104 880 :=
  r.join (g161_173_38_41 r d) (g173_184_35_38 r d) 39254 40520 (by decide +kernel)
theorem j9004 (r : Rules) (d : Data r) : r.good 38973 40357 1109 1292 981 :=
  r.join (g184_193_33_36 r d) (g193_209_30_33 r d) 38973 40357 (by decide +kernel)
theorem j9005 (r : Rules) (d : Data r) : r.good 39286 40860 1409 1622 1393 :=
  r.join (g221_239_26_28 r d) (g239_256_24_26 r d) 39286 40860 (by decide +kernel)
theorem j9006 (r : Rules) (d : Data r) : r.good 39286 40206 1297 1622 1891 :=
  r.join (g209_221_28_30 r d) (j9005 r d) 39286 40206 (by decide +kernel)
theorem j9007 (r : Rules) (d : Data r) : r.good 39286 40206 1109 1622 2872 :=
  r.join (j9004 r d) (j9006 r d) 39286 40206 (by decide +kernel)
theorem j9008 (r : Rules) (d : Data r) : r.good 39286 40206 967 1622 3752 :=
  r.join (j9003 r d) (j9007 r d) 39286 40206 (by decide +kernel)
theorem j9009 (r : Rules) (d : Data r) : r.good 39422 40083 719 1622 4952 :=
  r.join (j9002 r d) (j9008 r d) 39422 40083 (by decide +kernel)
theorem j9010 (r : Rules) (d : Data r) : r.good 39422 39942 617 1622 5475 :=
  r.join (j8997 r d) (j9009 r d) 39422 39942 (by decide +kernel)
theorem j9011 (r : Rules) (d : Data r) : r.good 39422 39942 617 3674 16946 :=
  r.join (j9010 r d) (j8985 r d) 39422 39942 (by decide +kernel)
theorem j9012 (r : Rules) (d : Data r) : r.good 39422 39942 617 8168 42516 :=
  r.join (j9011 r d) (j8957 r d) 39422 39942 (by decide +kernel)
theorem j9013 (r : Rules) (d : Data r) : r.good 39422 39942 617 17882 98319 :=
  r.join (j9012 r d) (j8989 r d) 39422 39942 (by decide +kernel)
theorem j9014 (r : Rules) (d : Data r) : r.good 39422 39942 617 38892 219157 :=
  r.join (j9013 r d) (j8993 r d) 39422 39942 (by decide +kernel)
theorem j9015 (r : Rules) (d : Data r) : r.good 39451 39942 617 39452 222574 :=
  r.join (j9014 r d) (g4096_4152_1_1 r d) 39451 39942 (by decide +kernel)
theorem block228 (r : Rules) (d : Data r) : r.cover 39452 39939 :=
  r.finish (j9015 r d) 39452 39939 50 (by decide +kernel)
theorem j9016 (r : Rules) (d : Data r) : r.good 39704 40768 659 710 263 :=
  r.join (g118_123_58_61 r d) (g123_126_56_58 r d) 39704 40768 (by decide +kernel)
theorem j9017 (r : Rules) (d : Data r) : r.good 39833 40768 631 710 449 :=
  r.join (g113_118_61_64 r d) (j9016 r d) 39833 40768 (by decide +kernel)
theorem j9018 (r : Rules) (d : Data r) : r.good 39641 40553 751 810 230 :=
  r.join (g131_135_51_53 r d) (g135_139_49_52 r d) 39641 40553 (by decide +kernel)
theorem j9019 (r : Rules) (d : Data r) : r.good 39641 40553 719 810 420 :=
  r.join (g126_131_53_56 r d) (j9018 r d) 39641 40553 (by decide +kernel)
theorem j9020 (r : Rules) (d : Data r) : r.good 39908 40549 811 908 544 :=
  r.join (g139_147_46_49 r d) (g147_154_44_47 r d) 39908 40549 (by decide +kernel)
theorem j9021 (r : Rules) (d : Data r) : r.good 39254 40613 911 1034 714 :=
  r.join (g154_161_41_44 r d) (g161_173_38_41 r d) 39254 40613 (by decide +kernel)
theorem j9022 (r : Rules) (d : Data r) : r.good 39908 40549 811 1034 1258 :=
  r.join (j9020 r d) (j9021 r d) 39908 40549 (by decide +kernel)
theorem j9023 (r : Rules) (d : Data r) : r.good 39908 40549 719 1034 1678 :=
  r.join (j9019 r d) (j9022 r d) 39908 40549 (by decide +kernel)
theorem j9024 (r : Rules) (d : Data r) : r.good 39630 40820 1187 1322 864 :=
  r.join (g193_201_32_34 r d) (g201_215_30_32 r d) 39630 40820 (by decide +kernel)
theorem j9025 (r : Rules) (d : Data r) : r.good 39630 40820 1109 1322 1229 :=
  r.join (g184_193_33_36 r d) (j9024 r d) 39630 40820 (by decide +kernel)
theorem j9026 (r : Rules) (d : Data r) : r.good 39806 41660 1439 1622 1183 :=
  r.join (g226_241_26_28 r d) (g241_256_24_26 r d) 39806 41660 (by decide +kernel)
theorem j9027 (r : Rules) (d : Data r) : r.good 39806 41136 1327 1622 1642 :=
  r.join (g215_226_27_30 r d) (j9026 r d) 39806 41136 (by decide +kernel)
theorem j9028 (r : Rules) (d : Data r) : r.good 39806 40820 1109 1622 2871 :=
  r.join (j9025 r d) (j9027 r d) 39806 40820 (by decide +kernel)
theorem j9029 (r : Rules) (d : Data r) : r.good 39806 40520 1039 1622 3273 :=
  r.join (g173_184_36_38 r d) (j9028 r d) 39806 40520 (by decide +kernel)
theorem j9030 (r : Rules) (d : Data r) : r.good 39908 40520 719 1622 4951 :=
  r.join (j9023 r d) (j9029 r d) 39908 40520 (by decide +kernel)
theorem j9031 (r : Rules) (d : Data r) : r.good 39908 40520 631 1622 5400 :=
  r.join (j9017 r d) (j9030 r d) 39908 40520 (by decide +kernel)
theorem j9032 (r : Rules) (d : Data r) : r.good 39881 40674 1627 2100 2608 :=
  r.join (g256_288_21_24 r d) (g288_316_19_21 r d) 39881 40674 (by decide +kernel)
theorem j9033 (r : Rules) (d : Data r) : r.good 39881 40674 1627 2474 4796 :=
  r.join (j9032 r d) (g316_365_16_19 r d) 39881 40674 (by decide +kernel)
theorem j9034 (r : Rules) (d : Data r) : r.good 39012 41654 2777 3674 5127 :=
  r.join (g402_457_12_14 r d) (g457_512_10_12 r d) 39012 41654 (by decide +kernel)
theorem j9035 (r : Rules) (d : Data r) : r.good 39012 41654 2477 3674 6763 :=
  r.join (g365_402_14_16 r d) (j9034 r d) 39012 41654 (by decide +kernel)
theorem j9036 (r : Rules) (d : Data r) : r.good 39881 40674 1627 3674 11559 :=
  r.join (j9033 r d) (j9035 r d) 39881 40674 (by decide +kernel)
theorem j9037 (r : Rules) (d : Data r) : r.good 39908 40520 631 3674 16959 :=
  r.join (j9031 r d) (j9036 r d) 39908 40520 (by decide +kernel)
theorem j9038 (r : Rules) (d : Data r) : r.good 39908 40446 631 8168 42529 :=
  r.join (j9037 r d) (j8957 r d) 39908 40446 (by decide +kernel)
theorem j9039 (r : Rules) (d : Data r) : r.good 39908 40446 631 17882 98332 :=
  r.join (j9038 r d) (j8989 r d) 39908 40446 (by decide +kernel)
theorem j9040 (r : Rules) (d : Data r) : r.good 39908 40446 631 38892 219170 :=
  r.join (j9039 r d) (j8993 r d) 39908 40446 (by decide +kernel)
theorem j9041 (r : Rules) (d : Data r) : r.good 39937 40446 631 39938 225337 :=
  r.join (j9040 r d) (g4096_4197_1_1 r d) 39937 40446 (by decide +kernel)
theorem block229 (r : Rules) (d : Data r) : r.cover 39940 40426 :=
  r.finish (j9041 r d) 39940 40426 50 (by decide +kernel)
theorem j9042 (r : Rules) (d : Data r) : r.good 40413 41459 659 710 263 :=
  r.join (g118_123_59_62 r d) (g123_126_57_59 r d) 40413 41459 (by decide +kernel)
theorem j9043 (r : Rules) (d : Data r) : r.good 40413 41014 631 710 449 :=
  r.join (g113_118_61_64 r d) (j9042 r d) 40413 41014 (by decide +kernel)
theorem j9044 (r : Rules) (d : Data r) : r.good 39988 40968 751 810 230 :=
  r.join (g131_135_52_54 r d) (g135_139_49_52 r d) 39988 40968 (by decide +kernel)
theorem j9045 (r : Rules) (d : Data r) : r.good 40122 40968 719 810 420 :=
  r.join (g126_131_54_56 r d) (j9044 r d) 40122 40968 (by decide +kernel)
theorem j9046 (r : Rules) (d : Data r) : r.good 40279 41231 811 908 544 :=
  r.join (g139_147_47_50 r d) (g147_154_44_47 r d) 40279 41231 (by decide +kernel)
theorem j9047 (r : Rules) (d : Data r) : r.good 40279 40994 811 954 820 :=
  r.join (j9046 r d) (g154_161_42_44 r d) 40279 40994 (by decide +kernel)
theorem j9048 (r : Rules) (d : Data r) : r.good 40279 40968 719 954 1240 :=
  r.join (j9045 r d) (j9047 r d) 40279 40968 (by decide +kernel)
theorem j9049 (r : Rules) (d : Data r) : r.good 40287 41559 967 1104 880 :=
  r.join (g161_173_39_42 r d) (g173_184_36_39 r d) 40287 41559 (by decide +kernel)
theorem j9050 (r : Rules) (d : Data r) : r.good 40154 41032 1109 1292 1022 :=
  r.join (g184_193_34_36 r d) (g193_209_31_34 r d) 40154 41032 (by decide +kernel)
theorem j9051 (r : Rules) (d : Data r) : r.good 39286 41120 1409 1622 1393 :=
  r.join (g221_239_26_29 r d) (g239_256_24_26 r d) 39286 41120 (by decide +kernel)
theorem j9052 (r : Rules) (d : Data r) : r.good 39286 41120 1297 1622 1891 :=
  r.join (g209_221_28_31 r d) (j9051 r d) 39286 41120 (by decide +kernel)
theorem j9053 (r : Rules) (d : Data r) : r.good 40154 41032 1109 1622 2913 :=
  r.join (j9050 r d) (j9052 r d) 40154 41032 (by decide +kernel)
theorem j9054 (r : Rules) (d : Data r) : r.good 40287 41032 967 1622 3793 :=
  r.join (j9049 r d) (j9053 r d) 40287 41032 (by decide +kernel)
theorem j9055 (r : Rules) (d : Data r) : r.good 40287 40968 719 1622 5033 :=
  r.join (j9048 r d) (j9054 r d) 40287 40968 (by decide +kernel)
theorem j9056 (r : Rules) (d : Data r) : r.good 40413 40968 631 1622 5482 :=
  r.join (j9043 r d) (j9055 r d) 40413 40968 (by decide +kernel)
theorem j9057 (r : Rules) (d : Data r) : r.good 40319 42215 1627 2000 1903 :=
  r.join (g256_272_23_25 r d) (g272_302_20_23 r d) 40319 42215 (by decide +kernel)
theorem j9058 (r : Rules) (d : Data r) : r.good 39834 42062 2003 2580 3256 :=
  r.join (g302_329_18_20 r d) (g329_375_15_18 r d) 39834 42062 (by decide +kernel)
theorem j9059 (r : Rules) (d : Data r) : r.good 40319 42062 1627 2580 5159 :=
  r.join (j9057 r d) (j9058 r d) 40319 42062 (by decide +kernel)
theorem j9060 (r : Rules) (d : Data r) : r.good 40403 41455 2591 3674 6312 :=
  r.join (g375_444_12_15 r d) (g444_512_11_13 r d) 40403 41455 (by decide +kernel)
theorem j9061 (r : Rules) (d : Data r) : r.good 40403 41455 1627 3674 11471 :=
  r.join (j9059 r d) (j9060 r d) 40403 41455 (by decide +kernel)
theorem j9062 (r : Rules) (d : Data r) : r.good 40413 40968 631 3674 16953 :=
  r.join (j9056 r d) (j9061 r d) 40413 40968 (by decide +kernel)
theorem j9063 (r : Rules) (d : Data r) : r.good 38072 43046 3677 5852 12497 :=
  r.join (g512_640_8_11 r d) (g640_768_6_8 r d) 38072 43046 (by decide +kernel)
theorem j9064 (r : Rules) (d : Data r) : r.good 38072 40998 3677 8168 25570 :=
  r.join (j9063 r d) (g768_1024_4_6 r d) 38072 40998 (by decide +kernel)
theorem j9065 (r : Rules) (d : Data r) : r.good 40413 40968 631 8168 42523 :=
  r.join (j9062 r d) (j9064 r d) 40413 40968 (by decide +kernel)
theorem j9066 (r : Rules) (d : Data r) : r.good 38733 41907 8171 12912 27334 :=
  r.join (g1024_1280_3_5 r d) (g1280_1536_3_3 r d) 38733 41907 (by decide +kernel)
theorem j9067 (r : Rules) (d : Data r) : r.good 38733 41907 8171 17882 55803 :=
  r.join (j9066 r d) (j8959 r d) 38733 41907 (by decide +kernel)
theorem j9068 (r : Rules) (d : Data r) : r.good 40413 40968 631 17882 98326 :=
  r.join (j9065 r d) (j9067 r d) 40413 40968 (by decide +kernel)
theorem j9069 (r : Rules) (d : Data r) : r.good 22961 53672 17891 22962 29314 :=
  r.join (g2048_2304_1_2 r d) (g2304_2560_1_2 r d) 22961 53672 (by decide +kernel)
theorem j9070 (r : Rules) (d : Data r) : r.good 28183 45925 17891 28184 59293 :=
  r.join (j9069 r d) (j8389 r d) 28183 45925 (by decide +kernel)
theorem j9071 (r : Rules) (d : Data r) : r.good 38891 45925 17891 38892 120838 :=
  r.join (j9070 r d) (j8992 r d) 38891 45925 (by decide +kernel)
theorem j9072 (r : Rules) (d : Data r) : r.good 40413 40968 631 38892 219164 :=
  r.join (j9068 r d) (j9071 r d) 40413 40968 (by decide +kernel)
theorem j9073 (r : Rules) (d : Data r) : r.good 40427 40968 631 40428 227778 :=
  r.join (j9072 r d) (g4096_4237_1_1 r d) 40427 40968 (by decide +kernel)
theorem block230 (r : Rules) (d : Data r) : r.cover 40427 40914 :=
  r.finish (j9073 r d) 40427 40914 50 (by decide +kernel)
theorem j9074 (r : Rules) (d : Data r) : r.good 40769 41642 661 720 225 :=
  r.join (g119_124_59_62 r d) (g124_127_56_59 r d) 40769 41642 (by decide +kernel)
theorem j9075 (r : Rules) (d : Data r) : r.good 40858 41642 641 720 411 :=
  r.join (g114_119_62_64 r d) (j9074 r d) 40858 41642 (by decide +kernel)
theorem j9076 (r : Rules) (d : Data r) : r.good 40621 41634 757 830 346 :=
  r.join (g132_136_52_54 r d) (g136_144_49_52 r d) 40621 41634 (by decide +kernel)
theorem j9077 (r : Rules) (d : Data r) : r.good 40621 41438 727 830 536 :=
  r.join (g127_132_54_56 r d) (j9076 r d) 40621 41438 (by decide +kernel)
theorem j9078 (r : Rules) (d : Data r) : r.good 40526 41500 839 938 548 :=
  r.join (g144_151_46_49 r d) (g151_158_43_46 r d) 40526 41500 (by decide +kernel)
theorem j9079 (r : Rules) (d : Data r) : r.good 40840 41403 839 1022 1064 :=
  r.join (j9078 r d) (g158_171_40_43 r d) 40840 41403 (by decide +kernel)
theorem j9080 (r : Rules) (d : Data r) : r.good 40840 41403 727 1022 1600 :=
  r.join (j9077 r d) (j9079 r d) 40840 41403 (by decide +kernel)
theorem j9081 (r : Rules) (d : Data r) : r.good 40441 41685 1031 1172 847 :=
  r.join (g171_182_37_40 r d) (g182_192_34_37 r d) 40441 41685 (by decide +kernel)
theorem j9082 (r : Rules) (d : Data r) : r.good 40889 41853 1181 1320 822 :=
  r.join (g192_200_33_35 r d) (g200_214_31_33 r d) 40889 41853 (by decide +kernel)
theorem j9083 (r : Rules) (d : Data r) : r.good 40525 41556 1321 1622 1685 :=
  r.join (g214_225_28_31 r d) (g225_256_25_28 r d) 40525 41556 (by decide +kernel)
theorem j9084 (r : Rules) (d : Data r) : r.good 40889 41556 1181 1622 2507 :=
  r.join (j9082 r d) (j9083 r d) 40889 41556 (by decide +kernel)
theorem j9085 (r : Rules) (d : Data r) : r.good 40889 41556 1031 1622 3354 :=
  r.join (j9081 r d) (j9084 r d) 40889 41556 (by decide +kernel)
theorem j9086 (r : Rules) (d : Data r) : r.good 40889 41403 727 1622 4954 :=
  r.join (j9080 r d) (j9085 r d) 40889 41403 (by decide +kernel)
theorem j9087 (r : Rules) (d : Data r) : r.good 40889 41403 641 1622 5365 :=
  r.join (j9075 r d) (j9086 r d) 40889 41403 (by decide +kernel)
theorem j9088 (r : Rules) (d : Data r) : r.good 40681 42062 1627 2394 4257 :=
  r.join (j9057 r d) (g302_355_17_20 r d) 40681 42062 (by decide +kernel)
theorem j9089 (r : Rules) (d : Data r) : r.good 40403 41872 2719 3674 5446 :=
  r.join (g395_454_12_15 r d) (g454_512_11_12 r d) 40403 41872 (by decide +kernel)
theorem j9090 (r : Rules) (d : Data r) : r.good 40695 41872 2399 3674 7213 :=
  r.join (g355_395_15_17 r d) (j9089 r d) 40695 41872 (by decide +kernel)
theorem j9091 (r : Rules) (d : Data r) : r.good 40695 41872 1627 3674 11470 :=
  r.join (j9088 r d) (j9090 r d) 40695 41872 (by decide +kernel)
theorem j9092 (r : Rules) (d : Data r) : r.good 40889 41403 641 3674 16835 :=
  r.join (j9087 r d) (j9091 r d) 40889 41403 (by decide +kernel)
theorem j9093 (r : Rules) (d : Data r) : r.good 40835 43046 3677 8168 25570 :=
  r.join (j9063 r d) (g768_1024_5_7 r d) 40835 43046 (by decide +kernel)
theorem j9094 (r : Rules) (d : Data r) : r.good 40889 41403 641 8168 42405 :=
  r.join (j9092 r d) (j9093 r d) 40889 41403 (by decide +kernel)
theorem j9095 (r : Rules) (d : Data r) : r.good 40889 41403 641 17882 98208 :=
  r.join (j9094 r d) (j9067 r d) 40889 41403 (by decide +kernel)
theorem j9096 (r : Rules) (d : Data r) : r.good 40798 53672 17891 22962 29314 :=
  r.join (g2048_2304_2_2 r d) (g2304_2560_1_2 r d) 40798 53672 (by decide +kernel)
theorem j9097 (r : Rules) (d : Data r) : r.good 40798 45925 17891 28184 59293 :=
  r.join (j9096 r d) (j8389 r d) 40798 45925 (by decide +kernel)
theorem j9098 (r : Rules) (d : Data r) : r.good 40798 45925 17891 38892 120838 :=
  r.join (j9097 r d) (j8992 r d) 40798 45925 (by decide +kernel)
theorem j9099 (r : Rules) (d : Data r) : r.good 40889 41403 641 38892 219046 :=
  r.join (j9095 r d) (j9098 r d) 40889 41403 (by decide +kernel)
theorem j9100 (r : Rules) (d : Data r) : r.good 40903 41403 641 40904 230478 :=
  r.join (j9099 r d) (g4096_4283_1_1 r d) 40903 41403 (by decide +kernel)
theorem block231 (r : Rules) (d : Data r) : r.cover 40915 41401 :=
  r.finish (j9100 r d) 40915 41401 51 (by decide +kernel)
theorem j9101 (r : Rules) (d : Data r) : r.good 41122 41973 647 710 338 :=
  r.join (g116_121_61_64 r d) (g121_126_58_61 r d) 41122 41973 (by decide +kernel)
theorem j9102 (r : Rules) (d : Data r) : r.good 41259 42055 751 810 229 :=
  r.join (g131_135_53_55 r d) (g135_139_51_54 r d) 41259 42055 (by decide +kernel)
theorem j9103 (r : Rules) (d : Data r) : r.good 41259 42055 719 810 381 :=
  r.join (g126_131_55_58 r d) (j9102 r d) 41259 42055 (by decide +kernel)
theorem j9104 (r : Rules) (d : Data r) : r.good 41136 42090 811 908 544 :=
  r.join (g139_147_48_51 r d) (g147_154_45_48 r d) 41136 42090 (by decide +kernel)
theorem j9105 (r : Rules) (d : Data r) : r.good 41136 41905 811 954 820 :=
  r.join (j9104 r d) (g154_161_43_45 r d) 41136 41905 (by decide +kernel)
theorem j9106 (r : Rules) (d : Data r) : r.good 41259 41905 719 954 1201 :=
  r.join (j9103 r d) (j9105 r d) 41259 41905 (by decide +kernel)
theorem j9107 (r : Rules) (d : Data r) : r.good 41320 42547 967 1104 920 :=
  r.join (g161_173_40_43 r d) (g173_184_37_40 r d) 41320 42547 (by decide +kernel)
theorem j9108 (r : Rules) (d : Data r) : r.good 41335 42141 1109 1292 981 :=
  r.join (g184_193_35_37 r d) (g193_209_32_35 r d) 41335 42141 (by decide +kernel)
theorem j9109 (r : Rules) (d : Data r) : r.good 40797 42269 1409 1622 1393 :=
  r.join (g221_239_27_29 r d) (g239_256_25_27 r d) 40797 42269 (by decide +kernel)
theorem j9110 (r : Rules) (d : Data r) : r.good 40797 42269 1297 1622 1850 :=
  r.join (g209_221_29_32 r d) (j9109 r d) 40797 42269 (by decide +kernel)
theorem j9111 (r : Rules) (d : Data r) : r.good 41335 42141 1109 1622 2831 :=
  r.join (j9108 r d) (j9110 r d) 41335 42141 (by decide +kernel)
theorem j9112 (r : Rules) (d : Data r) : r.good 41335 42141 967 1622 3751 :=
  r.join (j9107 r d) (j9111 r d) 41335 42141 (by decide +kernel)
theorem j9113 (r : Rules) (d : Data r) : r.good 41335 41905 719 1622 4952 :=
  r.join (j9106 r d) (j9112 r d) 41335 41905 (by decide +kernel)
theorem j9114 (r : Rules) (d : Data r) : r.good 41335 41905 647 1622 5290 :=
  r.join (j9101 r d) (j9113 r d) 41335 41905 (by decide +kernel)
theorem j9115 (r : Rules) (d : Data r) : r.good 41338 42301 1627 2100 2564 :=
  r.join (g256_288_22_25 r d) (g288_316_19_22 r d) 41338 42301 (by decide +kernel)
theorem j9116 (r : Rules) (d : Data r) : r.good 41338 42219 1627 2474 4752 :=
  r.join (j9115 r d) (g316_365_16_19 r d) 41338 42219 (by decide +kernel)
theorem j9117 (r : Rules) (d : Data r) : r.good 40403 42108 2477 3674 6764 :=
  r.join (g365_439_13_16 r d) (g439_512_11_13 r d) 40403 42108 (by decide +kernel)
theorem j9118 (r : Rules) (d : Data r) : r.good 41338 42108 1627 3674 11516 :=
  r.join (j9116 r d) (j9117 r d) 41338 42108 (by decide +kernel)
theorem j9119 (r : Rules) (d : Data r) : r.good 41338 41905 647 3674 16806 :=
  r.join (j9114 r d) (j9118 r d) 41338 41905 (by decide +kernel)
theorem j9120 (r : Rules) (d : Data r) : r.good 40957 43046 3677 5852 12497 :=
  r.join (g512_640_8_11 r d) (g640_768_7_8 r d) 40957 43046 (by decide +kernel)
theorem j9121 (r : Rules) (d : Data r) : r.good 40957 43046 3677 8168 25570 :=
  r.join (j9120 r d) (g768_1024_5_7 r d) 40957 43046 (by decide +kernel)
theorem j9122 (r : Rules) (d : Data r) : r.good 41338 41905 647 8168 42376 :=
  r.join (j9119 r d) (j9121 r d) 41338 41905 (by decide +kernel)
theorem j9123 (r : Rules) (d : Data r) : r.good 41338 41905 647 17882 98179 :=
  r.join (j9122 r d) (j9067 r d) 41338 41905 (by decide +kernel)
theorem j9124 (r : Rules) (d : Data r) : r.good 41338 41905 647 38892 219017 :=
  r.join (j9123 r d) (j9098 r d) 41338 41905 (by decide +kernel)
theorem j9125 (r : Rules) (d : Data r) : r.good 41399 41905 647 41400 233392 :=
  r.join (j9124 r d) (g4096_4331_1_1 r d) 41399 41905 (by decide +kernel)
theorem block232 (r : Rules) (d : Data r) : r.cover 41402 41889 :=
  r.finish (j9125 r d) 41402 41889 51 (by decide +kernel)
theorem j9126 (r : Rules) (d : Data r) : r.good 41359 42444 653 702 300 :=
  r.join (g117_122_61_64 r d) (g122_125_59_62 r d) 41359 42444 (by decide +kernel)
theorem j9127 (r : Rules) (d : Data r) : r.good 41855 43063 743 798 229 :=
  r.join (g130_134_55_57 r d) (g134_138_52_55 r d) 41855 43063 (by decide +kernel)
theorem j9128 (r : Rules) (d : Data r) : r.good 41855 42539 709 798 381 :=
  r.join (g125_130_56_59 r d) (j9127 r d) 41855 42539 (by decide +kernel)
theorem j9129 (r : Rules) (d : Data r) : r.good 41689 42628 857 948 548 :=
  r.join (g146_153_47_49 r d) (g153_160_44_46 r d) 41689 42628 (by decide +kernel)
theorem j9130 (r : Rules) (d : Data r) : r.good 41797 42628 809 948 819 :=
  r.join (g138_146_49_52 r d) (j9129 r d) 41797 42628 (by decide +kernel)
theorem j9131 (r : Rules) (d : Data r) : r.good 41797 42628 809 992 1057 :=
  r.join (j9130 r d) (g160_166_42_44 r d) 41797 42628 (by decide +kernel)
theorem j9132 (r : Rules) (d : Data r) : r.good 41855 42539 709 992 1438 :=
  r.join (j9128 r d) (j9131 r d) 41855 42539 (by decide +kernel)
theorem j9133 (r : Rules) (d : Data r) : r.good 41773 42759 997 1130 843 :=
  r.join (g166_178_39_42 r d) (g178_188_37_39 r d) 41773 42759 (by decide +kernel)
theorem j9134 (r : Rules) (d : Data r) : r.good 41696 42586 1151 1304 902 :=
  r.join (g188_197_34_36 r d) (g197_212_32_34 r d) 41696 42586 (by decide +kernel)
theorem j9135 (r : Rules) (d : Data r) : r.good 41121 42809 1427 1622 1310 :=
  r.join (g223_240_27_29 r d) (g240_256_25_27 r d) 41121 42809 (by decide +kernel)
theorem j9136 (r : Rules) (d : Data r) : r.good 41267 42809 1307 1622 1768 :=
  r.join (g212_223_29_32 r d) (j9135 r d) 41267 42809 (by decide +kernel)
theorem j9137 (r : Rules) (d : Data r) : r.good 41696 42586 1151 1622 2670 :=
  r.join (j9134 r d) (j9136 r d) 41696 42586 (by decide +kernel)
theorem j9138 (r : Rules) (d : Data r) : r.good 41773 42586 997 1622 3513 :=
  r.join (j9133 r d) (j9137 r d) 41773 42586 (by decide +kernel)
theorem j9139 (r : Rules) (d : Data r) : r.good 41855 42539 709 1622 4951 :=
  r.join (j9132 r d) (j9138 r d) 41855 42539 (by decide +kernel)
theorem j9140 (r : Rules) (d : Data r) : r.good 41855 42444 653 1622 5251 :=
  r.join (j9126 r d) (j9139 r d) 41855 42444 (by decide +kernel)
theorem j9141 (r : Rules) (d : Data r) : r.good 41294 43928 1627 1878 1335 :=
  r.join (g256_272_23_26 r d) (g272_287_22_24 r d) 41294 43928 (by decide +kernel)
theorem j9142 (r : Rules) (d : Data r) : r.good 41294 43216 1627 2100 2562 :=
  r.join (j9141 r d) (g287_316_19_22 r d) 41294 43216 (by decide +kernel)
theorem j9143 (r : Rules) (d : Data r) : r.good 41346 43870 2111 2660 3048 :=
  r.join (g316_341_18_20 r d) (g341_384_15_18 r d) 41346 43870 (by decide +kernel)
theorem j9144 (r : Rules) (d : Data r) : r.good 41346 43216 1627 2660 5610 :=
  r.join (j9142 r d) (j9143 r d) 41346 43216 (by decide +kernel)
theorem j9145 (r : Rules) (d : Data r) : r.good 41197 42607 2663 3674 5903 :=
  r.join (g384_448_13_15 r d) (g448_512_11_13 r d) 41197 42607 (by decide +kernel)
theorem j9146 (r : Rules) (d : Data r) : r.good 41346 42607 1627 3674 11513 :=
  r.join (j9144 r d) (j9145 r d) 41346 42607 (by decide +kernel)
theorem j9147 (r : Rules) (d : Data r) : r.good 41855 42444 653 3674 16764 :=
  r.join (j9140 r d) (j9146 r d) 41855 42444 (by decide +kernel)
theorem j9148 (r : Rules) (d : Data r) : r.good 41855 42444 653 8168 42334 :=
  r.join (j9147 r d) (j9121 r d) 41855 42444 (by decide +kernel)
theorem j9149 (r : Rules) (d : Data r) : r.good 41852 49025 8171 12912 27334 :=
  r.join (g1024_1280_4_5 r d) (g1280_1536_3_4 r d) 41852 49025 (by decide +kernel)
theorem j9150 (r : Rules) (d : Data r) : r.good 41852 46076 8171 17882 55803 :=
  r.join (j9149 r d) (j8959 r d) 41852 46076 (by decide +kernel)
theorem j9151 (r : Rules) (d : Data r) : r.good 41855 42444 653 17882 98137 :=
  r.join (j9148 r d) (j9150 r d) 41855 42444 (by decide +kernel)
theorem j9152 (r : Rules) (d : Data r) : r.good 41855 42444 653 38892 218975 :=
  r.join (j9151 r d) (j9098 r d) 41855 42444 (by decide +kernel)
theorem j9153 (r : Rules) (d : Data r) : r.good 41887 77805 38903 41888 17197 :=
  r.join (g4096_4352_1_1 r d) (g4352_4377_1_1 r d) 41887 77805 (by decide +kernel)
theorem j9154 (r : Rules) (d : Data r) : r.good 41887 42444 653 41888 236172 :=
  r.join (j9152 r d) (j9153 r d) 41887 42444 (by decide +kernel)
theorem block233 (r : Rules) (d : Data r) : r.cover 41890 42376 :=
  r.finish (j9154 r d) 41890 42376 51 (by decide +kernel)
theorem j9155 (r : Rules) (d : Data r) : r.good 42151 42964 661 720 263 :=
  r.join (g119_124_61_64 r d) (g124_127_58_61 r d) 42151 42964 (by decide +kernel)
theorem j9156 (r : Rules) (d : Data r) : r.good 42279 43148 757 830 384 :=
  r.join (g132_136_54_56 r d) (g136_144_51_54 r d) 42279 43148 (by decide +kernel)
theorem j9157 (r : Rules) (d : Data r) : r.good 42279 42892 727 830 574 :=
  r.join (g127_132_56_58 r d) (j9156 r d) 42279 42892 (by decide +kernel)
theorem j9158 (r : Rules) (d : Data r) : r.good 42288 43266 839 938 468 :=
  r.join (g144_151_48_51 r d) (g151_158_45_48 r d) 42288 43266 (by decide +kernel)
theorem j9159 (r : Rules) (d : Data r) : r.good 42288 43266 839 984 745 :=
  r.join (j9158 r d) (g158_165_43_45 r d) 42288 43266 (by decide +kernel)
theorem j9160 (r : Rules) (d : Data r) : r.good 42288 42892 727 984 1319 :=
  r.join (j9157 r d) (j9159 r d) 42288 42892 (by decide +kernel)
theorem j9161 (r : Rules) (d : Data r) : r.good 42156 43301 1031 1172 766 :=
  r.join (g171_182_38_41 r d) (g182_192_36_39 r d) 42156 43301 (by decide +kernel)
theorem j9162 (r : Rules) (d : Data r) : r.good 42156 43301 991 1172 1005 :=
  r.join (g165_171_41_43 r d) (j9161 r d) 42156 43301 (by decide +kernel)
theorem j9163 (r : Rules) (d : Data r) : r.good 42208 43084 1181 1320 822 :=
  r.join (g192_200_34_36 r d) (g200_214_32_34 r d) 42208 43084 (by decide +kernel)
theorem j9164 (r : Rules) (d : Data r) : r.good 42146 42989 1321 1622 1685 :=
  r.join (g214_225_29_32 r d) (g225_256_26_29 r d) 42146 42989 (by decide +kernel)
theorem j9165 (r : Rules) (d : Data r) : r.good 42208 42989 1181 1622 2507 :=
  r.join (j9163 r d) (j9164 r d) 42208 42989 (by decide +kernel)
theorem j9166 (r : Rules) (d : Data r) : r.good 42208 42989 991 1622 3512 :=
  r.join (j9162 r d) (j9165 r d) 42208 42989 (by decide +kernel)
theorem j9167 (r : Rules) (d : Data r) : r.good 42288 42892 727 1622 4831 :=
  r.join (j9160 r d) (j9166 r d) 42288 42892 (by decide +kernel)
theorem j9168 (r : Rules) (d : Data r) : r.good 42288 42892 661 1622 5094 :=
  r.join (j9155 r d) (j9167 r d) 42288 42892 (by decide +kernel)
theorem j9169 (r : Rules) (d : Data r) : r.good 42072 43928 1627 2000 1903 :=
  r.join (g256_272_24_26 r d) (g272_302_21_24 r d) 42072 43928 (by decide +kernel)
theorem j9170 (r : Rules) (d : Data r) : r.good 42047 44065 2003 2580 3256 :=
  r.join (g302_329_19_21 r d) (g329_375_16_19 r d) 42047 44065 (by decide +kernel)
theorem j9171 (r : Rules) (d : Data r) : r.good 42072 43928 1627 2580 5159 :=
  r.join (j9169 r d) (j9170 r d) 42072 43928 (by decide +kernel)
theorem j9172 (r : Rules) (d : Data r) : r.good 40573 43917 2591 3674 6312 :=
  r.join (g375_444_13_16 r d) (g444_512_11_13 r d) 40573 43917 (by decide +kernel)
theorem j9173 (r : Rules) (d : Data r) : r.good 42072 43917 1627 3674 11471 :=
  r.join (j9171 r d) (j9172 r d) 42072 43917 (by decide +kernel)
theorem j9174 (r : Rules) (d : Data r) : r.good 42288 42892 661 3674 16565 :=
  r.join (j9168 r d) (j9173 r d) 42288 42892 (by decide +kernel)
theorem j9175 (r : Rules) (d : Data r) : r.good 42288 42892 661 8168 42135 :=
  r.join (j9174 r d) (j9121 r d) 42288 42892 (by decide +kernel)
theorem j9176 (r : Rules) (d : Data r) : r.good 42288 42892 661 17882 97938 :=
  r.join (j9175 r d) (j9150 r d) 42288 42892 (by decide +kernel)
theorem j9177 (r : Rules) (d : Data r) : r.good 42288 42892 661 38892 218776 :=
  r.join (j9176 r d) (j9098 r d) 42288 42892 (by decide +kernel)
theorem j9178 (r : Rules) (d : Data r) : r.good 42373 77805 38903 42374 20331 :=
  r.join (g4096_4352_1_1 r d) (g4352_4428_1_1 r d) 42373 77805 (by decide +kernel)
theorem j9179 (r : Rules) (d : Data r) : r.good 42373 42892 661 42374 239107 :=
  r.join (j9177 r d) (j9178 r d) 42373 42892 (by decide +kernel)
theorem block234 (r : Rules) (d : Data r) : r.cover 42377 42864 :=
  r.finish (j9179 r d) 42377 42864 51 (by decide +kernel)
theorem j9180 (r : Rules) (d : Data r) : r.good 42616 43832 743 798 267 :=
  r.join (g130_134_56_58 r d) (g134_138_53_56 r d) 42616 43832 (by decide +kernel)
theorem j9181 (r : Rules) (d : Data r) : r.good 42862 43832 709 798 381 :=
  r.join (g125_130_58_61 r d) (j9180 r d) 42862 43832 (by decide +kernel)
theorem j9182 (r : Rules) (d : Data r) : r.good 42615 43535 857 948 548 :=
  r.join (g146_153_48_50 r d) (g153_160_45_47 r d) 42615 43535 (by decide +kernel)
theorem j9183 (r : Rules) (d : Data r) : r.good 42650 43535 809 948 858 :=
  r.join (g138_146_50_53 r d) (j9182 r d) 42650 43535 (by decide +kernel)
theorem j9184 (r : Rules) (d : Data r) : r.good 42650 43535 809 992 1096 :=
  r.join (j9183 r d) (g160_166_43_45 r d) 42650 43535 (by decide +kernel)
theorem j9185 (r : Rules) (d : Data r) : r.good 42862 43535 709 992 1477 :=
  r.join (j9181 r d) (j9184 r d) 42862 43535 (by decide +kernel)
theorem j9186 (r : Rules) (d : Data r) : r.good 42520 43828 997 1130 843 :=
  r.join (g166_178_40_43 r d) (g178_188_37_40 r d) 42520 43828 (by decide +kernel)
theorem j9187 (r : Rules) (d : Data r) : r.good 42455 43737 1151 1304 902 :=
  r.join (g188_197_35_37 r d) (g197_212_32_35 r d) 42455 43737 (by decide +kernel)
theorem j9188 (r : Rules) (d : Data r) : r.good 42644 44236 1427 1622 1310 :=
  r.join (g223_240_28_30 r d) (g240_256_26_28 r d) 42644 44236 (by decide +kernel)
theorem j9189 (r : Rules) (d : Data r) : r.good 42690 44236 1307 1622 1768 :=
  r.join (g212_223_30_33 r d) (j9188 r d) 42690 44236 (by decide +kernel)
theorem j9190 (r : Rules) (d : Data r) : r.good 42690 43737 1151 1622 2670 :=
  r.join (j9187 r d) (j9189 r d) 42690 43737 (by decide +kernel)
theorem j9191 (r : Rules) (d : Data r) : r.good 42690 43737 997 1622 3513 :=
  r.join (j9186 r d) (j9190 r d) 42690 43737 (by decide +kernel)
theorem j9192 (r : Rules) (d : Data r) : r.good 42862 43535 709 1622 4990 :=
  r.join (j9185 r d) (j9191 r d) 42862 43535 (by decide +kernel)
theorem j9193 (r : Rules) (d : Data r) : r.good 42862 43535 673 1622 5140 :=
  r.join (g120_125_61_64 r d) (j9192 r d) 42862 43535 (by decide +kernel)
theorem j9194 (r : Rules) (d : Data r) : r.good 42862 43535 673 3674 16611 :=
  r.join (j9193 r d) (j9173 r d) 42862 43535 (by decide +kernel)
theorem j9195 (r : Rules) (d : Data r) : r.good 42831 44123 3677 5852 12497 :=
  r.join (g512_640_9_11 r d) (g640_768_7_9 r d) 42831 44123 (by decide +kernel)
theorem j9196 (r : Rules) (d : Data r) : r.good 42831 44123 3677 8168 25570 :=
  r.join (j9195 r d) (g768_1024_5_7 r d) 42831 44123 (by decide +kernel)
theorem j9197 (r : Rules) (d : Data r) : r.good 42862 43535 673 8168 42181 :=
  r.join (j9194 r d) (j9196 r d) 42862 43535 (by decide +kernel)
theorem j9198 (r : Rules) (d : Data r) : r.good 42862 43535 673 17882 97984 :=
  r.join (j9197 r d) (j9150 r d) 42862 43535 (by decide +kernel)
theorem j9199 (r : Rules) (d : Data r) : r.good 42862 43535 673 38892 218822 :=
  r.join (j9198 r d) (j9098 r d) 42862 43535 (by decide +kernel)
theorem j9200 (r : Rules) (d : Data r) : r.good 42863 77805 38903 42864 23653 :=
  r.join (g4096_4352_1_1 r d) (g4352_4482_1_1 r d) 42863 77805 (by decide +kernel)
theorem j9201 (r : Rules) (d : Data r) : r.good 42863 43535 673 42864 242475 :=
  r.join (j9199 r d) (j9200 r d) 42863 43535 (by decide +kernel)
theorem block235 (r : Rules) (d : Data r) : r.cover 42865 43351 :=
  r.finish (j9201 r d) 42865 43351 51 (by decide +kernel)
theorem j9202 (r : Rules) (d : Data r) : r.good 43029 44394 683 692 74 :=
  r.join (g122_123_63_64 r d) (g123_124_62_64 r d) 43029 44394 (by decide +kernel)
theorem j9203 (r : Rules) (d : Data r) : r.good 43249 44666 701 710 37 :=
  r.join (g124_125_61_63 r d) (g125_126_61_62 r d) 43249 44666 (by decide +kernel)
theorem j9204 (r : Rules) (d : Data r) : r.good 43249 44577 701 720 74 :=
  r.join (j9203 r d) (g126_127_60_61 r d) 43249 44577 (by decide +kernel)
theorem j9205 (r : Rules) (d : Data r) : r.good 43249 44394 683 720 148 :=
  r.join (j9202 r d) (j9204 r d) 43249 44394 (by decide +kernel)
theorem j9206 (r : Rules) (d : Data r) : r.good 43247 44339 727 744 114 :=
  r.join (g127_129_59_60 r d) (g129_131_58_59 r d) 43247 44339 (by decide +kernel)
theorem j9207 (r : Rules) (d : Data r) : r.good 43149 44662 757 762 76 :=
  r.join (g132_133_57_58 r d) (g133_134_56_58 r d) 43149 44662 (by decide +kernel)
theorem j9208 (r : Rules) (d : Data r) : r.good 43149 44662 751 762 114 :=
  r.join (g131_132_57_59 r d) (j9207 r d) 43149 44662 (by decide +kernel)
theorem j9209 (r : Rules) (d : Data r) : r.good 43247 44339 727 762 228 :=
  r.join (j9206 r d) (j9208 r d) 43247 44339 (by decide +kernel)
theorem j9210 (r : Rules) (d : Data r) : r.good 43285 44631 787 798 38 :=
  r.join (g136_137_55_56 r d) (g137_138_54_55 r d) 43285 44631 (by decide +kernel)
theorem j9211 (r : Rules) (d : Data r) : r.good 43285 44494 787 812 115 :=
  r.join (j9210 r d) (g138_140_53_54 r d) 43285 44494 (by decide +kernel)
theorem j9212 (r : Rules) (d : Data r) : r.good 43285 44333 787 830 270 :=
  r.join (j9211 r d) (g140_144_52_53 r d) 43285 44333 (by decide +kernel)
theorem j9213 (r : Rules) (d : Data r) : r.good 43288 44333 769 830 346 :=
  r.join (g134_136_56_57 r d) (j9212 r d) 43288 44333 (by decide +kernel)
theorem j9214 (r : Rules) (d : Data r) : r.good 43288 44333 769 840 384 :=
  r.join (j9213 r d) (g144_145_51_52 r d) 43288 44333 (by decide +kernel)
theorem j9215 (r : Rules) (d : Data r) : r.good 43288 44333 727 840 612 :=
  r.join (j9209 r d) (j9214 r d) 43288 44333 (by decide +kernel)
theorem j9216 (r : Rules) (d : Data r) : r.good 43267 44726 877 884 117 :=
  r.join (g149_151_49_50 r d) (g151_152_49_50 r d) 43267 44726 (by decide +kernel)
theorem j9217 (r : Rules) (d : Data r) : r.good 43267 44355 853 884 272 :=
  r.join (g145_149_50_51 r d) (j9216 r d) 43267 44355 (by decide +kernel)
theorem j9218 (r : Rules) (d : Data r) : r.good 43193 44442 907 920 78 :=
  r.join (g153_155_47_48 r d) (g155_156_47_48 r d) 43193 44442 (by decide +kernel)
theorem j9219 (r : Rules) (d : Data r) : r.good 43193 44349 887 920 117 :=
  r.join (g152_153_48_49 r d) (j9218 r d) 43193 44349 (by decide +kernel)
theorem j9220 (r : Rules) (d : Data r) : r.good 43286 44591 929 942 117 :=
  r.join (g156_158_46_47 r d) (g158_159_46_47 r d) 43286 44591 (by decide +kernel)
theorem j9221 (r : Rules) (d : Data r) : r.good 43286 44349 887 942 234 :=
  r.join (j9219 r d) (j9220 r d) 43286 44349 (by decide +kernel)
theorem j9222 (r : Rules) (d : Data r) : r.good 43286 44349 853 942 506 :=
  r.join (j9217 r d) (j9221 r d) 43286 44349 (by decide +kernel)
theorem j9223 (r : Rules) (d : Data r) : r.good 42988 44481 947 978 198 :=
  r.join (g159_161_45_46 r d) (g161_164_44_45 r d) 42988 44481 (by decide +kernel)
theorem j9224 (r : Rules) (d : Data r) : r.good 43252 44594 983 998 118 :=
  r.join (g164_165_44_45 r d) (g165_167_43_44 r d) 43252 44594 (by decide +kernel)
theorem j9225 (r : Rules) (d : Data r) : r.good 43252 44481 947 998 316 :=
  r.join (j9223 r d) (j9224 r d) 43252 44481 (by decide +kernel)
theorem j9226 (r : Rules) (d : Data r) : r.good 43286 44349 853 998 822 :=
  r.join (j9222 r d) (j9225 r d) 43286 44349 (by decide +kernel)
theorem j9227 (r : Rules) (d : Data r) : r.good 43288 44333 727 998 1434 :=
  r.join (j9215 r d) (j9226 r d) 43288 44333 (by decide +kernel)
theorem j9228 (r : Rules) (d : Data r) : r.good 43302 44395 1009 1032 199 :=
  r.join (g167_170_42_43 r d) (g170_172_42_43 r d) 43302 44395 (by decide +kernel)
theorem j9229 (r : Rules) (d : Data r) : r.good 43091 44418 1033 1052 160 :=
  r.join (g172_175_41_42 r d) (g175_176_41_42 r d) 43091 44418 (by decide +kernel)
theorem j9230 (r : Rules) (d : Data r) : r.good 43302 44395 1009 1052 359 :=
  r.join (j9228 r d) (j9229 r d) 43302 44395 (by decide +kernel)
theorem j9231 (r : Rules) (d : Data r) : r.good 43017 44561 1061 1104 321 :=
  r.join (g176_179_40_41 r d) (g179_184_39_40 r d) 43017 44561 (by decide +kernel)
theorem j9232 (r : Rules) (d : Data r) : r.good 42902 44359 1109 1130 121 :=
  r.join (g184_187_38_39 r d) (g187_188_38_39 r d) 42902 44359 (by decide +kernel)
theorem j9233 (r : Rules) (d : Data r) : r.good 43031 44359 1109 1164 243 :=
  r.join (j9232 r d) (g188_191_37_38 r d) 43031 44359 (by decide +kernel)
theorem j9234 (r : Rules) (d : Data r) : r.good 43031 44359 1061 1164 564 :=
  r.join (j9231 r d) (j9233 r d) 43031 44359 (by decide +kernel)
theorem j9235 (r : Rules) (d : Data r) : r.good 43302 44359 1009 1164 923 :=
  r.join (j9230 r d) (j9234 r d) 43302 44359 (by decide +kernel)
theorem j9236 (r : Rules) (d : Data r) : r.good 43295 44880 1213 1238 246 :=
  r.join (g196_200_35_36 r d) (g200_202_35_36 r d) 43295 44880 (by decide +kernel)
theorem j9237 (r : Rules) (d : Data r) : r.good 43295 44497 1171 1238 450 :=
  r.join (g191_196_36_37 r d) (j9236 r d) 43295 44497 (by decide +kernel)
theorem j9238 (r : Rules) (d : Data r) : r.good 43131 44845 1303 1328 165 :=
  r.join (g211_213_33_34 r d) (g213_216_32_33 r d) 43131 44845 (by decide +kernel)
theorem j9239 (r : Rules) (d : Data r) : r.good 43131 44694 1277 1328 454 :=
  r.join (g204_211_33_34 r d) (j9238 r d) 43131 44694 (by decide +kernel)
theorem j9240 (r : Rules) (d : Data r) : r.good 43131 44694 1249 1328 536 :=
  r.join (g202_204_34_35 r d) (j9239 r d) 43131 44694 (by decide +kernel)
theorem j9241 (r : Rules) (d : Data r) : r.good 43295 44497 1171 1328 986 :=
  r.join (j9237 r d) (j9240 r d) 43295 44497 (by decide +kernel)
theorem j9242 (r : Rules) (d : Data r) : r.good 42811 44912 1361 1382 166 :=
  r.join (g216_219_31_32 r d) (g219_220_31_32 r d) 42811 44912 (by decide +kernel)
theorem j9243 (r : Rules) (d : Data r) : r.good 42949 44422 1433 1512 547 :=
  r.join (g225_233_29_30 r d) (g233_239_28_29 r d) 42949 44422 (by decide +kernel)
theorem j9244 (r : Rules) (d : Data r) : r.good 42949 44422 1399 1512 756 :=
  r.join (g220_225_30_31 r d) (j9243 r d) 42949 44422 (by decide +kernel)
theorem j9245 (r : Rules) (d : Data r) : r.good 42741 44715 1549 1622 552 :=
  r.join (g242_249_27_28 r d) (g249_256_26_27 r d) 42741 44715 (by decide +kernel)
theorem j9246 (r : Rules) (d : Data r) : r.good 43204 44715 1523 1622 678 :=
  r.join (g239_242_28_29 r d) (j9245 r d) 43204 44715 (by decide +kernel)
theorem j9247 (r : Rules) (d : Data r) : r.good 43204 44422 1399 1622 1434 :=
  r.join (j9244 r d) (j9246 r d) 43204 44422 (by decide +kernel)
theorem j9248 (r : Rules) (d : Data r) : r.good 43204 44422 1361 1622 1600 :=
  r.join (j9242 r d) (j9247 r d) 43204 44422 (by decide +kernel)
theorem j9249 (r : Rules) (d : Data r) : r.good 43295 44422 1171 1622 2586 :=
  r.join (j9241 r d) (j9248 r d) 43295 44422 (by decide +kernel)
theorem j9250 (r : Rules) (d : Data r) : r.good 43302 44359 1009 1622 3509 :=
  r.join (j9235 r d) (j9249 r d) 43302 44359 (by decide +kernel)
theorem j9251 (r : Rules) (d : Data r) : r.good 43302 44333 727 1622 4943 :=
  r.join (j9227 r d) (j9250 r d) 43302 44333 (by decide +kernel)
theorem j9252 (r : Rules) (d : Data r) : r.good 43302 44333 683 1622 5091 :=
  r.join (j9205 r d) (j9251 r d) 43302 44333 (by decide +kernel)
theorem j9253 (r : Rules) (d : Data r) : r.good 43238 45008 1627 1724 513 :=
  r.join (g256_260_26_27 r d) (g260_268_25_26 r d) 43238 45008 (by decide +kernel)
theorem j9254 (r : Rules) (d : Data r) : r.good 42941 44724 1733 1868 691 :=
  r.join (g268_276_24_25 r d) (g276_284_23_24 r d) 42941 44724 (by decide +kernel)
theorem j9255 (r : Rules) (d : Data r) : r.good 43238 44724 1627 1868 1204 :=
  r.join (j9253 r d) (j9254 r d) 43238 44724 (by decide +kernel)
theorem j9256 (r : Rules) (d : Data r) : r.good 42580 44412 1931 2130 1142 :=
  r.join (g292_306_21_22 r d) (g306_319_20_21 r d) 42580 44412 (by decide +kernel)
theorem j9257 (r : Rules) (d : Data r) : r.good 42580 44412 1871 2130 1490 :=
  r.join (g284_292_22_23 r d) (j9256 r d) 42580 44412 (by decide +kernel)
theorem j9258 (r : Rules) (d : Data r) : r.good 43238 44412 1627 2130 2694 :=
  r.join (j9255 r d) (j9257 r d) 43238 44412 (by decide +kernel)
theorem j9259 (r : Rules) (d : Data r) : r.good 43074 44750 2131 2394 1604 :=
  r.join (g319_332_19_20 r d) (g332_355_18_19 r d) 43074 44750 (by decide +kernel)
theorem j9260 (r : Rules) (d : Data r) : r.good 42544 44585 2399 2660 1311 :=
  r.join (g355_365_17_18 r d) (g365_384_16_17 r d) 42544 44585 (by decide +kernel)
theorem j9261 (r : Rules) (d : Data r) : r.good 43074 44585 2131 2660 2915 :=
  r.join (j9259 r d) (j9260 r d) 43074 44585 (by decide +kernel)
theorem j9262 (r : Rules) (d : Data r) : r.good 43238 44412 1627 2660 5609 :=
  r.join (j9258 r d) (j9261 r d) 43238 44412 (by decide +kernel)
theorem j9263 (r : Rules) (d : Data r) : r.good 43185 45270 2663 3084 2525 :=
  r.join (g384_416_15_16 r d) (g416_440_14_15 r d) 43185 45270 (by decide +kernel)
theorem j9264 (r : Rules) (d : Data r) : r.good 41604 45096 3257 3674 2539 :=
  r.join (g458_485_12_13 r d) (g485_512_11_12 r d) 41604 45096 (by decide +kernel)
theorem j9265 (r : Rules) (d : Data r) : r.good 42289 45096 3089 3674 3376 :=
  r.join (g440_458_13_14 r d) (j9264 r d) 42289 45096 (by decide +kernel)
theorem j9266 (r : Rules) (d : Data r) : r.good 43185 45096 2663 3674 5901 :=
  r.join (j9263 r d) (j9265 r d) 43185 45096 (by decide +kernel)
theorem j9267 (r : Rules) (d : Data r) : r.good 43238 44412 1627 3674 11510 :=
  r.join (j9262 r d) (j9266 r d) 43238 44412 (by decide +kernel)
theorem j9268 (r : Rules) (d : Data r) : r.good 43302 44333 683 3674 16601 :=
  r.join (j9252 r d) (j9267 r d) 43302 44333 (by decide +kernel)
theorem j9269 (r : Rules) (d : Data r) : r.good 43219 47171 3677 4160 2864 :=
  r.join (g512_544_11_12 r d) (g544_572_10_11 r d) 43219 47171 (by decide +kernel)
theorem j9270 (r : Rules) (d : Data r) : r.good 43219 45946 3677 4598 5235 :=
  r.join (j9269 r d) (g572_621_9_10 r d) 43219 45946 (by decide +kernel)
theorem j9271 (r : Rules) (d : Data r) : r.good 41864 46029 4603 5852 7261 :=
  r.join (g621_695_8_9 r d) (g695_768_7_8 r d) 41864 46029 (by decide +kernel)
theorem j9272 (r : Rules) (d : Data r) : r.good 43219 45946 3677 5852 12496 :=
  r.join (j9270 r d) (j9271 r d) 43219 45946 (by decide +kernel)
theorem j9273 (r : Rules) (d : Data r) : r.good 41862 46855 5857 8168 13072 :=
  r.join (g768_896_6_7 r d) (g896_1024_5_6 r d) 41862 46855 (by decide +kernel)
theorem j9274 (r : Rules) (d : Data r) : r.good 43219 45946 3677 8168 25568 :=
  r.join (j9272 r d) (j9273 r d) 43219 45946 (by decide +kernel)
theorem j9275 (r : Rules) (d : Data r) : r.good 43302 44333 683 8168 42169 :=
  r.join (j9268 r d) (j9274 r d) 43302 44333 (by decide +kernel)
theorem j9276 (r : Rules) (d : Data r) : r.good 43302 44333 683 17882 97972 :=
  r.join (j9275 r d) (j9150 r d) 43302 44333 (by decide +kernel)
theorem j9277 (r : Rules) (d : Data r) : r.good 43302 44333 683 38892 218810 :=
  r.join (j9276 r d) (j9098 r d) 43302 44333 (by decide +kernel)
theorem j9278 (r : Rules) (d : Data r) : r.good 43331 77805 38903 43332 26055 :=
  r.join (g4096_4352_1_1 r d) (g4352_4521_1_1 r d) 43331 77805 (by decide +kernel)
theorem j9279 (r : Rules) (d : Data r) : r.good 43331 44333 683 43332 244865 :=
  r.join (j9277 r d) (j9278 r d) 43331 44333 (by decide +kernel)
theorem block236 (r : Rules) (d : Data r) : r.cover 43352 44326 :=
  r.finish (j9279 r d) 43352 44326 51 (by decide +kernel)
theorem j9280 (r : Rules) (d : Data r) : r.good 43833 44833 751 810 268 :=
  r.join (g131_135_57_59 r d) (g135_139_54_57 r d) 43833 44833 (by decide +kernel)
theorem j9281 (r : Rules) (d : Data r) : r.good 43837 44833 719 810 420 :=
  r.join (g126_131_59_62 r d) (j9280 r d) 43837 44833 (by decide +kernel)
theorem j9282 (r : Rules) (d : Data r) : r.good 44050 45032 859 938 313 :=
  r.join (g147_151_50_52 r d) (g151_158_47_50 r d) 44050 45032 (by decide +kernel)
theorem j9283 (r : Rules) (d : Data r) : r.good 44050 45032 829 938 468 :=
  r.join (g143_147_51_54 r d) (j9282 r d) 44050 45032 (by decide +kernel)
theorem j9284 (r : Rules) (d : Data r) : r.good 44050 45032 811 938 584 :=
  r.join (g139_143_53_55 r d) (j9283 r d) 44050 45032 (by decide +kernel)
theorem j9285 (r : Rules) (d : Data r) : r.good 44050 44833 719 938 1004 :=
  r.join (j9281 r d) (j9284 r d) 44050 44833 (by decide +kernel)
theorem j9286 (r : Rules) (d : Data r) : r.good 44235 45167 941 1022 476 :=
  r.join (g158_165_45_47 r d) (g165_171_43_45 r d) 44235 45167 (by decide +kernel)
theorem j9287 (r : Rules) (d : Data r) : r.good 43720 44976 1031 1172 766 :=
  r.join (g171_182_40_43 r d) (g182_192_37_40 r d) 43720 44976 (by decide +kernel)
theorem j9288 (r : Rules) (d : Data r) : r.good 44235 44976 941 1172 1242 :=
  r.join (j9286 r d) (j9287 r d) 44235 44976 (by decide +kernel)
theorem j9289 (r : Rules) (d : Data r) : r.good 44192 44877 1181 1382 1072 :=
  r.join (g192_208_34_37 r d) (g208_220_32_34 r d) 44192 44877 (by decide +kernel)
theorem j9290 (r : Rules) (d : Data r) : r.good 43767 45329 1399 1622 1351 :=
  r.join (g220_238_29_32 r d) (g238_256_27_29 r d) 43767 45329 (by decide +kernel)
theorem j9291 (r : Rules) (d : Data r) : r.good 44192 44877 1181 1622 2423 :=
  r.join (j9289 r d) (j9290 r d) 44192 44877 (by decide +kernel)
theorem j9292 (r : Rules) (d : Data r) : r.good 44235 44877 941 1622 3665 :=
  r.join (j9288 r d) (j9291 r d) 44235 44877 (by decide +kernel)
theorem j9293 (r : Rules) (d : Data r) : r.good 44235 44833 719 1622 4669 :=
  r.join (j9285 r d) (j9292 r d) 44235 44833 (by decide +kernel)
theorem j9294 (r : Rules) (d : Data r) : r.good 44235 44833 691 1622 4744 :=
  r.join (g123_126_62_64 r d) (j9293 r d) 44235 44833 (by decide +kernel)
theorem j9295 (r : Rules) (d : Data r) : r.good 43978 45555 1627 2000 1903 :=
  r.join (g256_272_25_27 r d) (g272_302_22_25 r d) 43978 45555 (by decide +kernel)
theorem j9296 (r : Rules) (d : Data r) : r.good 44260 46068 2003 2580 3256 :=
  r.join (g302_329_20_22 r d) (g329_375_17_20 r d) 44260 46068 (by decide +kernel)
theorem j9297 (r : Rules) (d : Data r) : r.good 44260 45555 1627 2580 5159 :=
  r.join (j9295 r d) (j9296 r d) 44260 45555 (by decide +kernel)
theorem j9298 (r : Rules) (d : Data r) : r.good 44076 46637 2591 3674 6312 :=
  r.join (g375_444_14_17 r d) (g444_512_12_14 r d) 44076 46637 (by decide +kernel)
theorem j9299 (r : Rules) (d : Data r) : r.good 44260 45555 1627 3674 11471 :=
  r.join (j9297 r d) (j9298 r d) 44260 45555 (by decide +kernel)
theorem j9300 (r : Rules) (d : Data r) : r.good 44260 44833 691 3674 16215 :=
  r.join (j9294 r d) (j9299 r d) 44260 44833 (by decide +kernel)
theorem j9301 (r : Rules) (d : Data r) : r.good 42831 47800 3677 5852 12497 :=
  r.join (g512_640_9_12 r d) (g640_768_7_9 r d) 42831 47800 (by decide +kernel)
theorem j9302 (r : Rules) (d : Data r) : r.good 42831 46855 3677 8168 25570 :=
  r.join (j9301 r d) (g768_1024_5_7 r d) 42831 46855 (by decide +kernel)
theorem j9303 (r : Rules) (d : Data r) : r.good 44260 44833 691 8168 41785 :=
  r.join (j9300 r d) (j9302 r d) 44260 44833 (by decide +kernel)
theorem j9304 (r : Rules) (d : Data r) : r.good 44260 44833 691 17882 97588 :=
  r.join (j9303 r d) (j9150 r d) 44260 44833 (by decide +kernel)
theorem j9305 (r : Rules) (d : Data r) : r.good 44260 44833 691 38892 218426 :=
  r.join (j9304 r d) (j9098 r d) 44260 44833 (by decide +kernel)
theorem j9306 (r : Rules) (d : Data r) : r.good 44273 77805 38903 44274 31421 :=
  r.join (g4096_4352_1_1 r d) (g4352_4608_1_1 r d) 44273 77805 (by decide +kernel)
theorem j9307 (r : Rules) (d : Data r) : r.good 44293 77805 38903 44294 31606 :=
  r.join (j9306 r d) (g4608_4611_1_1 r d) 44293 77805 (by decide +kernel)
theorem j9308 (r : Rules) (d : Data r) : r.good 44293 44833 691 44294 250032 :=
  r.join (j9305 r d) (j9307 r d) 44293 44833 (by decide +kernel)
theorem block237 (r : Rules) (d : Data r) : r.cover 44327 44814 :=
  r.finish (j9308 r d) 44327 44814 51 (by decide +kernel)
theorem j9309 (r : Rules) (d : Data r) : r.good 44663 45659 739 788 305 :=
  r.join (g129_133_59_61 r d) (g133_137_56_59 r d) 44663 45659 (by decide +kernel)
theorem j9310 (r : Rules) (d : Data r) : r.good 44713 45564 701 788 418 :=
  r.join (g124_129_61_64 r d) (j9309 r d) 44713 45564 (by decide +kernel)
theorem j9311 (r : Rules) (d : Data r) : r.good 44150 46061 853 920 312 :=
  r.join (g145_152_50_53 r d) (g152_156_48_51 r d) 44150 46061 (by decide +kernel)
theorem j9312 (r : Rules) (d : Data r) : r.good 44467 45428 797 920 544 :=
  r.join (g137_145_53_56 r d) (j9311 r d) 44467 45428 (by decide +kernel)
theorem j9313 (r : Rules) (d : Data r) : r.good 44666 45428 797 972 820 :=
  r.join (j9312 r d) (g156_163_46_48 r d) 44666 45428 (by decide +kernel)
theorem j9314 (r : Rules) (d : Data r) : r.good 44713 45428 701 972 1238 :=
  r.join (j9310 r d) (j9313 r d) 44713 45428 (by decide +kernel)
theorem j9315 (r : Rules) (d : Data r) : r.good 44567 45821 1019 1154 765 :=
  r.join (g169_180_41_44 r d) (g180_190_38_41 r d) 44567 45821 (by decide +kernel)
theorem j9316 (r : Rules) (d : Data r) : r.good 44572 45821 977 1154 964 :=
  r.join (g163_169_44_46 r d) (j9315 r d) 44572 45821 (by decide +kernel)
theorem j9317 (r : Rules) (d : Data r) : r.good 44028 45356 1163 1320 903 :=
  r.join (g190_199_36_38 r d) (g199_214_33_36 r d) 44028 45356 (by decide +kernel)
theorem j9318 (r : Rules) (d : Data r) : r.good 44399 45855 1433 1622 1141 :=
  r.join (g225_241_29_31 r d) (g241_256_27_29 r d) 44399 45855 (by decide +kernel)
theorem j9319 (r : Rules) (d : Data r) : r.good 44399 45855 1321 1622 1600 :=
  r.join (g214_225_31_34 r d) (j9318 r d) 44399 45855 (by decide +kernel)
theorem j9320 (r : Rules) (d : Data r) : r.good 44399 45356 1163 1622 2503 :=
  r.join (j9317 r d) (j9319 r d) 44399 45356 (by decide +kernel)
theorem j9321 (r : Rules) (d : Data r) : r.good 44572 45356 977 1622 3467 :=
  r.join (j9316 r d) (j9320 r d) 44572 45356 (by decide +kernel)
theorem j9322 (r : Rules) (d : Data r) : r.good 44713 45356 701 1622 4705 :=
  r.join (j9314 r d) (j9321 r d) 44713 45356 (by decide +kernel)
theorem j9323 (r : Rules) (d : Data r) : r.good 44713 45356 701 3674 16176 :=
  r.join (j9322 r d) (j9299 r d) 44713 45356 (by decide +kernel)
theorem j9324 (r : Rules) (d : Data r) : r.good 44713 45356 701 8168 41746 :=
  r.join (j9323 r d) (j9302 r d) 44713 45356 (by decide +kernel)
theorem j9325 (r : Rules) (d : Data r) : r.good 44713 45356 701 17882 97549 :=
  r.join (j9324 r d) (j9150 r d) 44713 45356 (by decide +kernel)
theorem j9326 (r : Rules) (d : Data r) : r.good 44713 45356 701 38892 218387 :=
  r.join (j9325 r d) (j9098 r d) 44713 45356 (by decide +kernel)
theorem j9327 (r : Rules) (d : Data r) : r.good 44809 77805 38903 44810 34386 :=
  r.join (j9306 r d) (g4608_4656_1_1 r d) 44809 77805 (by decide +kernel)
theorem j9328 (r : Rules) (d : Data r) : r.good 44809 45356 701 44810 252773 :=
  r.join (j9326 r d) (j9327 r d) 44809 45356 (by decide +kernel)
theorem block238 (r : Rules) (d : Data r) : r.cover 44815 45301 :=
  r.finish (j9328 r d) 44815 45301 51 (by decide +kernel)
theorem j9329 (r : Rules) (d : Data r) : r.good 45297 46527 719 728 75 :=
  r.join (g126_127_63_64 r d) (g127_128_62_63 r d) 45297 46527 (by decide +kernel)
theorem j9330 (r : Rules) (d : Data r) : r.good 45079 46556 733 740 76 :=
  r.join (g128_129_61_63 r d) (g129_130_61_62 r d) 45079 46556 (by decide +kernel)
theorem j9331 (r : Rules) (d : Data r) : r.good 45060 46561 743 752 76 :=
  r.join (g130_131_60_62 r d) (g131_132_60_61 r d) 45060 46561 (by decide +kernel)
theorem j9332 (r : Rules) (d : Data r) : r.good 45079 46556 733 752 152 :=
  r.join (j9330 r d) (j9331 r d) 45079 46556 (by decide +kernel)
theorem j9333 (r : Rules) (d : Data r) : r.good 44899 46420 757 762 76 :=
  r.join (g132_133_59_61 r d) (g133_134_59_60 r d) 44899 46420 (by decide +kernel)
theorem j9334 (r : Rules) (d : Data r) : r.good 44834 46379 769 774 76 :=
  r.join (g134_135_58_60 r d) (g135_136_58_59 r d) 44834 46379 (by decide +kernel)
theorem j9335 (r : Rules) (d : Data r) : r.good 44899 46379 757 774 152 :=
  r.join (j9333 r d) (j9334 r d) 44899 46379 (by decide +kernel)
theorem j9336 (r : Rules) (d : Data r) : r.good 45079 46379 733 774 304 :=
  r.join (j9332 r d) (j9335 r d) 45079 46379 (by decide +kernel)
theorem j9337 (r : Rules) (d : Data r) : r.good 44859 46432 787 798 76 :=
  r.join (g136_137_57_58 r d) (g137_138_56_58 r d) 44859 46432 (by decide +kernel)
theorem j9338 (r : Rules) (d : Data r) : r.good 44605 46921 809 812 76 :=
  r.join (g138_139_55_57 r d) (g139_140_55_57 r d) 44605 46921 (by decide +kernel)
theorem j9339 (r : Rules) (d : Data r) : r.good 44859 46432 787 812 152 :=
  r.join (j9337 r d) (j9338 r d) 44859 46432 (by decide +kernel)
theorem j9340 (r : Rules) (d : Data r) : r.good 45265 46311 821 830 115 :=
  r.join (g140_142_55_56 r d) (g142_144_54_55 r d) 45265 46311 (by decide +kernel)
theorem j9341 (r : Rules) (d : Data r) : r.good 45265 46311 787 830 267 :=
  r.join (j9339 r d) (j9340 r d) 45265 46311 (by decide +kernel)
theorem j9342 (r : Rules) (d : Data r) : r.good 45265 46311 733 830 571 :=
  r.join (j9336 r d) (j9341 r d) 45265 46311 (by decide +kernel)
theorem j9343 (r : Rules) (d : Data r) : r.good 45209 46914 839 854 76 :=
  r.join (g144_145_53_55 r d) (g145_146_53_54 r d) 45209 46914 (by decide +kernel)
theorem j9344 (r : Rules) (d : Data r) : r.good 45209 46277 839 860 153 :=
  r.join (j9343 r d) (g146_148_52_53 r d) 45209 46277 (by decide +kernel)
theorem j9345 (r : Rules) (d : Data r) : r.good 45209 46277 839 864 192 :=
  r.join (j9344 r d) (g148_149_52_53 r d) 45209 46277 (by decide +kernel)
theorem j9346 (r : Rules) (d : Data r) : r.good 45237 46480 877 908 117 :=
  r.join (g149_153_51_52 r d) (g153_154_49_51 r d) 45237 46480 (by decide +kernel)
theorem j9347 (r : Rules) (d : Data r) : r.good 45168 46449 929 942 117 :=
  r.join (g156_158_48_49 r d) (g158_159_48_49 r d) 45168 46449 (by decide +kernel)
theorem j9348 (r : Rules) (d : Data r) : r.good 45168 46449 911 942 156 :=
  r.join (g154_156_49_50 r d) (j9347 r d) 45168 46449 (by decide +kernel)
theorem j9349 (r : Rules) (d : Data r) : r.good 45237 46449 877 942 273 :=
  r.join (j9346 r d) (j9348 r d) 45237 46449 (by decide +kernel)
theorem j9350 (r : Rules) (d : Data r) : r.good 45237 46277 839 942 465 :=
  r.join (j9345 r d) (j9349 r d) 45237 46277 (by decide +kernel)
theorem j9351 (r : Rules) (d : Data r) : r.good 45265 46277 733 942 1036 :=
  r.join (j9342 r d) (j9350 r d) 45265 46277 (by decide +kernel)
theorem j9352 (r : Rules) (d : Data r) : r.good 45218 46415 967 984 158 :=
  r.join (g161_164_46_47 r d) (g164_165_46_47 r d) 45218 46415 (by decide +kernel)
theorem j9353 (r : Rules) (d : Data r) : r.good 45218 46402 947 984 237 :=
  r.join (g159_161_47_48 r d) (j9352 r d) 45218 46402 (by decide +kernel)
theorem j9354 (r : Rules) (d : Data r) : r.good 44924 46413 1009 1022 118 :=
  r.join (g167_170_44_45 r d) (g170_171_44_45 r d) 44924 46413 (by decide +kernel)
theorem j9355 (r : Rules) (d : Data r) : r.good 44924 46413 991 1022 197 :=
  r.join (g165_167_45_46 r d) (j9354 r d) 44924 46413 (by decide +kernel)
theorem j9356 (r : Rules) (d : Data r) : r.good 45218 46402 947 1022 434 :=
  r.join (j9353 r d) (j9355 r d) 45218 46402 (by decide +kernel)
theorem j9357 (r : Rules) (d : Data r) : r.good 45193 46394 1031 1052 200 :=
  r.join (g171_174_43_44 r d) (g174_176_43_44 r d) 45193 46394 (by decide +kernel)
theorem j9358 (r : Rules) (d : Data r) : r.good 45223 46683 1061 1104 281 :=
  r.join (g176_179_42_43 r d) (g179_184_41_42 r d) 45223 46683 (by decide +kernel)
theorem j9359 (r : Rules) (d : Data r) : r.good 44967 46288 1109 1154 242 :=
  r.join (g184_187_40_41 r d) (g187_190_39_40 r d) 44967 46288 (by decide +kernel)
theorem j9360 (r : Rules) (d : Data r) : r.good 45223 46288 1061 1154 523 :=
  r.join (j9358 r d) (j9359 r d) 45223 46288 (by decide +kernel)
theorem j9361 (r : Rules) (d : Data r) : r.good 45223 46288 1031 1154 723 :=
  r.join (j9357 r d) (j9360 r d) 45223 46288 (by decide +kernel)
end PiIntegral.Bulk

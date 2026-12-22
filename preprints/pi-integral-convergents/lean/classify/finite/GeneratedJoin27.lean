module

public import classify.finite.GeneratedJoin26

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j15777 (r : Rules) (d : Data r) : r.good 944938 1397966 465989 472470 38584 :=
  r.join (g38912_39168_2_2 r d) (g39168_39424_2_2 r d) 944938 1397966 (by decide +kernel)
theorem j15778 (r : Rules) (d : Data r) : r.good 958058 1417430 472477 479030 38624 :=
  r.join (g39424_39680_2_2 r d) (g39680_39936_2_2 r d) 958058 1417430 (by decide +kernel)
theorem j15779 (r : Rules) (d : Data r) : r.good 958058 1397966 465989 479030 77208 :=
  r.join (j15777 r d) (j15778 r d) 958058 1397966 (by decide +kernel)
theorem j15780 (r : Rules) (d : Data r) : r.good 972086 1437122 479041 486044 38665 :=
  r.join (g39936_40192_2_2 r d) (g40192_40448_2_2 r d) 972086 1437122 (by decide +kernel)
theorem j15781 (r : Rules) (d : Data r) : r.good 985238 1458158 486053 492620 38706 :=
  r.join (g40448_40704_2_2 r d) (g40704_40960_2_2 r d) 985238 1458158 (by decide +kernel)
theorem j15782 (r : Rules) (d : Data r) : r.good 985238 1437122 479041 492620 77371 :=
  r.join (j15780 r d) (j15781 r d) 985238 1437122 (by decide +kernel)
theorem j15783 (r : Rules) (d : Data r) : r.good 985238 1397966 465989 492620 154579 :=
  r.join (j15779 r d) (j15782 r d) 985238 1397966 (by decide +kernel)
theorem j15784 (r : Rules) (d : Data r) : r.good 985238 1316966 438989 492620 308478 :=
  r.join (j15776 r d) (j15783 r d) 985238 1316966 (by decide +kernel)
theorem j15785 (r : Rules) (d : Data r) : r.good 985238 1168598 386119 492620 614085 :=
  r.join (j15769 r d) (j15784 r d) 985238 1168598 (by decide +kernel)
theorem j15786 (r : Rules) (d : Data r) : r.good 998318 1477886 492629 499160 38746 :=
  r.join (g40960_41216_2_2 r d) (g41216_41472_2_2 r d) 998318 1477886 (by decide +kernel)
theorem j15787 (r : Rules) (d : Data r) : r.good 1011742 1497542 499181 505872 38786 :=
  r.join (g41472_41728_2_2 r d) (g41728_41984_2_2 r d) 1011742 1497542 (by decide +kernel)
theorem j15788 (r : Rules) (d : Data r) : r.good 1011742 1477886 492629 505872 77532 :=
  r.join (j15786 r d) (j15787 r d) 1011742 1477886 (by decide +kernel)
theorem j15789 (r : Rules) (d : Data r) : r.good 1025534 1517630 505877 512768 38826 :=
  r.join (g41984_42240_2_2 r d) (g42240_42496_2_2 r d) 1025534 1517630 (by decide +kernel)
theorem j15790 (r : Rules) (d : Data r) : r.good 1038698 1538336 512779 519350 38864 :=
  r.join (g42496_42752_2_2 r d) (g42752_43008_2_2 r d) 1038698 1538336 (by decide +kernel)
theorem j15791 (r : Rules) (d : Data r) : r.good 1038698 1517630 505877 519350 77690 :=
  r.join (j15789 r d) (j15790 r d) 1038698 1517630 (by decide +kernel)
theorem j15792 (r : Rules) (d : Data r) : r.good 1038698 1477886 492629 519350 155222 :=
  r.join (j15788 r d) (j15791 r d) 1038698 1477886 (by decide +kernel)
theorem j15793 (r : Rules) (d : Data r) : r.good 1051966 1558058 519353 525984 38902 :=
  r.join (g43008_43264_2_2 r d) (g43264_43520_2_2 r d) 1051966 1558058 (by decide +kernel)
theorem j15794 (r : Rules) (d : Data r) : r.good 1065478 1578080 526027 532740 38939 :=
  r.join (g43520_43776_2_2 r d) (g43776_44032_2_2 r d) 1065478 1578080 (by decide +kernel)
theorem j15795 (r : Rules) (d : Data r) : r.good 1065478 1558058 519353 532740 77841 :=
  r.join (j15793 r d) (j15794 r d) 1065478 1558058 (by decide +kernel)
theorem j15796 (r : Rules) (d : Data r) : r.good 1079242 1598252 532751 539622 38977 :=
  r.join (g44032_44288_2_2 r d) (g44288_44544_2_2 r d) 1079242 1598252 (by decide +kernel)
theorem j15797 (r : Rules) (d : Data r) : r.good 1093018 1618886 539629 546510 39015 :=
  r.join (g44544_44800_2_2 r d) (g44800_45056_2_2 r d) 1093018 1618886 (by decide +kernel)
theorem j15798 (r : Rules) (d : Data r) : r.good 1093018 1598252 532751 546510 77992 :=
  r.join (j15796 r d) (j15797 r d) 1093018 1598252 (by decide +kernel)
theorem j15799 (r : Rules) (d : Data r) : r.good 1093018 1558058 519353 546510 155833 :=
  r.join (j15795 r d) (j15798 r d) 1093018 1558058 (by decide +kernel)
theorem j15800 (r : Rules) (d : Data r) : r.good 1093018 1477886 492629 546510 311055 :=
  r.join (j15792 r d) (j15799 r d) 1093018 1477886 (by decide +kernel)
theorem j15801 (r : Rules) (d : Data r) : r.good 1106498 1639568 546523 553250 39051 :=
  r.join (g45056_45312_2_2 r d) (g45312_45568_2_2 r d) 1106498 1639568 (by decide +kernel)
theorem j15802 (r : Rules) (d : Data r) : r.good 1120186 1659758 553253 560094 39089 :=
  r.join (g45568_45824_2_2 r d) (g45824_46080_2_2 r d) 1120186 1659758 (by decide +kernel)
theorem j15803 (r : Rules) (d : Data r) : r.good 1120186 1639568 546523 560094 78140 :=
  r.join (j15801 r d) (j15802 r d) 1120186 1639568 (by decide +kernel)
theorem j15804 (r : Rules) (d : Data r) : r.good 1126934 1680320 560107 566972 39125 :=
  r.join (g46080_46336_2_2 r d) (g46336_46592_1_2 r d) 1126934 1680320 (by decide +kernel)
theorem j15805 (r : Rules) (d : Data r) : r.good 573647 1700930 566977 573648 39160 :=
  r.join (g46592_46848_1_2 r d) (g46848_47104_1_2 r d) 573647 1700930 (by decide +kernel)
theorem j15806 (r : Rules) (d : Data r) : r.good 1126934 1680320 560107 573648 78285 :=
  r.join (j15804 r d) (j15805 r d) 1126934 1680320 (by decide +kernel)
theorem j15807 (r : Rules) (d : Data r) : r.good 1126934 1639568 546523 573648 156425 :=
  r.join (j15803 r d) (j15806 r d) 1126934 1639568 (by decide +kernel)
theorem j15808 (r : Rules) (d : Data r) : r.good 580417 1721018 573673 580418 39194 :=
  r.join (g47104_47360_1_2 r d) (g47360_47616_1_2 r d) 580417 1721018 (by decide +kernel)
theorem j15809 (r : Rules) (d : Data r) : r.good 587057 1160941 573673 587058 78423 :=
  r.join (j15808 r d) (j14894 r d) 587057 1160941 (by decide +kernel)
theorem j15810 (r : Rules) (d : Data r) : r.good 600703 1160941 573673 600704 156982 :=
  r.join (j15809 r d) (j14987 r d) 600703 1160941 (by decide +kernel)
theorem j15811 (r : Rules) (d : Data r) : r.good 1126934 1160941 546523 600704 313407 :=
  r.join (j15807 r d) (j15810 r d) 1126934 1160941 (by decide +kernel)
theorem j15812 (r : Rules) (d : Data r) : r.good 1126934 1160941 492629 600704 624462 :=
  r.join (j15800 r d) (j15811 r d) 1126934 1160941 (by decide +kernel)
theorem j15813 (r : Rules) (d : Data r) : r.good 1126934 1160941 386119 600704 1238547 :=
  r.join (j15785 r d) (j15812 r d) 1126934 1160941 (by decide +kernel)
theorem j15814 (r : Rules) (d : Data r) : r.good 648871 1284141 642071 648872 39526 :=
  r.join (g52224_52480_1_1 r d) (g52480_52736_1_1 r d) 648871 1284141 (by decide +kernel)
theorem j15815 (r : Rules) (d : Data r) : r.good 655637 1297773 648887 655638 39556 :=
  r.join (g52736_52992_1_1 r d) (g52992_53248_1_1 r d) 655637 1297773 (by decide +kernel)
theorem j15816 (r : Rules) (d : Data r) : r.good 655637 1284141 642071 655638 79082 :=
  r.join (j15814 r d) (j15815 r d) 655637 1284141 (by decide +kernel)
theorem j15817 (r : Rules) (d : Data r) : r.good 655637 1256125 628063 655638 158037 :=
  r.join (j15169 r d) (j15816 r d) 655637 1256125 (by decide +kernel)
theorem j15818 (r : Rules) (d : Data r) : r.good 655637 1201453 600727 655638 315552 :=
  r.join (j15086 r d) (j15817 r d) 655637 1201453 (by decide +kernel)
theorem j15819 (r : Rules) (d : Data r) : r.good 662591 1311285 655643 662592 39588 :=
  r.join (g53248_53504_1_1 r d) (g53504_53760_1_1 r d) 662591 1311285 (by decide +kernel)
theorem j15820 (r : Rules) (d : Data r) : r.good 669527 1325233 662617 669528 39618 :=
  r.join (g53760_54016_1_1 r d) (g54016_54272_1_1 r d) 669527 1325233 (by decide +kernel)
theorem j15821 (r : Rules) (d : Data r) : r.good 669527 1311285 655643 669528 79206 :=
  r.join (j15819 r d) (j15820 r d) 669527 1311285 (by decide +kernel)
theorem j15822 (r : Rules) (d : Data r) : r.good 676297 1339101 669551 676298 39648 :=
  r.join (g54272_54528_1_1 r d) (g54528_54784_1_1 r d) 676297 1339101 (by decide +kernel)
theorem j15823 (r : Rules) (d : Data r) : r.good 683251 1352673 676337 683252 39679 :=
  r.join (g54784_55040_1_1 r d) (g55040_55296_1_1 r d) 683251 1352673 (by decide +kernel)
theorem j15824 (r : Rules) (d : Data r) : r.good 683251 1339101 669551 683252 79327 :=
  r.join (j15822 r d) (j15823 r d) 683251 1339101 (by decide +kernel)
theorem j15825 (r : Rules) (d : Data r) : r.good 683251 1311285 655643 683252 158533 :=
  r.join (j15821 r d) (j15824 r d) 683251 1311285 (by decide +kernel)
theorem j15826 (r : Rules) (d : Data r) : r.good 689929 1366513 683257 689930 39708 :=
  r.join (g55296_55552_1_1 r d) (g55552_55808_1_1 r d) 689929 1366513 (by decide +kernel)
theorem j15827 (r : Rules) (d : Data r) : r.good 696853 1379901 689951 696854 39737 :=
  r.join (g55808_56064_1_1 r d) (g56064_56320_1_1 r d) 696853 1379901 (by decide +kernel)
theorem j15828 (r : Rules) (d : Data r) : r.good 696853 1366513 683257 696854 79445 :=
  r.join (j15826 r d) (j15827 r d) 696853 1366513 (by decide +kernel)
theorem j15829 (r : Rules) (d : Data r) : r.good 703883 1393773 696887 703884 39767 :=
  r.join (g56320_56576_1_1 r d) (g56576_56832_1_1 r d) 703883 1393773 (by decide +kernel)
theorem j15830 (r : Rules) (d : Data r) : r.good 710531 1407793 703897 710532 39795 :=
  r.join (g56832_57088_1_1 r d) (g57088_57344_1_1 r d) 710531 1407793 (by decide +kernel)
theorem j15831 (r : Rules) (d : Data r) : r.good 710531 1393773 696887 710532 79562 :=
  r.join (j15829 r d) (j15830 r d) 710531 1393773 (by decide +kernel)
theorem j15832 (r : Rules) (d : Data r) : r.good 710531 1366513 683257 710532 159007 :=
  r.join (j15828 r d) (j15831 r d) 710531 1366513 (by decide +kernel)
theorem j15833 (r : Rules) (d : Data r) : r.good 710531 1311285 655643 710532 317540 :=
  r.join (j15825 r d) (j15832 r d) 710531 1311285 (by decide +kernel)
theorem j15834 (r : Rules) (d : Data r) : r.good 710531 1201453 600727 710532 633092 :=
  r.join (j15818 r d) (j15833 r d) 710531 1201453 (by decide +kernel)
theorem j15835 (r : Rules) (d : Data r) : r.good 717527 1421113 710557 717528 39823 :=
  r.join (g57344_57600_1_1 r d) (g57600_57856_1_1 r d) 717527 1421113 (by decide +kernel)
theorem j15836 (r : Rules) (d : Data r) : r.good 724441 1435057 717529 724442 39853 :=
  r.join (g57856_58112_1_1 r d) (g58112_58368_1_1 r d) 724441 1435057 (by decide +kernel)
theorem j15837 (r : Rules) (d : Data r) : r.good 724441 1421113 710557 724442 79676 :=
  r.join (j15835 r d) (j15836 r d) 724441 1421113 (by decide +kernel)
theorem j15838 (r : Rules) (d : Data r) : r.good 731287 1448893 724447 731288 39881 :=
  r.join (g58368_58624_1_1 r d) (g58624_58880_1_1 r d) 731287 1448893 (by decide +kernel)
theorem j15839 (r : Rules) (d : Data r) : r.good 738197 1462597 731299 738198 39909 :=
  r.join (g58880_59136_1_1 r d) (g59136_59392_1_1 r d) 738197 1462597 (by decide +kernel)
theorem j15840 (r : Rules) (d : Data r) : r.good 738197 1448893 724447 738198 79790 :=
  r.join (j15838 r d) (j15839 r d) 738197 1448893 (by decide +kernel)
theorem j15841 (r : Rules) (d : Data r) : r.good 738197 1421113 710557 738198 159466 :=
  r.join (j15837 r d) (j15840 r d) 738197 1421113 (by decide +kernel)
theorem j15842 (r : Rules) (d : Data r) : r.good 745397 1476421 738211 745398 39936 :=
  r.join (g59392_59648_1_1 r d) (g59648_59904_1_1 r d) 745397 1476421 (by decide +kernel)
theorem j15843 (r : Rules) (d : Data r) : r.good 752299 1490941 745471 752300 39965 :=
  r.join (g59904_60160_1_1 r d) (g60160_60416_1_1 r d) 752299 1490941 (by decide +kernel)
theorem j15844 (r : Rules) (d : Data r) : r.good 752299 1476421 738211 752300 79901 :=
  r.join (j15842 r d) (j15843 r d) 752299 1476421 (by decide +kernel)
theorem j15845 (r : Rules) (d : Data r) : r.good 759397 1504605 752303 759398 39991 :=
  r.join (g60416_60672_1_1 r d) (g60672_60928_1_1 r d) 759397 1504605 (by decide +kernel)
theorem j15846 (r : Rules) (d : Data r) : r.good 766079 1518801 759401 766080 40019 :=
  r.join (g60928_61184_1_1 r d) (g61184_61440_1_1 r d) 766079 1518801 (by decide +kernel)
theorem j15847 (r : Rules) (d : Data r) : r.good 766079 1504605 752303 766080 80010 :=
  r.join (j15845 r d) (j15846 r d) 766079 1504605 (by decide +kernel)
theorem j15848 (r : Rules) (d : Data r) : r.good 766079 1476421 738211 766080 159911 :=
  r.join (j15844 r d) (j15847 r d) 766079 1476421 (by decide +kernel)
theorem j15849 (r : Rules) (d : Data r) : r.good 766079 1421113 710557 766080 319377 :=
  r.join (j15841 r d) (j15848 r d) 766079 1421113 (by decide +kernel)
theorem j15850 (r : Rules) (d : Data r) : r.good 772963 1532181 766091 772964 40045 :=
  r.join (g61440_61696_1_1 r d) (g61696_61952_1_1 r d) 772963 1532181 (by decide +kernel)
theorem j15851 (r : Rules) (d : Data r) : r.good 779971 1545973 772987 779972 40071 :=
  r.join (g61952_62208_1_1 r d) (g62208_62464_1_1 r d) 779971 1545973 (by decide +kernel)
theorem j15852 (r : Rules) (d : Data r) : r.good 779971 1532181 766091 779972 80116 :=
  r.join (j15850 r d) (j15851 r d) 779971 1532181 (by decide +kernel)
theorem j15853 (r : Rules) (d : Data r) : r.good 786901 1559961 779981 786902 40098 :=
  r.join (g62464_62720_1_1 r d) (g62720_62976_1_1 r d) 786901 1559961 (by decide +kernel)
theorem j15854 (r : Rules) (d : Data r) : r.good 793757 1573861 786931 793758 40124 :=
  r.join (g62976_63232_1_1 r d) (g63232_63488_1_1 r d) 793757 1573861 (by decide +kernel)
theorem j15855 (r : Rules) (d : Data r) : r.good 793757 1559961 779981 793758 80222 :=
  r.join (j15853 r d) (j15854 r d) 793757 1559961 (by decide +kernel)
theorem j15856 (r : Rules) (d : Data r) : r.good 793757 1532181 766091 793758 160338 :=
  r.join (j15852 r d) (j15855 r d) 793757 1532181 (by decide +kernel)
theorem j15857 (r : Rules) (d : Data r) : r.good 800587 1587537 793769 800588 40149 :=
  r.join (g63488_63744_1_1 r d) (g63744_64000_1_1 r d) 800587 1587537 (by decide +kernel)
theorem j15858 (r : Rules) (d : Data r) : r.good 807629 1601185 800593 807630 40175 :=
  r.join (g64000_64256_1_1 r d) (g64256_64512_1_1 r d) 807629 1601185 (by decide +kernel)
theorem j15859 (r : Rules) (d : Data r) : r.good 807629 1587537 793769 807630 80324 :=
  r.join (j15857 r d) (j15858 r d) 807629 1587537 (by decide +kernel)
theorem j15860 (r : Rules) (d : Data r) : r.good 814631 1615273 807637 814632 40200 :=
  r.join (g64512_64768_1_1 r d) (g64768_65024_1_1 r d) 814631 1615273 (by decide +kernel)
theorem j15861 (r : Rules) (d : Data r) : r.good 821647 1629265 814633 821648 40226 :=
  r.join (g65024_65280_1_1 r d) (g65280_65536_1_1 r d) 821647 1629265 (by decide +kernel)
theorem j15862 (r : Rules) (d : Data r) : r.good 821647 1615273 807637 821648 80426 :=
  r.join (j15860 r d) (j15861 r d) 821647 1615273 (by decide +kernel)
theorem j15863 (r : Rules) (d : Data r) : r.good 821647 1587537 793769 821648 160750 :=
  r.join (j15859 r d) (j15862 r d) 821647 1587537 (by decide +kernel)
theorem j15864 (r : Rules) (d : Data r) : r.good 821647 1532181 766091 821648 321088 :=
  r.join (j15856 r d) (j15863 r d) 821647 1532181 (by decide +kernel)
theorem j15865 (r : Rules) (d : Data r) : r.good 821647 1421113 710557 821648 640465 :=
  r.join (j15849 r d) (j15864 r d) 821647 1421113 (by decide +kernel)
theorem j15866 (r : Rules) (d : Data r) : r.good 821647 1201453 600727 821648 1273557 :=
  r.join (j15834 r d) (j15865 r d) 821647 1201453 (by decide +kernel)
theorem j15867 (r : Rules) (d : Data r) : r.good 1126934 1160941 386119 821648 2512104 :=
  r.join (j15813 r d) (j15866 r d) 1126934 1160941 (by decide +kernel)
theorem j15868 (r : Rules) (d : Data r) : r.good 1128399 1160890 17863 821648 4633059 :=
  r.join (j15754 r d) (j15867 r d) 1128399 1160890 (by decide +kernel)
theorem j15869 (r : Rules) (d : Data r) : r.good 828383 1643301 821651 828384 40250 :=
  r.join (g65536_65792_1_1 r d) (g65792_66048_1_1 r d) 828383 1643301 (by decide +kernel)
theorem j15870 (r : Rules) (d : Data r) : r.good 835441 1656793 828397 835442 40275 :=
  r.join (g66048_66304_1_1 r d) (g66304_66560_1_1 r d) 835441 1656793 (by decide +kernel)
theorem j15871 (r : Rules) (d : Data r) : r.good 835441 1643301 821651 835442 80525 :=
  r.join (j15869 r d) (j15870 r d) 835441 1643301 (by decide +kernel)
theorem j15872 (r : Rules) (d : Data r) : r.good 842473 1670901 835451 842474 40300 :=
  r.join (g66560_66816_1_1 r d) (g66816_67072_1_1 r d) 842473 1670901 (by decide +kernel)
theorem j15873 (r : Rules) (d : Data r) : r.good 849539 1684953 842477 849540 40325 :=
  r.join (g67072_67328_1_1 r d) (g67328_67584_1_1 r d) 849539 1684953 (by decide +kernel)
theorem j15874 (r : Rules) (d : Data r) : r.good 849539 1670901 835451 849540 80625 :=
  r.join (j15872 r d) (j15873 r d) 849539 1670901 (by decide +kernel)
theorem j15875 (r : Rules) (d : Data r) : r.good 849539 1643301 821651 849540 161150 :=
  r.join (j15871 r d) (j15874 r d) 849539 1643301 (by decide +kernel)
theorem j15876 (r : Rules) (d : Data r) : r.good 856637 1699141 849571 856638 40350 :=
  r.join (g67584_67840_1_1 r d) (g67840_68096_1_1 r d) 856637 1699141 (by decide +kernel)
theorem j15877 (r : Rules) (d : Data r) : r.good 863633 1713297 856649 863634 40374 :=
  r.join (g68096_68352_1_1 r d) (g68352_68608_1_1 r d) 863633 1713297 (by decide +kernel)
theorem j15878 (r : Rules) (d : Data r) : r.good 863633 1699141 849571 863634 80724 :=
  r.join (j15876 r d) (j15877 r d) 863633 1699141 (by decide +kernel)
theorem j15879 (r : Rules) (d : Data r) : r.good 870301 1727281 863641 870302 40397 :=
  r.join (g68608_68864_1_1 r d) (g68864_69120_1_1 r d) 870301 1727281 (by decide +kernel)
theorem j15880 (r : Rules) (d : Data r) : r.good 877397 1740645 870323 877398 40420 :=
  r.join (g69120_69376_1_1 r d) (g69376_69632_1_1 r d) 877397 1740645 (by decide +kernel)
theorem j15881 (r : Rules) (d : Data r) : r.good 877397 1727281 863641 877398 80817 :=
  r.join (j15879 r d) (j15880 r d) 877397 1727281 (by decide +kernel)
theorem j15882 (r : Rules) (d : Data r) : r.good 877397 1699141 849571 877398 161541 :=
  r.join (j15878 r d) (j15881 r d) 877397 1699141 (by decide +kernel)
theorem j15883 (r : Rules) (d : Data r) : r.good 877397 1643301 821651 877398 322691 :=
  r.join (j15875 r d) (j15882 r d) 877397 1643301 (by decide +kernel)
theorem j15884 (r : Rules) (d : Data r) : r.good 884353 1754797 877399 884354 40444 :=
  r.join (g69632_69888_1_1 r d) (g69888_70144_1_1 r d) 884353 1754797 (by decide +kernel)
theorem j15885 (r : Rules) (d : Data r) : r.good 891491 1768725 884363 891492 40468 :=
  r.join (g70144_70400_1_1 r d) (g70400_70656_1_1 r d) 891491 1768725 (by decide +kernel)
theorem j15886 (r : Rules) (d : Data r) : r.good 891491 1754797 877399 891492 80912 :=
  r.join (j15884 r d) (j15885 r d) 891491 1754797 (by decide +kernel)
theorem j15887 (r : Rules) (d : Data r) : r.good 898361 1782985 891493 898362 40490 :=
  r.join (g70656_70912_1_1 r d) (g70912_71168_1_1 r d) 898361 1782985 (by decide +kernel)
theorem j15888 (r : Rules) (d : Data r) : r.good 905651 1796737 898369 905652 40514 :=
  r.join (g71168_71424_1_1 r d) (g71424_71680_1_1 r d) 905651 1796737 (by decide +kernel)
theorem j15889 (r : Rules) (d : Data r) : r.good 905651 1782985 891493 905652 81004 :=
  r.join (j15887 r d) (j15888 r d) 905651 1782985 (by decide +kernel)
theorem j15890 (r : Rules) (d : Data r) : r.good 905651 1754797 877399 905652 161916 :=
  r.join (j15886 r d) (j15889 r d) 905651 1754797 (by decide +kernel)
theorem j15891 (r : Rules) (d : Data r) : r.good 912367 1811317 905659 912368 40537 :=
  r.join (g71680_71936_1_1 r d) (g71936_72192_1_1 r d) 912367 1811317 (by decide +kernel)
theorem j15892 (r : Rules) (d : Data r) : r.good 919591 1824781 912391 919592 40560 :=
  r.join (g72192_72448_1_1 r d) (g72448_72704_1_1 r d) 919591 1824781 (by decide +kernel)
theorem j15893 (r : Rules) (d : Data r) : r.good 919591 1811317 905659 919592 81097 :=
  r.join (j15891 r d) (j15892 r d) 919591 1811317 (by decide +kernel)
theorem j15894 (r : Rules) (d : Data r) : r.good 926399 1839225 919613 926400 40582 :=
  r.join (g72704_72960_1_1 r d) (g72960_73216_1_1 r d) 926399 1839225 (by decide +kernel)
theorem j15895 (r : Rules) (d : Data r) : r.good 933643 1852821 926411 933644 40604 :=
  r.join (g73216_73472_1_1 r d) (g73472_73728_1_1 r d) 933643 1852821 (by decide +kernel)
theorem j15896 (r : Rules) (d : Data r) : r.good 933643 1839225 919613 933644 81186 :=
  r.join (j15894 r d) (j15895 r d) 933643 1839225 (by decide +kernel)
theorem j15897 (r : Rules) (d : Data r) : r.good 933643 1811317 905659 933644 162283 :=
  r.join (j15893 r d) (j15896 r d) 933643 1811317 (by decide +kernel)
theorem j15898 (r : Rules) (d : Data r) : r.good 933643 1754797 877399 933644 324199 :=
  r.join (j15890 r d) (j15897 r d) 933643 1754797 (by decide +kernel)
theorem j15899 (r : Rules) (d : Data r) : r.good 933643 1643301 821651 933644 646890 :=
  r.join (j15883 r d) (j15898 r d) 933643 1643301 (by decide +kernel)
theorem j15900 (r : Rules) (d : Data r) : r.good 940739 1867297 933649 940740 40627 :=
  r.join (g73728_73984_1_1 r d) (g73984_74240_1_1 r d) 940739 1867297 (by decide +kernel)
theorem j15901 (r : Rules) (d : Data r) : r.good 947819 1881517 940759 947820 40649 :=
  r.join (g74240_74496_1_1 r d) (g74496_74752_1_1 r d) 947819 1881517 (by decide +kernel)
theorem j15902 (r : Rules) (d : Data r) : r.good 947819 1867297 933649 947820 81276 :=
  r.join (j15900 r d) (j15901 r d) 947819 1867297 (by decide +kernel)
theorem j15903 (r : Rules) (d : Data r) : r.good 954971 1895665 947833 954972 40672 :=
  r.join (g74752_75008_1_1 r d) (g75008_75264_1_1 r d) 954971 1895665 (by decide +kernel)
theorem j15904 (r : Rules) (d : Data r) : r.good 962033 1909945 954973 962034 40694 :=
  r.join (g75264_75520_1_1 r d) (g75520_75776_1_1 r d) 962033 1909945 (by decide +kernel)
theorem j15905 (r : Rules) (d : Data r) : r.good 962033 1895665 947833 962034 81366 :=
  r.join (j15903 r d) (j15904 r d) 962033 1895665 (by decide +kernel)
theorem j15906 (r : Rules) (d : Data r) : r.good 962033 1867297 933649 962034 162642 :=
  r.join (j15902 r d) (j15905 r d) 962033 1867297 (by decide +kernel)
theorem j15907 (r : Rules) (d : Data r) : r.good 969167 1924081 962041 969168 40715 :=
  r.join (g75776_76032_1_1 r d) (g76032_76288_1_1 r d) 969167 1924081 (by decide +kernel)
theorem j15908 (r : Rules) (d : Data r) : r.good 976091 1938357 969179 976092 40737 :=
  r.join (g76288_76544_1_1 r d) (g76544_76800_1_1 r d) 976091 1938357 (by decide +kernel)
theorem j15909 (r : Rules) (d : Data r) : r.good 976091 1924081 962041 976092 81452 :=
  r.join (j15907 r d) (j15908 r d) 976091 1924081 (by decide +kernel)
theorem j15910 (r : Rules) (d : Data r) : r.good 983447 1952185 976093 983448 40758 :=
  r.join (g76800_77056_1_1 r d) (g77056_77312_1_1 r d) 983447 1952185 (by decide +kernel)
theorem j15911 (r : Rules) (d : Data r) : r.good 990637 1966897 983449 990638 40781 :=
  r.join (g77312_77568_1_1 r d) (g77568_77824_1_1 r d) 990637 1966897 (by decide +kernel)
theorem j15912 (r : Rules) (d : Data r) : r.good 990637 1952185 976093 990638 81539 :=
  r.join (j15910 r d) (j15911 r d) 990637 1952185 (by decide +kernel)
theorem j15913 (r : Rules) (d : Data r) : r.good 990637 1924081 962041 990638 162991 :=
  r.join (j15909 r d) (j15912 r d) 990637 1924081 (by decide +kernel)
theorem j15914 (r : Rules) (d : Data r) : r.good 990637 1867297 933649 990638 325633 :=
  r.join (j15906 r d) (j15913 r d) 990637 1867297 (by decide +kernel)
theorem j15915 (r : Rules) (d : Data r) : r.good 997693 1981285 990643 997694 40802 :=
  r.join (g77824_78080_1_1 r d) (g78080_78336_1_1 r d) 997693 1981285 (by decide +kernel)
theorem j15916 (r : Rules) (d : Data r) : r.good 1004677 1995397 997699 1004678 40823 :=
  r.join (g78336_78592_1_1 r d) (g78592_78848_1_1 r d) 1004677 1995397 (by decide +kernel)
theorem j15917 (r : Rules) (d : Data r) : r.good 1004677 1981285 990643 1004678 81625 :=
  r.join (j15915 r d) (j15916 r d) 1004677 1981285 (by decide +kernel)
theorem j15918 (r : Rules) (d : Data r) : r.good 1011601 2009373 1004687 1011602 40843 :=
  r.join (g78848_79104_1_1 r d) (g79104_79360_1_1 r d) 1011601 2009373 (by decide +kernel)
theorem j15919 (r : Rules) (d : Data r) : r.good 1018733 2023261 1011631 1018734 40863 :=
  r.join (g79360_79616_1_1 r d) (g79616_79872_1_1 r d) 1018733 2023261 (by decide +kernel)
theorem j15920 (r : Rules) (d : Data r) : r.good 1018733 2009373 1004687 1018734 81706 :=
  r.join (j15918 r d) (j15919 r d) 1018733 2009373 (by decide +kernel)
theorem j15921 (r : Rules) (d : Data r) : r.good 1018733 1981285 990643 1018734 163331 :=
  r.join (j15917 r d) (j15920 r d) 1018733 1981285 (by decide +kernel)
theorem j15922 (r : Rules) (d : Data r) : r.good 1025579 2037525 1018763 1025580 40883 :=
  r.join (g79872_80128_1_1 r d) (g80128_80384_1_1 r d) 1025579 2037525 (by decide +kernel)
theorem j15923 (r : Rules) (d : Data r) : r.good 1032841 2051221 1025611 1032842 40904 :=
  r.join (g80384_80640_1_1 r d) (g80640_80896_1_1 r d) 1032841 2051221 (by decide +kernel)
theorem j15924 (r : Rules) (d : Data r) : r.good 1032841 2037525 1018763 1032842 81787 :=
  r.join (j15922 r d) (j15923 r d) 1032841 2037525 (by decide +kernel)
theorem j15925 (r : Rules) (d : Data r) : r.good 1040069 2065693 1032847 1040070 40925 :=
  r.join (g80896_81152_1_1 r d) (g81152_81408_1_1 r d) 1040069 2065693 (by decide +kernel)
theorem j15926 (r : Rules) (d : Data r) : r.good 1047127 2080141 1040071 1047128 40945 :=
  r.join (g81408_81664_1_1 r d) (g81664_81920_1_1 r d) 1047127 2080141 (by decide +kernel)
theorem j15927 (r : Rules) (d : Data r) : r.good 1047127 2065693 1032847 1047128 81870 :=
  r.join (j15925 r d) (j15926 r d) 1047127 2065693 (by decide +kernel)
theorem j15928 (r : Rules) (d : Data r) : r.good 1047127 2037525 1018763 1047128 163657 :=
  r.join (j15924 r d) (j15927 r d) 1047127 2037525 (by decide +kernel)
theorem j15929 (r : Rules) (d : Data r) : r.good 1047127 1981285 990643 1047128 326988 :=
  r.join (j15921 r d) (j15928 r d) 1047127 1981285 (by decide +kernel)
theorem j15930 (r : Rules) (d : Data r) : r.good 1047127 1867297 933649 1047128 652621 :=
  r.join (j15914 r d) (j15929 r d) 1047127 1867297 (by decide +kernel)
theorem j15931 (r : Rules) (d : Data r) : r.good 1047127 1643301 821651 1047128 1299511 :=
  r.join (j15899 r d) (j15930 r d) 1047127 1643301 (by decide +kernel)
theorem j15932 (r : Rules) (d : Data r) : r.good 1054363 2094261 1047131 1054364 40965 :=
  r.join (g81920_82176_1_1 r d) (g82176_82432_1_1 r d) 1054363 2094261 (by decide +kernel)
theorem j15933 (r : Rules) (d : Data r) : r.good 1061623 2108737 1054369 1061624 40985 :=
  r.join (g82432_82688_1_1 r d) (g82688_82944_1_1 r d) 1061623 2108737 (by decide +kernel)
theorem j15934 (r : Rules) (d : Data r) : r.good 1061623 2094261 1047131 1061624 81950 :=
  r.join (j15932 r d) (j15933 r d) 1061623 2094261 (by decide +kernel)
theorem j15935 (r : Rules) (d : Data r) : r.good 1068757 2123257 1061629 1068758 41005 :=
  r.join (g82944_83200_1_1 r d) (g83200_83456_1_1 r d) 1068757 2123257 (by decide +kernel)
theorem j15936 (r : Rules) (d : Data r) : r.good 1075727 2137521 1068761 1075728 41025 :=
  r.join (g83456_83712_1_1 r d) (g83712_83968_1_1 r d) 1075727 2137521 (by decide +kernel)
theorem j15937 (r : Rules) (d : Data r) : r.good 1075727 2123257 1061629 1075728 82030 :=
  r.join (j15935 r d) (j15936 r d) 1075727 2123257 (by decide +kernel)
theorem j15938 (r : Rules) (d : Data r) : r.good 1075727 2094261 1047131 1075728 163980 :=
  r.join (j15934 r d) (j15937 r d) 1075727 2094261 (by decide +kernel)
theorem j15939 (r : Rules) (d : Data r) : r.good 1082761 2151457 1075729 1082762 41045 :=
  r.join (g83968_84224_1_1 r d) (g84224_84480_1_1 r d) 1082761 2151457 (by decide +kernel)
theorem j15940 (r : Rules) (d : Data r) : r.good 1090217 2165553 1082777 1090218 41063 :=
  r.join (g84480_84736_1_1 r d) (g84736_84992_1_1 r d) 1090217 2165553 (by decide +kernel)
theorem j15941 (r : Rules) (d : Data r) : r.good 1090217 2151457 1075729 1090218 82108 :=
  r.join (j15939 r d) (j15940 r d) 1090217 2151457 (by decide +kernel)
theorem j15942 (r : Rules) (d : Data r) : r.good 1096999 2180481 1090241 1097000 41083 :=
  r.join (g84992_85248_1_1 r d) (g85248_85504_1_1 r d) 1096999 2180481 (by decide +kernel)
theorem j15943 (r : Rules) (d : Data r) : r.good 1104193 2194017 1097009 1104194 41102 :=
  r.join (g85504_85760_1_1 r d) (g85760_86016_1_1 r d) 1104193 2194017 (by decide +kernel)
theorem j15944 (r : Rules) (d : Data r) : r.good 1104193 2180481 1090241 1104194 82185 :=
  r.join (j15942 r d) (j15943 r d) 1104193 2180481 (by decide +kernel)
theorem j15945 (r : Rules) (d : Data r) : r.good 1104193 2151457 1075729 1104194 164293 :=
  r.join (j15941 r d) (j15944 r d) 1104193 2151457 (by decide +kernel)
theorem j15946 (r : Rules) (d : Data r) : r.good 1104193 2094261 1047131 1104194 328273 :=
  r.join (j15938 r d) (j15945 r d) 1104193 2094261 (by decide +kernel)
theorem j15947 (r : Rules) (d : Data r) : r.good 1111021 2208405 1104203 1111022 41121 :=
  r.join (g86016_86272_1_1 r d) (g86272_86528_1_1 r d) 1111021 2208405 (by decide +kernel)
theorem j15948 (r : Rules) (d : Data r) : r.good 1118023 2222061 1111031 1118024 41139 :=
  r.join (g86528_86784_1_1 r d) (g86784_87040_1_1 r d) 1118023 2222061 (by decide +kernel)
theorem j15949 (r : Rules) (d : Data r) : r.good 1118023 2208405 1104203 1118024 82260 :=
  r.join (j15947 r d) (j15948 r d) 1118023 2208405 (by decide +kernel)
theorem j15950 (r : Rules) (d : Data r) : r.good 1125431 2236053 1118027 1125432 41159 :=
  r.join (g87040_87296_1_1 r d) (g87296_87552_1_1 r d) 1125431 2236053 (by decide +kernel)
theorem j15951 (r : Rules) (d : Data r) : r.good 1129523 2250865 1125433 1129524 24044 :=
  r.join (g87552_87808_1_1 r d) (g87808_87851_1_1 r d) 1129523 2250865 (by decide +kernel)
theorem j15952 (r : Rules) (d : Data r) : r.good 1129523 2236053 1118027 1129524 65203 :=
  r.join (j15950 r d) (j15951 r d) 1129523 2236053 (by decide +kernel)
theorem j15953 (r : Rules) (d : Data r) : r.good 1129523 2208405 1104203 1129524 147463 :=
  r.join (j15949 r d) (j15952 r d) 1129523 2208405 (by decide +kernel)
theorem j15954 (r : Rules) (d : Data r) : r.good 1129523 2094261 1047131 1129524 475736 :=
  r.join (j15946 r d) (j15953 r d) 1129523 2094261 (by decide +kernel)
theorem j15955 (r : Rules) (d : Data r) : r.good 1129523 1643301 821651 1129524 1775247 :=
  r.join (j15931 r d) (j15954 r d) 1129523 1643301 (by decide +kernel)
theorem j15956 (r : Rules) (d : Data r) : r.good 1129523 1160890 17863 1129524 6408306 :=
  r.join (j15868 r d) (j15955 r d) 1129523 1160890 (by decide +kernel)
theorem block424 (r : Rules) (d : Data r) : r.cover 1129529 1160729 :=
  r.finish (j15956 r d) 1129529 1160729 65 (by decide +kernel)
theorem j15957 (r : Rules) (d : Data r) : r.good 1152286 1193339 19373 20400 6395 :=
  r.join (g2190_2247_58_61 r d) (g2247_2304_56_59 r d) 1152286 1193339 (by decide +kernel)
theorem j15958 (r : Rules) (d : Data r) : r.good 1159980 1193339 18917 20400 8557 :=
  r.join (g2151_2190_60_63 r d) (j15957 r d) 1159980 1193339 (by decide +kernel)
theorem j15959 (r : Rules) (d : Data r) : r.good 1159980 1192164 18341 20400 11450 :=
  r.join (g2100_2151_61_64 r d) (j15958 r d) 1159980 1192164 (by decide +kernel)
theorem j15960 (r : Rules) (d : Data r) : r.good 1158355 1200818 20407 21530 6374 :=
  r.join (g2304_2368_55_58 r d) (g2368_2416_53_56 r d) 1158355 1200818 (by decide +kernel)
theorem j15961 (r : Rules) (d : Data r) : r.good 1154036 1200365 21557 22962 8259 :=
  r.join (g2416_2488_52_55 r d) (g2488_2560_50_53 r d) 1154036 1200365 (by decide +kernel)
theorem j15962 (r : Rules) (d : Data r) : r.good 1158355 1200365 20407 22962 14633 :=
  r.join (j15960 r d) (j15961 r d) 1158355 1200365 (by decide +kernel)
theorem j15963 (r : Rules) (d : Data r) : r.good 1159980 1192164 18341 22962 26083 :=
  r.join (j15959 r d) (j15962 r d) 1159980 1192164 (by decide +kernel)
theorem j15964 (r : Rules) (d : Data r) : r.good 1151235 1196111 24169 25584 7418 :=
  r.join (g2688_2752_46_49 r d) (g2752_2816_45_47 r d) 1151235 1196111 (by decide +kernel)
theorem j15965 (r : Rules) (d : Data r) : r.good 1159248 1194075 22963 25584 14796 :=
  r.join (g2560_2688_48_51 r d) (j15964 r d) 1159248 1194075 (by decide +kernel)
theorem j15966 (r : Rules) (d : Data r) : r.good 1155503 1202682 25589 28184 15007 :=
  r.join (g2816_2944_43_46 r d) (g2944_3072_41_44 r d) 1155503 1202682 (by decide +kernel)
theorem j15967 (r : Rules) (d : Data r) : r.good 1159248 1194075 22963 28184 29803 :=
  r.join (j15965 r d) (j15966 r d) 1159248 1194075 (by decide +kernel)
theorem j15968 (r : Rules) (d : Data r) : r.good 1159980 1192164 18341 28184 55886 :=
  r.join (j15963 r d) (j15967 r d) 1159980 1192164 (by decide +kernel)
theorem j15969 (r : Rules) (d : Data r) : r.good 1148667 1208392 28201 30870 15204 :=
  r.join (g3072_3200_39_42 r d) (g3200_3328_37_40 r d) 1148667 1208392 (by decide +kernel)
theorem j15970 (r : Rules) (d : Data r) : r.good 1160388 1192768 30871 33488 15332 :=
  r.join (g3328_3456_36_38 r d) (g3456_3584_34_36 r d) 1160388 1192768 (by decide +kernel)
theorem j15971 (r : Rules) (d : Data r) : r.good 1160388 1192768 28201 33488 30536 :=
  r.join (j15969 r d) (j15970 r d) 1160388 1192768 (by decide +kernel)
theorem j15972 (r : Rules) (d : Data r) : r.good 1157984 1194302 33493 38892 30947 :=
  r.join (g3584_3840_32_35 r d) (g3840_4096_29_32 r d) 1157984 1194302 (by decide +kernel)
theorem j15973 (r : Rules) (d : Data r) : r.good 1160388 1192768 28201 38892 61483 :=
  r.join (j15971 r d) (j15972 r d) 1160388 1192768 (by decide +kernel)
theorem j15974 (r : Rules) (d : Data r) : r.good 1160388 1192164 18341 38892 117369 :=
  r.join (j15968 r d) (j15973 r d) 1160388 1192164 (by decide +kernel)
theorem j15975 (r : Rules) (d : Data r) : r.good 1151098 1205992 38903 44274 31421 :=
  r.join (g4096_4352_27_30 r d) (g4352_4608_26_28 r d) 1151098 1205992 (by decide +kernel)
theorem j15976 (r : Rules) (d : Data r) : r.good 1147033 1195532 44279 49872 31790 :=
  r.join (g4608_4864_24_26 r d) (g4864_5120_23_25 r d) 1147033 1195532 (by decide +kernel)
theorem j15977 (r : Rules) (d : Data r) : r.good 1151098 1195532 38903 49872 63211 :=
  r.join (j15975 r d) (j15976 r d) 1151098 1195532 (by decide +kernel)
theorem j15978 (r : Rules) (d : Data r) : r.good 1158806 1197047 49877 55502 32057 :=
  r.join (g5120_5376_22_23 r d) (g5376_5632_20_22 r d) 1158806 1197047 (by decide +kernel)
theorem j15979 (r : Rules) (d : Data r) : r.good 1158259 1221241 55511 60962 32352 :=
  r.join (g5632_5888_19_21 r d) (g5888_6144_19_20 r d) 1158259 1221241 (by decide +kernel)
theorem j15980 (r : Rules) (d : Data r) : r.good 1158806 1197047 49877 60962 64409 :=
  r.join (j15978 r d) (j15979 r d) 1158806 1197047 (by decide +kernel)
theorem j15981 (r : Rules) (d : Data r) : r.good 1158806 1195532 38903 60962 127620 :=
  r.join (j15977 r d) (j15980 r d) 1158806 1195532 (by decide +kernel)
theorem j15982 (r : Rules) (d : Data r) : r.good 1148814 1212940 61001 66798 32628 :=
  r.join (g6144_6400_18_19 r d) (g6400_6656_17_18 r d) 1148814 1212940 (by decide +kernel)
theorem j15983 (r : Rules) (d : Data r) : r.good 1159504 1202561 66809 72470 32946 :=
  r.join (g6656_6912_16_17 r d) (g6912_7168_16_17 r d) 1159504 1202561 (by decide +kernel)
theorem j15984 (r : Rules) (d : Data r) : r.good 1159504 1202561 61001 72470 65574 :=
  r.join (j15982 r d) (j15983 r d) 1159504 1202561 (by decide +kernel)
theorem j15985 (r : Rules) (d : Data r) : r.good 1130295 1205871 72481 78204 33179 :=
  r.join (g7168_7424_15_16 r d) (g7424_7680_14_15 r d) 1130295 1205871 (by decide +kernel)
theorem j15986 (r : Rules) (d : Data r) : r.good 1135078 1216244 78229 84048 33397 :=
  r.join (g7680_7936_14_15 r d) (g7936_8192_13_14 r d) 1135078 1216244 (by decide +kernel)
theorem j15987 (r : Rules) (d : Data r) : r.good 1135078 1205871 72481 84048 66576 :=
  r.join (j15985 r d) (j15986 r d) 1135078 1205871 (by decide +kernel)
theorem j15988 (r : Rules) (d : Data r) : r.good 1159504 1202561 61001 84048 132150 :=
  r.join (j15984 r d) (j15987 r d) 1159504 1202561 (by decide +kernel)
theorem j15989 (r : Rules) (d : Data r) : r.good 1159504 1195532 38903 84048 259770 :=
  r.join (j15981 r d) (j15988 r d) 1159504 1195532 (by decide +kernel)
theorem j15990 (r : Rules) (d : Data r) : r.good 1160388 1192164 18341 84048 377139 :=
  r.join (j15974 r d) (j15989 r d) 1160388 1192164 (by decide +kernel)
theorem j15991 (r : Rules) (d : Data r) : r.good 1130753 1217901 84053 89910 33603 :=
  r.join (g8192_8448_13_14 r d) (g8448_8704_12_13 r d) 1130753 1217901 (by decide +kernel)
theorem j15992 (r : Rules) (d : Data r) : r.good 1147404 1205970 89917 95618 33794 :=
  r.join (g8704_8960_12_13 r d) (g8960_9216_12_12 r d) 1147404 1205970 (by decide +kernel)
theorem j15993 (r : Rules) (d : Data r) : r.good 1147404 1205970 84053 95618 67397 :=
  r.join (j15991 r d) (j15992 r d) 1147404 1205970 (by decide +kernel)
theorem j15994 (r : Rules) (d : Data r) : r.good 1117391 1243072 95621 101582 33975 :=
  r.join (g9216_9472_11_12 r d) (g9472_9728_11_12 r d) 1117391 1243072 (by decide +kernel)
theorem j15995 (r : Rules) (d : Data r) : r.good 1150523 1219187 101599 107610 34147 :=
  r.join (g9728_9984_11_11 r d) (g9984_10240_10_11 r d) 1150523 1219187 (by decide +kernel)
theorem j15996 (r : Rules) (d : Data r) : r.good 1150523 1219187 95621 107610 68122 :=
  r.join (j15994 r d) (j15995 r d) 1150523 1219187 (by decide +kernel)
theorem j15997 (r : Rules) (d : Data r) : r.good 1150523 1205970 84053 107610 135519 :=
  r.join (j15993 r d) (j15996 r d) 1150523 1205970 (by decide +kernel)
theorem j15998 (r : Rules) (d : Data r) : r.good 1135370 1216390 107621 113538 34312 :=
  r.join (g10240_10496_10_11 r d) (g10496_10752_10_10 r d) 1135370 1216390 (by decide +kernel)
theorem j15999 (r : Rules) (d : Data r) : r.good 1076697 1248928 113539 119634 34468 :=
  r.join (g10752_11008_9_10 r d) (g11008_11264_9_10 r d) 1076697 1248928 (by decide +kernel)
theorem j16000 (r : Rules) (d : Data r) : r.good 1135370 1216390 107621 119634 68780 :=
  r.join (j15998 r d) (j15999 r d) 1135370 1216390 (by decide +kernel)
theorem j16001 (r : Rules) (d : Data r) : r.good 1129563 1196529 119653 125508 34616 :=
  r.join (g11264_11520_9_9 r d) (g11520_11776_9_9 r d) 1129563 1196529 (by decide +kernel)
theorem j16002 (r : Rules) (d : Data r) : r.good 1156581 1255089 125509 131544 34756 :=
  r.join (g11776_12032_9_9 r d) (g12032_12288_8_9 r d) 1156581 1255089 (by decide +kernel)
theorem j16003 (r : Rules) (d : Data r) : r.good 1156581 1196529 119653 131544 69372 :=
  r.join (j16001 r d) (j16002 r d) 1156581 1196529 (by decide +kernel)
theorem j16004 (r : Rules) (d : Data r) : r.good 1156581 1196529 107621 131544 138152 :=
  r.join (j16000 r d) (j16003 r d) 1156581 1196529 (by decide +kernel)
theorem j16005 (r : Rules) (d : Data r) : r.good 1156581 1196529 84053 131544 273671 :=
  r.join (j15997 r d) (j16004 r d) 1156581 1196529 (by decide +kernel)
theorem j16006 (r : Rules) (d : Data r) : r.good 1099864 1211336 131561 137484 34893 :=
  r.join (g12288_12544_8_9 r d) (g12544_12800_8_8 r d) 1099864 1211336 (by decide +kernel)
theorem j16007 (r : Rules) (d : Data r) : r.good 1148936 1237418 137491 143618 35021 :=
  r.join (g12800_13056_8_8 r d) (g13056_13312_8_8 r d) 1148936 1237418 (by decide +kernel)
theorem j16008 (r : Rules) (d : Data r) : r.good 1148936 1211336 131561 143618 69914 :=
  r.join (j16006 r d) (j16007 r d) 1148936 1211336 (by decide +kernel)
theorem j16009 (r : Rules) (d : Data r) : r.good 1048103 1292660 143629 149730 35149 :=
  r.join (g13312_13568_7_8 r d) (g13568_13824_7_8 r d) 1048103 1292660 (by decide +kernel)
theorem j16010 (r : Rules) (d : Data r) : r.good 1090033 1197847 143629 155720 70416 :=
  r.join (j16009 r d) (j15678 r d) 1090033 1197847 (by decide +kernel)
theorem j16011 (r : Rules) (d : Data r) : r.good 1148936 1197847 131561 155720 140330 :=
  r.join (j16008 r d) (j16010 r d) 1148936 1197847 (by decide +kernel)
theorem j16012 (r : Rules) (d : Data r) : r.good 1133797 1245783 155723 161972 35383 :=
  r.join (g14336_14592_7_7 r d) (g14592_14848_7_7 r d) 1133797 1245783 (by decide +kernel)
theorem j16013 (r : Rules) (d : Data r) : r.good 1156127 1295815 161977 168294 35498 :=
  r.join (g14848_15104_7_7 r d) (g15104_15360_6_7 r d) 1156127 1295815 (by decide +kernel)
theorem j16014 (r : Rules) (d : Data r) : r.good 1156127 1245783 155723 168294 70881 :=
  r.join (j16012 r d) (j16013 r d) 1156127 1245783 (by decide +kernel)
theorem j16015 (r : Rules) (d : Data r) : r.good 1046802 1200142 168323 174468 35608 :=
  r.join (g15360_15616_6_7 r d) (g15616_15872_6_6 r d) 1046802 1200142 (by decide +kernel)
theorem j16016 (r : Rules) (d : Data r) : r.good 1083066 1200142 168323 180512 71320 :=
  r.join (j16015 r d) (j15685 r d) 1083066 1200142 (by decide +kernel)
theorem j16017 (r : Rules) (d : Data r) : r.good 1156127 1200142 155723 180512 142201 :=
  r.join (j16014 r d) (j16016 r d) 1156127 1200142 (by decide +kernel)
theorem j16018 (r : Rules) (d : Data r) : r.good 1156127 1197847 131561 180512 282531 :=
  r.join (j16011 r d) (j16017 r d) 1156127 1197847 (by decide +kernel)
theorem j16019 (r : Rules) (d : Data r) : r.good 1156581 1196529 84053 180512 556202 :=
  r.join (j16005 r d) (j16018 r d) 1156581 1196529 (by decide +kernel)
theorem j16020 (r : Rules) (d : Data r) : r.good 1160388 1192164 18341 180512 933341 :=
  r.join (j15990 r d) (j16019 r d) 1160388 1192164 (by decide +kernel)
theorem j16021 (r : Rules) (d : Data r) : r.good 1157586 1307130 186733 192932 35910 :=
  r.join (g16896_17152_6_6 r d) (g17152_17408_6_6 r d) 1157586 1307130 (by decide +kernel)
theorem j16022 (r : Rules) (d : Data r) : r.good 1157586 1263730 180533 192932 71723 :=
  r.join (j15691 r d) (j16021 r d) 1157586 1263730 (by decide +kernel)
theorem j16023 (r : Rules) (d : Data r) : r.good 996055 1350642 192949 199212 36005 :=
  r.join (g17408_17664_5_6 r d) (g17664_17920_5_6 r d) 996055 1350642 (by decide +kernel)
theorem j16024 (r : Rules) (d : Data r) : r.good 1027795 1195481 192949 205560 72104 :=
  r.join (j16023 r d) (j15695 r d) 1027795 1195481 (by decide +kernel)
theorem j16025 (r : Rules) (d : Data r) : r.good 1157586 1195481 180533 205560 143827 :=
  r.join (j16022 r d) (j16024 r d) 1157586 1195481 (by decide +kernel)
theorem j16026 (r : Rules) (d : Data r) : r.good 1152355 1346153 224359 230472 36444 :=
  r.join (g19968_20224_5_5 r d) (g20224_20480_5_5 r d) 1152355 1346153 (by decide +kernel)
theorem j16027 (r : Rules) (d : Data r) : r.good 1152355 1308893 218149 230472 72805 :=
  r.join (j15701 r d) (j16026 r d) 1152355 1308893 (by decide +kernel)
theorem j16028 (r : Rules) (d : Data r) : r.good 1152355 1233533 205589 230472 145270 :=
  r.join (j15700 r d) (j16027 r d) 1152355 1233533 (by decide +kernel)
theorem j16029 (r : Rules) (d : Data r) : r.good 1157586 1195481 180533 230472 289097 :=
  r.join (j16025 r d) (j16028 r d) 1157586 1195481 (by decide +kernel)
theorem j16030 (r : Rules) (d : Data r) : r.good 948572 1382873 230479 237144 36525 :=
  r.join (g20480_20736_4_5 r d) (g20736_20992_4_5 r d) 948572 1382873 (by decide +kernel)
theorem j16031 (r : Rules) (d : Data r) : r.good 973916 1201704 237151 243480 36606 :=
  r.join (g20992_21248_4_5 r d) (g21248_21504_4_4 r d) 973916 1201704 (by decide +kernel)
theorem j16032 (r : Rules) (d : Data r) : r.good 973916 1201704 230479 243480 73131 :=
  r.join (j16030 r d) (j16031 r d) 973916 1201704 (by decide +kernel)
theorem j16033 (r : Rules) (d : Data r) : r.good 1024132 1201704 230479 256034 146570 :=
  r.join (j16032 r d) (j15711 r d) 1024132 1201704 (by decide +kernel)
theorem j16034 (r : Rules) (d : Data r) : r.good 1126876 1201704 230479 281720 294320 :=
  r.join (j16033 r d) (j15719 r d) 1126876 1201704 (by decide +kernel)
theorem j16035 (r : Rules) (d : Data r) : r.good 1157586 1195481 180533 281720 583417 :=
  r.join (j16029 r d) (j16034 r d) 1157586 1195481 (by decide +kernel)
theorem j16036 (r : Rules) (d : Data r) : r.good 1153444 1408684 281737 288362 37109 :=
  r.join (g24576_24832_4_4 r d) (g24832_25088_4_4 r d) 1153444 1408684 (by decide +kernel)
theorem j16037 (r : Rules) (d : Data r) : r.good 884463 1441914 288383 294822 37177 :=
  r.join (g25088_25344_3_4 r d) (g25344_25600_3_4 r d) 884463 1441914 (by decide +kernel)
theorem j16038 (r : Rules) (d : Data r) : r.good 1153444 1408684 281737 294822 74286 :=
  r.join (j16036 r d) (j16037 r d) 1153444 1408684 (by decide +kernel)
theorem j16039 (r : Rules) (d : Data r) : r.good 904209 1192635 294829 301404 37243 :=
  r.join (g25600_25856_3_4 r d) (g25856_26112_3_3 r d) 904209 1192635 (by decide +kernel)
theorem j16040 (r : Rules) (d : Data r) : r.good 922953 1192635 294829 307652 74549 :=
  r.join (j16039 r d) (j15726 r d) 922953 1192635 (by decide +kernel)
theorem j16041 (r : Rules) (d : Data r) : r.good 1153444 1192635 281737 307652 148835 :=
  r.join (j16038 r d) (j16040 r d) 1153444 1192635 (by decide +kernel)
theorem j16042 (r : Rules) (d : Data r) : r.good 1153444 1192635 281737 333428 298662 :=
  r.join (j16041 r d) (j15735 r d) 1153444 1192635 (by decide +kernel)
theorem j16043 (r : Rules) (d : Data r) : r.good 1138497 1491771 372943 379500 37931 :=
  r.join (g31744_32000_3_3 r d) (g32000_32256_3_3 r d) 1138497 1491771 (by decide +kernel)
theorem j16044 (r : Rules) (d : Data r) : r.good 1158351 1518003 379501 386118 37982 :=
  r.join (g32256_32512_3_3 r d) (g32512_32768_3_3 r d) 1158351 1518003 (by decide +kernel)
theorem j16045 (r : Rules) (d : Data r) : r.good 1158351 1491771 372943 386118 75913 :=
  r.join (j16043 r d) (j16044 r d) 1158351 1491771 (by decide +kernel)
theorem j16046 (r : Rules) (d : Data r) : r.good 1158351 1437763 359441 386118 151615 :=
  r.join (j15746 r d) (j16045 r d) 1158351 1437763 (by decide +kernel)
theorem j16047 (r : Rules) (d : Data r) : r.good 1158351 1333731 333433 386118 302359 :=
  r.join (j15743 r d) (j16046 r d) 1158351 1333731 (by decide +kernel)
theorem j16048 (r : Rules) (d : Data r) : r.good 1158351 1192635 281737 386118 601021 :=
  r.join (j16042 r d) (j16047 r d) 1158351 1192635 (by decide +kernel)
theorem j16049 (r : Rules) (d : Data r) : r.good 1158351 1192635 180533 386118 1184438 :=
  r.join (j16035 r d) (j16048 r d) 1158351 1192635 (by decide +kernel)
theorem j16050 (r : Rules) (d : Data r) : r.good 1160388 1192164 18341 386118 2117779 :=
  r.join (j16020 r d) (j16049 r d) 1160388 1192164 (by decide +kernel)
theorem j16051 (r : Rules) (d : Data r) : r.good 785198 1544475 386119 392600 38032 :=
  r.join (g32768_33024_2_3 r d) (g33024_33280_2_3 r d) 785198 1544475 (by decide +kernel)
theorem j16052 (r : Rules) (d : Data r) : r.good 798302 1570443 392611 399152 38081 :=
  r.join (g33280_33536_2_3 r d) (g33536_33792_2_3 r d) 798302 1570443 (by decide +kernel)
theorem j16053 (r : Rules) (d : Data r) : r.good 798302 1544475 386119 399152 76113 :=
  r.join (j16051 r d) (j16052 r d) 798302 1544475 (by decide +kernel)
theorem j16054 (r : Rules) (d : Data r) : r.good 825182 1197488 386119 412592 152424 :=
  r.join (j16053 r d) (j15760 r d) 825182 1197488 (by decide +kernel)
theorem j16055 (r : Rules) (d : Data r) : r.good 877966 1197488 386119 438984 305607 :=
  r.join (j16054 r d) (j15768 r d) 877966 1197488 (by decide +kernel)
theorem j16056 (r : Rules) (d : Data r) : r.good 985238 1197488 386119 492620 614085 :=
  r.join (j16055 r d) (j15784 r d) 985238 1197488 (by decide +kernel)
theorem j16057 (r : Rules) (d : Data r) : r.good 1133942 1680320 560107 566972 39125 :=
  r.join (g46080_46336_2_2 r d) (g46336_46592_2_2 r d) 1133942 1680320 (by decide +kernel)
theorem j16058 (r : Rules) (d : Data r) : r.good 1147294 1700930 566977 573648 39160 :=
  r.join (g46592_46848_2_2 r d) (g46848_47104_2_2 r d) 1147294 1700930 (by decide +kernel)
theorem j16059 (r : Rules) (d : Data r) : r.good 1147294 1680320 560107 573648 78285 :=
  r.join (j16057 r d) (j16058 r d) 1147294 1680320 (by decide +kernel)
theorem j16060 (r : Rules) (d : Data r) : r.good 1147294 1639568 546523 573648 156425 :=
  r.join (j15803 r d) (j16059 r d) 1147294 1639568 (by decide +kernel)
theorem j16061 (r : Rules) (d : Data r) : r.good 1154066 1721018 573673 580418 39194 :=
  r.join (g47104_47360_2_2 r d) (g47360_47616_1_2 r d) 1154066 1721018 (by decide +kernel)
theorem j16062 (r : Rules) (d : Data r) : r.good 587057 1741412 580471 587058 39229 :=
  r.join (g47616_47872_1_2 r d) (g47872_48128_1_2 r d) 587057 1741412 (by decide +kernel)
theorem j16063 (r : Rules) (d : Data r) : r.good 1154066 1721018 573673 587058 78423 :=
  r.join (j16061 r d) (j16062 r d) 1154066 1721018 (by decide +kernel)
theorem j16064 (r : Rules) (d : Data r) : r.good 593933 1761188 587063 593934 39263 :=
  r.join (g48128_48384_1_2 r d) (g48384_48640_1_2 r d) 593933 1761188 (by decide +kernel)
theorem j16065 (r : Rules) (d : Data r) : r.good 600703 1194601 593951 600704 39296 :=
  r.join (g48640_48896_1_2 r d) (g48896_49152_1_1 r d) 600703 1194601 (by decide +kernel)
theorem j16066 (r : Rules) (d : Data r) : r.good 600703 1194601 587063 600704 78559 :=
  r.join (j16064 r d) (j16065 r d) 600703 1194601 (by decide +kernel)
theorem j16067 (r : Rules) (d : Data r) : r.good 1154066 1194601 573673 600704 156982 :=
  r.join (j16063 r d) (j16066 r d) 1154066 1194601 (by decide +kernel)
theorem j16068 (r : Rules) (d : Data r) : r.good 1154066 1194601 546523 600704 313407 :=
  r.join (j16060 r d) (j16067 r d) 1154066 1194601 (by decide +kernel)
theorem j16069 (r : Rules) (d : Data r) : r.good 1154066 1194601 492629 600704 624462 :=
  r.join (j15800 r d) (j16068 r d) 1154066 1194601 (by decide +kernel)
theorem j16070 (r : Rules) (d : Data r) : r.good 1154066 1194601 386119 600704 1238547 :=
  r.join (j16056 r d) (j16069 r d) 1154066 1194601 (by decide +kernel)
theorem j16071 (r : Rules) (d : Data r) : r.good 1154066 1194601 386119 821648 2512104 :=
  r.join (j16070 r d) (j15866 r d) 1154066 1194601 (by decide +kernel)
theorem j16072 (r : Rules) (d : Data r) : r.good 1160388 1192164 18341 821648 4629883 :=
  r.join (j16050 r d) (j16071 r d) 1160388 1192164 (by decide +kernel)
theorem j16073 (r : Rules) (d : Data r) : r.good 1132519 2250865 1125433 1132520 41177 :=
  r.join (g87552_87808_1_1 r d) (g87808_88064_1_1 r d) 1132519 2250865 (by decide +kernel)
theorem j16074 (r : Rules) (d : Data r) : r.good 1132519 2236053 1118027 1132520 82336 :=
  r.join (j15950 r d) (j16073 r d) 1132519 2236053 (by decide +kernel)
theorem j16075 (r : Rules) (d : Data r) : r.good 1132519 2208405 1104203 1132520 164596 :=
  r.join (j15949 r d) (j16074 r d) 1132519 2208405 (by decide +kernel)
theorem j16076 (r : Rules) (d : Data r) : r.good 1139669 2265057 1132529 1139670 41195 :=
  r.join (g88064_88320_1_1 r d) (g88320_88576_1_1 r d) 1139669 2265057 (by decide +kernel)
theorem j16077 (r : Rules) (d : Data r) : r.good 1146967 2279361 1139681 1146968 41215 :=
  r.join (g88576_88832_1_1 r d) (g88832_89088_1_1 r d) 1146967 2279361 (by decide +kernel)
theorem j16078 (r : Rules) (d : Data r) : r.good 1146967 2265057 1132529 1146968 82410 :=
  r.join (j16076 r d) (j16077 r d) 1146967 2265057 (by decide +kernel)
theorem j16079 (r : Rules) (d : Data r) : r.good 1154159 2293977 1146989 1154160 41233 :=
  r.join (g89088_89344_1_1 r d) (g89344_89600_1_1 r d) 1154159 2293977 (by decide +kernel)
theorem j16080 (r : Rules) (d : Data r) : r.good 1160717 2308345 1154173 1160718 38833 :=
  r.join (g89600_89856_1_1 r d) (g89856_90082_1_1 r d) 1160717 2308345 (by decide +kernel)
theorem j16081 (r : Rules) (d : Data r) : r.good 1160717 2293977 1146989 1160718 80066 :=
  r.join (j16079 r d) (j16080 r d) 1160717 2293977 (by decide +kernel)
theorem j16082 (r : Rules) (d : Data r) : r.good 1160717 2265057 1132529 1160718 162476 :=
  r.join (j16078 r d) (j16081 r d) 1160717 2265057 (by decide +kernel)
theorem j16083 (r : Rules) (d : Data r) : r.good 1160717 2208405 1104203 1160718 327072 :=
  r.join (j16075 r d) (j16082 r d) 1160717 2208405 (by decide +kernel)
theorem j16084 (r : Rules) (d : Data r) : r.good 1160717 2094261 1047131 1160718 655345 :=
  r.join (j15946 r d) (j16083 r d) 1160717 2094261 (by decide +kernel)
theorem j16085 (r : Rules) (d : Data r) : r.good 1160717 1643301 821651 1160718 1954856 :=
  r.join (j15931 r d) (j16084 r d) 1160717 1643301 (by decide +kernel)
theorem j16086 (r : Rules) (d : Data r) : r.good 1160717 1192164 18341 1160718 6584739 :=
  r.join (j16072 r d) (j16085 r d) 1160717 1192164 (by decide +kernel)
theorem block425 (r : Rules) (d : Data r) : r.cover 1160730 1191930 :=
  r.finish (j16086 r d) 1160730 1191930 65 (by decide +kernel)
theorem j16087 (r : Rules) (d : Data r) : r.good 22961 1224534 18839 22962 22846 :=
  r.join (g2145_2304_1_64 r d) (g2304_2560_1_64 r d) 22961 1224534 (by decide +kernel)
theorem j16088 (r : Rules) (d : Data r) : r.good 28183 1224534 18839 28184 51419 :=
  r.join (j16087 r d) (j13424 r d) 28183 1224534 (by decide +kernel)
theorem j16089 (r : Rules) (d : Data r) : r.good 38891 1224534 18839 38892 111223 :=
  r.join (j16088 r d) (j13428 r d) 38891 1224534 (by decide +kernel)
theorem j16090 (r : Rules) (d : Data r) : r.good 84047 1224534 18839 84048 367456 :=
  r.join (j16089 r d) (j13445 r d) 84047 1224534 (by decide +kernel)
theorem j16091 (r : Rules) (d : Data r) : r.good 180511 1224534 18839 180512 922253 :=
  r.join (j16090 r d) (j13477 r d) 180511 1224534 (by decide +kernel)
theorem j16092 (r : Rules) (d : Data r) : r.good 386117 1224534 18839 386118 2106620 :=
  r.join (j16091 r d) (j14370 r d) 386117 1224534 (by decide +kernel)
theorem j16093 (r : Rules) (d : Data r) : r.good 821647 1224534 18839 821648 4618724 :=
  r.join (j16092 r d) (j15368 r d) 821647 1224534 (by decide +kernel)
theorem j16094 (r : Rules) (d : Data r) : r.good 1118023 4444123 1111031 1118024 41139 :=
  r.join (g86528_86784_1_3 r d) (g86784_87040_1_3 r d) 1118023 4444123 (by decide +kernel)
theorem j16095 (r : Rules) (d : Data r) : r.good 1118023 4416811 1104203 1118024 82260 :=
  r.join (j15619 r d) (j16094 r d) 1118023 4416811 (by decide +kernel)
theorem j16096 (r : Rules) (d : Data r) : r.good 1125431 4472107 1118027 1125432 41159 :=
  r.join (g87040_87296_1_3 r d) (g87296_87552_1_3 r d) 1125431 4472107 (by decide +kernel)
theorem j16097 (r : Rules) (d : Data r) : r.good 1132519 4501731 1125433 1132520 41177 :=
  r.join (g87552_87808_1_3 r d) (g87808_88064_1_3 r d) 1132519 4501731 (by decide +kernel)
theorem j16098 (r : Rules) (d : Data r) : r.good 1132519 4472107 1118027 1132520 82336 :=
  r.join (j16096 r d) (j16097 r d) 1132519 4472107 (by decide +kernel)
theorem j16099 (r : Rules) (d : Data r) : r.good 1132519 4416811 1104203 1132520 164596 :=
  r.join (j16095 r d) (j16098 r d) 1132519 4416811 (by decide +kernel)
theorem j16100 (r : Rules) (d : Data r) : r.good 1139669 4530115 1132529 1139670 41195 :=
  r.join (g88064_88320_1_3 r d) (g88320_88576_1_3 r d) 1139669 4530115 (by decide +kernel)
theorem j16101 (r : Rules) (d : Data r) : r.good 1146967 4558723 1139681 1146968 41215 :=
  r.join (g88576_88832_1_3 r d) (g88832_89088_1_3 r d) 1146967 4558723 (by decide +kernel)
theorem j16102 (r : Rules) (d : Data r) : r.good 1146967 4530115 1132529 1146968 82410 :=
  r.join (j16100 r d) (j16101 r d) 1146967 4530115 (by decide +kernel)
theorem j16103 (r : Rules) (d : Data r) : r.good 1154159 4587955 1146989 1154160 41233 :=
  r.join (g89088_89344_1_3 r d) (g89344_89600_1_3 r d) 1154159 4587955 (by decide +kernel)
theorem j16104 (r : Rules) (d : Data r) : r.good 1161137 4616691 1154173 1161138 41251 :=
  r.join (g89600_89856_1_3 r d) (g89856_90112_1_3 r d) 1161137 4616691 (by decide +kernel)
theorem j16105 (r : Rules) (d : Data r) : r.good 1161137 4587955 1146989 1161138 82484 :=
  r.join (j16103 r d) (j16104 r d) 1161137 4587955 (by decide +kernel)
theorem j16106 (r : Rules) (d : Data r) : r.good 1161137 4530115 1132529 1161138 164894 :=
  r.join (j16102 r d) (j16105 r d) 1161137 4530115 (by decide +kernel)
theorem j16107 (r : Rules) (d : Data r) : r.good 1161137 4416811 1104203 1161138 329490 :=
  r.join (j16099 r d) (j16106 r d) 1161137 4416811 (by decide +kernel)
theorem j16108 (r : Rules) (d : Data r) : r.good 1161137 4188523 1047131 1161138 657763 :=
  r.join (j15618 r d) (j16107 r d) 1161137 4188523 (by decide +kernel)
theorem j16109 (r : Rules) (d : Data r) : r.good 1167937 4644571 1161143 1167938 41269 :=
  r.join (g90112_90368_1_3 r d) (g90368_90624_1_3 r d) 1167937 4644571 (by decide +kernel)
theorem j16110 (r : Rules) (d : Data r) : r.good 1175257 4671811 1167953 1175258 41287 :=
  r.join (g90624_90880_1_3 r d) (g90880_91136_1_3 r d) 1175257 4671811 (by decide +kernel)
theorem j16111 (r : Rules) (d : Data r) : r.good 1175257 4644571 1161143 1175258 82556 :=
  r.join (j16109 r d) (j16110 r d) 1175257 4644571 (by decide +kernel)
theorem j16112 (r : Rules) (d : Data r) : r.good 1182121 4701067 1175267 1182122 41304 :=
  r.join (g91136_91392_1_3 r d) (g91392_91648_1_3 r d) 1182121 4701067 (by decide +kernel)
theorem j16113 (r : Rules) (d : Data r) : r.good 1189121 4728531 1182133 1189122 41322 :=
  r.join (g91648_91904_1_3 r d) (g91904_92160_1_3 r d) 1189121 4728531 (by decide +kernel)
theorem j16114 (r : Rules) (d : Data r) : r.good 1189121 4701067 1175267 1189122 82626 :=
  r.join (j16112 r d) (j16113 r d) 1189121 4701067 (by decide +kernel)
theorem j16115 (r : Rules) (d : Data r) : r.good 1189121 4644571 1161143 1189122 165182 :=
  r.join (j16111 r d) (j16114 r d) 1189121 4644571 (by decide +kernel)
theorem j16116 (r : Rules) (d : Data r) : r.good 1191923 4644571 1161143 1191924 181328 :=
  r.join (j16115 r d) (g92160_92360_1_3 r d) 1191923 4644571 (by decide +kernel)
theorem j16117 (r : Rules) (d : Data r) : r.good 1191923 4188523 1047131 1191924 839091 :=
  r.join (j16108 r d) (j16116 r d) 1191923 4188523 (by decide +kernel)
theorem j16118 (r : Rules) (d : Data r) : r.good 1191923 4005067 821651 1191924 2138602 :=
  r.join (j15567 r d) (j16117 r d) 1191923 4005067 (by decide +kernel)
theorem j16119 (r : Rules) (d : Data r) : r.good 1191923 1224534 18839 1191924 6757326 :=
  r.join (j16093 r d) (j16118 r d) 1191923 1224534 (by decide +kernel)
theorem block426 (r : Rules) (d : Data r) : r.cover 1191931 1223131 :=
  r.finish (j16119 r d) 1191931 1223131 65 (by decide +kernel)
theorem j16120 (r : Rules) (d : Data r) : r.good 22961 1254564 19301 22962 20627 :=
  r.join (g2186_2304_1_64 r d) (g2304_2560_1_64 r d) 22961 1254564 (by decide +kernel)
theorem j16121 (r : Rules) (d : Data r) : r.good 28183 1254564 19301 28184 49200 :=
  r.join (j16120 r d) (j13424 r d) 28183 1254564 (by decide +kernel)
theorem j16122 (r : Rules) (d : Data r) : r.good 38891 1254564 19301 38892 109004 :=
  r.join (j16121 r d) (j13428 r d) 38891 1254564 (by decide +kernel)
theorem j16123 (r : Rules) (d : Data r) : r.good 84047 1254564 19301 84048 365237 :=
  r.join (j16122 r d) (j13445 r d) 84047 1254564 (by decide +kernel)
theorem j16124 (r : Rules) (d : Data r) : r.good 180511 1254564 19301 180512 920034 :=
  r.join (j16123 r d) (j13477 r d) 180511 1254564 (by decide +kernel)
theorem j16125 (r : Rules) (d : Data r) : r.good 386117 1254564 19301 386118 2104401 :=
  r.join (j16124 r d) (j14370 r d) 386117 1254564 (by decide +kernel)
theorem j16126 (r : Rules) (d : Data r) : r.good 821647 1254564 19301 821648 4616505 :=
  r.join (j16125 r d) (j15368 r d) 821647 1254564 (by decide +kernel)
theorem j16127 (r : Rules) (d : Data r) : r.good 1196309 4756507 1189127 1196310 41340 :=
  r.join (g92160_92416_1_3 r d) (g92416_92672_1_3 r d) 1196309 4756507 (by decide +kernel)
theorem j16128 (r : Rules) (d : Data r) : r.good 1203641 4785291 1196323 1203642 41357 :=
  r.join (g92672_92928_1_3 r d) (g92928_93184_1_3 r d) 1203641 4785291 (by decide +kernel)
theorem j16129 (r : Rules) (d : Data r) : r.good 1203641 4756507 1189127 1203642 82697 :=
  r.join (j16127 r d) (j16128 r d) 1203641 4756507 (by decide +kernel)
theorem j16130 (r : Rules) (d : Data r) : r.good 1211083 4814643 1203661 1211084 41376 :=
  r.join (g93184_93440_1_3 r d) (g93440_93696_1_3 r d) 1211083 4814643 (by decide +kernel)
theorem j16131 (r : Rules) (d : Data r) : r.good 1217963 4844347 1211087 1217964 41393 :=
  r.join (g93696_93952_1_3 r d) (g93952_94208_1_3 r d) 1217963 4844347 (by decide +kernel)
theorem j16132 (r : Rules) (d : Data r) : r.good 1217963 4814643 1203661 1217964 82769 :=
  r.join (j16130 r d) (j16131 r d) 1217963 4814643 (by decide +kernel)
theorem j16133 (r : Rules) (d : Data r) : r.good 1217963 4756507 1189127 1217964 165466 :=
  r.join (j16129 r d) (j16132 r d) 1217963 4756507 (by decide +kernel)
theorem j16134 (r : Rules) (d : Data r) : r.good 1217963 4644571 1161143 1217964 330648 :=
  r.join (j16115 r d) (j16133 r d) 1217963 4644571 (by decide +kernel)
theorem j16135 (r : Rules) (d : Data r) : r.good 1223119 4871907 1217977 1223120 28791 :=
  r.join (g94208_94464_1_3 r d) (g94464_94564_1_3 r d) 1223119 4871907 (by decide +kernel)
theorem j16136 (r : Rules) (d : Data r) : r.good 1223119 4644571 1161143 1223120 359439 :=
  r.join (j16134 r d) (j16135 r d) 1223119 4644571 (by decide +kernel)
theorem j16137 (r : Rules) (d : Data r) : r.good 1223119 4188523 1047131 1223120 1017202 :=
  r.join (j16108 r d) (j16136 r d) 1223119 4188523 (by decide +kernel)
theorem j16138 (r : Rules) (d : Data r) : r.good 1223119 4005067 821651 1223120 2316713 :=
  r.join (j15567 r d) (j16137 r d) 1223119 4005067 (by decide +kernel)
theorem j16139 (r : Rules) (d : Data r) : r.good 1223119 1254564 19301 1223120 6933218 :=
  r.join (j16126 r d) (j16138 r d) 1223119 1254564 (by decide +kernel)
theorem block427 (r : Rules) (d : Data r) : r.cover 1223132 1254331 :=
  r.finish (j16139 r d) 1223132 1254331 65 (by decide +kernel)
theorem j16140 (r : Rules) (d : Data r) : r.good 22961 1286544 19793 22962 17891 :=
  r.join (g2238_2304_1_64 r d) (g2304_2560_1_64 r d) 22961 1286544 (by decide +kernel)
theorem j16141 (r : Rules) (d : Data r) : r.good 28183 1286544 19793 28184 46464 :=
  r.join (j16140 r d) (j13424 r d) 28183 1286544 (by decide +kernel)
theorem j16142 (r : Rules) (d : Data r) : r.good 38891 1286544 19793 38892 106268 :=
  r.join (j16141 r d) (j13428 r d) 38891 1286544 (by decide +kernel)
theorem j16143 (r : Rules) (d : Data r) : r.good 84047 1286544 19793 84048 362501 :=
  r.join (j16142 r d) (j13445 r d) 84047 1286544 (by decide +kernel)
theorem j16144 (r : Rules) (d : Data r) : r.good 180511 1286544 19793 180512 917298 :=
  r.join (j16143 r d) (j13477 r d) 180511 1286544 (by decide +kernel)
theorem j16145 (r : Rules) (d : Data r) : r.good 386117 1286544 19793 386118 2101665 :=
  r.join (j16144 r d) (j14370 r d) 386117 1286544 (by decide +kernel)
theorem j16146 (r : Rules) (d : Data r) : r.good 821647 1286544 19793 821648 4613769 :=
  r.join (j16145 r d) (j15368 r d) 821647 1286544 (by decide +kernel)
theorem j16147 (r : Rules) (d : Data r) : r.good 1225331 4871907 1217977 1225332 41410 :=
  r.join (g94208_94464_1_3 r d) (g94464_94720_1_3 r d) 1225331 4871907 (by decide +kernel)
theorem j16148 (r : Rules) (d : Data r) : r.good 1232531 4901443 1225361 1232532 41428 :=
  r.join (g94720_94976_1_3 r d) (g94976_95232_1_3 r d) 1232531 4901443 (by decide +kernel)
theorem j16149 (r : Rules) (d : Data r) : r.good 1232531 4871907 1217977 1232532 82838 :=
  r.join (j16147 r d) (j16148 r d) 1232531 4871907 (by decide +kernel)
theorem j16150 (r : Rules) (d : Data r) : r.good 1239989 4930147 1232537 1239990 41446 :=
  r.join (g95232_95488_1_3 r d) (g95488_95744_1_3 r d) 1239989 4930147 (by decide +kernel)
theorem j16151 (r : Rules) (d : Data r) : r.good 1247189 4960027 1240007 1247190 41463 :=
  r.join (g95744_96000_1_3 r d) (g96000_96256_1_3 r d) 1247189 4960027 (by decide +kernel)
theorem j16152 (r : Rules) (d : Data r) : r.good 1247189 4930147 1232537 1247190 82909 :=
  r.join (j16150 r d) (j16151 r d) 1247189 4930147 (by decide +kernel)
theorem j16153 (r : Rules) (d : Data r) : r.good 1247189 4871907 1217977 1247190 165747 :=
  r.join (j16149 r d) (j16152 r d) 1247189 4871907 (by decide +kernel)
theorem j16154 (r : Rules) (d : Data r) : r.good 1254329 4988835 1247209 1254330 41075 :=
  r.join (g96256_96512_1_3 r d) (g96512_96763_1_3 r d) 1254329 4988835 (by decide +kernel)
theorem j16155 (r : Rules) (d : Data r) : r.good 1254329 4871907 1217977 1254330 206822 :=
  r.join (j16153 r d) (j16154 r d) 1254329 4871907 (by decide +kernel)
theorem j16156 (r : Rules) (d : Data r) : r.good 1254329 4644571 1161143 1254330 537470 :=
  r.join (j16134 r d) (j16155 r d) 1254329 4644571 (by decide +kernel)
theorem j16157 (r : Rules) (d : Data r) : r.good 1254329 4188523 1047131 1254330 1195233 :=
  r.join (j16108 r d) (j16156 r d) 1254329 4188523 (by decide +kernel)
theorem j16158 (r : Rules) (d : Data r) : r.good 1254329 4005067 821651 1254330 2494744 :=
  r.join (j15567 r d) (j16157 r d) 1254329 4005067 (by decide +kernel)
theorem j16159 (r : Rules) (d : Data r) : r.good 1254329 1286544 19793 1254330 7108513 :=
  r.join (j16146 r d) (j16158 r d) 1254329 1286544 (by decide +kernel)
theorem block428 (r : Rules) (d : Data r) : r.cover 1254332 1285532 :=
  r.finish (j16159 r d) 1254332 1285532 65 (by decide +kernel)
theorem j16160 (r : Rules) (d : Data r) : r.good 22961 1316964 20261 22962 15147 :=
  r.join (g2288_2304_1_64 r d) (g2304_2560_1_64 r d) 22961 1316964 (by decide +kernel)
theorem j16161 (r : Rules) (d : Data r) : r.good 28183 1316964 20261 28184 43720 :=
  r.join (j16160 r d) (j13424 r d) 28183 1316964 (by decide +kernel)
theorem j16162 (r : Rules) (d : Data r) : r.good 38891 1316964 20261 38892 103524 :=
  r.join (j16161 r d) (j13428 r d) 38891 1316964 (by decide +kernel)
theorem j16163 (r : Rules) (d : Data r) : r.good 84047 1316964 20261 84048 359757 :=
  r.join (j16162 r d) (j13445 r d) 84047 1316964 (by decide +kernel)
theorem j16164 (r : Rules) (d : Data r) : r.good 180511 1316964 20261 180512 914554 :=
  r.join (j16163 r d) (j13477 r d) 180511 1316964 (by decide +kernel)
theorem j16165 (r : Rules) (d : Data r) : r.good 386117 1316964 20261 386118 2098921 :=
  r.join (j16164 r d) (j14370 r d) 386117 1316964 (by decide +kernel)
theorem j16166 (r : Rules) (d : Data r) : r.good 821647 1316964 20261 821648 4611025 :=
  r.join (j16165 r d) (j15368 r d) 821647 1316964 (by decide +kernel)
theorem j16167 (r : Rules) (d : Data r) : r.good 1254427 4988835 1247209 1254428 41480 :=
  r.join (g96256_96512_1_3 r d) (g96512_96768_1_3 r d) 1254427 4988835 (by decide +kernel)
theorem j16168 (r : Rules) (d : Data r) : r.good 1261373 5017731 1254433 1261374 41496 :=
  r.join (g96768_97024_1_3 r d) (g97024_97280_1_3 r d) 1261373 5017731 (by decide +kernel)
theorem j16169 (r : Rules) (d : Data r) : r.good 1261373 4988835 1247209 1261374 82976 :=
  r.join (j16167 r d) (j16168 r d) 1261373 4988835 (by decide +kernel)
theorem j16170 (r : Rules) (d : Data r) : r.good 1268453 5045547 1261387 1268454 41514 :=
  r.join (g97280_97536_1_3 r d) (g97536_97792_1_3 r d) 1268453 5045547 (by decide +kernel)
theorem j16171 (r : Rules) (d : Data r) : r.good 1275749 5073843 1268461 1275750 41530 :=
  r.join (g97792_98048_1_3 r d) (g98048_98304_1_3 r d) 1275749 5073843 (by decide +kernel)
theorem j16172 (r : Rules) (d : Data r) : r.good 1275749 5045547 1261387 1275750 83044 :=
  r.join (j16170 r d) (j16171 r d) 1275749 5045547 (by decide +kernel)
theorem j16173 (r : Rules) (d : Data r) : r.good 1275749 4988835 1247209 1275750 166020 :=
  r.join (j16169 r d) (j16172 r d) 1275749 4988835 (by decide +kernel)
theorem j16174 (r : Rules) (d : Data r) : r.good 1275749 4871907 1217977 1275750 331767 :=
  r.join (j16153 r d) (j16173 r d) 1275749 4871907 (by decide +kernel)
theorem j16175 (r : Rules) (d : Data r) : r.good 1275749 4644571 1161143 1275750 662415 :=
  r.join (j16134 r d) (j16174 r d) 1275749 4644571 (by decide +kernel)
theorem j16176 (r : Rules) (d : Data r) : r.good 1275749 4188523 1047131 1275750 1320178 :=
  r.join (j16108 r d) (j16175 r d) 1275749 4188523 (by decide +kernel)
theorem j16177 (r : Rules) (d : Data r) : r.good 1275749 4005067 821651 1275750 2619689 :=
  r.join (j15567 r d) (j16176 r d) 1275749 4005067 (by decide +kernel)
theorem j16178 (r : Rules) (d : Data r) : r.good 1282903 5103003 1275751 1282904 41546 :=
  r.join (g98304_98560_1_3 r d) (g98560_98816_1_3 r d) 1282903 5103003 (by decide +kernel)
theorem j16179 (r : Rules) (d : Data r) : r.good 1285519 5103003 1275751 1285520 56481 :=
  r.join (j16178 r d) (g98816_99000_1_3 r d) 1285519 5103003 (by decide +kernel)
theorem j16180 (r : Rules) (d : Data r) : r.good 1285519 4005067 821651 1285520 2676170 :=
  r.join (j16177 r d) (j16179 r d) 1285519 4005067 (by decide +kernel)
theorem j16181 (r : Rules) (d : Data r) : r.good 1285519 1316964 20261 1285520 7287195 :=
  r.join (j16166 r d) (j16180 r d) 1285519 1316964 (by decide +kernel)
theorem block429 (r : Rules) (d : Data r) : r.cover 1285533 1316733 :=
  r.finish (j16181 r d) 1285533 1316733 65 (by decide +kernel)
theorem j16182 (r : Rules) (d : Data r) : r.good 28183 1348294 20743 28184 41314 :=
  r.join (g2333_2560_1_64 r d) (j13424 r d) 28183 1348294 (by decide +kernel)
theorem j16183 (r : Rules) (d : Data r) : r.good 38891 1348294 20743 38892 101118 :=
  r.join (j16182 r d) (j13428 r d) 38891 1348294 (by decide +kernel)
theorem j16184 (r : Rules) (d : Data r) : r.good 84047 1348294 20743 84048 357351 :=
  r.join (j16183 r d) (j13445 r d) 84047 1348294 (by decide +kernel)
theorem j16185 (r : Rules) (d : Data r) : r.good 180511 1348294 20743 180512 912148 :=
  r.join (j16184 r d) (j13477 r d) 180511 1348294 (by decide +kernel)
theorem j16186 (r : Rules) (d : Data r) : r.good 386117 1348294 20743 386118 2096515 :=
  r.join (j16185 r d) (j14370 r d) 386117 1348294 (by decide +kernel)
theorem j16187 (r : Rules) (d : Data r) : r.good 821647 1348294 20743 821648 4608619 :=
  r.join (j16186 r d) (j15368 r d) 821647 1348294 (by decide +kernel)
theorem j16188 (r : Rules) (d : Data r) : r.good 1289933 5131627 1282907 1289934 41564 :=
  r.join (g98816_99072_1_3 r d) (g99072_99328_1_3 r d) 1289933 5131627 (by decide +kernel)
theorem j16189 (r : Rules) (d : Data r) : r.good 1289933 5103003 1275751 1289934 83110 :=
  r.join (j16178 r d) (j16188 r d) 1289933 5103003 (by decide +kernel)
theorem j16190 (r : Rules) (d : Data r) : r.good 1297337 5159851 1289963 1297338 41580 :=
  r.join (g99328_99584_1_3 r d) (g99584_99840_1_3 r d) 1297337 5159851 (by decide +kernel)
theorem j16191 (r : Rules) (d : Data r) : r.good 1304581 5189395 1297349 1304582 41596 :=
  r.join (g99840_100096_1_3 r d) (g100096_100352_1_3 r d) 1304581 5189395 (by decide +kernel)
theorem j16192 (r : Rules) (d : Data r) : r.good 1304581 5159851 1289963 1304582 83176 :=
  r.join (j16190 r d) (j16191 r d) 1304581 5159851 (by decide +kernel)
theorem j16193 (r : Rules) (d : Data r) : r.good 1304581 5103003 1275751 1304582 166286 :=
  r.join (j16189 r d) (j16192 r d) 1304581 5103003 (by decide +kernel)
theorem j16194 (r : Rules) (d : Data r) : r.good 1311773 5218363 1304591 1311774 41612 :=
  r.join (g100352_100608_1_3 r d) (g100608_100864_1_3 r d) 1311773 5218363 (by decide +kernel)
theorem j16195 (r : Rules) (d : Data r) : r.good 1316729 5247187 1311797 1316730 27317 :=
  r.join (g100864_101120_1_3 r d) (g101120_101200_1_3 r d) 1316729 5247187 (by decide +kernel)
theorem j16196 (r : Rules) (d : Data r) : r.good 1316729 5218363 1304591 1316730 68929 :=
  r.join (j16194 r d) (j16195 r d) 1316729 5218363 (by decide +kernel)
theorem j16197 (r : Rules) (d : Data r) : r.good 1316729 5103003 1275751 1316730 235215 :=
  r.join (j16193 r d) (j16196 r d) 1316729 5103003 (by decide +kernel)
theorem j16198 (r : Rules) (d : Data r) : r.good 1316729 4005067 821651 1316730 2854904 :=
  r.join (j16177 r d) (j16197 r d) 1316729 4005067 (by decide +kernel)
theorem j16199 (r : Rules) (d : Data r) : r.good 1316729 1348294 20743 1316730 7463523 :=
  r.join (j16187 r d) (j16198 r d) 1316729 1348294 (by decide +kernel)
theorem block430 (r : Rules) (d : Data r) : r.cover 1316734 1347934 :=
  r.finish (j16199 r d) 1316734 1347934 66 (by decide +kernel)
theorem j16200 (r : Rules) (d : Data r) : r.good 28183 1379364 21221 28184 38501 :=
  r.join (g2384_2560_1_64 r d) (j13424 r d) 28183 1379364 (by decide +kernel)
theorem j16201 (r : Rules) (d : Data r) : r.good 38891 1379364 21221 38892 98305 :=
  r.join (j16200 r d) (j13428 r d) 38891 1379364 (by decide +kernel)
theorem j16202 (r : Rules) (d : Data r) : r.good 84047 1379364 21221 84048 354538 :=
  r.join (j16201 r d) (j13445 r d) 84047 1379364 (by decide +kernel)
theorem j16203 (r : Rules) (d : Data r) : r.good 180511 1379364 21221 180512 909335 :=
  r.join (j16202 r d) (j13477 r d) 180511 1379364 (by decide +kernel)
theorem j16204 (r : Rules) (d : Data r) : r.good 386117 1379364 21221 386118 2093702 :=
  r.join (j16203 r d) (j14370 r d) 386117 1379364 (by decide +kernel)
theorem j16205 (r : Rules) (d : Data r) : r.good 821647 1379364 21221 821648 4605806 :=
  r.join (j16204 r d) (j15368 r d) 821647 1379364 (by decide +kernel)
theorem j16206 (r : Rules) (d : Data r) : r.good 1319083 5247187 1311797 1319084 41630 :=
  r.join (g100864_101120_1_3 r d) (g101120_101376_1_3 r d) 1319083 5247187 (by decide +kernel)
theorem j16207 (r : Rules) (d : Data r) : r.good 1319083 5218363 1304591 1319084 83242 :=
  r.join (j16194 r d) (j16206 r d) 1319083 5218363 (by decide +kernel)
theorem j16208 (r : Rules) (d : Data r) : r.good 1326287 5276427 1319107 1326288 41646 :=
  r.join (g101376_101632_1_3 r d) (g101632_101888_1_3 r d) 1326287 5276427 (by decide +kernel)
theorem j16209 (r : Rules) (d : Data r) : r.good 1333621 5305203 1326301 1333622 41662 :=
  r.join (g101888_102144_1_3 r d) (g102144_102400_1_3 r d) 1333621 5305203 (by decide +kernel)
theorem j16210 (r : Rules) (d : Data r) : r.good 1333621 5276427 1319107 1333622 83308 :=
  r.join (j16208 r d) (j16209 r d) 1333621 5276427 (by decide +kernel)
theorem j16211 (r : Rules) (d : Data r) : r.good 1333621 5218363 1304591 1333622 166550 :=
  r.join (j16207 r d) (j16210 r d) 1333621 5218363 (by decide +kernel)
theorem j16212 (r : Rules) (d : Data r) : r.good 1333621 5103003 1275751 1333622 332836 :=
  r.join (j16193 r d) (j16211 r d) 1333621 5103003 (by decide +kernel)
theorem j16213 (r : Rules) (d : Data r) : r.good 1340777 4000946 1333649 1340778 41678 :=
  r.join (g102400_102656_1_2 r d) (g102656_102912_1_2 r d) 1340777 4000946 (by decide +kernel)
theorem j16214 (r : Rules) (d : Data r) : r.good 1347919 4022366 1340789 1347920 40553 :=
  r.join (g102912_103168_1_2 r d) (g103168_103410_1_2 r d) 1347919 4022366 (by decide +kernel)
theorem j16215 (r : Rules) (d : Data r) : r.good 1347919 4000946 1333649 1347920 82231 :=
  r.join (j16213 r d) (j16214 r d) 1347919 4000946 (by decide +kernel)
theorem j16216 (r : Rules) (d : Data r) : r.good 1347919 4000946 1275751 1347920 415067 :=
  r.join (j16212 r d) (j16215 r d) 1347919 4000946 (by decide +kernel)
theorem j16217 (r : Rules) (d : Data r) : r.good 1347919 4000946 821651 1347920 3034756 :=
  r.join (j16177 r d) (j16216 r d) 1347919 4000946 (by decide +kernel)
theorem j16218 (r : Rules) (d : Data r) : r.good 1347919 1379364 21221 1347920 7640562 :=
  r.join (j16205 r d) (j16217 r d) 1347919 1379364 (by decide +kernel)
theorem block431 (r : Rules) (d : Data r) : r.cover 1347935 1379134 :=
  r.finish (j16218 r d) 1347935 1379134 66 (by decide +kernel)
theorem j16219 (r : Rules) (d : Data r) : r.good 28183 1410564 21701 28184 35795 :=
  r.join (g2433_2560_1_64 r d) (j13424 r d) 28183 1410564 (by decide +kernel)
theorem j16220 (r : Rules) (d : Data r) : r.good 38891 1410564 21701 38892 95599 :=
  r.join (j16219 r d) (j13428 r d) 38891 1410564 (by decide +kernel)
theorem j16221 (r : Rules) (d : Data r) : r.good 84047 1410564 21701 84048 351832 :=
  r.join (j16220 r d) (j13445 r d) 84047 1410564 (by decide +kernel)
theorem j16222 (r : Rules) (d : Data r) : r.good 180511 1410564 21701 180512 906629 :=
  r.join (j16221 r d) (j13477 r d) 180511 1410564 (by decide +kernel)
theorem j16223 (r : Rules) (d : Data r) : r.good 386117 1410564 21701 386118 2090996 :=
  r.join (j16222 r d) (j14370 r d) 386117 1410564 (by decide +kernel)
theorem j16224 (r : Rules) (d : Data r) : r.good 821647 1410564 21701 821648 4603100 :=
  r.join (j16223 r d) (j15368 r d) 821647 1410564 (by decide +kernel)
theorem j16225 (r : Rules) (d : Data r) : r.good 1348129 4022366 1340789 1348130 41694 :=
  r.join (g102912_103168_1_2 r d) (g103168_103424_1_2 r d) 1348129 4022366 (by decide +kernel)
theorem j16226 (r : Rules) (d : Data r) : r.good 1348129 4000946 1333649 1348130 83372 :=
  r.join (j16213 r d) (j16225 r d) 1348129 4000946 (by decide +kernel)
theorem j16227 (r : Rules) (d : Data r) : r.good 1355447 4044398 1348133 1355448 41710 :=
  r.join (g103424_103680_1_2 r d) (g103680_103936_1_2 r d) 1355447 4044398 (by decide +kernel)
theorem j16228 (r : Rules) (d : Data r) : r.good 1362643 4066346 1355449 1362644 41726 :=
  r.join (g103936_104192_1_2 r d) (g104192_104448_1_2 r d) 1362643 4066346 (by decide +kernel)
theorem j16229 (r : Rules) (d : Data r) : r.good 1362643 4044398 1348133 1362644 83436 :=
  r.join (j16227 r d) (j16228 r d) 1362643 4044398 (by decide +kernel)
theorem j16230 (r : Rules) (d : Data r) : r.good 1362643 4000946 1333649 1362644 166808 :=
  r.join (j16226 r d) (j16229 r d) 1362643 4000946 (by decide +kernel)
theorem j16231 (r : Rules) (d : Data r) : r.good 1369871 4087958 1362653 1369872 41741 :=
  r.join (g104448_104704_1_2 r d) (g104704_104960_1_2 r d) 1369871 4087958 (by decide +kernel)
theorem j16232 (r : Rules) (d : Data r) : r.good 1377169 4109648 1369883 1377170 41756 :=
  r.join (g104960_105216_1_2 r d) (g105216_105472_1_2 r d) 1377169 4109648 (by decide +kernel)
theorem j16233 (r : Rules) (d : Data r) : r.good 1377169 4087958 1362653 1377170 83497 :=
  r.join (j16231 r d) (j16232 r d) 1377169 4087958 (by decide +kernel)
theorem j16234 (r : Rules) (d : Data r) : r.good 1379129 4087958 1362653 1379130 96059 :=
  r.join (j16233 r d) (g105472_105626_1_2 r d) 1379129 4087958 (by decide +kernel)
theorem j16235 (r : Rules) (d : Data r) : r.good 1379129 4000946 1333649 1379130 262867 :=
  r.join (j16230 r d) (j16234 r d) 1379129 4000946 (by decide +kernel)
theorem j16236 (r : Rules) (d : Data r) : r.good 1379129 4000946 1275751 1379130 595703 :=
  r.join (j16212 r d) (j16235 r d) 1379129 4000946 (by decide +kernel)
theorem j16237 (r : Rules) (d : Data r) : r.good 1379129 4000946 821651 1379130 3215392 :=
  r.join (j16177 r d) (j16236 r d) 1379129 4000946 (by decide +kernel)
theorem j16238 (r : Rules) (d : Data r) : r.good 1379129 1410564 21701 1379130 7818492 :=
  r.join (j16224 r d) (j16237 r d) 1379129 1410564 (by decide +kernel)
theorem block432 (r : Rules) (d : Data r) : r.cover 1379135 1410335 :=
  r.finish (j16238 r d) 1379135 1410335 66 (by decide +kernel)
theorem j16239 (r : Rules) (d : Data r) : r.good 28183 1442284 22189 28184 32738 :=
  r.join (g2486_2560_1_64 r d) (j13424 r d) 28183 1442284 (by decide +kernel)
theorem j16240 (r : Rules) (d : Data r) : r.good 38891 1442284 22189 38892 92542 :=
  r.join (j16239 r d) (j13428 r d) 38891 1442284 (by decide +kernel)
theorem j16241 (r : Rules) (d : Data r) : r.good 84047 1442284 22189 84048 348775 :=
  r.join (j16240 r d) (j13445 r d) 84047 1442284 (by decide +kernel)
theorem j16242 (r : Rules) (d : Data r) : r.good 180511 1442284 22189 180512 903572 :=
  r.join (j16241 r d) (j13477 r d) 180511 1442284 (by decide +kernel)
theorem j16243 (r : Rules) (d : Data r) : r.good 386117 1442284 22189 386118 2087939 :=
  r.join (j16242 r d) (j14370 r d) 386117 1442284 (by decide +kernel)
theorem j16244 (r : Rules) (d : Data r) : r.good 821647 1442284 22189 821648 4600043 :=
  r.join (j16243 r d) (j15368 r d) 821647 1442284 (by decide +kernel)
theorem j16245 (r : Rules) (d : Data r) : r.good 1384343 4131536 1377179 1384344 41772 :=
  r.join (g105472_105728_1_2 r d) (g105728_105984_1_2 r d) 1384343 4131536 (by decide +kernel)
theorem j16246 (r : Rules) (d : Data r) : r.good 1391521 4153046 1384349 1391522 41788 :=
  r.join (g105984_106240_1_2 r d) (g106240_106496_1_2 r d) 1391521 4153046 (by decide +kernel)
theorem j16247 (r : Rules) (d : Data r) : r.good 1391521 4131536 1377179 1391522 83560 :=
  r.join (j16245 r d) (j16246 r d) 1391521 4131536 (by decide +kernel)
theorem j16248 (r : Rules) (d : Data r) : r.good 1391521 4087958 1362653 1391522 167057 :=
  r.join (j16233 r d) (j16247 r d) 1391521 4087958 (by decide +kernel)
theorem j16249 (r : Rules) (d : Data r) : r.good 1391521 4000946 1333649 1391522 333865 :=
  r.join (j16230 r d) (j16248 r d) 1391521 4000946 (by decide +kernel)
theorem j16250 (r : Rules) (d : Data r) : r.good 1391521 4000946 1275751 1391522 666701 :=
  r.join (j16212 r d) (j16249 r d) 1391521 4000946 (by decide +kernel)
theorem j16251 (r : Rules) (d : Data r) : r.good 1398497 4174646 1391549 1398498 41803 :=
  r.join (g106496_106752_1_2 r d) (g106752_107008_1_2 r d) 1398497 4174646 (by decide +kernel)
theorem j16252 (r : Rules) (d : Data r) : r.good 1405879 4195550 1398517 1405880 41818 :=
  r.join (g107008_107264_1_2 r d) (g107264_107520_1_2 r d) 1405879 4195550 (by decide +kernel)
theorem j16253 (r : Rules) (d : Data r) : r.good 1405879 4174646 1391549 1405880 83621 :=
  r.join (j16251 r d) (j16252 r d) 1405879 4174646 (by decide +kernel)
theorem j16254 (r : Rules) (d : Data r) : r.good 1410319 4217756 1405919 1410320 25327 :=
  r.join (g107520_107776_1_2 r d) (g107776_107830_1_2 r d) 1410319 4217756 (by decide +kernel)
theorem j16255 (r : Rules) (d : Data r) : r.good 1410319 4174646 1391549 1410320 108948 :=
  r.join (j16253 r d) (j16254 r d) 1410319 4174646 (by decide +kernel)
theorem j16256 (r : Rules) (d : Data r) : r.good 1410319 4000946 1275751 1410320 775649 :=
  r.join (j16250 r d) (j16255 r d) 1410319 4000946 (by decide +kernel)
theorem j16257 (r : Rules) (d : Data r) : r.good 1410319 4000946 821651 1410320 3395338 :=
  r.join (j16177 r d) (j16256 r d) 1410319 4000946 (by decide +kernel)
theorem j16258 (r : Rules) (d : Data r) : r.good 1410319 1442284 22189 1410320 7995381 :=
  r.join (j16244 r d) (j16257 r d) 1410319 1442284 (by decide +kernel)
theorem block433 (r : Rules) (d : Data r) : r.cover 1410336 1441536 :=
  r.finish (j16258 r d) 1410336 1441536 66 (by decide +kernel)
theorem j16259 (r : Rules) (d : Data r) : r.good 28183 1473484 22669 28184 30310 :=
  r.join (g2530_2560_1_64 r d) (j13424 r d) 28183 1473484 (by decide +kernel)
theorem j16260 (r : Rules) (d : Data r) : r.good 38891 1473484 22669 38892 90114 :=
  r.join (j16259 r d) (j13428 r d) 38891 1473484 (by decide +kernel)
theorem j16261 (r : Rules) (d : Data r) : r.good 84047 1473484 22669 84048 346347 :=
  r.join (j16260 r d) (j13445 r d) 84047 1473484 (by decide +kernel)
theorem j16262 (r : Rules) (d : Data r) : r.good 180511 1473484 22669 180512 901144 :=
  r.join (j16261 r d) (j13477 r d) 180511 1473484 (by decide +kernel)
theorem j16263 (r : Rules) (d : Data r) : r.good 386117 1473484 22669 386118 2085511 :=
  r.join (j16262 r d) (j14370 r d) 386117 1473484 (by decide +kernel)
theorem j16264 (r : Rules) (d : Data r) : r.good 821647 1473484 22669 821648 4597615 :=
  r.join (j16263 r d) (j15368 r d) 821647 1473484 (by decide +kernel)
theorem j16265 (r : Rules) (d : Data r) : r.good 1413029 4217756 1405919 1413030 41833 :=
  r.join (g107520_107776_1_2 r d) (g107776_108032_1_2 r d) 1413029 4217756 (by decide +kernel)
theorem j16266 (r : Rules) (d : Data r) : r.good 1420831 4239092 1413031 1420832 41848 :=
  r.join (g108032_108288_1_2 r d) (g108288_108544_1_2 r d) 1420831 4239092 (by decide +kernel)
theorem j16267 (r : Rules) (d : Data r) : r.good 1420831 4217756 1405919 1420832 83681 :=
  r.join (j16265 r d) (j16266 r d) 1420831 4217756 (by decide +kernel)
theorem j16268 (r : Rules) (d : Data r) : r.good 1420831 4174646 1391549 1420832 167302 :=
  r.join (j16253 r d) (j16267 r d) 1420831 4174646 (by decide +kernel)
theorem j16269 (r : Rules) (d : Data r) : r.good 1427893 4262522 1420841 1427894 41864 :=
  r.join (g108544_108800_1_2 r d) (g108800_109056_1_2 r d) 1427893 4262522 (by decide +kernel)
theorem j16270 (r : Rules) (d : Data r) : r.good 1434997 4283690 1427897 1434998 41879 :=
  r.join (g109056_109312_1_2 r d) (g109312_109568_1_2 r d) 1434997 4283690 (by decide +kernel)
theorem j16271 (r : Rules) (d : Data r) : r.good 1434997 4262522 1420841 1434998 83743 :=
  r.join (j16269 r d) (j16270 r d) 1434997 4262522 (by decide +kernel)
theorem j16272 (r : Rules) (d : Data r) : r.good 1441529 4305002 1435001 1441530 38129 :=
  r.join (g109568_109824_1_2 r d) (g109824_110034_1_2 r d) 1441529 4305002 (by decide +kernel)
theorem j16273 (r : Rules) (d : Data r) : r.good 1441529 4262522 1420841 1441530 121872 :=
  r.join (j16271 r d) (j16272 r d) 1441529 4262522 (by decide +kernel)
theorem j16274 (r : Rules) (d : Data r) : r.good 1441529 4174646 1391549 1441530 289174 :=
  r.join (j16268 r d) (j16273 r d) 1441529 4174646 (by decide +kernel)
theorem j16275 (r : Rules) (d : Data r) : r.good 1441529 4000946 1275751 1441530 955875 :=
  r.join (j16250 r d) (j16274 r d) 1441529 4000946 (by decide +kernel)
theorem j16276 (r : Rules) (d : Data r) : r.good 1441529 4000946 821651 1441530 3575564 :=
  r.join (j16177 r d) (j16275 r d) 1441529 4000946 (by decide +kernel)
theorem j16277 (r : Rules) (d : Data r) : r.good 1441529 1473484 22669 1441530 8173179 :=
  r.join (j16264 r d) (j16276 r d) 1441529 1473484 (by decide +kernel)
theorem block434 (r : Rules) (d : Data r) : r.cover 1441537 1472737 :=
  r.finish (j16277 r d) 1441537 1472737 66 (by decide +kernel)
theorem j16278 (r : Rules) (d : Data r) : r.good 28183 1504294 23143 28184 27356 :=
  r.join (g2581_2816_1_64 r d) (g2816_3072_1_64 r d) 28183 1504294 (by decide +kernel)
theorem j16279 (r : Rules) (d : Data r) : r.good 38891 1504294 23143 38892 87160 :=
  r.join (j16278 r d) (j13428 r d) 38891 1504294 (by decide +kernel)
theorem j16280 (r : Rules) (d : Data r) : r.good 84047 1504294 23143 84048 343393 :=
  r.join (j16279 r d) (j13445 r d) 84047 1504294 (by decide +kernel)
theorem j16281 (r : Rules) (d : Data r) : r.good 180511 1504294 23143 180512 898190 :=
  r.join (j16280 r d) (j13477 r d) 180511 1504294 (by decide +kernel)
theorem j16282 (r : Rules) (d : Data r) : r.good 386117 1504294 23143 386118 2082557 :=
  r.join (j16281 r d) (j14370 r d) 386117 1504294 (by decide +kernel)
theorem j16283 (r : Rules) (d : Data r) : r.good 821647 1504294 23143 821648 4594661 :=
  r.join (j16282 r d) (j15368 r d) 821647 1504294 (by decide +kernel)
theorem j16284 (r : Rules) (d : Data r) : r.good 1442209 4305002 1435001 1442210 41893 :=
  r.join (g109568_109824_1_2 r d) (g109824_110080_1_2 r d) 1442209 4305002 (by decide +kernel)
theorem j16285 (r : Rules) (d : Data r) : r.good 1449551 4326680 1442227 1449552 41908 :=
  r.join (g110080_110336_1_2 r d) (g110336_110592_1_2 r d) 1449551 4326680 (by decide +kernel)
theorem j16286 (r : Rules) (d : Data r) : r.good 1449551 4305002 1435001 1449552 83801 :=
  r.join (j16284 r d) (j16285 r d) 1449551 4305002 (by decide +kernel)
theorem j16287 (r : Rules) (d : Data r) : r.good 1449551 4262522 1420841 1449552 167544 :=
  r.join (j16271 r d) (j16286 r d) 1449551 4262522 (by decide +kernel)
theorem j16288 (r : Rules) (d : Data r) : r.good 1449551 4174646 1391549 1449552 334846 :=
  r.join (j16268 r d) (j16287 r d) 1449551 4174646 (by decide +kernel)
theorem j16289 (r : Rules) (d : Data r) : r.good 1456561 4348670 1449557 1456562 41923 :=
  r.join (g110592_110848_1_2 r d) (g110848_111104_1_2 r d) 1456561 4348670 (by decide +kernel)
theorem j16290 (r : Rules) (d : Data r) : r.good 1463897 4369808 1456603 1463898 41938 :=
  r.join (g111104_111360_1_2 r d) (g111360_111616_1_2 r d) 1463897 4369808 (by decide +kernel)
theorem j16291 (r : Rules) (d : Data r) : r.good 1463897 4348670 1449557 1463898 83861 :=
  r.join (j16289 r d) (j16290 r d) 1463897 4348670 (by decide +kernel)
theorem j16292 (r : Rules) (d : Data r) : r.good 1471343 4391696 1463899 1471344 41952 :=
  r.join (g111616_111872_1_2 r d) (g111872_112128_1_2 r d) 1471343 4391696 (by decide +kernel)
theorem j16293 (r : Rules) (d : Data r) : r.good 1472719 4391696 1463899 1472720 50393 :=
  r.join (j16292 r d) (g112128_112231_1_2 r d) 1472719 4391696 (by decide +kernel)
theorem j16294 (r : Rules) (d : Data r) : r.good 1472719 4348670 1449557 1472720 134254 :=
  r.join (j16291 r d) (j16293 r d) 1472719 4348670 (by decide +kernel)
theorem j16295 (r : Rules) (d : Data r) : r.good 1472719 4174646 1391549 1472720 469100 :=
  r.join (j16288 r d) (j16294 r d) 1472719 4174646 (by decide +kernel)
theorem j16296 (r : Rules) (d : Data r) : r.good 1472719 4000946 1275751 1472720 1135801 :=
  r.join (j16250 r d) (j16295 r d) 1472719 4000946 (by decide +kernel)
theorem j16297 (r : Rules) (d : Data r) : r.good 1472719 4000946 821651 1472720 3755490 :=
  r.join (j16177 r d) (j16296 r d) 1472719 4000946 (by decide +kernel)
theorem j16298 (r : Rules) (d : Data r) : r.good 1472719 1504294 23143 1472720 8350151 :=
  r.join (j16283 r d) (j16297 r d) 1472719 1504294 (by decide +kernel)
theorem block435 (r : Rules) (d : Data r) : r.cover 1472738 1503937 :=
  r.finish (j16298 r d) 1472738 1503937 66 (by decide +kernel)
theorem j16299 (r : Rules) (d : Data r) : r.good 28183 1535494 23623 28184 24802 :=
  r.join (g2626_2816_1_64 r d) (g2816_3072_1_64 r d) 28183 1535494 (by decide +kernel)
theorem j16300 (r : Rules) (d : Data r) : r.good 38891 1535494 23623 38892 84606 :=
  r.join (j16299 r d) (j13428 r d) 38891 1535494 (by decide +kernel)
theorem j16301 (r : Rules) (d : Data r) : r.good 84047 1535494 23623 84048 340839 :=
  r.join (j16300 r d) (j13445 r d) 84047 1535494 (by decide +kernel)
theorem j16302 (r : Rules) (d : Data r) : r.good 180511 1535494 23623 180512 895636 :=
  r.join (j16301 r d) (j13477 r d) 180511 1535494 (by decide +kernel)
theorem j16303 (r : Rules) (d : Data r) : r.good 386117 1535494 23623 386118 2080003 :=
  r.join (j16302 r d) (j14370 r d) 386117 1535494 (by decide +kernel)
theorem j16304 (r : Rules) (d : Data r) : r.good 821647 1535494 23623 821648 4592107 :=
  r.join (j16303 r d) (j15368 r d) 821647 1535494 (by decide +kernel)
theorem j16305 (r : Rules) (d : Data r) : r.good 1478513 4414082 1471361 1478514 41967 :=
  r.join (g112128_112384_1_2 r d) (g112384_112640_1_2 r d) 1478513 4414082 (by decide +kernel)
theorem j16306 (r : Rules) (d : Data r) : r.good 1478513 4391696 1463899 1478514 83919 :=
  r.join (j16292 r d) (j16305 r d) 1478513 4391696 (by decide +kernel)
theorem j16307 (r : Rules) (d : Data r) : r.good 1478513 4348670 1449557 1478514 167780 :=
  r.join (j16291 r d) (j16306 r d) 1478513 4348670 (by decide +kernel)
theorem j16308 (r : Rules) (d : Data r) : r.good 1485739 4435646 1478549 1485740 41981 :=
  r.join (g112640_112896_1_2 r d) (g112896_113152_1_2 r d) 1485739 4435646 (by decide +kernel)
theorem j16309 (r : Rules) (d : Data r) : r.good 1492823 4457252 1485751 1492824 41996 :=
  r.join (g113152_113408_1_2 r d) (g113408_113664_1_2 r d) 1492823 4457252 (by decide +kernel)
theorem j16310 (r : Rules) (d : Data r) : r.good 1492823 4435646 1478549 1492824 83977 :=
  r.join (j16308 r d) (j16309 r d) 1492823 4435646 (by decide +kernel)
theorem j16311 (r : Rules) (d : Data r) : r.good 1500283 4478576 1492859 1500284 42010 :=
  r.join (g113664_113920_1_2 r d) (g113920_114176_1_2 r d) 1500283 4478576 (by decide +kernel)
theorem j16312 (r : Rules) (d : Data r) : r.good 1503937 4500878 1500293 1503938 21994 :=
  r.join (g114176_114432_1_2 r d) (g114432_114444_1_2 r d) 1503937 4500878 (by decide +kernel)
theorem j16313 (r : Rules) (d : Data r) : r.good 1503937 4478576 1492859 1503938 64004 :=
  r.join (j16311 r d) (j16312 r d) 1503937 4478576 (by decide +kernel)
theorem j16314 (r : Rules) (d : Data r) : r.good 1503937 4435646 1478549 1503938 147981 :=
  r.join (j16310 r d) (j16313 r d) 1503937 4435646 (by decide +kernel)
theorem j16315 (r : Rules) (d : Data r) : r.good 1503937 4348670 1449557 1503938 315761 :=
  r.join (j16307 r d) (j16314 r d) 1503937 4348670 (by decide +kernel)
theorem j16316 (r : Rules) (d : Data r) : r.good 1503937 4174646 1391549 1503938 650607 :=
  r.join (j16288 r d) (j16315 r d) 1503937 4174646 (by decide +kernel)
theorem j16317 (r : Rules) (d : Data r) : r.good 1503937 4000946 1275751 1503938 1317308 :=
  r.join (j16250 r d) (j16316 r d) 1503937 4000946 (by decide +kernel)
theorem j16318 (r : Rules) (d : Data r) : r.good 1503937 4000946 821651 1503938 3936997 :=
  r.join (j16177 r d) (j16317 r d) 1503937 4000946 (by decide +kernel)
theorem j16319 (r : Rules) (d : Data r) : r.good 1503937 1535494 23623 1503938 8529104 :=
  r.join (j16304 r d) (j16318 r d) 1503937 1535494 (by decide +kernel)
theorem block436 (r : Rules) (d : Data r) : r.cover 1503938 1535138 :=
  r.finish (j16319 r d) 1503938 1535138 66 (by decide +kernel)
theorem j16320 (r : Rules) (d : Data r) : r.good 28183 1566694 24103 28184 21951 :=
  r.join (g2680_2816_1_64 r d) (g2816_3072_1_64 r d) 28183 1566694 (by decide +kernel)
theorem j16321 (r : Rules) (d : Data r) : r.good 38891 1566694 24103 38892 81755 :=
  r.join (j16320 r d) (j13428 r d) 38891 1566694 (by decide +kernel)
theorem j16322 (r : Rules) (d : Data r) : r.good 84047 1566694 24103 84048 337988 :=
  r.join (j16321 r d) (j13445 r d) 84047 1566694 (by decide +kernel)
theorem j16323 (r : Rules) (d : Data r) : r.good 180511 1566694 24103 180512 892785 :=
  r.join (j16322 r d) (j13477 r d) 180511 1566694 (by decide +kernel)
theorem j16324 (r : Rules) (d : Data r) : r.good 386117 1566694 24103 386118 2077152 :=
  r.join (j16323 r d) (j14370 r d) 386117 1566694 (by decide +kernel)
theorem j16325 (r : Rules) (d : Data r) : r.good 821647 1566694 24103 821648 4589256 :=
  r.join (j16324 r d) (j15368 r d) 821647 1566694 (by decide +kernel)
theorem j16326 (r : Rules) (d : Data r) : r.good 1507111 4500878 1500293 1507112 42024 :=
  r.join (g114176_114432_1_2 r d) (g114432_114688_1_2 r d) 1507111 4500878 (by decide +kernel)
theorem j16327 (r : Rules) (d : Data r) : r.good 1507111 4478576 1492859 1507112 84034 :=
  r.join (j16311 r d) (j16326 r d) 1507111 4478576 (by decide +kernel)
theorem j16328 (r : Rules) (d : Data r) : r.good 1507111 4435646 1478549 1507112 168011 :=
  r.join (j16310 r d) (j16327 r d) 1507111 4435646 (by decide +kernel)
theorem j16329 (r : Rules) (d : Data r) : r.good 1507111 4348670 1449557 1507112 335791 :=
  r.join (j16307 r d) (j16328 r d) 1507111 4348670 (by decide +kernel)
theorem j16330 (r : Rules) (d : Data r) : r.good 1507111 4174646 1391549 1507112 670637 :=
  r.join (j16288 r d) (j16329 r d) 1507111 4174646 (by decide +kernel)
theorem j16331 (r : Rules) (d : Data r) : r.good 1507111 4000946 1275751 1507112 1337338 :=
  r.join (j16250 r d) (j16330 r d) 1507111 4000946 (by decide +kernel)
theorem j16332 (r : Rules) (d : Data r) : r.good 1514399 4521368 1507123 1514400 42038 :=
  r.join (g114688_114944_1_2 r d) (g114944_115200_1_2 r d) 1514399 4521368 (by decide +kernel)
theorem j16333 (r : Rules) (d : Data r) : r.good 1521853 4543220 1514407 1521854 42052 :=
  r.join (g115200_115456_1_2 r d) (g115456_115712_1_2 r d) 1521853 4543220 (by decide +kernel)
theorem j16334 (r : Rules) (d : Data r) : r.good 1521853 4521368 1507123 1521854 84090 :=
  r.join (j16332 r d) (j16333 r d) 1521853 4521368 (by decide +kernel)
theorem j16335 (r : Rules) (d : Data r) : r.good 1529267 4565576 1521859 1529268 42067 :=
  r.join (g115712_115968_1_2 r d) (g115968_116224_1_2 r d) 1529267 4565576 (by decide +kernel)
theorem j16336 (r : Rules) (d : Data r) : r.good 1535137 4587818 1529273 1535138 32299 :=
  r.join (g116224_116480_1_2 r d) (g116480_116617_1_2 r d) 1535137 4587818 (by decide +kernel)
theorem j16337 (r : Rules) (d : Data r) : r.good 1535137 4565576 1521859 1535138 74366 :=
  r.join (j16335 r d) (j16336 r d) 1535137 4565576 (by decide +kernel)
theorem j16338 (r : Rules) (d : Data r) : r.good 1535137 4521368 1507123 1535138 158456 :=
  r.join (j16334 r d) (j16337 r d) 1535137 4521368 (by decide +kernel)
theorem j16339 (r : Rules) (d : Data r) : r.good 1535137 4000946 1275751 1535138 1495794 :=
  r.join (j16331 r d) (j16338 r d) 1535137 4000946 (by decide +kernel)
theorem j16340 (r : Rules) (d : Data r) : r.good 1535137 4000946 821651 1535138 4115483 :=
  r.join (j16177 r d) (j16339 r d) 1535137 4000946 (by decide +kernel)
theorem j16341 (r : Rules) (d : Data r) : r.good 1535137 1566694 24103 1535138 8704739 :=
  r.join (j16325 r d) (j16340 r d) 1535137 1566694 (by decide +kernel)
theorem block437 (r : Rules) (d : Data r) : r.cover 1535139 1566339 :=
  r.finish (j16341 r d) 1535139 1566339 66 (by decide +kernel)
theorem j16342 (r : Rules) (d : Data r) : r.good 28183 1598544 24593 28184 19445 :=
  r.join (g2724_2816_1_64 r d) (g2816_3072_1_64 r d) 28183 1598544 (by decide +kernel)
theorem j16343 (r : Rules) (d : Data r) : r.good 38891 1598544 24593 38892 79249 :=
  r.join (j16342 r d) (j13428 r d) 38891 1598544 (by decide +kernel)
theorem j16344 (r : Rules) (d : Data r) : r.good 84047 1598544 24593 84048 335482 :=
  r.join (j16343 r d) (j13445 r d) 84047 1598544 (by decide +kernel)
theorem j16345 (r : Rules) (d : Data r) : r.good 180511 1598544 24593 180512 890279 :=
  r.join (j16344 r d) (j13477 r d) 180511 1598544 (by decide +kernel)
theorem j16346 (r : Rules) (d : Data r) : r.good 386117 1598544 24593 386118 2074646 :=
  r.join (j16345 r d) (j14370 r d) 386117 1598544 (by decide +kernel)
theorem j16347 (r : Rules) (d : Data r) : r.good 821647 1598544 24593 821648 4586750 :=
  r.join (j16346 r d) (j15368 r d) 821647 1598544 (by decide +kernel)
theorem j16348 (r : Rules) (d : Data r) : r.good 1536679 4587818 1529273 1536680 42081 :=
  r.join (g116224_116480_1_2 r d) (g116480_116736_1_2 r d) 1536679 4587818 (by decide +kernel)
theorem j16349 (r : Rules) (d : Data r) : r.good 1536679 4565576 1521859 1536680 84148 :=
  r.join (j16335 r d) (j16348 r d) 1536679 4565576 (by decide +kernel)
theorem j16350 (r : Rules) (d : Data r) : r.good 1536679 4521368 1507123 1536680 168238 :=
  r.join (j16334 r d) (j16349 r d) 1536679 4521368 (by decide +kernel)
theorem j16351 (r : Rules) (d : Data r) : r.good 1544167 4610048 1536683 1544168 42095 :=
  r.join (g116736_116992_1_2 r d) (g116992_117248_1_2 r d) 1544167 4610048 (by decide +kernel)
theorem j16352 (r : Rules) (d : Data r) : r.good 1551463 4632512 1544171 1551464 42109 :=
  r.join (g117248_117504_1_2 r d) (g117504_117760_1_2 r d) 1551463 4632512 (by decide +kernel)
theorem j16353 (r : Rules) (d : Data r) : r.good 1551463 4610048 1536683 1551464 84204 :=
  r.join (j16351 r d) (j16352 r d) 1551463 4610048 (by decide +kernel)
theorem j16354 (r : Rules) (d : Data r) : r.good 1558651 4654400 1551467 1558652 42123 :=
  r.join (g117760_118016_1_2 r d) (g118016_118272_1_2 r d) 1558651 4654400 (by decide +kernel)
theorem j16355 (r : Rules) (d : Data r) : r.good 1565929 4676018 1558673 1565930 42137 :=
  r.join (g118272_118528_1_2 r d) (g118528_118784_1_2 r d) 1565929 4676018 (by decide +kernel)
theorem j16356 (r : Rules) (d : Data r) : r.good 1565929 4654400 1551467 1565930 84260 :=
  r.join (j16354 r d) (j16355 r d) 1565929 4654400 (by decide +kernel)
theorem j16357 (r : Rules) (d : Data r) : r.good 1565929 4610048 1536683 1565930 168464 :=
  r.join (j16353 r d) (j16356 r d) 1565929 4610048 (by decide +kernel)
theorem j16358 (r : Rules) (d : Data r) : r.good 1565929 4521368 1507123 1565930 336702 :=
  r.join (j16350 r d) (j16357 r d) 1565929 4521368 (by decide +kernel)
theorem j16359 (r : Rules) (d : Data r) : r.good 1566307 4521368 1507123 1566308 339006 :=
  r.join (j16358 r d) (g118784_118812_1_2 r d) 1566307 4521368 (by decide +kernel)
theorem j16360 (r : Rules) (d : Data r) : r.good 1566307 4000946 1275751 1566308 1676344 :=
  r.join (j16331 r d) (j16359 r d) 1566307 4000946 (by decide +kernel)
theorem j16361 (r : Rules) (d : Data r) : r.good 1566307 4000946 821651 1566308 4296033 :=
  r.join (j16177 r d) (j16360 r d) 1566307 4000946 (by decide +kernel)
theorem j16362 (r : Rules) (d : Data r) : r.good 1566307 1598544 24593 1566308 8882783 :=
  r.join (j16347 r d) (j16361 r d) 1566307 1598544 (by decide +kernel)
end PiIntegral.Bulk

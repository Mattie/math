module

public import classify.finite.GeneratedJoin28

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j16941 (r : Rules) (d : Data r) : r.good 2240372 2732614 546523 560094 78140 :=
  r.join (j16939 r d) (j16940 r d) 2240372 2732614 (by decide +kernel)
theorem j16942 (r : Rules) (d : Data r) : r.good 1700913 2800534 560107 566972 39125 :=
  r.join (g46080_46336_3_4 r d) (g46336_46592_3_4 r d) 1700913 2800534 (by decide +kernel)
theorem j16943 (r : Rules) (d : Data r) : r.good 1720941 2834884 566977 573648 39160 :=
  r.join (g46592_46848_3_4 r d) (g46848_47104_3_4 r d) 1720941 2834884 (by decide +kernel)
theorem j16944 (r : Rules) (d : Data r) : r.good 1720941 2800534 560107 573648 78285 :=
  r.join (j16942 r d) (j16943 r d) 1720941 2800534 (by decide +kernel)
theorem j16945 (r : Rules) (d : Data r) : r.good 2240372 2732614 546523 573648 156425 :=
  r.join (j16941 r d) (j16944 r d) 2240372 2732614 (by decide +kernel)
theorem j16946 (r : Rules) (d : Data r) : r.good 1741251 2868364 573673 580418 39194 :=
  r.join (g47104_47360_3_4 r d) (g47360_47616_3_4 r d) 1741251 2868364 (by decide +kernel)
theorem j16947 (r : Rules) (d : Data r) : r.good 1761171 2321883 580471 587058 39229 :=
  r.join (g47616_47872_3_3 r d) (g47872_48128_3_3 r d) 1761171 2321883 (by decide +kernel)
theorem j16948 (r : Rules) (d : Data r) : r.good 1761171 2321883 573673 587058 78423 :=
  r.join (j16946 r d) (j16947 r d) 1761171 2321883 (by decide +kernel)
theorem j16949 (r : Rules) (d : Data r) : r.good 1781799 2348251 587063 593934 39263 :=
  r.join (g48128_48384_3_3 r d) (g48384_48640_3_3 r d) 1781799 2348251 (by decide +kernel)
theorem j16950 (r : Rules) (d : Data r) : r.good 1802109 2375803 593951 600704 39296 :=
  r.join (g48640_48896_3_3 r d) (g48896_49152_3_3 r d) 1802109 2375803 (by decide +kernel)
theorem j16951 (r : Rules) (d : Data r) : r.good 1802109 2348251 587063 600704 78559 :=
  r.join (j16949 r d) (j16950 r d) 1802109 2348251 (by decide +kernel)
theorem j16952 (r : Rules) (d : Data r) : r.good 1802109 2321883 573673 600704 156982 :=
  r.join (j16948 r d) (j16951 r d) 1802109 2321883 (by decide +kernel)
theorem j16953 (r : Rules) (d : Data r) : r.good 2240372 2321883 546523 600704 313407 :=
  r.join (j16945 r d) (j16952 r d) 2240372 2321883 (by decide +kernel)
theorem j16954 (r : Rules) (d : Data r) : r.good 2240372 2321883 492629 600704 624462 :=
  r.join (j16938 r d) (j16953 r d) 2240372 2321883 (by decide +kernel)
theorem j16955 (r : Rules) (d : Data r) : r.good 2245535 2316713 386119 600704 1238547 :=
  r.join (j16923 r d) (j16954 r d) 2245535 2316713 (by decide +kernel)
theorem j16956 (r : Rules) (d : Data r) : r.good 1822263 2402907 600727 607422 39330 :=
  r.join (g49152_49408_3_3 r d) (g49408_49664_3_3 r d) 1822263 2402907 (by decide +kernel)
theorem j16957 (r : Rules) (d : Data r) : r.good 1842801 2429691 607423 614268 39362 :=
  r.join (g49664_49920_3_3 r d) (g49920_50176_3_3 r d) 1842801 2429691 (by decide +kernel)
theorem j16958 (r : Rules) (d : Data r) : r.good 1842801 2402907 600727 614268 78692 :=
  r.join (j16956 r d) (j16957 r d) 1842801 2402907 (by decide +kernel)
theorem j16959 (r : Rules) (d : Data r) : r.good 1862997 2457115 614279 621000 39395 :=
  r.join (g50176_50432_3_3 r d) (g50432_50688_3_3 r d) 1862997 2457115 (by decide +kernel)
theorem j16960 (r : Rules) (d : Data r) : r.good 1884171 2484027 621007 628058 39428 :=
  r.join (g50688_50944_3_3 r d) (g50944_51200_3_3 r d) 1884171 2484027 (by decide +kernel)
theorem j16961 (r : Rules) (d : Data r) : r.good 1884171 2457115 614279 628058 78823 :=
  r.join (j16959 r d) (j16960 r d) 1884171 2457115 (by decide +kernel)
theorem j16962 (r : Rules) (d : Data r) : r.good 1884171 2402907 600727 628058 157515 :=
  r.join (j16958 r d) (j16961 r d) 1884171 2402907 (by decide +kernel)
theorem j16963 (r : Rules) (d : Data r) : r.good 1904781 2512251 628063 634928 39462 :=
  r.join (g51200_51456_3_3 r d) (g51456_51712_3_3 r d) 1904781 2512251 (by decide +kernel)
theorem j16964 (r : Rules) (d : Data r) : r.good 1926147 2539747 634937 642050 39493 :=
  r.join (g51712_51968_3_3 r d) (g51968_52224_3_3 r d) 1926147 2539747 (by decide +kernel)
theorem j16965 (r : Rules) (d : Data r) : r.good 1926147 2512251 628063 642050 78955 :=
  r.join (j16963 r d) (j16964 r d) 1926147 2512251 (by decide +kernel)
theorem j16966 (r : Rules) (d : Data r) : r.good 1946613 2568283 642071 648872 39526 :=
  r.join (g52224_52480_3_3 r d) (g52480_52736_3_3 r d) 1946613 2568283 (by decide +kernel)
theorem j16967 (r : Rules) (d : Data r) : r.good 1966911 2595547 648887 655638 39556 :=
  r.join (g52736_52992_3_3 r d) (g52992_53248_3_3 r d) 1966911 2595547 (by decide +kernel)
theorem j16968 (r : Rules) (d : Data r) : r.good 1966911 2568283 642071 655638 79082 :=
  r.join (j16966 r d) (j16967 r d) 1966911 2568283 (by decide +kernel)
theorem j16969 (r : Rules) (d : Data r) : r.good 1966911 2512251 628063 655638 158037 :=
  r.join (j16965 r d) (j16968 r d) 1966911 2512251 (by decide +kernel)
theorem j16970 (r : Rules) (d : Data r) : r.good 1966911 2402907 600727 655638 315552 :=
  r.join (j16962 r d) (j16969 r d) 1966911 2402907 (by decide +kernel)
theorem j16971 (r : Rules) (d : Data r) : r.good 1987773 2622571 655643 662592 39588 :=
  r.join (g53248_53504_3_3 r d) (g53504_53760_3_3 r d) 1987773 2622571 (by decide +kernel)
theorem j16972 (r : Rules) (d : Data r) : r.good 2008581 2650467 662617 669528 39618 :=
  r.join (g53760_54016_3_3 r d) (g54016_54272_3_3 r d) 2008581 2650467 (by decide +kernel)
theorem j16973 (r : Rules) (d : Data r) : r.good 2008581 2622571 655643 669528 79206 :=
  r.join (j16971 r d) (j16972 r d) 2008581 2622571 (by decide +kernel)
theorem j16974 (r : Rules) (d : Data r) : r.good 2028891 2678203 669551 676298 39648 :=
  r.join (g54272_54528_3_3 r d) (g54528_54784_3_3 r d) 2028891 2678203 (by decide +kernel)
theorem j16975 (r : Rules) (d : Data r) : r.good 2049753 2705347 676337 683252 39679 :=
  r.join (g54784_55040_3_3 r d) (g55040_55296_3_3 r d) 2049753 2705347 (by decide +kernel)
theorem j16976 (r : Rules) (d : Data r) : r.good 2049753 2678203 669551 683252 79327 :=
  r.join (j16974 r d) (j16975 r d) 2049753 2678203 (by decide +kernel)
theorem j16977 (r : Rules) (d : Data r) : r.good 2049753 2622571 655643 683252 158533 :=
  r.join (j16973 r d) (j16976 r d) 2049753 2622571 (by decide +kernel)
theorem j16978 (r : Rules) (d : Data r) : r.good 2069787 2733027 683257 689930 39708 :=
  r.join (g55296_55552_3_3 r d) (g55552_55808_3_3 r d) 2069787 2733027 (by decide +kernel)
theorem j16979 (r : Rules) (d : Data r) : r.good 2090559 2759803 689951 696854 39737 :=
  r.join (g55808_56064_3_3 r d) (g56064_56320_3_3 r d) 2090559 2759803 (by decide +kernel)
theorem j16980 (r : Rules) (d : Data r) : r.good 2090559 2733027 683257 696854 79445 :=
  r.join (j16978 r d) (j16979 r d) 2090559 2733027 (by decide +kernel)
theorem j16981 (r : Rules) (d : Data r) : r.good 2111649 2787547 696887 703884 39767 :=
  r.join (g56320_56576_3_3 r d) (g56576_56832_3_3 r d) 2111649 2787547 (by decide +kernel)
theorem j16982 (r : Rules) (d : Data r) : r.good 2131593 2815587 703897 710532 39795 :=
  r.join (g56832_57088_3_3 r d) (g57088_57344_3_3 r d) 2131593 2815587 (by decide +kernel)
theorem j16983 (r : Rules) (d : Data r) : r.good 2131593 2787547 696887 710532 79562 :=
  r.join (j16981 r d) (j16982 r d) 2131593 2787547 (by decide +kernel)
theorem j16984 (r : Rules) (d : Data r) : r.good 2131593 2733027 683257 710532 159007 :=
  r.join (j16980 r d) (j16983 r d) 2131593 2733027 (by decide +kernel)
theorem j16985 (r : Rules) (d : Data r) : r.good 2131593 2622571 655643 710532 317540 :=
  r.join (j16977 r d) (j16984 r d) 2131593 2622571 (by decide +kernel)
theorem j16986 (r : Rules) (d : Data r) : r.good 2131593 2402907 600727 710532 633092 :=
  r.join (j16970 r d) (j16985 r d) 2131593 2402907 (by decide +kernel)
theorem j16987 (r : Rules) (d : Data r) : r.good 2152581 2842227 710557 717528 39823 :=
  r.join (g57344_57600_3_3 r d) (g57600_57856_3_3 r d) 2152581 2842227 (by decide +kernel)
theorem j16988 (r : Rules) (d : Data r) : r.good 2173323 2870115 717529 724442 39853 :=
  r.join (g57856_58112_3_3 r d) (g58112_58368_3_3 r d) 2173323 2870115 (by decide +kernel)
theorem j16989 (r : Rules) (d : Data r) : r.good 2173323 2842227 710557 724442 79676 :=
  r.join (j16987 r d) (j16988 r d) 2173323 2842227 (by decide +kernel)
theorem j16990 (r : Rules) (d : Data r) : r.good 2193861 2897787 724447 731288 39881 :=
  r.join (g58368_58624_3_3 r d) (g58624_58880_3_3 r d) 2193861 2897787 (by decide +kernel)
theorem j16991 (r : Rules) (d : Data r) : r.good 2214591 2925195 731299 738198 39909 :=
  r.join (g58880_59136_3_3 r d) (g59136_59392_3_3 r d) 2214591 2925195 (by decide +kernel)
theorem j16992 (r : Rules) (d : Data r) : r.good 2214591 2897787 724447 738198 79790 :=
  r.join (j16990 r d) (j16991 r d) 2214591 2897787 (by decide +kernel)
theorem j16993 (r : Rules) (d : Data r) : r.good 2214591 2842227 710557 738198 159466 :=
  r.join (j16989 r d) (j16992 r d) 2214591 2842227 (by decide +kernel)
theorem j16994 (r : Rules) (d : Data r) : r.good 2236191 2952843 738211 745398 39936 :=
  r.join (g59392_59648_3_3 r d) (g59648_59904_3_3 r d) 2236191 2952843 (by decide +kernel)
theorem j16995 (r : Rules) (d : Data r) : r.good 2246763 2981883 745471 752300 39965 :=
  r.join (g59904_60160_3_3 r d) (g60160_60416_2_3 r d) 2246763 2981883 (by decide +kernel)
theorem j16996 (r : Rules) (d : Data r) : r.good 2246763 2952843 738211 752300 79901 :=
  r.join (j16994 r d) (j16995 r d) 2246763 2952843 (by decide +kernel)
theorem j16997 (r : Rules) (d : Data r) : r.good 1518794 3009211 752303 759398 39991 :=
  r.join (g60416_60672_2_3 r d) (g60672_60928_2_3 r d) 1518794 3009211 (by decide +kernel)
theorem j16998 (r : Rules) (d : Data r) : r.good 1532158 3037603 759401 766080 40019 :=
  r.join (g60928_61184_2_3 r d) (g61184_61440_2_3 r d) 1532158 3037603 (by decide +kernel)
theorem j16999 (r : Rules) (d : Data r) : r.good 1532158 3009211 752303 766080 80010 :=
  r.join (j16997 r d) (j16998 r d) 1532158 3009211 (by decide +kernel)
theorem j17000 (r : Rules) (d : Data r) : r.good 2246763 2952843 738211 766080 159911 :=
  r.join (j16996 r d) (j16999 r d) 2246763 2952843 (by decide +kernel)
theorem j17001 (r : Rules) (d : Data r) : r.good 2246763 2842227 710557 766080 319377 :=
  r.join (j16993 r d) (j17000 r d) 2246763 2842227 (by decide +kernel)
theorem j17002 (r : Rules) (d : Data r) : r.good 1545926 3064363 766091 772964 40045 :=
  r.join (g61440_61696_2_3 r d) (g61696_61952_2_3 r d) 1545926 3064363 (by decide +kernel)
theorem j17003 (r : Rules) (d : Data r) : r.good 1559942 2318960 772987 779972 40071 :=
  r.join (g61952_62208_2_2 r d) (g62208_62464_2_2 r d) 1559942 2318960 (by decide +kernel)
theorem j17004 (r : Rules) (d : Data r) : r.good 1559942 2318960 766091 779972 80116 :=
  r.join (j17002 r d) (j17003 r d) 1559942 2318960 (by decide +kernel)
theorem j17005 (r : Rules) (d : Data r) : r.good 1573802 2339942 779981 786902 40098 :=
  r.join (g62464_62720_2_2 r d) (g62720_62976_2_2 r d) 1573802 2339942 (by decide +kernel)
theorem j17006 (r : Rules) (d : Data r) : r.good 1587514 2360792 786931 793758 40124 :=
  r.join (g62976_63232_2_2 r d) (g63232_63488_2_2 r d) 1587514 2360792 (by decide +kernel)
theorem j17007 (r : Rules) (d : Data r) : r.good 1587514 2339942 779981 793758 80222 :=
  r.join (j17005 r d) (j17006 r d) 1587514 2339942 (by decide +kernel)
theorem j17008 (r : Rules) (d : Data r) : r.good 1587514 2318960 766091 793758 160338 :=
  r.join (j17004 r d) (j17007 r d) 1587514 2318960 (by decide +kernel)
theorem j17009 (r : Rules) (d : Data r) : r.good 1601174 2381306 793769 800588 40149 :=
  r.join (g63488_63744_2_2 r d) (g63744_64000_2_2 r d) 1601174 2381306 (by decide +kernel)
theorem j17010 (r : Rules) (d : Data r) : r.good 1615258 2401778 800593 807630 40175 :=
  r.join (g64000_64256_2_2 r d) (g64256_64512_2_2 r d) 1615258 2401778 (by decide +kernel)
theorem j17011 (r : Rules) (d : Data r) : r.good 1615258 2381306 793769 807630 80324 :=
  r.join (j17009 r d) (j17010 r d) 1615258 2381306 (by decide +kernel)
theorem j17012 (r : Rules) (d : Data r) : r.good 1629262 2422910 807637 814632 40200 :=
  r.join (g64512_64768_2_2 r d) (g64768_65024_2_2 r d) 1629262 2422910 (by decide +kernel)
theorem j17013 (r : Rules) (d : Data r) : r.good 1643294 2443898 814633 821648 40226 :=
  r.join (g65024_65280_2_2 r d) (g65280_65536_2_2 r d) 1643294 2443898 (by decide +kernel)
theorem j17014 (r : Rules) (d : Data r) : r.good 1643294 2422910 807637 821648 80426 :=
  r.join (j17012 r d) (j17013 r d) 1643294 2422910 (by decide +kernel)
theorem j17015 (r : Rules) (d : Data r) : r.good 1643294 2381306 793769 821648 160750 :=
  r.join (j17011 r d) (j17014 r d) 1643294 2381306 (by decide +kernel)
theorem j17016 (r : Rules) (d : Data r) : r.good 1643294 2318960 766091 821648 321088 :=
  r.join (j17008 r d) (j17015 r d) 1643294 2318960 (by decide +kernel)
theorem j17017 (r : Rules) (d : Data r) : r.good 2246763 2318960 710557 821648 640465 :=
  r.join (j17001 r d) (j17016 r d) 2246763 2318960 (by decide +kernel)
theorem j17018 (r : Rules) (d : Data r) : r.good 2246763 2318960 600727 821648 1273557 :=
  r.join (j16986 r d) (j17017 r d) 2246763 2318960 (by decide +kernel)
theorem j17019 (r : Rules) (d : Data r) : r.good 2246763 2316713 386119 821648 2512104 :=
  r.join (j16955 r d) (j17018 r d) 2246763 2316713 (by decide +kernel)
theorem j17020 (r : Rules) (d : Data r) : r.good 2250060 2315387 35671 821648 4530587 :=
  r.join (j16892 r d) (j17019 r d) 2250060 2315387 (by decide +kernel)
theorem j17021 (r : Rules) (d : Data r) : r.good 1656766 2464952 821651 828384 40250 :=
  r.join (g65536_65792_2_2 r d) (g65792_66048_2_2 r d) 1656766 2464952 (by decide +kernel)
theorem j17022 (r : Rules) (d : Data r) : r.good 1670882 2485190 828397 835442 40275 :=
  r.join (g66048_66304_2_2 r d) (g66304_66560_2_2 r d) 1670882 2485190 (by decide +kernel)
theorem j17023 (r : Rules) (d : Data r) : r.good 1670882 2464952 821651 835442 80525 :=
  r.join (j17021 r d) (j17022 r d) 1670882 2464952 (by decide +kernel)
theorem j17024 (r : Rules) (d : Data r) : r.good 1684946 2506352 835451 842474 40300 :=
  r.join (g66560_66816_2_2 r d) (g66816_67072_2_2 r d) 1684946 2506352 (by decide +kernel)
theorem j17025 (r : Rules) (d : Data r) : r.good 1699078 2527430 842477 849540 40325 :=
  r.join (g67072_67328_2_2 r d) (g67328_67584_2_2 r d) 1699078 2527430 (by decide +kernel)
theorem j17026 (r : Rules) (d : Data r) : r.good 1699078 2506352 835451 849540 80625 :=
  r.join (j17024 r d) (j17025 r d) 1699078 2506352 (by decide +kernel)
theorem j17027 (r : Rules) (d : Data r) : r.good 1699078 2464952 821651 849540 161150 :=
  r.join (j17023 r d) (j17026 r d) 1699078 2464952 (by decide +kernel)
theorem j17028 (r : Rules) (d : Data r) : r.good 1713274 2548712 849571 856638 40350 :=
  r.join (g67584_67840_2_2 r d) (g67840_68096_2_2 r d) 1713274 2548712 (by decide +kernel)
theorem j17029 (r : Rules) (d : Data r) : r.good 1727266 2569946 856649 863634 40374 :=
  r.join (g68096_68352_2_2 r d) (g68352_68608_2_2 r d) 1727266 2569946 (by decide +kernel)
theorem j17030 (r : Rules) (d : Data r) : r.good 1727266 2548712 849571 863634 80724 :=
  r.join (j17028 r d) (j17029 r d) 1727266 2548712 (by decide +kernel)
theorem j17031 (r : Rules) (d : Data r) : r.good 1740602 2590922 863641 870302 40397 :=
  r.join (g68608_68864_2_2 r d) (g68864_69120_2_2 r d) 1740602 2590922 (by decide +kernel)
theorem j17032 (r : Rules) (d : Data r) : r.good 1754794 2610968 870323 877398 40420 :=
  r.join (g69120_69376_2_2 r d) (g69376_69632_2_2 r d) 1754794 2610968 (by decide +kernel)
theorem j17033 (r : Rules) (d : Data r) : r.good 1754794 2590922 863641 877398 80817 :=
  r.join (j17031 r d) (j17032 r d) 1754794 2590922 (by decide +kernel)
theorem j17034 (r : Rules) (d : Data r) : r.good 1754794 2548712 849571 877398 161541 :=
  r.join (j17030 r d) (j17033 r d) 1754794 2548712 (by decide +kernel)
theorem j17035 (r : Rules) (d : Data r) : r.good 1754794 2464952 821651 877398 322691 :=
  r.join (j17027 r d) (j17034 r d) 1754794 2464952 (by decide +kernel)
theorem j17036 (r : Rules) (d : Data r) : r.good 1768706 2632196 877399 884354 40444 :=
  r.join (g69632_69888_2_2 r d) (g69888_70144_2_2 r d) 1768706 2632196 (by decide +kernel)
theorem j17037 (r : Rules) (d : Data r) : r.good 1782982 2653088 884363 891492 40468 :=
  r.join (g70144_70400_2_2 r d) (g70400_70656_2_2 r d) 1782982 2653088 (by decide +kernel)
theorem j17038 (r : Rules) (d : Data r) : r.good 1782982 2632196 877399 891492 80912 :=
  r.join (j17036 r d) (j17037 r d) 1782982 2632196 (by decide +kernel)
theorem j17039 (r : Rules) (d : Data r) : r.good 1796722 2674478 891493 898362 40490 :=
  r.join (g70656_70912_2_2 r d) (g70912_71168_2_2 r d) 1796722 2674478 (by decide +kernel)
theorem j17040 (r : Rules) (d : Data r) : r.good 1811302 2695106 898369 905652 40514 :=
  r.join (g71168_71424_2_2 r d) (g71424_71680_2_2 r d) 1811302 2695106 (by decide +kernel)
theorem j17041 (r : Rules) (d : Data r) : r.good 1811302 2674478 891493 905652 81004 :=
  r.join (j17039 r d) (j17040 r d) 1811302 2674478 (by decide +kernel)
theorem j17042 (r : Rules) (d : Data r) : r.good 1811302 2632196 877399 905652 161916 :=
  r.join (j17038 r d) (j17041 r d) 1811302 2632196 (by decide +kernel)
theorem j17043 (r : Rules) (d : Data r) : r.good 1824734 2716976 905659 912368 40537 :=
  r.join (g71680_71936_2_2 r d) (g71936_72192_2_2 r d) 1824734 2716976 (by decide +kernel)
theorem j17044 (r : Rules) (d : Data r) : r.good 1839182 2737172 912391 919592 40560 :=
  r.join (g72192_72448_2_2 r d) (g72448_72704_2_2 r d) 1839182 2737172 (by decide +kernel)
theorem j17045 (r : Rules) (d : Data r) : r.good 1839182 2716976 905659 919592 81097 :=
  r.join (j17043 r d) (j17044 r d) 1839182 2716976 (by decide +kernel)
theorem j17046 (r : Rules) (d : Data r) : r.good 1852798 2758838 919613 926400 40582 :=
  r.join (g72704_72960_2_2 r d) (g72960_73216_2_2 r d) 1852798 2758838 (by decide +kernel)
theorem j17047 (r : Rules) (d : Data r) : r.good 1867286 2779232 926411 933644 40604 :=
  r.join (g73216_73472_2_2 r d) (g73472_73728_2_2 r d) 1867286 2779232 (by decide +kernel)
theorem j17048 (r : Rules) (d : Data r) : r.good 1867286 2758838 919613 933644 81186 :=
  r.join (j17046 r d) (j17047 r d) 1867286 2758838 (by decide +kernel)
theorem j17049 (r : Rules) (d : Data r) : r.good 1867286 2716976 905659 933644 162283 :=
  r.join (j17045 r d) (j17048 r d) 1867286 2716976 (by decide +kernel)
theorem j17050 (r : Rules) (d : Data r) : r.good 1867286 2632196 877399 933644 324199 :=
  r.join (j17042 r d) (j17049 r d) 1867286 2632196 (by decide +kernel)
theorem j17051 (r : Rules) (d : Data r) : r.good 1867286 2464952 821651 933644 646890 :=
  r.join (j17035 r d) (j17050 r d) 1867286 2464952 (by decide +kernel)
theorem j17052 (r : Rules) (d : Data r) : r.good 1881478 2800946 933649 940740 40627 :=
  r.join (g73728_73984_2_2 r d) (g73984_74240_2_2 r d) 1881478 2800946 (by decide +kernel)
theorem j17053 (r : Rules) (d : Data r) : r.good 1895638 2822276 940759 947820 40649 :=
  r.join (g74240_74496_2_2 r d) (g74496_74752_2_2 r d) 1895638 2822276 (by decide +kernel)
theorem j17054 (r : Rules) (d : Data r) : r.good 1895638 2800946 933649 947820 81276 :=
  r.join (j17052 r d) (j17053 r d) 1895638 2800946 (by decide +kernel)
theorem j17055 (r : Rules) (d : Data r) : r.good 1909942 2843498 947833 954972 40672 :=
  r.join (g74752_75008_2_2 r d) (g75008_75264_2_2 r d) 1909942 2843498 (by decide +kernel)
theorem j17056 (r : Rules) (d : Data r) : r.good 1924066 2864918 954973 962034 40694 :=
  r.join (g75264_75520_2_2 r d) (g75520_75776_2_2 r d) 1924066 2864918 (by decide +kernel)
theorem j17057 (r : Rules) (d : Data r) : r.good 1924066 2843498 947833 962034 81366 :=
  r.join (j17055 r d) (j17056 r d) 1924066 2843498 (by decide +kernel)
theorem j17058 (r : Rules) (d : Data r) : r.good 1924066 2800946 933649 962034 162642 :=
  r.join (j17054 r d) (j17057 r d) 1924066 2800946 (by decide +kernel)
theorem j17059 (r : Rules) (d : Data r) : r.good 1938334 2886122 962041 969168 40715 :=
  r.join (g75776_76032_2_2 r d) (g76032_76288_2_2 r d) 1938334 2886122 (by decide +kernel)
theorem j17060 (r : Rules) (d : Data r) : r.good 1952182 2907536 969179 976092 40737 :=
  r.join (g76288_76544_2_2 r d) (g76544_76800_2_2 r d) 1952182 2907536 (by decide +kernel)
theorem j17061 (r : Rules) (d : Data r) : r.good 1952182 2886122 962041 976092 81452 :=
  r.join (j17059 r d) (j17060 r d) 1952182 2886122 (by decide +kernel)
theorem j17062 (r : Rules) (d : Data r) : r.good 1966894 2928278 976093 983448 40758 :=
  r.join (g76800_77056_2_2 r d) (g77056_77312_2_2 r d) 1966894 2928278 (by decide +kernel)
theorem j17063 (r : Rules) (d : Data r) : r.good 1981274 2950346 983449 990638 40781 :=
  r.join (g77312_77568_2_2 r d) (g77568_77824_2_2 r d) 1981274 2950346 (by decide +kernel)
theorem j17064 (r : Rules) (d : Data r) : r.good 1981274 2928278 976093 990638 81539 :=
  r.join (j17062 r d) (j17063 r d) 1981274 2928278 (by decide +kernel)
theorem j17065 (r : Rules) (d : Data r) : r.good 1981274 2886122 962041 990638 162991 :=
  r.join (j17061 r d) (j17064 r d) 1981274 2886122 (by decide +kernel)
theorem j17066 (r : Rules) (d : Data r) : r.good 1981274 2800946 933649 990638 325633 :=
  r.join (j17058 r d) (j17065 r d) 1981274 2800946 (by decide +kernel)
theorem j17067 (r : Rules) (d : Data r) : r.good 1995386 2971928 990643 997694 40802 :=
  r.join (g77824_78080_2_2 r d) (g78080_78336_2_2 r d) 1995386 2971928 (by decide +kernel)
theorem j17068 (r : Rules) (d : Data r) : r.good 2009354 2993096 997699 1004678 40823 :=
  r.join (g78336_78592_2_2 r d) (g78592_78848_2_2 r d) 2009354 2993096 (by decide +kernel)
theorem j17069 (r : Rules) (d : Data r) : r.good 2009354 2971928 990643 1004678 81625 :=
  r.join (j17067 r d) (j17068 r d) 2009354 2971928 (by decide +kernel)
theorem j17070 (r : Rules) (d : Data r) : r.good 2023202 3014060 1004687 1011602 40843 :=
  r.join (g78848_79104_2_2 r d) (g79104_79360_2_2 r d) 2023202 3014060 (by decide +kernel)
theorem j17071 (r : Rules) (d : Data r) : r.good 2037466 3034892 1011631 1018734 40863 :=
  r.join (g79360_79616_2_2 r d) (g79616_79872_2_2 r d) 2037466 3034892 (by decide +kernel)
theorem j17072 (r : Rules) (d : Data r) : r.good 2037466 3014060 1004687 1018734 81706 :=
  r.join (j17070 r d) (j17071 r d) 2037466 3014060 (by decide +kernel)
theorem j17073 (r : Rules) (d : Data r) : r.good 2037466 2971928 990643 1018734 163331 :=
  r.join (j17069 r d) (j17072 r d) 2037466 2971928 (by decide +kernel)
theorem j17074 (r : Rules) (d : Data r) : r.good 2051158 3056288 1018763 1025580 40883 :=
  r.join (g79872_80128_2_2 r d) (g80128_80384_2_2 r d) 2051158 3056288 (by decide +kernel)
theorem j17075 (r : Rules) (d : Data r) : r.good 2065682 3076832 1025611 1032842 40904 :=
  r.join (g80384_80640_2_2 r d) (g80640_80896_2_2 r d) 2065682 3076832 (by decide +kernel)
theorem j17076 (r : Rules) (d : Data r) : r.good 2065682 3056288 1018763 1032842 81787 :=
  r.join (j17074 r d) (j17075 r d) 2065682 3056288 (by decide +kernel)
theorem j17077 (r : Rules) (d : Data r) : r.good 2080138 3098540 1032847 1040070 40925 :=
  r.join (g80896_81152_2_2 r d) (g81152_81408_2_2 r d) 2080138 3098540 (by decide +kernel)
theorem j17078 (r : Rules) (d : Data r) : r.good 2094254 3120212 1040071 1047128 40945 :=
  r.join (g81408_81664_2_2 r d) (g81664_81920_2_2 r d) 2094254 3120212 (by decide +kernel)
theorem j17079 (r : Rules) (d : Data r) : r.good 2094254 3098540 1032847 1047128 81870 :=
  r.join (j17077 r d) (j17078 r d) 2094254 3098540 (by decide +kernel)
theorem j17080 (r : Rules) (d : Data r) : r.good 2094254 3056288 1018763 1047128 163657 :=
  r.join (j17076 r d) (j17079 r d) 2094254 3056288 (by decide +kernel)
theorem j17081 (r : Rules) (d : Data r) : r.good 2094254 2971928 990643 1047128 326988 :=
  r.join (j17073 r d) (j17080 r d) 2094254 2971928 (by decide +kernel)
theorem j17082 (r : Rules) (d : Data r) : r.good 2094254 2800946 933649 1047128 652621 :=
  r.join (j17066 r d) (j17081 r d) 2094254 2800946 (by decide +kernel)
theorem j17083 (r : Rules) (d : Data r) : r.good 2094254 2464952 821651 1047128 1299511 :=
  r.join (j17051 r d) (j17082 r d) 2094254 2464952 (by decide +kernel)
theorem j17084 (r : Rules) (d : Data r) : r.good 2108726 3141392 1047131 1054364 40965 :=
  r.join (g81920_82176_2_2 r d) (g82176_82432_2_2 r d) 2108726 3141392 (by decide +kernel)
theorem j17085 (r : Rules) (d : Data r) : r.good 2123246 3163106 1054369 1061624 40985 :=
  r.join (g82432_82688_2_2 r d) (g82688_82944_2_2 r d) 2123246 3163106 (by decide +kernel)
theorem j17086 (r : Rules) (d : Data r) : r.good 2123246 3141392 1047131 1061624 81950 :=
  r.join (j17084 r d) (j17085 r d) 2123246 3141392 (by decide +kernel)
theorem j17087 (r : Rules) (d : Data r) : r.good 2137514 3184886 1061629 1068758 41005 :=
  r.join (g82944_83200_2_2 r d) (g83200_83456_2_2 r d) 2137514 3184886 (by decide +kernel)
theorem j17088 (r : Rules) (d : Data r) : r.good 2151454 3206282 1068761 1075728 41025 :=
  r.join (g83456_83712_2_2 r d) (g83712_83968_2_2 r d) 2151454 3206282 (by decide +kernel)
theorem j17089 (r : Rules) (d : Data r) : r.good 2151454 3184886 1061629 1075728 82030 :=
  r.join (j17087 r d) (j17088 r d) 2151454 3184886 (by decide +kernel)
theorem j17090 (r : Rules) (d : Data r) : r.good 2151454 3141392 1047131 1075728 163980 :=
  r.join (j17086 r d) (j17089 r d) 2151454 3141392 (by decide +kernel)
theorem j17091 (r : Rules) (d : Data r) : r.good 2165522 3227186 1075729 1082762 41045 :=
  r.join (g83968_84224_2_2 r d) (g84224_84480_2_2 r d) 2165522 3227186 (by decide +kernel)
theorem j17092 (r : Rules) (d : Data r) : r.good 2180434 3248330 1082777 1090218 41063 :=
  r.join (g84480_84736_2_2 r d) (g84736_84992_2_2 r d) 2180434 3248330 (by decide +kernel)
theorem j17093 (r : Rules) (d : Data r) : r.good 2180434 3227186 1075729 1090218 82108 :=
  r.join (j17091 r d) (j17092 r d) 2180434 3227186 (by decide +kernel)
theorem j17094 (r : Rules) (d : Data r) : r.good 2193998 3270722 1090241 1097000 41083 :=
  r.join (g84992_85248_2_2 r d) (g85248_85504_2_2 r d) 2193998 3270722 (by decide +kernel)
theorem j17095 (r : Rules) (d : Data r) : r.good 2208386 3291026 1097009 1104194 41102 :=
  r.join (g85504_85760_2_2 r d) (g85760_86016_2_2 r d) 2208386 3291026 (by decide +kernel)
theorem j17096 (r : Rules) (d : Data r) : r.good 2208386 3270722 1090241 1104194 82185 :=
  r.join (j17094 r d) (j17095 r d) 2208386 3270722 (by decide +kernel)
theorem j17097 (r : Rules) (d : Data r) : r.good 2208386 3227186 1075729 1104194 164293 :=
  r.join (j17093 r d) (j17096 r d) 2208386 3227186 (by decide +kernel)
theorem j17098 (r : Rules) (d : Data r) : r.good 2208386 3141392 1047131 1104194 328273 :=
  r.join (j17090 r d) (j17097 r d) 2208386 3141392 (by decide +kernel)
theorem j17099 (r : Rules) (d : Data r) : r.good 2222042 3312608 1104203 1111022 41121 :=
  r.join (g86016_86272_2_2 r d) (g86272_86528_2_2 r d) 2222042 3312608 (by decide +kernel)
theorem j17100 (r : Rules) (d : Data r) : r.good 2236046 3333092 1111031 1118024 41139 :=
  r.join (g86528_86784_2_2 r d) (g86784_87040_2_2 r d) 2236046 3333092 (by decide +kernel)
theorem j17101 (r : Rules) (d : Data r) : r.good 2236046 3312608 1104203 1118024 82260 :=
  r.join (j17099 r d) (j17100 r d) 2236046 3312608 (by decide +kernel)
theorem j17102 (r : Rules) (d : Data r) : r.good 2250862 3354080 1118027 1125432 41159 :=
  r.join (g87040_87296_2_2 r d) (g87296_87552_2_2 r d) 2250862 3354080 (by decide +kernel)
theorem j17103 (r : Rules) (d : Data r) : r.good 1132519 3376298 1125433 1132520 41177 :=
  r.join (g87552_87808_1_2 r d) (g87808_88064_1_2 r d) 1132519 3376298 (by decide +kernel)
theorem j17104 (r : Rules) (d : Data r) : r.good 2250862 3354080 1118027 1132520 82336 :=
  r.join (j17102 r d) (j17103 r d) 2250862 3354080 (by decide +kernel)
theorem j17105 (r : Rules) (d : Data r) : r.good 2250862 3312608 1104203 1132520 164596 :=
  r.join (j17101 r d) (j17104 r d) 2250862 3312608 (by decide +kernel)
theorem j17106 (r : Rules) (d : Data r) : r.good 1139669 3397586 1132529 1139670 41195 :=
  r.join (g88064_88320_1_2 r d) (g88320_88576_1_2 r d) 1139669 3397586 (by decide +kernel)
theorem j17107 (r : Rules) (d : Data r) : r.good 1146967 3419042 1139681 1146968 41215 :=
  r.join (g88576_88832_1_2 r d) (g88832_89088_1_2 r d) 1146967 3419042 (by decide +kernel)
theorem j17108 (r : Rules) (d : Data r) : r.good 1146967 3397586 1132529 1146968 82410 :=
  r.join (j17106 r d) (j17107 r d) 1146967 3397586 (by decide +kernel)
theorem j17109 (r : Rules) (d : Data r) : r.good 1154159 3440966 1146989 1154160 41233 :=
  r.join (g89088_89344_1_2 r d) (g89344_89600_1_2 r d) 1154159 3440966 (by decide +kernel)
theorem j17110 (r : Rules) (d : Data r) : r.good 1161137 2315217 1154173 1161138 41251 :=
  r.join (g89600_89856_1_2 r d) (g89856_90112_1_1 r d) 1161137 2315217 (by decide +kernel)
theorem j17111 (r : Rules) (d : Data r) : r.good 1161137 2315217 1146989 1161138 82484 :=
  r.join (j17109 r d) (j17110 r d) 1161137 2315217 (by decide +kernel)
theorem j17112 (r : Rules) (d : Data r) : r.good 1161137 2315217 1132529 1161138 164894 :=
  r.join (j17108 r d) (j17111 r d) 1161137 2315217 (by decide +kernel)
theorem j17113 (r : Rules) (d : Data r) : r.good 2250862 2315217 1104203 1161138 329490 :=
  r.join (j17105 r d) (j17112 r d) 2250862 2315217 (by decide +kernel)
theorem j17114 (r : Rules) (d : Data r) : r.good 2250862 2315217 1047131 1161138 657763 :=
  r.join (j17098 r d) (j17113 r d) 2250862 2315217 (by decide +kernel)
theorem j17115 (r : Rules) (d : Data r) : r.good 1167937 2322285 1161143 1167938 41269 :=
  r.join (g90112_90368_1_1 r d) (g90368_90624_1_1 r d) 1167937 2322285 (by decide +kernel)
theorem j17116 (r : Rules) (d : Data r) : r.good 1175257 2335905 1167953 1175258 41287 :=
  r.join (g90624_90880_1_1 r d) (g90880_91136_1_1 r d) 1175257 2335905 (by decide +kernel)
theorem j17117 (r : Rules) (d : Data r) : r.good 1175257 2322285 1161143 1175258 82556 :=
  r.join (j17115 r d) (j17116 r d) 1175257 2322285 (by decide +kernel)
theorem j17118 (r : Rules) (d : Data r) : r.good 1182121 2350533 1175267 1182122 41304 :=
  r.join (g91136_91392_1_1 r d) (g91392_91648_1_1 r d) 1182121 2350533 (by decide +kernel)
theorem j17119 (r : Rules) (d : Data r) : r.good 1189121 2364265 1182133 1189122 41322 :=
  r.join (g91648_91904_1_1 r d) (g91904_92160_1_1 r d) 1189121 2364265 (by decide +kernel)
theorem j17120 (r : Rules) (d : Data r) : r.good 1189121 2350533 1175267 1189122 82626 :=
  r.join (j17118 r d) (j17119 r d) 1189121 2350533 (by decide +kernel)
theorem j17121 (r : Rules) (d : Data r) : r.good 1189121 2322285 1161143 1189122 165182 :=
  r.join (j17117 r d) (j17120 r d) 1189121 2322285 (by decide +kernel)
theorem j17122 (r : Rules) (d : Data r) : r.good 1196309 2378253 1189127 1196310 41340 :=
  r.join (g92160_92416_1_1 r d) (g92416_92672_1_1 r d) 1196309 2378253 (by decide +kernel)
theorem j17123 (r : Rules) (d : Data r) : r.good 1203641 2392645 1196323 1203642 41357 :=
  r.join (g92672_92928_1_1 r d) (g92928_93184_1_1 r d) 1203641 2392645 (by decide +kernel)
theorem j17124 (r : Rules) (d : Data r) : r.good 1203641 2378253 1189127 1203642 82697 :=
  r.join (j17122 r d) (j17123 r d) 1203641 2378253 (by decide +kernel)
theorem j17125 (r : Rules) (d : Data r) : r.good 1211083 2407321 1203661 1211084 41376 :=
  r.join (g93184_93440_1_1 r d) (g93440_93696_1_1 r d) 1211083 2407321 (by decide +kernel)
theorem j17126 (r : Rules) (d : Data r) : r.good 1217963 2422173 1211087 1217964 41393 :=
  r.join (g93696_93952_1_1 r d) (g93952_94208_1_1 r d) 1217963 2422173 (by decide +kernel)
theorem j17127 (r : Rules) (d : Data r) : r.good 1217963 2407321 1203661 1217964 82769 :=
  r.join (j17125 r d) (j17126 r d) 1217963 2407321 (by decide +kernel)
theorem j17128 (r : Rules) (d : Data r) : r.good 1217963 2378253 1189127 1217964 165466 :=
  r.join (j17124 r d) (j17127 r d) 1217963 2378253 (by decide +kernel)
theorem j17129 (r : Rules) (d : Data r) : r.good 1217963 2322285 1161143 1217964 330648 :=
  r.join (j17121 r d) (j17128 r d) 1217963 2322285 (by decide +kernel)
theorem j17130 (r : Rules) (d : Data r) : r.good 1225331 2435953 1217977 1225332 41410 :=
  r.join (g94208_94464_1_1 r d) (g94464_94720_1_1 r d) 1225331 2435953 (by decide +kernel)
theorem j17131 (r : Rules) (d : Data r) : r.good 1232531 2450721 1225361 1232532 41428 :=
  r.join (g94720_94976_1_1 r d) (g94976_95232_1_1 r d) 1232531 2450721 (by decide +kernel)
theorem j17132 (r : Rules) (d : Data r) : r.good 1232531 2435953 1217977 1232532 82838 :=
  r.join (j17130 r d) (j17131 r d) 1232531 2435953 (by decide +kernel)
theorem j17133 (r : Rules) (d : Data r) : r.good 1239989 2465073 1232537 1239990 41446 :=
  r.join (g95232_95488_1_1 r d) (g95488_95744_1_1 r d) 1239989 2465073 (by decide +kernel)
theorem j17134 (r : Rules) (d : Data r) : r.good 1247189 2480013 1240007 1247190 41463 :=
  r.join (g95744_96000_1_1 r d) (g96000_96256_1_1 r d) 1247189 2480013 (by decide +kernel)
theorem j17135 (r : Rules) (d : Data r) : r.good 1247189 2465073 1232537 1247190 82909 :=
  r.join (j17133 r d) (j17134 r d) 1247189 2465073 (by decide +kernel)
theorem j17136 (r : Rules) (d : Data r) : r.good 1247189 2435953 1217977 1247190 165747 :=
  r.join (j17132 r d) (j17135 r d) 1247189 2435953 (by decide +kernel)
theorem j17137 (r : Rules) (d : Data r) : r.good 1254427 2494417 1247209 1254428 41480 :=
  r.join (g96256_96512_1_1 r d) (g96512_96768_1_1 r d) 1254427 2494417 (by decide +kernel)
theorem j17138 (r : Rules) (d : Data r) : r.good 1261373 2508865 1254433 1261374 41496 :=
  r.join (g96768_97024_1_1 r d) (g97024_97280_1_1 r d) 1261373 2508865 (by decide +kernel)
theorem j17139 (r : Rules) (d : Data r) : r.good 1261373 2494417 1247209 1261374 82976 :=
  r.join (j17137 r d) (j17138 r d) 1261373 2494417 (by decide +kernel)
theorem j17140 (r : Rules) (d : Data r) : r.good 1268453 2522773 1261387 1268454 41514 :=
  r.join (g97280_97536_1_1 r d) (g97536_97792_1_1 r d) 1268453 2522773 (by decide +kernel)
theorem j17141 (r : Rules) (d : Data r) : r.good 1275749 2536921 1268461 1275750 41530 :=
  r.join (g97792_98048_1_1 r d) (g98048_98304_1_1 r d) 1275749 2536921 (by decide +kernel)
theorem j17142 (r : Rules) (d : Data r) : r.good 1275749 2522773 1261387 1275750 83044 :=
  r.join (j17140 r d) (j17141 r d) 1275749 2522773 (by decide +kernel)
theorem j17143 (r : Rules) (d : Data r) : r.good 1275749 2494417 1247209 1275750 166020 :=
  r.join (j17139 r d) (j17142 r d) 1275749 2494417 (by decide +kernel)
theorem j17144 (r : Rules) (d : Data r) : r.good 1275749 2435953 1217977 1275750 331767 :=
  r.join (j17136 r d) (j17143 r d) 1275749 2435953 (by decide +kernel)
theorem j17145 (r : Rules) (d : Data r) : r.good 1275749 2322285 1161143 1275750 662415 :=
  r.join (j17129 r d) (j17144 r d) 1275749 2322285 (by decide +kernel)
theorem j17146 (r : Rules) (d : Data r) : r.good 2250862 2315217 1047131 1275750 1320178 :=
  r.join (j17114 r d) (j17145 r d) 2250862 2315217 (by decide +kernel)
theorem j17147 (r : Rules) (d : Data r) : r.good 2250862 2315217 821651 1275750 2619689 :=
  r.join (j17083 r d) (j17146 r d) 2250862 2315217 (by decide +kernel)
theorem j17148 (r : Rules) (d : Data r) : r.good 1282903 2551501 1275751 1282904 41546 :=
  r.join (g98304_98560_1_1 r d) (g98560_98816_1_1 r d) 1282903 2551501 (by decide +kernel)
theorem j17149 (r : Rules) (d : Data r) : r.good 1289933 2565813 1282907 1289934 41564 :=
  r.join (g98816_99072_1_1 r d) (g99072_99328_1_1 r d) 1289933 2565813 (by decide +kernel)
theorem j17150 (r : Rules) (d : Data r) : r.good 1289933 2551501 1275751 1289934 83110 :=
  r.join (j17148 r d) (j17149 r d) 1289933 2551501 (by decide +kernel)
theorem j17151 (r : Rules) (d : Data r) : r.good 1297337 2579925 1289963 1297338 41580 :=
  r.join (g99328_99584_1_1 r d) (g99584_99840_1_1 r d) 1297337 2579925 (by decide +kernel)
theorem j17152 (r : Rules) (d : Data r) : r.good 1304581 2594697 1297349 1304582 41596 :=
  r.join (g99840_100096_1_1 r d) (g100096_100352_1_1 r d) 1304581 2594697 (by decide +kernel)
theorem j17153 (r : Rules) (d : Data r) : r.good 1304581 2579925 1289963 1304582 83176 :=
  r.join (j17151 r d) (j17152 r d) 1304581 2579925 (by decide +kernel)
theorem j17154 (r : Rules) (d : Data r) : r.good 1304581 2551501 1275751 1304582 166286 :=
  r.join (j17150 r d) (j17153 r d) 1304581 2551501 (by decide +kernel)
theorem j17155 (r : Rules) (d : Data r) : r.good 1311773 2609181 1304591 1311774 41612 :=
  r.join (g100352_100608_1_1 r d) (g100608_100864_1_1 r d) 1311773 2609181 (by decide +kernel)
theorem j17156 (r : Rules) (d : Data r) : r.good 1319083 2623593 1311797 1319084 41630 :=
  r.join (g100864_101120_1_1 r d) (g101120_101376_1_1 r d) 1319083 2623593 (by decide +kernel)
theorem j17157 (r : Rules) (d : Data r) : r.good 1319083 2609181 1304591 1319084 83242 :=
  r.join (j17155 r d) (j17156 r d) 1319083 2609181 (by decide +kernel)
theorem j17158 (r : Rules) (d : Data r) : r.good 1326287 2638213 1319107 1326288 41646 :=
  r.join (g101376_101632_1_1 r d) (g101632_101888_1_1 r d) 1326287 2638213 (by decide +kernel)
theorem j17159 (r : Rules) (d : Data r) : r.good 1333621 2652601 1326301 1333622 41662 :=
  r.join (g101888_102144_1_1 r d) (g102144_102400_1_1 r d) 1333621 2652601 (by decide +kernel)
theorem j17160 (r : Rules) (d : Data r) : r.good 1333621 2638213 1319107 1333622 83308 :=
  r.join (j17158 r d) (j17159 r d) 1333621 2638213 (by decide +kernel)
theorem j17161 (r : Rules) (d : Data r) : r.good 1333621 2609181 1304591 1333622 166550 :=
  r.join (j17157 r d) (j17160 r d) 1333621 2609181 (by decide +kernel)
theorem j17162 (r : Rules) (d : Data r) : r.good 1333621 2551501 1275751 1333622 332836 :=
  r.join (j17154 r d) (j17161 r d) 1333621 2551501 (by decide +kernel)
theorem j17163 (r : Rules) (d : Data r) : r.good 1340777 2667297 1333649 1340778 41678 :=
  r.join (g102400_102656_1_1 r d) (g102656_102912_1_1 r d) 1340777 2667297 (by decide +kernel)
theorem j17164 (r : Rules) (d : Data r) : r.good 1348129 2681577 1340789 1348130 41694 :=
  r.join (g102912_103168_1_1 r d) (g103168_103424_1_1 r d) 1348129 2681577 (by decide +kernel)
theorem j17165 (r : Rules) (d : Data r) : r.good 1348129 2667297 1333649 1348130 83372 :=
  r.join (j17163 r d) (j17164 r d) 1348129 2667297 (by decide +kernel)
theorem j17166 (r : Rules) (d : Data r) : r.good 1355447 2696265 1348133 1355448 41710 :=
  r.join (g103424_103680_1_1 r d) (g103680_103936_1_1 r d) 1355447 2696265 (by decide +kernel)
theorem j17167 (r : Rules) (d : Data r) : r.good 1362643 2710897 1355449 1362644 41726 :=
  r.join (g103936_104192_1_1 r d) (g104192_104448_1_1 r d) 1362643 2710897 (by decide +kernel)
theorem j17168 (r : Rules) (d : Data r) : r.good 1362643 2696265 1348133 1362644 83436 :=
  r.join (j17166 r d) (j17167 r d) 1362643 2696265 (by decide +kernel)
theorem j17169 (r : Rules) (d : Data r) : r.good 1362643 2667297 1333649 1362644 166808 :=
  r.join (j17165 r d) (j17168 r d) 1362643 2667297 (by decide +kernel)
theorem j17170 (r : Rules) (d : Data r) : r.good 1369871 2725305 1362653 1369872 41741 :=
  r.join (g104448_104704_1_1 r d) (g104704_104960_1_1 r d) 1369871 2725305 (by decide +kernel)
theorem j17171 (r : Rules) (d : Data r) : r.good 1377169 2739765 1369883 1377170 41756 :=
  r.join (g104960_105216_1_1 r d) (g105216_105472_1_1 r d) 1377169 2739765 (by decide +kernel)
theorem j17172 (r : Rules) (d : Data r) : r.good 1377169 2725305 1362653 1377170 83497 :=
  r.join (j17170 r d) (j17171 r d) 1377169 2725305 (by decide +kernel)
theorem j17173 (r : Rules) (d : Data r) : r.good 1384343 2754357 1377179 1384344 41772 :=
  r.join (g105472_105728_1_1 r d) (g105728_105984_1_1 r d) 1384343 2754357 (by decide +kernel)
theorem j17174 (r : Rules) (d : Data r) : r.good 1391521 2768697 1384349 1391522 41788 :=
  r.join (g105984_106240_1_1 r d) (g106240_106496_1_1 r d) 1391521 2768697 (by decide +kernel)
theorem j17175 (r : Rules) (d : Data r) : r.good 1391521 2754357 1377179 1391522 83560 :=
  r.join (j17173 r d) (j17174 r d) 1391521 2754357 (by decide +kernel)
theorem j17176 (r : Rules) (d : Data r) : r.good 1391521 2725305 1362653 1391522 167057 :=
  r.join (j17172 r d) (j17175 r d) 1391521 2725305 (by decide +kernel)
theorem j17177 (r : Rules) (d : Data r) : r.good 1391521 2667297 1333649 1391522 333865 :=
  r.join (j17169 r d) (j17176 r d) 1391521 2667297 (by decide +kernel)
theorem j17178 (r : Rules) (d : Data r) : r.good 1391521 2551501 1275751 1391522 666701 :=
  r.join (j17162 r d) (j17177 r d) 1391521 2551501 (by decide +kernel)
theorem j17179 (r : Rules) (d : Data r) : r.good 1398497 2783097 1391549 1398498 41803 :=
  r.join (g106496_106752_1_1 r d) (g106752_107008_1_1 r d) 1398497 2783097 (by decide +kernel)
theorem j17180 (r : Rules) (d : Data r) : r.good 1405879 2797033 1398517 1405880 41818 :=
  r.join (g107008_107264_1_1 r d) (g107264_107520_1_1 r d) 1405879 2797033 (by decide +kernel)
theorem j17181 (r : Rules) (d : Data r) : r.good 1405879 2783097 1391549 1405880 83621 :=
  r.join (j17179 r d) (j17180 r d) 1405879 2783097 (by decide +kernel)
theorem j17182 (r : Rules) (d : Data r) : r.good 1413029 2811837 1405919 1413030 41833 :=
  r.join (g107520_107776_1_1 r d) (g107776_108032_1_1 r d) 1413029 2811837 (by decide +kernel)
theorem j17183 (r : Rules) (d : Data r) : r.good 1420831 2826061 1413031 1420832 41848 :=
  r.join (g108032_108288_1_1 r d) (g108288_108544_1_1 r d) 1420831 2826061 (by decide +kernel)
theorem j17184 (r : Rules) (d : Data r) : r.good 1420831 2811837 1405919 1420832 83681 :=
  r.join (j17182 r d) (j17183 r d) 1420831 2811837 (by decide +kernel)
theorem j17185 (r : Rules) (d : Data r) : r.good 1420831 2783097 1391549 1420832 167302 :=
  r.join (j17181 r d) (j17184 r d) 1420831 2783097 (by decide +kernel)
theorem j17186 (r : Rules) (d : Data r) : r.good 1427893 2841681 1420841 1427894 41864 :=
  r.join (g108544_108800_1_1 r d) (g108800_109056_1_1 r d) 1427893 2841681 (by decide +kernel)
theorem j17187 (r : Rules) (d : Data r) : r.good 1434997 2855793 1427897 1434998 41879 :=
  r.join (g109056_109312_1_1 r d) (g109312_109568_1_1 r d) 1434997 2855793 (by decide +kernel)
theorem j17188 (r : Rules) (d : Data r) : r.good 1434997 2841681 1420841 1434998 83743 :=
  r.join (j17186 r d) (j17187 r d) 1434997 2841681 (by decide +kernel)
theorem j17189 (r : Rules) (d : Data r) : r.good 1442209 2870001 1435001 1442210 41893 :=
  r.join (g109568_109824_1_1 r d) (g109824_110080_1_1 r d) 1442209 2870001 (by decide +kernel)
theorem j17190 (r : Rules) (d : Data r) : r.good 1449551 2884453 1442227 1449552 41908 :=
  r.join (g110080_110336_1_1 r d) (g110336_110592_1_1 r d) 1449551 2884453 (by decide +kernel)
theorem j17191 (r : Rules) (d : Data r) : r.good 1449551 2870001 1435001 1449552 83801 :=
  r.join (j17189 r d) (j17190 r d) 1449551 2870001 (by decide +kernel)
theorem j17192 (r : Rules) (d : Data r) : r.good 1449551 2841681 1420841 1449552 167544 :=
  r.join (j17188 r d) (j17191 r d) 1449551 2841681 (by decide +kernel)
theorem j17193 (r : Rules) (d : Data r) : r.good 1449551 2783097 1391549 1449552 334846 :=
  r.join (j17185 r d) (j17192 r d) 1449551 2783097 (by decide +kernel)
theorem j17194 (r : Rules) (d : Data r) : r.good 1456561 2899113 1449557 1456562 41923 :=
  r.join (g110592_110848_1_1 r d) (g110848_111104_1_1 r d) 1456561 2899113 (by decide +kernel)
theorem j17195 (r : Rules) (d : Data r) : r.good 1463897 2913205 1456603 1463898 41938 :=
  r.join (g111104_111360_1_1 r d) (g111360_111616_1_1 r d) 1463897 2913205 (by decide +kernel)
theorem j17196 (r : Rules) (d : Data r) : r.good 1463897 2899113 1449557 1463898 83861 :=
  r.join (j17194 r d) (j17195 r d) 1463897 2899113 (by decide +kernel)
theorem j17197 (r : Rules) (d : Data r) : r.good 1471343 2927797 1463899 1471344 41952 :=
  r.join (g111616_111872_1_1 r d) (g111872_112128_1_1 r d) 1471343 2927797 (by decide +kernel)
theorem j17198 (r : Rules) (d : Data r) : r.good 1478513 2942721 1471361 1478514 41967 :=
  r.join (g112128_112384_1_1 r d) (g112384_112640_1_1 r d) 1478513 2942721 (by decide +kernel)
theorem j17199 (r : Rules) (d : Data r) : r.good 1478513 2927797 1463899 1478514 83919 :=
  r.join (j17197 r d) (j17198 r d) 1478513 2927797 (by decide +kernel)
theorem j17200 (r : Rules) (d : Data r) : r.good 1478513 2899113 1449557 1478514 167780 :=
  r.join (j17196 r d) (j17199 r d) 1478513 2899113 (by decide +kernel)
theorem j17201 (r : Rules) (d : Data r) : r.good 1485739 2957097 1478549 1485740 41981 :=
  r.join (g112640_112896_1_1 r d) (g112896_113152_1_1 r d) 1485739 2957097 (by decide +kernel)
theorem j17202 (r : Rules) (d : Data r) : r.good 1492823 2971501 1485751 1492824 41996 :=
  r.join (g113152_113408_1_1 r d) (g113408_113664_1_1 r d) 1492823 2971501 (by decide +kernel)
theorem j17203 (r : Rules) (d : Data r) : r.good 1492823 2957097 1478549 1492824 83977 :=
  r.join (j17201 r d) (j17202 r d) 1492823 2957097 (by decide +kernel)
theorem j17204 (r : Rules) (d : Data r) : r.good 1500283 2985717 1492859 1500284 42010 :=
  r.join (g113664_113920_1_1 r d) (g113920_114176_1_1 r d) 1500283 2985717 (by decide +kernel)
theorem j17205 (r : Rules) (d : Data r) : r.good 1507111 3000585 1500293 1507112 42024 :=
  r.join (g114176_114432_1_1 r d) (g114432_114688_1_1 r d) 1507111 3000585 (by decide +kernel)
theorem j17206 (r : Rules) (d : Data r) : r.good 1507111 2985717 1492859 1507112 84034 :=
  r.join (j17204 r d) (j17205 r d) 1507111 2985717 (by decide +kernel)
theorem j17207 (r : Rules) (d : Data r) : r.good 1507111 2957097 1478549 1507112 168011 :=
  r.join (j17203 r d) (j17206 r d) 1507111 2957097 (by decide +kernel)
theorem j17208 (r : Rules) (d : Data r) : r.good 1507111 2899113 1449557 1507112 335791 :=
  r.join (j17200 r d) (j17207 r d) 1507111 2899113 (by decide +kernel)
theorem j17209 (r : Rules) (d : Data r) : r.good 1507111 2783097 1391549 1507112 670637 :=
  r.join (j17193 r d) (j17208 r d) 1507111 2783097 (by decide +kernel)
theorem j17210 (r : Rules) (d : Data r) : r.good 1507111 2551501 1275751 1507112 1337338 :=
  r.join (j17178 r d) (j17209 r d) 1507111 2551501 (by decide +kernel)
theorem j17211 (r : Rules) (d : Data r) : r.good 1514399 3014245 1507123 1514400 42038 :=
  r.join (g114688_114944_1_1 r d) (g114944_115200_1_1 r d) 1514399 3014245 (by decide +kernel)
theorem j17212 (r : Rules) (d : Data r) : r.good 1521853 3028813 1514407 1521854 42052 :=
  r.join (g115200_115456_1_1 r d) (g115456_115712_1_1 r d) 1521853 3028813 (by decide +kernel)
theorem j17213 (r : Rules) (d : Data r) : r.good 1521853 3014245 1507123 1521854 84090 :=
  r.join (j17211 r d) (j17212 r d) 1521853 3014245 (by decide +kernel)
theorem j17214 (r : Rules) (d : Data r) : r.good 1529267 3043717 1521859 1529268 42067 :=
  r.join (g115712_115968_1_1 r d) (g115968_116224_1_1 r d) 1529267 3043717 (by decide +kernel)
theorem j17215 (r : Rules) (d : Data r) : r.good 1536679 3058545 1529273 1536680 42081 :=
  r.join (g116224_116480_1_1 r d) (g116480_116736_1_1 r d) 1536679 3058545 (by decide +kernel)
theorem j17216 (r : Rules) (d : Data r) : r.good 1536679 3043717 1521859 1536680 84148 :=
  r.join (j17214 r d) (j17215 r d) 1536679 3043717 (by decide +kernel)
theorem j17217 (r : Rules) (d : Data r) : r.good 1536679 3014245 1507123 1536680 168238 :=
  r.join (j17213 r d) (j17216 r d) 1536679 3014245 (by decide +kernel)
theorem j17218 (r : Rules) (d : Data r) : r.good 1544167 3073365 1536683 1544168 42095 :=
  r.join (g116736_116992_1_1 r d) (g116992_117248_1_1 r d) 1544167 3073365 (by decide +kernel)
theorem j17219 (r : Rules) (d : Data r) : r.good 1551463 3088341 1544171 1551464 42109 :=
  r.join (g117248_117504_1_1 r d) (g117504_117760_1_1 r d) 1551463 3088341 (by decide +kernel)
theorem j17220 (r : Rules) (d : Data r) : r.good 1551463 3073365 1536683 1551464 84204 :=
  r.join (j17218 r d) (j17219 r d) 1551463 3073365 (by decide +kernel)
theorem j17221 (r : Rules) (d : Data r) : r.good 1558651 3102933 1551467 1558652 42123 :=
  r.join (g117760_118016_1_1 r d) (g118016_118272_1_1 r d) 1558651 3102933 (by decide +kernel)
theorem j17222 (r : Rules) (d : Data r) : r.good 1565929 3117345 1558673 1565930 42137 :=
  r.join (g118272_118528_1_1 r d) (g118528_118784_1_1 r d) 1565929 3117345 (by decide +kernel)
theorem j17223 (r : Rules) (d : Data r) : r.good 1565929 3102933 1551467 1565930 84260 :=
  r.join (j17221 r d) (j17222 r d) 1565929 3102933 (by decide +kernel)
theorem j17224 (r : Rules) (d : Data r) : r.good 1565929 3073365 1536683 1565930 168464 :=
  r.join (j17220 r d) (j17223 r d) 1565929 3073365 (by decide +kernel)
theorem j17225 (r : Rules) (d : Data r) : r.good 1565929 3014245 1507123 1565930 336702 :=
  r.join (j17217 r d) (j17224 r d) 1565929 3014245 (by decide +kernel)
theorem j17226 (r : Rules) (d : Data r) : r.good 1573301 3131865 1565933 1573302 42151 :=
  r.join (g118784_119040_1_1 r d) (g119040_119296_1_1 r d) 1573301 3131865 (by decide +kernel)
theorem j17227 (r : Rules) (d : Data r) : r.good 1580699 3146605 1573303 1580700 42165 :=
  r.join (g119296_119552_1_1 r d) (g119552_119808_1_1 r d) 1580699 3146605 (by decide +kernel)
theorem j17228 (r : Rules) (d : Data r) : r.good 1580699 3131865 1565933 1580700 84316 :=
  r.join (j17226 r d) (j17227 r d) 1580699 3131865 (by decide +kernel)
theorem j17229 (r : Rules) (d : Data r) : r.good 1588211 3161413 1580707 1588212 42179 :=
  r.join (g119808_120064_1_1 r d) (g120064_120320_1_1 r d) 1588211 3161413 (by decide +kernel)
theorem j17230 (r : Rules) (d : Data r) : r.good 1595611 3176461 1588231 1595612 42193 :=
  r.join (g120320_120576_1_1 r d) (g120576_120832_1_1 r d) 1595611 3176461 (by decide +kernel)
theorem j17231 (r : Rules) (d : Data r) : r.good 1595611 3161413 1580707 1595612 84372 :=
  r.join (j17229 r d) (j17230 r d) 1595611 3161413 (by decide +kernel)
theorem j17232 (r : Rules) (d : Data r) : r.good 1595611 3131865 1565933 1595612 168688 :=
  r.join (j17228 r d) (j17231 r d) 1595611 3131865 (by decide +kernel)
theorem j17233 (r : Rules) (d : Data r) : r.good 1602883 3191245 1595623 1602884 42206 :=
  r.join (g120832_121088_1_1 r d) (g121088_121344_1_1 r d) 1602883 3191245 (by decide +kernel)
theorem j17234 (r : Rules) (d : Data r) : r.good 1610149 3205797 1602899 1610150 42219 :=
  r.join (g121344_121600_1_1 r d) (g121600_121856_1_1 r d) 1610149 3205797 (by decide +kernel)
theorem j17235 (r : Rules) (d : Data r) : r.good 1610149 3191245 1595623 1610150 84425 :=
  r.join (j17233 r d) (j17234 r d) 1610149 3191245 (by decide +kernel)
theorem j17236 (r : Rules) (d : Data r) : r.good 1617647 3220305 1610153 1617648 42233 :=
  r.join (g121856_122112_1_1 r d) (g122112_122368_1_1 r d) 1617647 3220305 (by decide +kernel)
theorem j17237 (r : Rules) (d : Data r) : r.good 1624963 3235321 1617661 1624964 42247 :=
  r.join (g122368_122624_1_1 r d) (g122624_122880_1_1 r d) 1624963 3235321 (by decide +kernel)
theorem j17238 (r : Rules) (d : Data r) : r.good 1624963 3220305 1610153 1624964 84480 :=
  r.join (j17236 r d) (j17237 r d) 1624963 3220305 (by decide +kernel)
theorem j17239 (r : Rules) (d : Data r) : r.good 1624963 3191245 1595623 1624964 168905 :=
  r.join (j17235 r d) (j17238 r d) 1624963 3191245 (by decide +kernel)
theorem j17240 (r : Rules) (d : Data r) : r.good 1624963 3131865 1565933 1624964 337593 :=
  r.join (j17232 r d) (j17239 r d) 1624963 3131865 (by decide +kernel)
theorem j17241 (r : Rules) (d : Data r) : r.good 1624963 3014245 1507123 1624964 674295 :=
  r.join (j17225 r d) (j17240 r d) 1624963 3014245 (by decide +kernel)
theorem j17242 (r : Rules) (d : Data r) : r.good 1632047 3249933 1624967 1632048 42259 :=
  r.join (g122880_123136_1_1 r d) (g123136_123392_1_1 r d) 1632047 3249933 (by decide +kernel)
theorem j17243 (r : Rules) (d : Data r) : r.good 1639471 3264157 1632079 1639472 42273 :=
  r.join (g123392_123648_1_1 r d) (g123648_123904_1_1 r d) 1639471 3264157 (by decide +kernel)
theorem j17244 (r : Rules) (d : Data r) : r.good 1639471 3249933 1624967 1639472 84532 :=
  r.join (j17242 r d) (j17243 r d) 1639471 3249933 (by decide +kernel)
theorem j17245 (r : Rules) (d : Data r) : r.good 1646783 3278961 1639481 1646784 42286 :=
  r.join (g123904_124160_1_1 r d) (g124160_124416_1_1 r d) 1646783 3278961 (by decide +kernel)
theorem j17246 (r : Rules) (d : Data r) : r.good 1654127 3293593 1646797 1654128 42299 :=
  r.join (g124416_124672_1_1 r d) (g124672_124928_1_1 r d) 1654127 3293593 (by decide +kernel)
theorem j17247 (r : Rules) (d : Data r) : r.good 1654127 3278961 1639481 1654128 84585 :=
  r.join (j17245 r d) (j17246 r d) 1654127 3278961 (by decide +kernel)
theorem j17248 (r : Rules) (d : Data r) : r.good 1654127 3249933 1624967 1654128 169117 :=
  r.join (j17244 r d) (j17247 r d) 1654127 3249933 (by decide +kernel)
theorem j17249 (r : Rules) (d : Data r) : r.good 1661599 3308305 1654153 1661600 42312 :=
  r.join (g124928_125184_1_1 r d) (g125184_125440_1_1 r d) 1661599 3308305 (by decide +kernel)
theorem j17250 (r : Rules) (d : Data r) : r.good 1668683 3323245 1661623 1668684 42325 :=
  r.join (g125440_125696_1_1 r d) (g125696_125952_1_1 r d) 1668683 3323245 (by decide +kernel)
theorem j17251 (r : Rules) (d : Data r) : r.good 1668683 3308305 1654153 1668684 84637 :=
  r.join (j17249 r d) (j17250 r d) 1668683 3308305 (by decide +kernel)
theorem j17252 (r : Rules) (d : Data r) : r.good 1675963 3337441 1668721 1675964 42338 :=
  r.join (g125952_126208_1_1 r d) (g126208_126464_1_1 r d) 1675963 3337441 (by decide +kernel)
theorem j17253 (r : Rules) (d : Data r) : r.good 1683271 3351933 1675967 1683272 42351 :=
  r.join (g126464_126720_1_1 r d) (g126720_126976_1_1 r d) 1683271 3351933 (by decide +kernel)
theorem j17254 (r : Rules) (d : Data r) : r.good 1683271 3337441 1668721 1683272 84689 :=
  r.join (j17252 r d) (j17253 r d) 1683271 3337441 (by decide +kernel)
theorem j17255 (r : Rules) (d : Data r) : r.good 1683271 3308305 1654153 1683272 169326 :=
  r.join (j17251 r d) (j17254 r d) 1683271 3308305 (by decide +kernel)
theorem j17256 (r : Rules) (d : Data r) : r.good 1683271 3249933 1624967 1683272 338443 :=
  r.join (j17248 r d) (j17255 r d) 1683271 3249933 (by decide +kernel)
theorem j17257 (r : Rules) (d : Data r) : r.good 1690847 3366585 1683293 1690848 42364 :=
  r.join (g126976_127232_1_1 r d) (g127232_127488_1_1 r d) 1690847 3366585 (by decide +kernel)
theorem j17258 (r : Rules) (d : Data r) : r.good 1698089 3381697 1690849 1698090 42377 :=
  r.join (g127488_127744_1_1 r d) (g127744_128000_1_1 r d) 1698089 3381697 (by decide +kernel)
theorem j17259 (r : Rules) (d : Data r) : r.good 1698089 3366585 1683293 1698090 84741 :=
  r.join (j17257 r d) (j17258 r d) 1698089 3366585 (by decide +kernel)
theorem j17260 (r : Rules) (d : Data r) : r.good 1705331 3396201 1698101 1705332 42389 :=
  r.join (g128000_128256_1_1 r d) (g128256_128512_1_1 r d) 1705331 3396201 (by decide +kernel)
theorem j17261 (r : Rules) (d : Data r) : r.good 1712759 3410677 1705339 1712760 42403 :=
  r.join (g128512_128768_1_1 r d) (g128768_129024_1_1 r d) 1712759 3410677 (by decide +kernel)
theorem j17262 (r : Rules) (d : Data r) : r.good 1712759 3396201 1698101 1712760 84792 :=
  r.join (j17260 r d) (j17261 r d) 1712759 3396201 (by decide +kernel)
theorem j17263 (r : Rules) (d : Data r) : r.good 1712759 3366585 1683293 1712760 169533 :=
  r.join (j17259 r d) (j17262 r d) 1712759 3366585 (by decide +kernel)
theorem j17264 (r : Rules) (d : Data r) : r.good 1720181 3425521 1712761 1720182 42415 :=
  r.join (g129024_129280_1_1 r d) (g129280_129536_1_1 r d) 1720181 3425521 (by decide +kernel)
theorem j17265 (r : Rules) (d : Data r) : r.good 1727597 3440365 1720183 1727598 42428 :=
  r.join (g129536_129792_1_1 r d) (g129792_130048_1_1 r d) 1727597 3440365 (by decide +kernel)
theorem j17266 (r : Rules) (d : Data r) : r.good 1727597 3425521 1712761 1727598 84843 :=
  r.join (j17264 r d) (j17265 r d) 1727597 3425521 (by decide +kernel)
theorem j17267 (r : Rules) (d : Data r) : r.good 1735159 3455245 1727623 1735160 42441 :=
  r.join (g130048_130304_1_1 r d) (g130304_130560_1_1 r d) 1735159 3455245 (by decide +kernel)
theorem j17268 (r : Rules) (d : Data r) : r.good 1742539 3470365 1735183 1742540 42453 :=
  r.join (g130560_130816_1_1 r d) (g130816_131072_1_1 r d) 1742539 3470365 (by decide +kernel)
theorem j17269 (r : Rules) (d : Data r) : r.good 1742539 3455245 1727623 1742540 84894 :=
  r.join (j17267 r d) (j17268 r d) 1742539 3455245 (by decide +kernel)
theorem j17270 (r : Rules) (d : Data r) : r.good 1742539 3425521 1712761 1742540 169737 :=
  r.join (j17266 r d) (j17269 r d) 1742539 3425521 (by decide +kernel)
theorem j17271 (r : Rules) (d : Data r) : r.good 1742539 3366585 1683293 1742540 339270 :=
  r.join (j17263 r d) (j17270 r d) 1742539 3366585 (by decide +kernel)
theorem j17272 (r : Rules) (d : Data r) : r.good 1742539 3249933 1624967 1742540 677713 :=
  r.join (j17256 r d) (j17271 r d) 1742539 3249933 (by decide +kernel)
theorem j17273 (r : Rules) (d : Data r) : r.good 1742539 3014245 1507123 1742540 1352008 :=
  r.join (j17241 r d) (j17272 r d) 1742539 3014245 (by decide +kernel)
theorem j17274 (r : Rules) (d : Data r) : r.good 1742539 2551501 1275751 1742540 2689346 :=
  r.join (j17210 r d) (j17273 r d) 1742539 2551501 (by decide +kernel)
theorem j17275 (r : Rules) (d : Data r) : r.good 2250862 2315217 821651 1742540 5309035 :=
  r.join (j17147 r d) (j17274 r d) 2250862 2315217 (by decide +kernel)
theorem j17276 (r : Rules) (d : Data r) : r.good 2250862 2315217 35671 1742540 9839622 :=
  r.join (j17020 r d) (j17275 r d) 2250862 2315217 (by decide +kernel)
theorem j17277 (r : Rules) (d : Data r) : r.good 1749611 3485125 1742563 1749612 42465 :=
  r.join (g131072_131328_1_1 r d) (g131328_131584_1_1 r d) 1749611 3485125 (by decide +kernel)
theorem j17278 (r : Rules) (d : Data r) : r.good 1756943 3499233 1749617 1756944 42477 :=
  r.join (g131584_131840_1_1 r d) (g131840_132096_1_1 r d) 1756943 3499233 (by decide +kernel)
theorem j17279 (r : Rules) (d : Data r) : r.good 1756943 3485125 1742563 1756944 84942 :=
  r.join (j17277 r d) (j17278 r d) 1756943 3485125 (by decide +kernel)
theorem j17280 (r : Rules) (d : Data r) : r.good 1764743 3513913 1756957 1764744 42491 :=
  r.join (g132096_132352_1_1 r d) (g132352_132608_1_1 r d) 1764743 3513913 (by decide +kernel)
theorem j17281 (r : Rules) (d : Data r) : r.good 1772273 3529513 1764757 1772274 42503 :=
  r.join (g132608_132864_1_1 r d) (g132864_133120_1_1 r d) 1772273 3529513 (by decide +kernel)
theorem j17282 (r : Rules) (d : Data r) : r.good 1772273 3513913 1756957 1772274 84994 :=
  r.join (j17280 r d) (j17281 r d) 1772273 3513913 (by decide +kernel)
theorem j17283 (r : Rules) (d : Data r) : r.good 1772273 3485125 1742563 1772274 169936 :=
  r.join (j17279 r d) (j17282 r d) 1772273 3485125 (by decide +kernel)
theorem j17284 (r : Rules) (d : Data r) : r.good 1779403 3544581 1772291 1779404 42515 :=
  r.join (g133120_133376_1_1 r d) (g133376_133632_1_1 r d) 1779403 3544581 (by decide +kernel)
theorem j17285 (r : Rules) (d : Data r) : r.good 1786727 3558817 1779409 1786728 42527 :=
  r.join (g133632_133888_1_1 r d) (g133888_134144_1_1 r d) 1786727 3558817 (by decide +kernel)
theorem j17286 (r : Rules) (d : Data r) : r.good 1786727 3544581 1772291 1786728 85042 :=
  r.join (j17284 r d) (j17285 r d) 1786727 3544581 (by decide +kernel)
theorem j17287 (r : Rules) (d : Data r) : r.good 1794181 3573505 1786753 1794182 42539 :=
  r.join (g134144_134400_1_1 r d) (g134400_134656_1_1 r d) 1794181 3573505 (by decide +kernel)
theorem j17288 (r : Rules) (d : Data r) : r.good 1801363 3588405 1794203 1801364 42551 :=
  r.join (g134656_134912_1_1 r d) (g134912_135168_1_1 r d) 1801363 3588405 (by decide +kernel)
theorem j17289 (r : Rules) (d : Data r) : r.good 1801363 3573505 1786753 1801364 85090 :=
  r.join (j17287 r d) (j17288 r d) 1801363 3573505 (by decide +kernel)
theorem j17290 (r : Rules) (d : Data r) : r.good 1801363 3544581 1772291 1801364 170132 :=
  r.join (j17286 r d) (j17289 r d) 1801363 3544581 (by decide +kernel)
theorem j17291 (r : Rules) (d : Data r) : r.good 1801363 3485125 1742563 1801364 340068 :=
  r.join (j17283 r d) (j17290 r d) 1801363 3485125 (by decide +kernel)
theorem j17292 (r : Rules) (d : Data r) : r.good 1808767 3602805 1801403 1808768 42563 :=
  r.join (g135168_135424_1_1 r d) (g135424_135680_1_1 r d) 1808767 3602805 (by decide +kernel)
theorem j17293 (r : Rules) (d : Data r) : r.good 1816007 3617545 1808773 1816008 42575 :=
  r.join (g135680_135936_1_1 r d) (g135936_136192_1_1 r d) 1816007 3617545 (by decide +kernel)
theorem j17294 (r : Rules) (d : Data r) : r.good 1816007 3602805 1801403 1816008 85138 :=
  r.join (j17292 r d) (j17293 r d) 1816007 3602805 (by decide +kernel)
theorem j17295 (r : Rules) (d : Data r) : r.good 1823609 3632053 1816027 1823610 42589 :=
  r.join (g136192_136448_1_1 r d) (g136448_136704_1_1 r d) 1823609 3632053 (by decide +kernel)
theorem j17296 (r : Rules) (d : Data r) : r.good 1830637 3647233 1823617 1830638 42599 :=
  r.join (g136704_136960_1_1 r d) (g136960_137216_1_1 r d) 1830637 3647233 (by decide +kernel)
theorem j17297 (r : Rules) (d : Data r) : r.good 1830637 3632053 1816027 1830638 85188 :=
  r.join (j17295 r d) (j17296 r d) 1830637 3632053 (by decide +kernel)
theorem j17298 (r : Rules) (d : Data r) : r.good 1830637 3602805 1801403 1830638 170326 :=
  r.join (j17294 r d) (j17297 r d) 1830637 3602805 (by decide +kernel)
theorem j17299 (r : Rules) (d : Data r) : r.good 1838297 3661317 1830659 1838298 42611 :=
  r.join (g137216_137472_1_1 r d) (g137472_137728_1_1 r d) 1838297 3661317 (by decide +kernel)
theorem j17300 (r : Rules) (d : Data r) : r.good 1845637 3676597 1838299 1845638 42623 :=
  r.join (g137728_137984_1_1 r d) (g137984_138240_1_1 r d) 1845637 3676597 (by decide +kernel)
theorem j17301 (r : Rules) (d : Data r) : r.good 1845637 3661317 1830659 1845638 85234 :=
  r.join (j17299 r d) (j17300 r d) 1845637 3661317 (by decide +kernel)
theorem j17302 (r : Rules) (d : Data r) : r.good 1853081 3691425 1845713 1853082 42635 :=
  r.join (g138240_138496_1_1 r d) (g138496_138752_1_1 r d) 1853081 3691425 (by decide +kernel)
theorem j17303 (r : Rules) (d : Data r) : r.good 1860193 3706165 1853083 1860194 42647 :=
  r.join (g138752_139008_1_1 r d) (g139008_139264_1_1 r d) 1860193 3706165 (by decide +kernel)
theorem j17304 (r : Rules) (d : Data r) : r.good 1860193 3691425 1845713 1860194 85282 :=
  r.join (j17302 r d) (j17303 r d) 1860193 3691425 (by decide +kernel)
theorem j17305 (r : Rules) (d : Data r) : r.good 1860193 3661317 1830659 1860194 170516 :=
  r.join (j17301 r d) (j17304 r d) 1860193 3661317 (by decide +kernel)
theorem j17306 (r : Rules) (d : Data r) : r.good 1860193 3602805 1801403 1860194 340842 :=
  r.join (j17298 r d) (j17305 r d) 1860193 3602805 (by decide +kernel)
theorem j17307 (r : Rules) (d : Data r) : r.good 1860193 3485125 1742563 1860194 680910 :=
  r.join (j17291 r d) (j17306 r d) 1860193 3485125 (by decide +kernel)
theorem j17308 (r : Rules) (d : Data r) : r.good 1867343 3720393 1860197 1867344 42659 :=
  r.join (g139264_139520_1_1 r d) (g139520_139776_1_1 r d) 1867343 3720393 (by decide +kernel)
theorem j17309 (r : Rules) (d : Data r) : r.good 1874959 3734701 1867351 1874960 42671 :=
  r.join (g139776_140032_1_1 r d) (g140032_140288_1_1 r d) 1874959 3734701 (by decide +kernel)
theorem j17310 (r : Rules) (d : Data r) : r.good 1874959 3720393 1860197 1874960 85330 :=
  r.join (j17308 r d) (j17309 r d) 1874959 3720393 (by decide +kernel)
theorem j17311 (r : Rules) (d : Data r) : r.good 1882163 3749973 1874987 1882164 42681 :=
  r.join (g140288_140544_1_1 r d) (g140544_140800_1_1 r d) 1882163 3749973 (by decide +kernel)
theorem j17312 (r : Rules) (d : Data r) : r.good 1889539 3764337 1882169 1889540 42693 :=
  r.join (g140800_141056_1_1 r d) (g141056_141312_1_1 r d) 1889539 3764337 (by decide +kernel)
theorem j17313 (r : Rules) (d : Data r) : r.good 1889539 3749973 1874987 1889540 85374 :=
  r.join (j17311 r d) (j17312 r d) 1889539 3749973 (by decide +kernel)
theorem j17314 (r : Rules) (d : Data r) : r.good 1889539 3720393 1860197 1889540 170704 :=
  r.join (j17310 r d) (j17313 r d) 1889539 3720393 (by decide +kernel)
theorem j17315 (r : Rules) (d : Data r) : r.good 1896899 3779101 1889551 1896900 42705 :=
  r.join (g141312_141568_1_1 r d) (g141568_141824_1_1 r d) 1896899 3779101 (by decide +kernel)
theorem j17316 (r : Rules) (d : Data r) : r.good 1904543 3793801 1896901 1904544 42717 :=
  r.join (g141824_142080_1_1 r d) (g142080_142336_1_1 r d) 1904543 3793801 (by decide +kernel)
theorem j17317 (r : Rules) (d : Data r) : r.good 1904543 3779101 1889551 1904544 85422 :=
  r.join (j17315 r d) (j17316 r d) 1904543 3779101 (by decide +kernel)
theorem j17318 (r : Rules) (d : Data r) : r.good 1911881 3809097 1904549 1911882 42728 :=
  r.join (g142336_142592_1_1 r d) (g142592_142848_1_1 r d) 1911881 3809097 (by decide +kernel)
theorem j17319 (r : Rules) (d : Data r) : r.good 1919119 3823773 1911887 1919120 42739 :=
  r.join (g142848_143104_1_1 r d) (g143104_143360_1_1 r d) 1919119 3823773 (by decide +kernel)
theorem j17320 (r : Rules) (d : Data r) : r.good 1919119 3809097 1904549 1919120 85467 :=
  r.join (j17318 r d) (j17319 r d) 1919119 3809097 (by decide +kernel)
theorem j17321 (r : Rules) (d : Data r) : r.good 1919119 3779101 1889551 1919120 170889 :=
  r.join (j17317 r d) (j17320 r d) 1919119 3779101 (by decide +kernel)
theorem j17322 (r : Rules) (d : Data r) : r.good 1919119 3720393 1860197 1919120 341593 :=
  r.join (j17314 r d) (j17321 r d) 1919119 3720393 (by decide +kernel)
theorem j17323 (r : Rules) (d : Data r) : r.good 1926569 3838245 1919123 1926570 42751 :=
  r.join (g143360_143616_1_1 r d) (g143616_143872_1_1 r d) 1926569 3838245 (by decide +kernel)
theorem j17324 (r : Rules) (d : Data r) : r.good 1933891 3853141 1926571 1933892 42761 :=
  r.join (g143872_144128_1_1 r d) (g144128_144384_1_1 r d) 1933891 3853141 (by decide +kernel)
theorem j17325 (r : Rules) (d : Data r) : r.good 1933891 3838245 1919123 1933892 85512 :=
  r.join (j17323 r d) (j17324 r d) 1933891 3838245 (by decide +kernel)
theorem j17326 (r : Rules) (d : Data r) : r.good 1941259 3867825 1933913 1941260 42773 :=
  r.join (g144384_144640_1_1 r d) (g144640_144896_1_1 r d) 1941259 3867825 (by decide +kernel)
theorem j17327 (r : Rules) (d : Data r) : r.good 1948511 3882525 1941263 1948512 42785 :=
  r.join (g144896_145152_1_1 r d) (g145152_145408_1_1 r d) 1948511 3882525 (by decide +kernel)
theorem j17328 (r : Rules) (d : Data r) : r.good 1948511 3867825 1933913 1948512 85558 :=
  r.join (j17326 r d) (j17327 r d) 1948511 3867825 (by decide +kernel)
theorem j17329 (r : Rules) (d : Data r) : r.good 1948511 3838245 1919123 1948512 171070 :=
  r.join (j17325 r d) (j17328 r d) 1948511 3838245 (by decide +kernel)
theorem j17330 (r : Rules) (d : Data r) : r.good 1955977 3897033 1948517 1955978 42795 :=
  r.join (g145408_145664_1_1 r d) (g145664_145920_1_1 r d) 1955977 3897033 (by decide +kernel)
theorem j17331 (r : Rules) (d : Data r) : r.good 1963457 3911965 1955983 1963458 42807 :=
  r.join (g145920_146176_1_1 r d) (g146176_146432_1_1 r d) 1963457 3911965 (by decide +kernel)
theorem j17332 (r : Rules) (d : Data r) : r.good 1963457 3897033 1948517 1963458 85602 :=
  r.join (j17330 r d) (j17331 r d) 1963457 3897033 (by decide +kernel)
theorem j17333 (r : Rules) (d : Data r) : r.good 1971329 3926917 1963459 1971330 42819 :=
  r.join (g146432_146688_1_1 r d) (g146688_146944_1_1 r d) 1971329 3926917 (by decide +kernel)
theorem j17334 (r : Rules) (d : Data r) : r.good 1978997 3942697 1971349 1978998 42830 :=
  r.join (g146944_147200_1_1 r d) (g147200_147456_1_1 r d) 1978997 3942697 (by decide +kernel)
theorem j17335 (r : Rules) (d : Data r) : r.good 1978997 3926917 1963459 1978998 85649 :=
  r.join (j17333 r d) (j17334 r d) 1978997 3926917 (by decide +kernel)
theorem j17336 (r : Rules) (d : Data r) : r.good 1978997 3897033 1948517 1978998 171251 :=
  r.join (j17332 r d) (j17335 r d) 1978997 3897033 (by decide +kernel)
theorem j17337 (r : Rules) (d : Data r) : r.good 1978997 3838245 1919123 1978998 342321 :=
  r.join (j17329 r d) (j17336 r d) 1978997 3838245 (by decide +kernel)
theorem j17338 (r : Rules) (d : Data r) : r.good 1978997 3720393 1860197 1978998 683914 :=
  r.join (j17322 r d) (j17337 r d) 1978997 3720393 (by decide +kernel)
theorem j17339 (r : Rules) (d : Data r) : r.good 1978997 3485125 1742563 1978998 1364824 :=
  r.join (j17307 r d) (j17338 r d) 1978997 3485125 (by decide +kernel)
theorem j17340 (r : Rules) (d : Data r) : r.good 1986277 3958077 1979039 1986278 42841 :=
  r.join (g147456_147712_1_1 r d) (g147712_147968_1_1 r d) 1986277 3958077 (by decide +kernel)
theorem j17341 (r : Rules) (d : Data r) : r.good 1993633 3972577 1986289 1993634 42852 :=
  r.join (g147968_148224_1_1 r d) (g148224_148480_1_1 r d) 1993633 3972577 (by decide +kernel)
theorem j17342 (r : Rules) (d : Data r) : r.good 1993633 3958077 1979039 1993634 85693 :=
  r.join (j17340 r d) (j17341 r d) 1993633 3958077 (by decide +kernel)
theorem j17343 (r : Rules) (d : Data r) : r.good 2000863 3987273 1993637 2000864 42863 :=
  r.join (g148480_148736_1_1 r d) (g148736_148992_1_1 r d) 2000863 3987273 (by decide +kernel)
theorem j17344 (r : Rules) (d : Data r) : r.good 2008103 3987273 1993637 2008104 85736 :=
  r.join (j17343 r d) (j16640 r d) 2008103 3987273 (by decide +kernel)
theorem j17345 (r : Rules) (d : Data r) : r.good 2008103 3958077 1979039 2008104 171429 :=
  r.join (j17342 r d) (j17344 r d) 2008103 3958077 (by decide +kernel)
theorem j17346 (r : Rules) (d : Data r) : r.good 2037643 3958077 1979039 2037644 343032 :=
  r.join (j17345 r d) (j16661 r d) 2037643 3958077 (by decide +kernel)
theorem j17347 (r : Rules) (d : Data r) : r.good 2097679 3958077 1979039 2097680 686754 :=
  r.join (j17346 r d) (j16702 r d) 2097679 3958077 (by decide +kernel)
theorem j17348 (r : Rules) (d : Data r) : r.good 2217143 3958077 1979039 2217144 1376194 :=
  r.join (j17347 r d) (j16765 r d) 2217143 3958077 (by decide +kernel)
theorem j17349 (r : Rules) (d : Data r) : r.good 2217143 3485125 1742563 2217144 2741018 :=
  r.join (j17339 r d) (j17348 r d) 2217143 3485125 (by decide +kernel)
theorem j17350 (r : Rules) (d : Data r) : r.good 2224907 4434361 2217181 2224908 43177 :=
  r.join (g163840_164096_1_1 r d) (g164096_164352_1_1 r d) 2224907 4434361 (by decide +kernel)
theorem j17351 (r : Rules) (d : Data r) : r.good 2232199 4449861 2224931 2232200 43186 :=
  r.join (g164352_164608_1_1 r d) (g164608_164864_1_1 r d) 2232199 4449861 (by decide +kernel)
theorem j17352 (r : Rules) (d : Data r) : r.good 2232199 4434361 2217181 2232200 86363 :=
  r.join (j17350 r d) (j17351 r d) 2232199 4434361 (by decide +kernel)
theorem j17353 (r : Rules) (d : Data r) : r.good 2239651 4464405 2232203 2239652 43196 :=
  r.join (g164864_165120_1_1 r d) (g165120_165376_1_1 r d) 2239651 4464405 (by decide +kernel)
theorem j17354 (r : Rules) (d : Data r) : r.good 2247229 4479333 2239667 2247230 43206 :=
  r.join (g165376_165632_1_1 r d) (g165632_165888_1_1 r d) 2247229 4479333 (by decide +kernel)
theorem j17355 (r : Rules) (d : Data r) : r.good 2247229 4464405 2232203 2247230 86402 :=
  r.join (j17353 r d) (j17354 r d) 2247229 4464405 (by decide +kernel)
theorem j17356 (r : Rules) (d : Data r) : r.good 2247229 4434361 2217181 2247230 172765 :=
  r.join (j17352 r d) (j17355 r d) 2247229 4434361 (by decide +kernel)
theorem j17357 (r : Rules) (d : Data r) : r.good 2252753 4494513 2247257 2252754 30892 :=
  r.join (g165888_166144_1_1 r d) (g166144_166254_1_1 r d) 2252753 4494513 (by decide +kernel)
theorem j17358 (r : Rules) (d : Data r) : r.good 2252753 4434361 2217181 2252754 203657 :=
  r.join (j17356 r d) (j17357 r d) 2252753 4434361 (by decide +kernel)
theorem j17359 (r : Rules) (d : Data r) : r.good 2252753 3485125 1742563 2252754 2944675 :=
  r.join (j17349 r d) (j17358 r d) 2252753 3485125 (by decide +kernel)
theorem j17360 (r : Rules) (d : Data r) : r.good 2252753 2315217 35671 2252754 12784297 :=
  r.join (j17276 r d) (j17359 r d) 2252753 2315217 (by decide +kernel)
theorem block460 (r : Rules) (d : Data r) : r.cover 2252757 2315158 :=
  r.finish (j17360 r d) 2252757 2315158 68 (by decide +kernel)
theorem j17361 (r : Rules) (d : Data r) : r.good 84047 2377894 36583 84048 269124 :=
  r.join (g3877_4096_1_64 r d) (j13445 r d) 84047 2377894 (by decide +kernel)
theorem j17362 (r : Rules) (d : Data r) : r.good 180511 2377894 36583 180512 823921 :=
  r.join (j17361 r d) (j13477 r d) 180511 2377894 (by decide +kernel)
theorem j17363 (r : Rules) (d : Data r) : r.good 386117 2377894 36583 386118 2008288 :=
  r.join (j17362 r d) (j14370 r d) 386117 2377894 (by decide +kernel)
theorem j17364 (r : Rules) (d : Data r) : r.good 821647 2377894 36583 821648 4520392 :=
  r.join (j17363 r d) (j15368 r d) 821647 2377894 (by decide +kernel)
theorem j17365 (r : Rules) (d : Data r) : r.good 1742539 2377894 36583 1742540 9829427 :=
  r.join (j17364 r d) (j16473 r d) 1742539 2377894 (by decide +kernel)
theorem j17366 (r : Rules) (d : Data r) : r.good 2254801 4494513 2247257 2254802 43216 :=
  r.join (g165888_166144_1_1 r d) (g166144_166400_1_1 r d) 2254801 4494513 (by decide +kernel)
theorem j17367 (r : Rules) (d : Data r) : r.good 2261993 4509661 2254831 2261994 43226 :=
  r.join (g166400_166656_1_1 r d) (g166656_166912_1_1 r d) 2261993 4509661 (by decide +kernel)
theorem j17368 (r : Rules) (d : Data r) : r.good 2261993 4494513 2247257 2261994 86442 :=
  r.join (j17366 r d) (j17367 r d) 2261993 4494513 (by decide +kernel)
theorem j17369 (r : Rules) (d : Data r) : r.good 2269343 4524033 2262017 2269344 43236 :=
  r.join (g166912_167168_1_1 r d) (g167168_167424_1_1 r d) 2269343 4524033 (by decide +kernel)
theorem j17370 (r : Rules) (d : Data r) : r.good 2276537 4538697 2269349 2276538 43245 :=
  r.join (g167424_167680_1_1 r d) (g167680_167936_1_1 r d) 2276537 4538697 (by decide +kernel)
theorem j17371 (r : Rules) (d : Data r) : r.good 2276537 4524033 2262017 2276538 86481 :=
  r.join (j17369 r d) (j17370 r d) 2276537 4524033 (by decide +kernel)
theorem j17372 (r : Rules) (d : Data r) : r.good 2276537 4494513 2247257 2276538 172923 :=
  r.join (j17368 r d) (j17371 r d) 2276537 4494513 (by decide +kernel)
theorem j17373 (r : Rules) (d : Data r) : r.good 2276537 4434361 2217181 2276538 345688 :=
  r.join (j17356 r d) (j17372 r d) 2276537 4434361 (by decide +kernel)
theorem j17374 (r : Rules) (d : Data r) : r.good 2284487 4553101 2276551 2284488 43255 :=
  r.join (g167936_168192_1_1 r d) (g168192_168448_1_1 r d) 2284487 4553101 (by decide +kernel)
theorem j17375 (r : Rules) (d : Data r) : r.good 2291959 4568977 2284489 2291960 43265 :=
  r.join (g168448_168704_1_1 r d) (g168704_168960_1_1 r d) 2291959 4568977 (by decide +kernel)
theorem j17376 (r : Rules) (d : Data r) : r.good 2291959 4553101 2276551 2291960 86520 :=
  r.join (j17374 r d) (j17375 r d) 2291959 4553101 (by decide +kernel)
theorem j17377 (r : Rules) (d : Data r) : r.good 2299483 4583925 2291963 2299484 43274 :=
  r.join (g168960_169216_1_1 r d) (g169216_169472_1_1 r d) 2299483 4583925 (by decide +kernel)
theorem j17378 (r : Rules) (d : Data r) : r.good 2307073 4598977 2299489 2307074 43284 :=
  r.join (g169472_169728_1_1 r d) (g169728_169984_1_1 r d) 2307073 4598977 (by decide +kernel)
theorem j17379 (r : Rules) (d : Data r) : r.good 2307073 4583925 2291963 2307074 86558 :=
  r.join (j17377 r d) (j17378 r d) 2307073 4583925 (by decide +kernel)
theorem j17380 (r : Rules) (d : Data r) : r.good 2307073 4553101 2276551 2307074 173078 :=
  r.join (j17376 r d) (j17379 r d) 2307073 4553101 (by decide +kernel)
theorem j17381 (r : Rules) (d : Data r) : r.good 2314603 4614165 2307083 2314604 43294 :=
  r.join (g169984_170240_1_1 r d) (g170240_170496_1_1 r d) 2314603 4614165 (by decide +kernel)
theorem j17382 (r : Rules) (d : Data r) : r.good 2315149 4614165 2307083 2315150 47268 :=
  r.join (j17381 r d) (g170496_170543_1_1 r d) 2315149 4614165 (by decide +kernel)
theorem j17383 (r : Rules) (d : Data r) : r.good 2315149 4553101 2276551 2315150 220346 :=
  r.join (j17380 r d) (j17382 r d) 2315149 4553101 (by decide +kernel)
theorem j17384 (r : Rules) (d : Data r) : r.good 2315149 4434361 2217181 2315150 566034 :=
  r.join (j17373 r d) (j17383 r d) 2315149 4434361 (by decide +kernel)
theorem j17385 (r : Rules) (d : Data r) : r.good 2315149 4001805 1742563 2315150 3307052 :=
  r.join (j16767 r d) (j17384 r d) 2315149 4001805 (by decide +kernel)
theorem j17386 (r : Rules) (d : Data r) : r.good 2315149 2377894 36583 2315150 13136479 :=
  r.join (j17365 r d) (j17385 r d) 2315149 2377894 (by decide +kernel)
theorem block461 (r : Rules) (d : Data r) : r.cover 2315159 2377559 :=
  r.finish (j17386 r d) 2315159 2377559 68 (by decide +kernel)
theorem j17387 (r : Rules) (d : Data r) : r.good 84047 2440554 37547 84048 263478 :=
  r.join (g3973_4096_1_64 r d) (j13445 r d) 84047 2440554 (by decide +kernel)
theorem j17388 (r : Rules) (d : Data r) : r.good 180511 2440554 37547 180512 818275 :=
  r.join (j17387 r d) (j13477 r d) 180511 2440554 (by decide +kernel)
theorem j17389 (r : Rules) (d : Data r) : r.good 386117 2440554 37547 386118 2002642 :=
  r.join (j17388 r d) (j14370 r d) 386117 2440554 (by decide +kernel)
theorem j17390 (r : Rules) (d : Data r) : r.good 821647 2440554 37547 821648 4514746 :=
  r.join (j17389 r d) (j15368 r d) 821647 2440554 (by decide +kernel)
theorem j17391 (r : Rules) (d : Data r) : r.good 1742539 2440554 37547 1742540 9823781 :=
  r.join (j17390 r d) (j16473 r d) 1742539 2440554 (by decide +kernel)
theorem j17392 (r : Rules) (d : Data r) : r.good 2322259 4629237 2314619 2322260 43303 :=
  r.join (g170496_170752_1_1 r d) (g170752_171008_1_1 r d) 2322259 4629237 (by decide +kernel)
theorem j17393 (r : Rules) (d : Data r) : r.good 2322259 4614165 2307083 2322260 86597 :=
  r.join (j17381 r d) (j17392 r d) 2322259 4614165 (by decide +kernel)
theorem j17394 (r : Rules) (d : Data r) : r.good 2329801 4644537 2322269 2329802 43313 :=
  r.join (g171008_171264_1_1 r d) (g171264_171520_1_1 r d) 2329801 4644537 (by decide +kernel)
theorem j17395 (r : Rules) (d : Data r) : r.good 2337299 4659613 2329807 2337300 43322 :=
  r.join (g171520_171776_1_1 r d) (g171776_172032_1_1 r d) 2337299 4659613 (by decide +kernel)
theorem j17396 (r : Rules) (d : Data r) : r.good 2337299 4644537 2322269 2337300 86635 :=
  r.join (j17394 r d) (j17395 r d) 2337299 4644537 (by decide +kernel)
theorem j17397 (r : Rules) (d : Data r) : r.good 2337299 4614165 2307083 2337300 173232 :=
  r.join (j17393 r d) (j17396 r d) 2337299 4614165 (by decide +kernel)
theorem j17398 (r : Rules) (d : Data r) : r.good 2337299 4553101 2276551 2337300 346310 :=
  r.join (j17380 r d) (j17397 r d) 2337299 4553101 (by decide +kernel)
theorem j17399 (r : Rules) (d : Data r) : r.good 2337299 4434361 2217181 2337300 691998 :=
  r.join (j17373 r d) (j17398 r d) 2337299 4434361 (by decide +kernel)
theorem j17400 (r : Rules) (d : Data r) : r.good 2344939 4674621 2337311 2344940 43332 :=
  r.join (g172032_172288_1_1 r d) (g172288_172544_1_1 r d) 2344939 4674621 (by decide +kernel)
theorem j17401 (r : Rules) (d : Data r) : r.good 2352643 4689885 2344943 2352644 43342 :=
  r.join (g172544_172800_1_1 r d) (g172800_173056_1_1 r d) 2352643 4689885 (by decide +kernel)
theorem j17402 (r : Rules) (d : Data r) : r.good 2352643 4674621 2337311 2352644 86674 :=
  r.join (j17400 r d) (j17401 r d) 2352643 4674621 (by decide +kernel)
theorem j17403 (r : Rules) (d : Data r) : r.good 2360087 4705305 2352653 2360088 43352 :=
  r.join (g173056_173312_1_1 r d) (g173312_173568_1_1 r d) 2360087 4705305 (by decide +kernel)
theorem j17404 (r : Rules) (d : Data r) : r.good 2367509 4720177 2360089 2367510 43360 :=
  r.join (g173568_173824_1_1 r d) (g173824_174080_1_1 r d) 2367509 4720177 (by decide +kernel)
theorem j17405 (r : Rules) (d : Data r) : r.good 2367509 4705305 2352653 2367510 86712 :=
  r.join (j17403 r d) (j17404 r d) 2367509 4705305 (by decide +kernel)
theorem j17406 (r : Rules) (d : Data r) : r.good 2367509 4674621 2337311 2367510 173386 :=
  r.join (j17402 r d) (j17405 r d) 2367509 4674621 (by decide +kernel)
theorem j17407 (r : Rules) (d : Data r) : r.good 2375207 4735021 2367511 2375208 43370 :=
  r.join (g174080_174336_1_1 r d) (g174336_174592_1_1 r d) 2375207 4735021 (by decide +kernel)
theorem j17408 (r : Rules) (d : Data r) : r.good 2377559 4735021 2367511 2377560 57264 :=
  r.join (j17407 r d) (g174592_174756_1_1 r d) 2377559 4735021 (by decide +kernel)
theorem j17409 (r : Rules) (d : Data r) : r.good 2377559 4674621 2337311 2377560 230650 :=
  r.join (j17406 r d) (j17408 r d) 2377559 4674621 (by decide +kernel)
theorem j17410 (r : Rules) (d : Data r) : r.good 2377559 4434361 2217181 2377560 922648 :=
  r.join (j17399 r d) (j17409 r d) 2377559 4434361 (by decide +kernel)
theorem j17411 (r : Rules) (d : Data r) : r.good 2377559 4001805 1742563 2377560 3663666 :=
  r.join (j16767 r d) (j17410 r d) 2377559 4001805 (by decide +kernel)
theorem j17412 (r : Rules) (d : Data r) : r.good 2377559 2440554 37547 2377560 13487447 :=
  r.join (j17391 r d) (j17411 r d) 2377559 2440554 (by decide +kernel)
theorem block462 (r : Rules) (d : Data r) : r.cover 2377560 2439961 :=
  r.finish (j17412 r d) 2377560 2439961 68 (by decide +kernel)
theorem j17413 (r : Rules) (d : Data r) : r.good 84047 2502564 38501 84048 258549 :=
  r.join (g4057_4096_1_64 r d) (j13445 r d) 84047 2502564 (by decide +kernel)
theorem j17414 (r : Rules) (d : Data r) : r.good 180511 2502564 38501 180512 813346 :=
  r.join (j17413 r d) (j13477 r d) 180511 2502564 (by decide +kernel)
theorem j17415 (r : Rules) (d : Data r) : r.good 386117 2502564 38501 386118 1997713 :=
  r.join (j17414 r d) (j14370 r d) 386117 2502564 (by decide +kernel)
theorem j17416 (r : Rules) (d : Data r) : r.good 821647 2502564 38501 821648 4509817 :=
  r.join (j17415 r d) (j15368 r d) 821647 2502564 (by decide +kernel)
theorem j17417 (r : Rules) (d : Data r) : r.good 1742539 2502564 38501 1742540 9818852 :=
  r.join (j17416 r d) (j16473 r d) 1742539 2502564 (by decide +kernel)
theorem j17418 (r : Rules) (d : Data r) : r.good 2382557 4750441 2375221 2382558 43380 :=
  r.join (g174592_174848_1_1 r d) (g174848_175104_1_1 r d) 2382557 4750441 (by decide +kernel)
theorem j17419 (r : Rules) (d : Data r) : r.good 2382557 4735021 2367511 2382558 86750 :=
  r.join (j17407 r d) (j17418 r d) 2382557 4735021 (by decide +kernel)
theorem j17420 (r : Rules) (d : Data r) : r.good 2389951 4765117 2382559 2389952 43388 :=
  r.join (g175104_175360_1_1 r d) (g175360_175616_1_1 r d) 2389951 4765117 (by decide +kernel)
theorem j17421 (r : Rules) (d : Data r) : r.good 2397613 4779933 2389967 2397614 43398 :=
  r.join (g175616_175872_1_1 r d) (g175872_176128_1_1 r d) 2397613 4779933 (by decide +kernel)
theorem j17422 (r : Rules) (d : Data r) : r.good 2397613 4765117 2382559 2397614 86786 :=
  r.join (j17420 r d) (j17421 r d) 2397613 4765117 (by decide +kernel)
theorem j17423 (r : Rules) (d : Data r) : r.good 2397613 4735021 2367511 2397614 173536 :=
  r.join (j17419 r d) (j17422 r d) 2397613 4735021 (by decide +kernel)
theorem j17424 (r : Rules) (d : Data r) : r.good 2397613 4674621 2337311 2397614 346922 :=
  r.join (j17406 r d) (j17423 r d) 2397613 4674621 (by decide +kernel)
theorem j17425 (r : Rules) (d : Data r) : r.good 2405089 4795233 2397617 2405090 43407 :=
  r.join (g176128_176384_1_1 r d) (g176384_176640_1_1 r d) 2405089 4795233 (by decide +kernel)
theorem j17426 (r : Rules) (d : Data r) : r.good 2412833 4810185 2405093 2412834 43416 :=
  r.join (g176640_176896_1_1 r d) (g176896_177152_1_1 r d) 2412833 4810185 (by decide +kernel)
theorem j17427 (r : Rules) (d : Data r) : r.good 2412833 4795233 2397617 2412834 86823 :=
  r.join (j17425 r d) (j17426 r d) 2412833 4795233 (by decide +kernel)
theorem j17428 (r : Rules) (d : Data r) : r.good 2420213 4825693 2412847 2420214 43426 :=
  r.join (g177152_177408_1_1 r d) (g177408_177664_1_1 r d) 2420213 4825693 (by decide +kernel)
theorem j17429 (r : Rules) (d : Data r) : r.good 2427721 4840473 2420237 2427722 43435 :=
  r.join (g177664_177920_1_1 r d) (g177920_178176_1_1 r d) 2427721 4840473 (by decide +kernel)
theorem j17430 (r : Rules) (d : Data r) : r.good 2427721 4825693 2412847 2427722 86861 :=
  r.join (j17428 r d) (j17429 r d) 2427721 4825693 (by decide +kernel)
theorem j17431 (r : Rules) (d : Data r) : r.good 2427721 4795233 2397617 2427722 173684 :=
  r.join (j17427 r d) (j17430 r d) 2427721 4795233 (by decide +kernel)
theorem j17432 (r : Rules) (d : Data r) : r.good 2435341 4855453 2427727 2435342 43444 :=
  r.join (g178176_178432_1_1 r d) (g178432_178688_1_1 r d) 2435341 4855453 (by decide +kernel)
theorem j17433 (r : Rules) (d : Data r) : r.good 2439953 4870701 2435351 2439954 24696 :=
  r.join (g178688_178944_1_1 r d) (g178944_178979_1_1 r d) 2439953 4870701 (by decide +kernel)
theorem j17434 (r : Rules) (d : Data r) : r.good 2439953 4855453 2427727 2439954 68140 :=
  r.join (j17432 r d) (j17433 r d) 2439953 4855453 (by decide +kernel)
theorem j17435 (r : Rules) (d : Data r) : r.good 2439953 4795233 2397617 2439954 241824 :=
  r.join (j17431 r d) (j17434 r d) 2439953 4795233 (by decide +kernel)
theorem j17436 (r : Rules) (d : Data r) : r.good 2439953 4674621 2337311 2439954 588746 :=
  r.join (j17424 r d) (j17435 r d) 2439953 4674621 (by decide +kernel)
theorem j17437 (r : Rules) (d : Data r) : r.good 2439953 4434361 2217181 2439954 1280744 :=
  r.join (j17399 r d) (j17436 r d) 2439953 4434361 (by decide +kernel)
theorem j17438 (r : Rules) (d : Data r) : r.good 2439953 4001805 1742563 2439954 4021762 :=
  r.join (j16767 r d) (j17437 r d) 2439953 4001805 (by decide +kernel)
theorem j17439 (r : Rules) (d : Data r) : r.good 2439953 2502564 38501 2439954 13840614 :=
  r.join (j17417 r d) (j17438 r d) 2439953 2502564 (by decide +kernel)
theorem block463 (r : Rules) (d : Data r) : r.cover 2439962 2502362 :=
  r.finish (j17439 r d) 2439962 2502362 68 (by decide +kernel)
theorem j17440 (r : Rules) (d : Data r) : r.good 44273 2564964 39461 44274 27574 :=
  r.join (g4152_4352_1_64 r d) (g4352_4608_1_64 r d) 44273 2564964 (by decide +kernel)
theorem j17441 (r : Rules) (d : Data r) : r.good 49871 2564964 39461 49872 58682 :=
  r.join (j17440 r d) (j13432 r d) 49871 2564964 (by decide +kernel)
theorem j17442 (r : Rules) (d : Data r) : r.good 60961 2564964 39461 60962 122144 :=
  r.join (j17441 r d) (j13436 r d) 60961 2564964 (by decide +kernel)
theorem j17443 (r : Rules) (d : Data r) : r.good 84047 2564964 39461 84048 252815 :=
  r.join (j17442 r d) (j13444 r d) 84047 2564964 (by decide +kernel)
theorem j17444 (r : Rules) (d : Data r) : r.good 180511 2564964 39461 180512 807612 :=
  r.join (j17443 r d) (j13477 r d) 180511 2564964 (by decide +kernel)
theorem j17445 (r : Rules) (d : Data r) : r.good 386117 2564964 39461 386118 1991979 :=
  r.join (j17444 r d) (j14370 r d) 386117 2564964 (by decide +kernel)
theorem j17446 (r : Rules) (d : Data r) : r.good 821647 2564964 39461 821648 4504083 :=
  r.join (j17445 r d) (j15368 r d) 821647 2564964 (by decide +kernel)
theorem j17447 (r : Rules) (d : Data r) : r.good 1742539 2564964 39461 1742540 9813118 :=
  r.join (j17446 r d) (j16473 r d) 1742539 2564964 (by decide +kernel)
theorem j17448 (r : Rules) (d : Data r) : r.good 2443069 4870701 2435351 2443070 43454 :=
  r.join (g178688_178944_1_1 r d) (g178944_179200_1_1 r d) 2443069 4870701 (by decide +kernel)
theorem j17449 (r : Rules) (d : Data r) : r.good 2443069 4855453 2427727 2443070 86898 :=
  r.join (j17432 r d) (j17448 r d) 2443069 4855453 (by decide +kernel)
theorem j17450 (r : Rules) (d : Data r) : r.good 2450549 4886185 2443093 2450550 43462 :=
  r.join (g179200_179456_1_1 r d) (g179456_179712_1_1 r d) 2450549 4886185 (by decide +kernel)
theorem j17451 (r : Rules) (d : Data r) : r.good 2458031 4901101 2450551 2458032 43472 :=
  r.join (g179712_179968_1_1 r d) (g179968_180224_1_1 r d) 2458031 4901101 (by decide +kernel)
theorem j17452 (r : Rules) (d : Data r) : r.good 2458031 4886185 2443093 2458032 86934 :=
  r.join (j17450 r d) (j17451 r d) 2458031 4886185 (by decide +kernel)
theorem j17453 (r : Rules) (d : Data r) : r.good 2458031 4855453 2427727 2458032 173832 :=
  r.join (j17449 r d) (j17452 r d) 2458031 4855453 (by decide +kernel)
theorem j17454 (r : Rules) (d : Data r) : r.good 2458031 4795233 2397617 2458032 347516 :=
  r.join (j17431 r d) (j17453 r d) 2458031 4795233 (by decide +kernel)
theorem j17455 (r : Rules) (d : Data r) : r.good 2458031 4674621 2337311 2458032 694438 :=
  r.join (j17424 r d) (j17454 r d) 2458031 4674621 (by decide +kernel)
theorem j17456 (r : Rules) (d : Data r) : r.good 2458031 4434361 2217181 2458032 1386436 :=
  r.join (j17399 r d) (j17455 r d) 2458031 4434361 (by decide +kernel)
theorem j17457 (r : Rules) (d : Data r) : r.good 2465263 4916077 2458039 2465264 43480 :=
  r.join (g180224_180480_1_1 r d) (g180480_180736_1_1 r d) 2465263 4916077 (by decide +kernel)
theorem j17458 (r : Rules) (d : Data r) : r.good 2473039 4930557 2465279 2473040 43490 :=
  r.join (g180736_180992_1_1 r d) (g180992_181248_1_1 r d) 2473039 4930557 (by decide +kernel)
theorem j17459 (r : Rules) (d : Data r) : r.good 2473039 4916077 2458039 2473040 86970 :=
  r.join (j17457 r d) (j17458 r d) 2473039 4916077 (by decide +kernel)
theorem j17460 (r : Rules) (d : Data r) : r.good 2480719 4946097 2473049 2480720 43499 :=
  r.join (g181248_181504_1_1 r d) (g181504_181760_1_1 r d) 2480719 4946097 (by decide +kernel)
theorem j17461 (r : Rules) (d : Data r) : r.good 2488121 4961457 2480729 2488122 43508 :=
  r.join (g181760_182016_1_1 r d) (g182016_182272_1_1 r d) 2488121 4961457 (by decide +kernel)
theorem j17462 (r : Rules) (d : Data r) : r.good 2488121 4946097 2473049 2488122 87007 :=
  r.join (j17460 r d) (j17461 r d) 2488121 4946097 (by decide +kernel)
theorem j17463 (r : Rules) (d : Data r) : r.good 2488121 4916077 2458039 2488122 173977 :=
  r.join (j17459 r d) (j17462 r d) 2488121 4916077 (by decide +kernel)
theorem j17464 (r : Rules) (d : Data r) : r.good 2495861 4976281 2488141 2495862 43517 :=
  r.join (g182272_182528_1_1 r d) (g182528_182784_1_1 r d) 2495861 4976281 (by decide +kernel)
theorem j17465 (r : Rules) (d : Data r) : r.good 2502361 4991737 2495869 2502362 38170 :=
  r.join (g182784_183040_1_1 r d) (g183040_183233_1_1 r d) 2502361 4991737 (by decide +kernel)
theorem j17466 (r : Rules) (d : Data r) : r.good 2502361 4976281 2488141 2502362 81687 :=
  r.join (j17464 r d) (j17465 r d) 2502361 4976281 (by decide +kernel)
theorem j17467 (r : Rules) (d : Data r) : r.good 2502361 4916077 2458039 2502362 255664 :=
  r.join (j17463 r d) (j17466 r d) 2502361 4916077 (by decide +kernel)
theorem j17468 (r : Rules) (d : Data r) : r.good 2502361 4434361 2217181 2502362 1642100 :=
  r.join (j17456 r d) (j17467 r d) 2502361 4434361 (by decide +kernel)
theorem j17469 (r : Rules) (d : Data r) : r.good 2502361 4001805 1742563 2502362 4383118 :=
  r.join (j16767 r d) (j17468 r d) 2502361 4001805 (by decide +kernel)
theorem j17470 (r : Rules) (d : Data r) : r.good 2502361 2564964 39461 2502362 14196236 :=
  r.join (j17447 r d) (j17469 r d) 2502361 2564964 (by decide +kernel)
theorem block464 (r : Rules) (d : Data r) : r.cover 2502363 2564764 :=
  r.finish (j17470 r d) 2502363 2564764 68 (by decide +kernel)
theorem j17471 (r : Rules) (d : Data r) : r.good 44273 2627494 40423 44274 22622 :=
  r.join (g4235_4352_1_64 r d) (g4352_4608_1_64 r d) 44273 2627494 (by decide +kernel)
theorem j17472 (r : Rules) (d : Data r) : r.good 49871 2627494 40423 49872 53730 :=
  r.join (j17471 r d) (j13432 r d) 49871 2627494 (by decide +kernel)
theorem j17473 (r : Rules) (d : Data r) : r.good 60961 2627494 40423 60962 117192 :=
  r.join (j17472 r d) (j13436 r d) 60961 2627494 (by decide +kernel)
theorem j17474 (r : Rules) (d : Data r) : r.good 84047 2627494 40423 84048 247863 :=
  r.join (j17473 r d) (j13444 r d) 84047 2627494 (by decide +kernel)
theorem j17475 (r : Rules) (d : Data r) : r.good 180511 2627494 40423 180512 802660 :=
  r.join (j17474 r d) (j13477 r d) 180511 2627494 (by decide +kernel)
theorem j17476 (r : Rules) (d : Data r) : r.good 386117 2627494 40423 386118 1987027 :=
  r.join (j17475 r d) (j14370 r d) 386117 2627494 (by decide +kernel)
theorem j17477 (r : Rules) (d : Data r) : r.good 821647 2627494 40423 821648 4499131 :=
  r.join (j17476 r d) (j15368 r d) 821647 2627494 (by decide +kernel)
theorem j17478 (r : Rules) (d : Data r) : r.good 1742539 2627494 40423 1742540 9808166 :=
  r.join (j17477 r d) (j16473 r d) 1742539 2627494 (by decide +kernel)
theorem j17479 (r : Rules) (d : Data r) : r.good 2503327 4991737 2495869 2503328 43526 :=
  r.join (g182784_183040_1_1 r d) (g183040_183296_1_1 r d) 2503327 4991737 (by decide +kernel)
theorem j17480 (r : Rules) (d : Data r) : r.good 2503327 4976281 2488141 2503328 87043 :=
  r.join (j17464 r d) (j17479 r d) 2503327 4976281 (by decide +kernel)
theorem j17481 (r : Rules) (d : Data r) : r.good 2510891 5006677 2503339 2510892 43534 :=
  r.join (g183296_183552_1_1 r d) (g183552_183808_1_1 r d) 2510891 5006677 (by decide +kernel)
theorem j17482 (r : Rules) (d : Data r) : r.good 2518501 5021805 2510903 2518502 43544 :=
  r.join (g183808_184064_1_1 r d) (g184064_184320_1_1 r d) 2518501 5021805 (by decide +kernel)
theorem j17483 (r : Rules) (d : Data r) : r.good 2518501 5006677 2503339 2518502 87078 :=
  r.join (j17481 r d) (j17482 r d) 2518501 5006677 (by decide +kernel)
theorem j17484 (r : Rules) (d : Data r) : r.good 2518501 4976281 2488141 2518502 174121 :=
  r.join (j17480 r d) (j17483 r d) 2518501 4976281 (by decide +kernel)
theorem j17485 (r : Rules) (d : Data r) : r.good 2518501 4916077 2458039 2518502 348098 :=
  r.join (j17463 r d) (j17484 r d) 2518501 4916077 (by decide +kernel)
theorem j17486 (r : Rules) (d : Data r) : r.good 2525701 5037021 2518511 2525702 43552 :=
  r.join (g184320_184576_1_1 r d) (g184576_184832_1_1 r d) 2525701 5037021 (by decide +kernel)
theorem j17487 (r : Rules) (d : Data r) : r.good 2533211 5051421 2525711 2533212 43560 :=
  r.join (g184832_185088_1_1 r d) (g185088_185344_1_1 r d) 2533211 5051421 (by decide +kernel)
theorem j17488 (r : Rules) (d : Data r) : r.good 2533211 5037021 2518511 2533212 87112 :=
  r.join (j17486 r d) (j17487 r d) 2533211 5037021 (by decide +kernel)
theorem j17489 (r : Rules) (d : Data r) : r.good 2540981 5066433 2533217 2540982 43570 :=
  r.join (g185344_185600_1_1 r d) (g185600_185856_1_1 r d) 2540981 5066433 (by decide +kernel)
theorem j17490 (r : Rules) (d : Data r) : r.good 2548697 5081965 2540983 2548698 43578 :=
  r.join (g185856_186112_1_1 r d) (g186112_186368_1_1 r d) 2548697 5081965 (by decide +kernel)
theorem j17491 (r : Rules) (d : Data r) : r.good 2548697 5066433 2533217 2548698 87148 :=
  r.join (j17489 r d) (j17490 r d) 2548697 5066433 (by decide +kernel)
theorem j17492 (r : Rules) (d : Data r) : r.good 2548697 5037021 2518511 2548698 174260 :=
  r.join (j17488 r d) (j17491 r d) 2548697 5037021 (by decide +kernel)
theorem j17493 (r : Rules) (d : Data r) : r.good 2556121 5097405 2548703 2556122 43588 :=
  r.join (g186368_186624_1_1 r d) (g186624_186880_1_1 r d) 2556121 5097405 (by decide +kernel)
theorem j17494 (r : Rules) (d : Data r) : r.good 2563711 5112265 2556133 2563712 43596 :=
  r.join (g186880_187136_1_1 r d) (g187136_187392_1_1 r d) 2563711 5112265 (by decide +kernel)
theorem j17495 (r : Rules) (d : Data r) : r.good 2563711 5097405 2548703 2563712 87184 :=
  r.join (j17493 r d) (j17494 r d) 2563711 5097405 (by decide +kernel)
theorem j17496 (r : Rules) (d : Data r) : r.good 2564759 5097405 2548703 2564760 93571 :=
  r.join (j17495 r d) (g187392_187467_1_1 r d) 2564759 5097405 (by decide +kernel)
theorem j17497 (r : Rules) (d : Data r) : r.good 2564759 5037021 2518511 2564760 267831 :=
  r.join (j17492 r d) (j17496 r d) 2564759 5037021 (by decide +kernel)
theorem j17498 (r : Rules) (d : Data r) : r.good 2564759 4916077 2458039 2564760 615929 :=
  r.join (j17485 r d) (j17497 r d) 2564759 4916077 (by decide +kernel)
theorem j17499 (r : Rules) (d : Data r) : r.good 2564759 4434361 2217181 2564760 2002365 :=
  r.join (j17456 r d) (j17498 r d) 2564759 4434361 (by decide +kernel)
theorem j17500 (r : Rules) (d : Data r) : r.good 2564759 4001805 1742563 2564760 4743383 :=
  r.join (j16767 r d) (j17499 r d) 2564759 4001805 (by decide +kernel)
theorem j17501 (r : Rules) (d : Data r) : r.good 2564759 2627494 40423 2564760 14551549 :=
  r.join (j17478 r d) (j17500 r d) 2564759 2627494 (by decide +kernel)
theorem block465 (r : Rules) (d : Data r) : r.cover 2564765 2627165 :=
  r.finish (j17501 r d) 2564765 2627165 68 (by decide +kernel)
theorem j17502 (r : Rules) (d : Data r) : r.good 44273 2689764 41381 44274 17046 :=
  r.join (g4327_4352_1_64 r d) (g4352_4608_1_64 r d) 44273 2689764 (by decide +kernel)
theorem j17503 (r : Rules) (d : Data r) : r.good 49871 2689764 41381 49872 48154 :=
  r.join (j17502 r d) (j13432 r d) 49871 2689764 (by decide +kernel)
theorem j17504 (r : Rules) (d : Data r) : r.good 60961 2689764 41381 60962 111616 :=
  r.join (j17503 r d) (j13436 r d) 60961 2689764 (by decide +kernel)
theorem j17505 (r : Rules) (d : Data r) : r.good 84047 2689764 41381 84048 242287 :=
  r.join (j17504 r d) (j13444 r d) 84047 2689764 (by decide +kernel)
theorem j17506 (r : Rules) (d : Data r) : r.good 180511 2689764 41381 180512 797084 :=
  r.join (j17505 r d) (j13477 r d) 180511 2689764 (by decide +kernel)
theorem j17507 (r : Rules) (d : Data r) : r.good 386117 2689764 41381 386118 1981451 :=
  r.join (j17506 r d) (j14370 r d) 386117 2689764 (by decide +kernel)
theorem j17508 (r : Rules) (d : Data r) : r.good 821647 2689764 41381 821648 4493555 :=
  r.join (j17507 r d) (j15368 r d) 821647 2689764 (by decide +kernel)
theorem j17509 (r : Rules) (d : Data r) : r.good 1742539 2689764 41381 1742540 9802590 :=
  r.join (j17508 r d) (j16473 r d) 1742539 2689764 (by decide +kernel)
theorem j17510 (r : Rules) (d : Data r) : r.good 2571281 5127445 2563723 2571282 43605 :=
  r.join (g187392_187648_1_1 r d) (g187648_187904_1_1 r d) 2571281 5127445 (by decide +kernel)
theorem j17511 (r : Rules) (d : Data r) : r.good 2578519 5142573 2571287 2578520 43614 :=
  r.join (g187904_188160_1_1 r d) (g188160_188416_1_1 r d) 2578519 5142573 (by decide +kernel)
theorem j17512 (r : Rules) (d : Data r) : r.good 2578519 5127445 2563723 2578520 87219 :=
  r.join (j17510 r d) (j17511 r d) 2578519 5127445 (by decide +kernel)
theorem j17513 (r : Rules) (d : Data r) : r.good 2578519 5097405 2548703 2578520 174403 :=
  r.join (j17495 r d) (j17512 r d) 2578519 5097405 (by decide +kernel)
theorem j17514 (r : Rules) (d : Data r) : r.good 2578519 5037021 2518511 2578520 348663 :=
  r.join (j17492 r d) (j17513 r d) 2578519 5037021 (by decide +kernel)
theorem j17515 (r : Rules) (d : Data r) : r.good 2578519 4916077 2458039 2578520 696761 :=
  r.join (j17485 r d) (j17514 r d) 2578519 4916077 (by decide +kernel)
theorem j17516 (r : Rules) (d : Data r) : r.good 2585971 5157057 2578529 2585972 43622 :=
  r.join (g188416_188672_1_1 r d) (g188672_188928_1_1 r d) 2585971 5157057 (by decide +kernel)
theorem j17517 (r : Rules) (d : Data r) : r.good 2593681 5171961 2585981 2593682 43630 :=
  r.join (g188928_189184_1_1 r d) (g189184_189440_1_1 r d) 2593681 5171961 (by decide +kernel)
theorem j17518 (r : Rules) (d : Data r) : r.good 2593681 5157057 2578529 2593682 87252 :=
  r.join (j17516 r d) (j17517 r d) 2593681 5157057 (by decide +kernel)
theorem j17519 (r : Rules) (d : Data r) : r.good 2601167 5187381 2593691 2601168 43639 :=
  r.join (g189440_189696_1_1 r d) (g189696_189952_1_1 r d) 2601167 5187381 (by decide +kernel)
theorem j17520 (r : Rules) (d : Data r) : r.good 2608993 5202393 2601197 2608994 43648 :=
  r.join (g189952_190208_1_1 r d) (g190208_190464_1_1 r d) 2608993 5202393 (by decide +kernel)
theorem j17521 (r : Rules) (d : Data r) : r.good 2608993 5187381 2593691 2608994 87287 :=
  r.join (j17519 r d) (j17520 r d) 2608993 5187381 (by decide +kernel)
theorem j17522 (r : Rules) (d : Data r) : r.good 2608993 5157057 2578529 2608994 174539 :=
  r.join (j17518 r d) (j17521 r d) 2608993 5157057 (by decide +kernel)
theorem j17523 (r : Rules) (d : Data r) : r.good 2616347 5218041 2609021 2616348 43656 :=
  r.join (g190464_190720_1_1 r d) (g190720_190976_1_1 r d) 2616347 5218041 (by decide +kernel)
theorem j17524 (r : Rules) (d : Data r) : r.good 2624051 5232705 2616353 2624052 43665 :=
  r.join (g190976_191232_1_1 r d) (g191232_191488_1_1 r d) 2624051 5232705 (by decide +kernel)
theorem j17525 (r : Rules) (d : Data r) : r.good 2624051 5218041 2609021 2624052 87321 :=
  r.join (j17523 r d) (j17524 r d) 2624051 5218041 (by decide +kernel)
theorem j17526 (r : Rules) (d : Data r) : r.good 2627143 5218041 2609021 2627144 104721 :=
  r.join (j17525 r d) (g191488_191692_1_1 r d) 2627143 5218041 (by decide +kernel)
theorem j17527 (r : Rules) (d : Data r) : r.good 2627143 5157057 2578529 2627144 279260 :=
  r.join (j17522 r d) (j17526 r d) 2627143 5157057 (by decide +kernel)
theorem j17528 (r : Rules) (d : Data r) : r.good 2627143 4916077 2458039 2627144 976021 :=
  r.join (j17515 r d) (j17527 r d) 2627143 4916077 (by decide +kernel)
theorem j17529 (r : Rules) (d : Data r) : r.good 2627143 4434361 2217181 2627144 2362457 :=
  r.join (j17456 r d) (j17528 r d) 2627143 4434361 (by decide +kernel)
theorem j17530 (r : Rules) (d : Data r) : r.good 2627143 4001805 1742563 2627144 5103475 :=
  r.join (j16767 r d) (j17529 r d) 2627143 4001805 (by decide +kernel)
theorem j17531 (r : Rules) (d : Data r) : r.good 2627143 2689764 41381 2627144 14906065 :=
  r.join (j17509 r d) (j17530 r d) 2627143 2689764 (by decide +kernel)
theorem block466 (r : Rules) (d : Data r) : r.cover 2627166 2689567 :=
  r.finish (j17531 r d) 2627166 2689567 69 (by decide +kernel)
theorem j17532 (r : Rules) (d : Data r) : r.good 49871 2752684 42349 49872 42197 :=
  r.join (g4425_4608_1_64 r d) (j13432 r d) 49871 2752684 (by decide +kernel)
theorem j17533 (r : Rules) (d : Data r) : r.good 60961 2752684 42349 60962 105659 :=
  r.join (j17532 r d) (j13436 r d) 60961 2752684 (by decide +kernel)
end PiIntegral.Bulk

module

public import classify.finite.GeneratedJoin2

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j1761 (r : Rules) (d : Data r) : r.good 7028 7064 109 1622 8164 :=
  r.join (j1758 r d) (j1760 r d) 7028 7064 (by decide +kernel)
theorem j1762 (r : Rules) (d : Data r) : r.good 7028 7064 109 3674 19770 :=
  r.join (j1761 r d) (g256_512_1_4 r d) 7028 7064 (by decide +kernel)
theorem j1763 (r : Rules) (d : Data r) : r.good 7027 7353 3677 7028 19331 :=
  r.join (g512_768_1_1 r d) (g768_903_1_1 r d) 7027 7353 (by decide +kernel)
theorem j1764 (r : Rules) (d : Data r) : r.good 7028 7064 109 7028 39101 :=
  r.join (j1762 r d) (j1763 r d) 7028 7064 (by decide +kernel)
theorem block40 (r : Rules) (d : Data r) : r.cover 7032 7062 :=
  r.finish (j1764 r d) 7032 7062 43 (by decide +kernel)
theorem j1765 (r : Rules) (d : Data r) : r.good 7006 7111 113 128 54 :=
  r.join (g28_29_62_62 r d) (g29_30_55_55 r d) 7006 7111 (by decide +kernel)
theorem j1766 (r : Rules) (d : Data r) : r.good 7006 7111 113 132 82 :=
  r.join (j1765 r d) (g30_31_53_54 r d) 7006 7111 (by decide +kernel)
theorem j1767 (r : Rules) (d : Data r) : r.good 6946 7151 149 158 28 :=
  r.join (g33_35_46_47 r d) (g35_36_44_45 r d) 6946 7151 (by decide +kernel)
theorem j1768 (r : Rules) (d : Data r) : r.good 6950 7123 137 158 56 :=
  r.join (g31_33_50_51 r d) (j1767 r d) 6950 7123 (by decide +kernel)
theorem j1769 (r : Rules) (d : Data r) : r.good 7014 7092 163 180 88 :=
  r.join (g36_38_42_43 r d) (g38_40_39_40 r d) 7014 7092 (by decide +kernel)
theorem j1770 (r : Rules) (d : Data r) : r.good 7059 7239 181 194 89 :=
  r.join (g40_41_39_39 r d) (g41_43_36_37 r d) 7059 7239 (by decide +kernel)
theorem j1771 (r : Rules) (d : Data r) : r.good 7059 7092 163 194 177 :=
  r.join (j1769 r d) (j1770 r d) 7059 7092 (by decide +kernel)
theorem j1772 (r : Rules) (d : Data r) : r.good 7059 7092 137 194 233 :=
  r.join (j1768 r d) (j1771 r d) 7059 7092 (by decide +kernel)
theorem j1773 (r : Rules) (d : Data r) : r.good 6965 7173 197 212 91 :=
  r.join (g43_45_35_36 r d) (g45_46_33_33 r d) 6965 7173 (by decide +kernel)
theorem j1774 (r : Rules) (d : Data r) : r.good 6989 7169 239 258 31 :=
  r.join (g50_52_29_29 r d) (g52_54_27_28 r d) 6989 7169 (by decide +kernel)
theorem j1775 (r : Rules) (d : Data r) : r.good 6990 7135 223 258 156 :=
  r.join (g46_50_30_31 r d) (j1774 r d) 6990 7135 (by decide +kernel)
theorem j1776 (r : Rules) (d : Data r) : r.good 7061 7305 281 308 130 :=
  r.join (g58_60_24_25 r d) (g60_62_23_24 r d) 7061 7305 (by decide +kernel)
theorem j1777 (r : Rules) (d : Data r) : r.good 7061 7100 263 308 226 :=
  r.join (g54_58_25_26 r d) (j1776 r d) 7061 7100 (by decide +kernel)
theorem j1778 (r : Rules) (d : Data r) : r.good 7061 7100 223 308 382 :=
  r.join (j1775 r d) (j1777 r d) 7061 7100 (by decide +kernel)
theorem j1779 (r : Rules) (d : Data r) : r.good 7061 7100 197 308 473 :=
  r.join (j1773 r d) (j1778 r d) 7061 7100 (by decide +kernel)
theorem j1780 (r : Rules) (d : Data r) : r.good 7061 7092 137 308 706 :=
  r.join (j1772 r d) (j1779 r d) 7061 7092 (by decide +kernel)
theorem j1781 (r : Rules) (d : Data r) : r.good 7061 7092 113 308 788 :=
  r.join (j1766 r d) (j1780 r d) 7061 7092 (by decide +kernel)
theorem j1782 (r : Rules) (d : Data r) : r.good 6980 7152 311 350 200 :=
  r.join (g62_66_21_22 r d) (g66_69_20_21 r d) 6980 7152 (by decide +kernel)
theorem j1783 (r : Rules) (d : Data r) : r.good 6894 7390 373 402 171 :=
  r.join (g72_75_18_19 r d) (g75_78_17_18 r d) 6894 7390 (by decide +kernel)
theorem j1784 (r : Rules) (d : Data r) : r.good 6973 7390 353 402 272 :=
  r.join (g69_72_19_20 r d) (j1783 r d) 6973 7390 (by decide +kernel)
theorem j1785 (r : Rules) (d : Data r) : r.good 6980 7152 311 402 472 :=
  r.join (j1782 r d) (j1784 r d) 6980 7152 (by decide +kernel)
theorem j1786 (r : Rules) (d : Data r) : r.good 7005 7184 443 510 391 :=
  r.join (g84_90_15_16 r d) (g90_96_13_14 r d) 7005 7184 (by decide +kernel)
theorem j1787 (r : Rules) (d : Data r) : r.good 7024 7184 409 510 565 :=
  r.join (g78_84_16_17 r d) (j1786 r d) 7024 7184 (by decide +kernel)
theorem j1788 (r : Rules) (d : Data r) : r.good 7044 7115 521 702 1072 :=
  r.join (g96_106_12_13 r d) (g106_125_10_11 r d) 7044 7115 (by decide +kernel)
theorem j1789 (r : Rules) (d : Data r) : r.good 7044 7115 409 702 1637 :=
  r.join (j1787 r d) (j1788 r d) 7044 7115 (by decide +kernel)
theorem j1790 (r : Rules) (d : Data r) : r.good 7044 7115 311 702 2109 :=
  r.join (j1785 r d) (j1789 r d) 7044 7115 (by decide +kernel)
theorem j1791 (r : Rules) (d : Data r) : r.good 7061 7092 113 702 2897 :=
  r.join (j1781 r d) (j1790 r d) 7061 7092 (by decide +kernel)
theorem j1792 (r : Rules) (d : Data r) : r.good 7016 7689 769 978 1171 :=
  r.join (g134_150_8_9 r d) (g150_164_7_8 r d) 7016 7689 (by decide +kernel)
theorem j1793 (r : Rules) (d : Data r) : r.good 7016 7689 709 978 1513 :=
  r.join (g125_134_9_10 r d) (j1792 r d) 7016 7689 (by decide +kernel)
theorem j1794 (r : Rules) (d : Data r) : r.good 7045 7114 1129 1622 2879 :=
  r.join (g187_222_5_6 r d) (g222_256_4_4 r d) 7045 7114 (by decide +kernel)
theorem j1795 (r : Rules) (d : Data r) : r.good 7045 7114 983 1622 3802 :=
  r.join (g164_187_6_7 r d) (j1794 r d) 7045 7114 (by decide +kernel)
theorem j1796 (r : Rules) (d : Data r) : r.good 7045 7114 709 1622 5315 :=
  r.join (j1793 r d) (j1795 r d) 7045 7114 (by decide +kernel)
theorem j1797 (r : Rules) (d : Data r) : r.good 7061 7092 113 1622 8212 :=
  r.join (j1791 r d) (j1796 r d) 7061 7092 (by decide +kernel)
theorem j1798 (r : Rules) (d : Data r) : r.good 7061 7092 113 3674 19818 :=
  r.join (j1797 r d) (j1191 r d) 7061 7092 (by decide +kernel)
theorem j1799 (r : Rules) (d : Data r) : r.good 7057 7353 3677 7058 19484 :=
  r.join (g512_768_1_1 r d) (g768_906_1_1 r d) 7057 7353 (by decide +kernel)
theorem j1800 (r : Rules) (d : Data r) : r.good 7061 7092 113 7058 39302 :=
  r.join (j1798 r d) (j1799 r d) 7061 7092 (by decide +kernel)
theorem block41 (r : Rules) (d : Data r) : r.cover 7063 7092 :=
  r.finish (j1800 r d) 7063 7092 43 (by decide +kernel)
theorem j1801 (r : Rules) (d : Data r) : r.good 7006 7231 113 128 54 :=
  r.join (g28_29_62_63 r d) (g29_30_55_56 r d) 7006 7231 (by decide +kernel)
theorem j1802 (r : Rules) (d : Data r) : r.good 7074 7204 113 132 82 :=
  r.join (j1801 r d) (g30_31_54_54 r d) 7074 7204 (by decide +kernel)
theorem j1803 (r : Rules) (d : Data r) : r.good 7065 7151 149 158 28 :=
  r.join (g33_35_46_47 r d) (g35_36_45_45 r d) 7065 7151 (by decide +kernel)
theorem j1804 (r : Rules) (d : Data r) : r.good 7089 7123 137 158 56 :=
  r.join (g31_33_51_51 r d) (j1803 r d) 7089 7123 (by decide +kernel)
theorem j1805 (r : Rules) (d : Data r) : r.good 7093 7171 163 174 29 :=
  r.join (g36_38_42_43 r d) (g38_39_41_41 r d) 7093 7171 (by decide +kernel)
theorem j1806 (r : Rules) (d : Data r) : r.good 7059 7159 179 194 119 :=
  r.join (g39_41_39_39 r d) (g41_43_36_37 r d) 7059 7159 (by decide +kernel)
theorem j1807 (r : Rules) (d : Data r) : r.good 7093 7159 163 194 148 :=
  r.join (j1805 r d) (j1806 r d) 7093 7159 (by decide +kernel)
theorem j1808 (r : Rules) (d : Data r) : r.good 7093 7123 137 194 204 :=
  r.join (j1804 r d) (j1807 r d) 7093 7123 (by decide +kernel)
theorem j1809 (r : Rules) (d : Data r) : r.good 7075 7316 271 308 194 :=
  r.join (g56_60_25_26 r d) (g60_62_23_24 r d) 7075 7316 (by decide +kernel)
theorem j1810 (r : Rules) (d : Data r) : r.good 7075 7316 263 308 258 :=
  r.join (g54_56_26_27 r d) (j1809 r d) 7075 7316 (by decide +kernel)
theorem j1811 (r : Rules) (d : Data r) : r.good 7075 7135 223 308 414 :=
  r.join (j1775 r d) (j1810 r d) 7075 7135 (by decide +kernel)
theorem j1812 (r : Rules) (d : Data r) : r.good 7075 7135 197 308 505 :=
  r.join (j1773 r d) (j1811 r d) 7075 7135 (by decide +kernel)
theorem j1813 (r : Rules) (d : Data r) : r.good 7093 7123 137 308 709 :=
  r.join (j1808 r d) (j1812 r d) 7093 7123 (by decide +kernel)
theorem j1814 (r : Rules) (d : Data r) : r.good 7093 7123 113 308 791 :=
  r.join (j1802 r d) (j1813 r d) 7093 7123 (by decide +kernel)
theorem j1815 (r : Rules) (d : Data r) : r.good 7073 7708 593 702 708 :=
  r.join (g106_116_11_12 r d) (g116_125_10_11 r d) 7073 7708 (by decide +kernel)
theorem j1816 (r : Rules) (d : Data r) : r.good 7073 7293 521 702 1072 :=
  r.join (g96_106_12_13 r d) (j1815 r d) 7073 7293 (by decide +kernel)
theorem j1817 (r : Rules) (d : Data r) : r.good 7073 7184 409 702 1637 :=
  r.join (j1787 r d) (j1816 r d) 7073 7184 (by decide +kernel)
theorem j1818 (r : Rules) (d : Data r) : r.good 7073 7152 311 702 2109 :=
  r.join (j1785 r d) (j1817 r d) 7073 7152 (by decide +kernel)
theorem j1819 (r : Rules) (d : Data r) : r.good 7093 7123 113 702 2900 :=
  r.join (j1814 r d) (j1818 r d) 7093 7123 (by decide +kernel)
theorem j1820 (r : Rules) (d : Data r) : r.good 7045 7902 1129 1622 2879 :=
  r.join (g187_222_5_6 r d) (g222_256_4_5 r d) 7045 7902 (by decide +kernel)
theorem j1821 (r : Rules) (d : Data r) : r.good 7045 7863 983 1622 3802 :=
  r.join (g164_187_6_7 r d) (j1820 r d) 7045 7863 (by decide +kernel)
theorem j1822 (r : Rules) (d : Data r) : r.good 7045 7689 709 1622 5315 :=
  r.join (j1793 r d) (j1821 r d) 7045 7689 (by decide +kernel)
theorem j1823 (r : Rules) (d : Data r) : r.good 7093 7123 113 1622 8215 :=
  r.join (j1819 r d) (j1822 r d) 7093 7123 (by decide +kernel)
theorem j1824 (r : Rules) (d : Data r) : r.good 7093 7123 113 3674 19821 :=
  r.join (j1823 r d) (j1191 r d) 7093 7123 (by decide +kernel)
theorem j1825 (r : Rules) (d : Data r) : r.good 7079 7353 3677 7080 19587 :=
  r.join (g512_768_1_1 r d) (g768_908_1_1 r d) 7079 7353 (by decide +kernel)
theorem j1826 (r : Rules) (d : Data r) : r.good 7093 7123 113 7080 39408 :=
  r.join (j1824 r d) (j1825 r d) 7093 7123 (by decide +kernel)
theorem block42 (r : Rules) (d : Data r) : r.cover 7093 7123 :=
  r.finish (j1826 r d) 7093 7123 43 (by decide +kernel)
theorem j1827 (r : Rules) (d : Data r) : r.good 7119 7231 113 128 54 :=
  r.join (g28_29_63_63 r d) (g29_30_56_56 r d) 7119 7231 (by decide +kernel)
theorem j1828 (r : Rules) (d : Data r) : r.good 7119 7204 113 132 82 :=
  r.join (j1827 r d) (g30_31_54_54 r d) 7119 7204 (by decide +kernel)
theorem j1829 (r : Rules) (d : Data r) : r.good 7097 7260 137 152 56 :=
  r.join (g31_33_51_52 r d) (g33_35_47_48 r d) 7097 7260 (by decide +kernel)
theorem j1830 (r : Rules) (d : Data r) : r.good 7065 7171 157 168 29 :=
  r.join (g35_36_45_45 r d) (g36_38_42_43 r d) 7065 7171 (by decide +kernel)
theorem j1831 (r : Rules) (d : Data r) : r.good 7097 7171 137 168 85 :=
  r.join (j1829 r d) (j1830 r d) 7097 7171 (by decide +kernel)
theorem j1832 (r : Rules) (d : Data r) : r.good 6965 7257 191 200 121 :=
  r.join (g41_43_36_37 r d) (g43_45_35_36 r d) 6965 7257 (by decide +kernel)
theorem j1833 (r : Rules) (d : Data r) : r.good 7059 7159 179 200 180 :=
  r.join (g39_41_39_39 r d) (j1832 r d) 7059 7159 (by decide +kernel)
theorem j1834 (r : Rules) (d : Data r) : r.good 7093 7159 173 200 180 :=
  r.join (g38_39_41_41 r d) (j1833 r d) 7093 7159 (by decide +kernel)
theorem j1835 (r : Rules) (d : Data r) : r.good 7097 7159 137 200 265 :=
  r.join (j1831 r d) (j1834 r d) 7097 7159 (by decide +kernel)
theorem j1836 (r : Rules) (d : Data r) : r.good 7037 7173 211 228 92 :=
  r.join (g45_46_33_33 r d) (g46_48_31_32 r d) 7037 7173 (by decide +kernel)
theorem j1837 (r : Rules) (d : Data r) : r.good 6990 7169 229 242 93 :=
  r.join (g48_50_30_31 r d) (g50_52_29_29 r d) 6990 7169 (by decide +kernel)
theorem j1838 (r : Rules) (d : Data r) : r.good 6994 7278 251 270 64 :=
  r.join (g52_54_27_28 r d) (g54_56_26_27 r d) 6994 7278 (by decide +kernel)
theorem j1839 (r : Rules) (d : Data r) : r.good 6994 7169 229 270 157 :=
  r.join (j1837 r d) (j1838 r d) 6994 7169 (by decide +kernel)
theorem j1840 (r : Rules) (d : Data r) : r.good 7061 7324 293 314 98 :=
  r.join (g60_62_23_24 r d) (g62_64_22_23 r d) 7061 7324 (by decide +kernel)
theorem j1841 (r : Rules) (d : Data r) : r.good 7075 7316 271 314 227 :=
  r.join (g56_60_25_26 r d) (j1840 r d) 7075 7316 (by decide +kernel)
theorem j1842 (r : Rules) (d : Data r) : r.good 7075 7169 229 314 384 :=
  r.join (j1839 r d) (j1841 r d) 7075 7169 (by decide +kernel)
theorem j1843 (r : Rules) (d : Data r) : r.good 7075 7169 211 314 476 :=
  r.join (j1836 r d) (j1842 r d) 7075 7169 (by decide +kernel)
theorem j1844 (r : Rules) (d : Data r) : r.good 7097 7159 137 314 741 :=
  r.join (j1835 r d) (j1843 r d) 7097 7159 (by decide +kernel)
theorem j1845 (r : Rules) (d : Data r) : r.good 7119 7159 113 314 823 :=
  r.join (j1828 r d) (j1844 r d) 7119 7159 (by decide +kernel)
theorem j1846 (r : Rules) (d : Data r) : r.good 7087 7200 347 410 375 :=
  r.join (g67_73_19_20 r d) (g73_79_17_18 r d) 7087 7200 (by decide +kernel)
theorem j1847 (r : Rules) (d : Data r) : r.good 7087 7200 317 410 475 :=
  r.join (g64_67_21_22 r d) (j1846 r d) 7087 7200 (by decide +kernel)
theorem j1848 (r : Rules) (d : Data r) : r.good 7088 7183 419 480 422 :=
  r.join (g79_85_16_17 r d) (g85_91_14_15 r d) 7088 7183 (by decide +kernel)
theorem j1849 (r : Rules) (d : Data r) : r.good 7088 7183 317 480 897 :=
  r.join (j1847 r d) (j1848 r d) 7088 7183 (by decide +kernel)
theorem j1850 (r : Rules) (d : Data r) : r.good 7116 7187 523 710 1074 :=
  r.join (g97_107_12_13 r d) (g107_126_10_11 r d) 7116 7187 (by decide +kernel)
theorem j1851 (r : Rules) (d : Data r) : r.good 7116 7187 487 710 1289 :=
  r.join (g91_97_13_14 r d) (j1850 r d) 7116 7187 (by decide +kernel)
theorem j1852 (r : Rules) (d : Data r) : r.good 7116 7183 317 710 2186 :=
  r.join (j1849 r d) (j1851 r d) 7116 7183 (by decide +kernel)
theorem j1853 (r : Rules) (d : Data r) : r.good 7119 7159 113 710 3009 :=
  r.join (j1845 r d) (j1852 r d) 7119 7159 (by decide +kernel)
theorem j1854 (r : Rules) (d : Data r) : r.good 6905 7720 1103 1622 3041 :=
  r.join (g183_220_5_6 r d) (g220_256_4_5 r d) 6905 7720 (by decide +kernel)
theorem j1855 (r : Rules) (d : Data r) : r.good 6905 7527 941 1622 4040 :=
  r.join (g158_183_6_7 r d) (j1854 r d) 6905 7527 (by decide +kernel)
theorem j1856 (r : Rules) (d : Data r) : r.good 6905 7189 719 1622 5279 :=
  r.join (j1214 r d) (j1855 r d) 6905 7189 (by decide +kernel)
theorem j1857 (r : Rules) (d : Data r) : r.good 7119 7159 113 1622 8288 :=
  r.join (j1853 r d) (j1856 r d) 7119 7159 (by decide +kernel)
theorem j1858 (r : Rules) (d : Data r) : r.good 7119 7159 113 3674 19894 :=
  r.join (j1857 r d) (j1191 r d) 7119 7159 (by decide +kernel)
theorem j1859 (r : Rules) (d : Data r) : r.good 7121 7353 3677 7122 19740 :=
  r.join (g512_768_1_1 r d) (g768_911_1_1 r d) 7121 7353 (by decide +kernel)
theorem j1860 (r : Rules) (d : Data r) : r.good 7121 7159 113 7122 39634 :=
  r.join (j1858 r d) (j1859 r d) 7121 7159 (by decide +kernel)
theorem block43 (r : Rules) (d : Data r) : r.cover 7124 7153 :=
  r.finish (j1860 r d) 7124 7153 43 (by decide +kernel)
theorem j1861 (r : Rules) (d : Data r) : r.good 7065 7221 157 164 0 :=
  r.join (g35_36_45_45 r d) (g36_37_43_44 r d) 7065 7221 (by decide +kernel)
theorem j1862 (r : Rules) (d : Data r) : r.good 7097 7221 137 164 56 :=
  r.join (j1829 r d) (j1861 r d) 7097 7221 (by decide +kernel)
theorem j1863 (r : Rules) (d : Data r) : r.good 7093 7265 167 174 29 :=
  r.join (g37_38_42_43 r d) (g38_39_41_41 r d) 7093 7265 (by decide +kernel)
theorem j1864 (r : Rules) (d : Data r) : r.good 7141 7257 191 200 121 :=
  r.join (g41_43_37_37 r d) (g43_45_35_36 r d) 7141 7257 (by decide +kernel)
theorem j1865 (r : Rules) (d : Data r) : r.good 7141 7257 179 200 180 :=
  r.join (g39_41_39_40 r d) (j1864 r d) 7141 7257 (by decide +kernel)
theorem j1866 (r : Rules) (d : Data r) : r.good 7141 7257 167 200 209 :=
  r.join (j1863 r d) (j1865 r d) 7141 7257 (by decide +kernel)
theorem j1867 (r : Rules) (d : Data r) : r.good 7141 7221 137 200 265 :=
  r.join (j1862 r d) (j1866 r d) 7141 7221 (by decide +kernel)
theorem j1868 (r : Rules) (d : Data r) : r.good 7037 7358 211 228 92 :=
  r.join (g45_46_33_34 r d) (g46_48_31_32 r d) 7037 7358 (by decide +kernel)
theorem j1869 (r : Rules) (d : Data r) : r.good 6990 7327 229 242 93 :=
  r.join (g48_50_30_31 r d) (g50_52_29_30 r d) 6990 7327 (by decide +kernel)
theorem j1870 (r : Rules) (d : Data r) : r.good 6994 7278 229 270 157 :=
  r.join (j1869 r d) (j1838 r d) 6994 7278 (by decide +kernel)
theorem j1871 (r : Rules) (d : Data r) : r.good 7075 7278 229 314 384 :=
  r.join (j1870 r d) (j1841 r d) 7075 7278 (by decide +kernel)
theorem j1872 (r : Rules) (d : Data r) : r.good 7075 7278 211 314 476 :=
  r.join (j1868 r d) (j1871 r d) 7075 7278 (by decide +kernel)
theorem j1873 (r : Rules) (d : Data r) : r.good 7141 7221 137 314 741 :=
  r.join (j1867 r d) (j1872 r d) 7141 7221 (by decide +kernel)
theorem j1874 (r : Rules) (d : Data r) : r.good 7141 7204 113 314 823 :=
  r.join (j1828 r d) (j1873 r d) 7141 7204 (by decide +kernel)
theorem j1875 (r : Rules) (d : Data r) : r.good 6986 7407 449 500 318 :=
  r.join (g85_88_15_16 r d) (g88_94_14_15 r d) 6986 7407 (by decide +kernel)
theorem j1876 (r : Rules) (d : Data r) : r.good 7088 7407 419 500 528 :=
  r.join (g79_85_16_17 r d) (j1875 r d) 7088 7407 (by decide +kernel)
theorem j1877 (r : Rules) (d : Data r) : r.good 7088 7200 317 500 1003 :=
  r.join (j1847 r d) (j1876 r d) 7088 7200 (by decide +kernel)
theorem j1878 (r : Rules) (d : Data r) : r.good 6677 7240 557 662 739 :=
  r.join (g100_110_11_12 r d) (g110_120_10_11 r d) 6677 7240 (by decide +kernel)
theorem j1879 (r : Rules) (d : Data r) : r.good 7111 7240 503 662 955 :=
  r.join (g94_100_13_14 r d) (j1878 r d) 7111 7240 (by decide +kernel)
theorem j1880 (r : Rules) (d : Data r) : r.good 7111 7200 317 662 1958 :=
  r.join (j1877 r d) (j1879 r d) 7111 7200 (by decide +kernel)
theorem j1881 (r : Rules) (d : Data r) : r.good 7141 7200 113 662 2781 :=
  r.join (j1874 r d) (j1880 r d) 7141 7200 (by decide +kernel)
theorem j1882 (r : Rules) (d : Data r) : r.good 7064 7969 797 984 1096 :=
  r.join (g137_152_8_9 r d) (g152_165_7_8 r d) 7064 7969 (by decide +kernel)
theorem j1883 (r : Rules) (d : Data r) : r.good 7083 7402 673 984 1742 :=
  r.join (g120_137_9_10 r d) (j1882 r d) 7083 7402 (by decide +kernel)
theorem j1884 (r : Rules) (d : Data r) : r.good 7045 8056 1151 1622 2838 :=
  r.join (g188_222_5_6 r d) (g222_256_4_5 r d) 7045 8056 (by decide +kernel)
theorem j1885 (r : Rules) (d : Data r) : r.good 7045 7927 991 1622 3762 :=
  r.join (g165_188_6_7 r d) (j1884 r d) 7045 7927 (by decide +kernel)
theorem j1886 (r : Rules) (d : Data r) : r.good 7083 7402 673 1622 5504 :=
  r.join (j1883 r d) (j1885 r d) 7083 7402 (by decide +kernel)
theorem j1887 (r : Rules) (d : Data r) : r.good 7141 7200 113 1622 8285 :=
  r.join (j1881 r d) (j1886 r d) 7141 7200 (by decide +kernel)
theorem j1888 (r : Rules) (d : Data r) : r.good 7141 7200 113 3674 19891 :=
  r.join (j1887 r d) (j1191 r d) 7141 7200 (by decide +kernel)
theorem j1889 (r : Rules) (d : Data r) : r.good 7151 7353 3677 7152 19894 :=
  r.join (g512_768_1_1 r d) (g768_914_1_1 r d) 7151 7353 (by decide +kernel)
theorem j1890 (r : Rules) (d : Data r) : r.good 7151 7200 113 7152 39785 :=
  r.join (j1888 r d) (j1889 r d) 7151 7200 (by decide +kernel)
theorem block44 (r : Rules) (d : Data r) : r.cover 7154 7184 :=
  r.finish (j1890 r d) 7154 7184 43 (by decide +kernel)
theorem j1891 (r : Rules) (d : Data r) : r.good 7181 7221 157 168 29 :=
  r.join (g35_37_44_45 r d) (g37_38_43_43 r d) 7181 7221 (by decide +kernel)
theorem j1892 (r : Rules) (d : Data r) : r.good 7181 7221 137 168 85 :=
  r.join (j1829 r d) (j1891 r d) 7181 7221 (by decide +kernel)
theorem j1893 (r : Rules) (d : Data r) : r.good 7174 7257 191 212 151 :=
  r.join (g41_45_36_37 r d) (g45_46_34_34 r d) 7174 7257 (by decide +kernel)
theorem j1894 (r : Rules) (d : Data r) : r.good 7174 7239 181 212 180 :=
  r.join (g40_41_39_39 r d) (j1893 r d) 7174 7239 (by decide +kernel)
theorem j1895 (r : Rules) (d : Data r) : r.good 7174 7239 173 212 209 :=
  r.join (g38_40_40_41 r d) (j1894 r d) 7174 7239 (by decide +kernel)
theorem j1896 (r : Rules) (d : Data r) : r.good 7181 7221 137 212 294 :=
  r.join (j1892 r d) (j1895 r d) 7181 7221 (by decide +kernel)
theorem j1897 (r : Rules) (d : Data r) : r.good 7075 7278 223 314 446 :=
  r.join (g46_48_31_32 r d) (j1871 r d) 7075 7278 (by decide +kernel)
theorem j1898 (r : Rules) (d : Data r) : r.good 7181 7221 137 314 740 :=
  r.join (j1896 r d) (j1897 r d) 7181 7221 (by decide +kernel)
theorem j1899 (r : Rules) (d : Data r) : r.good 7181 7204 113 314 822 :=
  r.join (j1828 r d) (j1898 r d) 7181 7204 (by decide +kernel)
theorem j1900 (r : Rules) (d : Data r) : r.good 7185 7541 419 480 422 :=
  r.join (g79_85_16_17 r d) (g85_91_15_16 r d) 7185 7541 (by decide +kernel)
theorem j1901 (r : Rules) (d : Data r) : r.good 7185 7200 317 480 897 :=
  r.join (j1847 r d) (j1900 r d) 7185 7200 (by decide +kernel)
theorem j1902 (r : Rules) (d : Data r) : r.good 7116 7304 487 594 580 :=
  r.join (g91_97_13_14 r d) (g97_107_12_13 r d) 7116 7304 (by decide +kernel)
theorem j1903 (r : Rules) (d : Data r) : r.good 7117 7786 599 710 709 :=
  r.join (g107_117_11_12 r d) (g117_126_10_11 r d) 7117 7786 (by decide +kernel)
theorem j1904 (r : Rules) (d : Data r) : r.good 7117 7304 487 710 1289 :=
  r.join (j1902 r d) (j1903 r d) 7117 7304 (by decide +kernel)
theorem j1905 (r : Rules) (d : Data r) : r.good 7185 7200 317 710 2186 :=
  r.join (j1901 r d) (j1904 r d) 7185 7200 (by decide +kernel)
theorem j1906 (r : Rules) (d : Data r) : r.good 7185 7200 113 710 3008 :=
  r.join (j1899 r d) (j1905 r d) 7185 7200 (by decide +kernel)
theorem j1907 (r : Rules) (d : Data r) : r.good 7048 7729 773 984 1172 :=
  r.join (g135_151_8_9 r d) (g151_165_7_8 r d) 7048 7729 (by decide +kernel)
theorem j1908 (r : Rules) (d : Data r) : r.good 7048 7729 719 984 1515 :=
  r.join (g126_135_9_10 r d) (j1907 r d) 7048 7729 (by decide +kernel)
theorem j1909 (r : Rules) (d : Data r) : r.good 7048 7729 719 1622 5277 :=
  r.join (j1908 r d) (j1885 r d) 7048 7729 (by decide +kernel)
theorem j1910 (r : Rules) (d : Data r) : r.good 7185 7200 113 1622 8285 :=
  r.join (j1906 r d) (j1909 r d) 7185 7200 (by decide +kernel)
theorem j1911 (r : Rules) (d : Data r) : r.good 7185 7200 113 3674 19891 :=
  r.join (j1910 r d) (j1191 r d) 7185 7200 (by decide +kernel)
theorem j1912 (r : Rules) (d : Data r) : r.good 7177 7353 3677 7178 19996 :=
  r.join (g512_768_1_1 r d) (g768_916_1_1 r d) 7177 7353 (by decide +kernel)
theorem j1913 (r : Rules) (d : Data r) : r.good 7185 7200 113 7178 39887 :=
  r.join (j1911 r d) (j1912 r d) 7185 7200 (by decide +kernel)
theorem block45 (r : Rules) (d : Data r) : r.cover 7185 7199 :=
  r.finish (j1913 r d) 7185 7199 43 (by decide +kernel)
theorem j1914 (r : Rules) (d : Data r) : r.good 7119 7231 113 132 82 :=
  r.join (j1827 r d) (g30_31_54_55 r d) 7119 7231 (by decide +kernel)
theorem j1915 (r : Rules) (d : Data r) : r.good 7172 7221 149 164 28 :=
  r.join (g33_35_47_48 r d) (g35_37_44_45 r d) 7172 7221 (by decide +kernel)
theorem j1916 (r : Rules) (d : Data r) : r.good 7172 7221 137 164 56 :=
  r.join (g31_33_51_52 r d) (j1915 r d) 7172 7221 (by decide +kernel)
theorem j1917 (r : Rules) (d : Data r) : r.good 7181 7265 167 180 58 :=
  r.join (g37_38_43_43 r d) (g38_40_40_41 r d) 7181 7265 (by decide +kernel)
theorem j1918 (r : Rules) (d : Data r) : r.good 7164 7239 181 200 150 :=
  r.join (g40_41_39_39 r d) (g41_45_36_37 r d) 7164 7239 (by decide +kernel)
theorem j1919 (r : Rules) (d : Data r) : r.good 7181 7239 167 200 208 :=
  r.join (j1917 r d) (j1918 r d) 7181 7239 (by decide +kernel)
theorem j1920 (r : Rules) (d : Data r) : r.good 7181 7221 137 200 264 :=
  r.join (j1916 r d) (j1919 r d) 7181 7221 (by decide +kernel)
theorem j1921 (r : Rules) (d : Data r) : r.good 7174 7358 211 228 92 :=
  r.join (g45_46_34_34 r d) (g46_48_31_32 r d) 7174 7358 (by decide +kernel)
theorem j1922 (r : Rules) (d : Data r) : r.good 7196 7278 251 270 96 :=
  r.join (g52_54_28_28 r d) (g54_56_26_27 r d) 7196 7278 (by decide +kernel)
theorem j1923 (r : Rules) (d : Data r) : r.good 7196 7278 229 270 189 :=
  r.join (j1869 r d) (j1922 r d) 7196 7278 (by decide +kernel)
theorem j1924 (r : Rules) (d : Data r) : r.good 7199 7316 271 314 261 :=
  r.join (g56_60_25_26 r d) (g60_64_23_24 r d) 7199 7316 (by decide +kernel)
theorem j1925 (r : Rules) (d : Data r) : r.good 7199 7278 229 314 450 :=
  r.join (j1923 r d) (j1924 r d) 7199 7278 (by decide +kernel)
theorem j1926 (r : Rules) (d : Data r) : r.good 7199 7278 211 314 542 :=
  r.join (j1921 r d) (j1925 r d) 7199 7278 (by decide +kernel)
theorem j1927 (r : Rules) (d : Data r) : r.good 7199 7221 137 314 806 :=
  r.join (j1920 r d) (j1926 r d) 7199 7221 (by decide +kernel)
theorem j1928 (r : Rules) (d : Data r) : r.good 7199 7221 113 314 888 :=
  r.join (j1914 r d) (j1927 r d) 7199 7221 (by decide +kernel)
theorem j1929 (r : Rules) (d : Data r) : r.good 7002 7542 379 410 171 :=
  r.join (g73_76_18_19 r d) (g76_79_17_18 r d) 7002 7542 (by decide +kernel)
theorem j1930 (r : Rules) (d : Data r) : r.good 7087 7286 347 410 374 :=
  r.join (g67_73_19_20 r d) (j1929 r d) 7087 7286 (by decide +kernel)
theorem j1931 (r : Rules) (d : Data r) : r.good 7087 7286 317 410 474 :=
  r.join (g64_67_21_22 r d) (j1930 r d) 7087 7286 (by decide +kernel)
theorem j1932 (r : Rules) (d : Data r) : r.good 7185 7286 317 480 896 :=
  r.join (j1931 r d) (j1900 r d) 7185 7286 (by decide +kernel)
theorem j1933 (r : Rules) (d : Data r) : r.good 7185 7286 317 710 2185 :=
  r.join (j1932 r d) (j1904 r d) 7185 7286 (by decide +kernel)
theorem j1934 (r : Rules) (d : Data r) : r.good 7199 7221 113 710 3073 :=
  r.join (j1928 r d) (j1933 r d) 7199 7221 (by decide +kernel)
theorem j1935 (r : Rules) (d : Data r) : r.good 7199 7221 113 1622 8350 :=
  r.join (j1934 r d) (j1909 r d) 7199 7221 (by decide +kernel)
theorem j1936 (r : Rules) (d : Data r) : r.good 7199 7221 113 3674 19956 :=
  r.join (j1935 r d) (j1191 r d) 7199 7221 (by decide +kernel)
theorem j1937 (r : Rules) (d : Data r) : r.good 7193 7353 3677 7194 20099 :=
  r.join (g512_768_1_1 r d) (g768_918_1_1 r d) 7193 7353 (by decide +kernel)
theorem j1938 (r : Rules) (d : Data r) : r.good 7199 7221 113 7194 40055 :=
  r.join (j1936 r d) (j1937 r d) 7199 7221 (by decide +kernel)
theorem block46 (r : Rules) (d : Data r) : r.cover 7200 7214 :=
  r.finish (j1938 r d) 7200 7214 43 (by decide +kernel)
theorem j1939 (r : Rules) (d : Data r) : r.good 7119 7344 113 128 27 :=
  r.join (g28_29_63_64 r d) (g29_30_56_57 r d) 7119 7344 (by decide +kernel)
theorem j1940 (r : Rules) (d : Data r) : r.good 7205 7335 113 132 55 :=
  r.join (j1939 r d) (g30_31_55_55 r d) 7205 7335 (by decide +kernel)
theorem j1941 (r : Rules) (d : Data r) : r.good 7097 7300 149 158 28 :=
  r.join (g33_35_47_48 r d) (g35_36_45_46 r d) 7097 7300 (by decide +kernel)
theorem j1942 (r : Rules) (d : Data r) : r.good 7097 7260 137 158 56 :=
  r.join (g31_33_51_52 r d) (j1941 r d) 7097 7260 (by decide +kernel)
theorem j1943 (r : Rules) (d : Data r) : r.good 7181 7265 163 180 29 :=
  r.join (g36_38_43_44 r d) (g38_40_40_41 r d) 7181 7265 (by decide +kernel)
theorem j1944 (r : Rules) (d : Data r) : r.good 7164 7257 181 200 150 :=
  r.join (g40_41_39_40 r d) (g41_45_36_37 r d) 7164 7257 (by decide +kernel)
theorem j1945 (r : Rules) (d : Data r) : r.good 7181 7257 163 200 179 :=
  r.join (j1943 r d) (j1944 r d) 7181 7257 (by decide +kernel)
theorem j1946 (r : Rules) (d : Data r) : r.good 7181 7257 137 200 235 :=
  r.join (j1942 r d) (j1945 r d) 7181 7257 (by decide +kernel)
theorem j1947 (r : Rules) (d : Data r) : r.good 7196 7278 229 258 125 :=
  r.join (j1869 r d) (g52_54_28_28 r d) 7196 7278 (by decide +kernel)
theorem j1948 (r : Rules) (d : Data r) : r.good 7199 7305 281 314 197 :=
  r.join (g58_60_25_25 r d) (g60_64_23_24 r d) 7199 7305 (by decide +kernel)
theorem j1949 (r : Rules) (d : Data r) : r.good 7202 7305 263 314 326 :=
  r.join (g54_58_26_27 r d) (j1948 r d) 7202 7305 (by decide +kernel)
theorem j1950 (r : Rules) (d : Data r) : r.good 7202 7278 229 314 451 :=
  r.join (j1947 r d) (j1949 r d) 7202 7278 (by decide +kernel)
theorem j1951 (r : Rules) (d : Data r) : r.good 7202 7278 211 314 543 :=
  r.join (j1921 r d) (j1950 r d) 7202 7278 (by decide +kernel)
theorem j1952 (r : Rules) (d : Data r) : r.good 7202 7257 137 314 778 :=
  r.join (j1946 r d) (j1951 r d) 7202 7257 (by decide +kernel)
theorem j1953 (r : Rules) (d : Data r) : r.good 7205 7257 113 314 833 :=
  r.join (j1940 r d) (j1952 r d) 7205 7257 (by decide +kernel)
theorem j1954 (r : Rules) (d : Data r) : r.good 7205 7257 113 710 3018 :=
  r.join (j1953 r d) (j1933 r d) 7205 7257 (by decide +kernel)
theorem j1955 (r : Rules) (d : Data r) : r.good 7205 7257 113 1622 8295 :=
  r.join (j1954 r d) (j1909 r d) 7205 7257 (by decide +kernel)
theorem j1956 (r : Rules) (d : Data r) : r.good 7205 7257 113 3674 19901 :=
  r.join (j1955 r d) (j1191 r d) 7205 7257 (by decide +kernel)
theorem j1957 (r : Rules) (d : Data r) : r.good 7213 7353 3677 7214 20252 :=
  r.join (g512_768_1_1 r d) (g768_921_1_1 r d) 7213 7353 (by decide +kernel)
theorem j1958 (r : Rules) (d : Data r) : r.good 7213 7257 113 7214 40153 :=
  r.join (j1956 r d) (j1957 r d) 7213 7257 (by decide +kernel)
theorem block47 (r : Rules) (d : Data r) : r.cover 7215 7245 :=
  r.finish (j1958 r d) 7215 7245 43 (by decide +kernel)
theorem j1959 (r : Rules) (d : Data r) : r.good 7239 7344 113 128 27 :=
  r.join (g28_29_64_64 r d) (g29_30_57_57 r d) 7239 7344 (by decide +kernel)
theorem j1960 (r : Rules) (d : Data r) : r.good 7239 7335 113 132 55 :=
  r.join (j1959 r d) (g30_31_55_55 r d) 7239 7335 (by decide +kernel)
theorem j1961 (r : Rules) (d : Data r) : r.good 7222 7300 149 158 57 :=
  r.join (g33_35_47_48 r d) (g35_36_46_46 r d) 7222 7300 (by decide +kernel)
theorem j1962 (r : Rules) (d : Data r) : r.good 7228 7300 137 158 85 :=
  r.join (g31_33_52_53 r d) (j1961 r d) 7228 7300 (by decide +kernel)
theorem j1963 (r : Rules) (d : Data r) : r.good 7181 7334 163 174 0 :=
  r.join (g36_38_43_44 r d) (g38_39_41_42 r d) 7181 7334 (by decide +kernel)
theorem j1964 (r : Rules) (d : Data r) : r.good 7240 7338 179 194 89 :=
  r.join (g39_41_40_40 r d) (g41_43_37_38 r d) 7240 7338 (by decide +kernel)
theorem j1965 (r : Rules) (d : Data r) : r.good 7240 7334 163 194 89 :=
  r.join (j1963 r d) (j1964 r d) 7240 7334 (by decide +kernel)
theorem j1966 (r : Rules) (d : Data r) : r.good 7240 7300 137 194 174 :=
  r.join (j1962 r d) (j1965 r d) 7240 7300 (by decide +kernel)
theorem j1967 (r : Rules) (d : Data r) : r.good 7174 7288 197 212 91 :=
  r.join (g43_45_36_36 r d) (g45_46_34_34 r d) 7174 7288 (by decide +kernel)
theorem j1968 (r : Rules) (d : Data r) : r.good 7230 7278 239 258 63 :=
  r.join (g50_52_30_30 r d) (g52_54_28_28 r d) 7230 7278 (by decide +kernel)
theorem j1969 (r : Rules) (d : Data r) : r.good 7230 7278 223 258 188 :=
  r.join (g46_50_31_32 r d) (j1968 r d) 7230 7278 (by decide +kernel)
theorem j1970 (r : Rules) (d : Data r) : r.good 7230 7278 223 314 514 :=
  r.join (j1969 r d) (j1949 r d) 7230 7278 (by decide +kernel)
theorem j1971 (r : Rules) (d : Data r) : r.good 7230 7278 197 314 605 :=
  r.join (j1967 r d) (j1970 r d) 7230 7278 (by decide +kernel)
theorem j1972 (r : Rules) (d : Data r) : r.good 7240 7278 137 314 779 :=
  r.join (j1966 r d) (j1971 r d) 7240 7278 (by decide +kernel)
theorem j1973 (r : Rules) (d : Data r) : r.good 7240 7278 113 314 834 :=
  r.join (j1960 r d) (j1972 r d) 7240 7278 (by decide +kernel)
theorem j1974 (r : Rules) (d : Data r) : r.good 7240 7278 113 710 3019 :=
  r.join (j1973 r d) (j1933 r d) 7240 7278 (by decide +kernel)
theorem j1975 (r : Rules) (d : Data r) : r.good 7240 7278 113 1622 8296 :=
  r.join (j1974 r d) (j1909 r d) 7240 7278 (by decide +kernel)
theorem j1976 (r : Rules) (d : Data r) : r.good 7240 7278 113 3674 19902 :=
  r.join (j1975 r d) (j1191 r d) 7240 7278 (by decide +kernel)
theorem j1977 (r : Rules) (d : Data r) : r.good 7243 7353 3677 7244 20458 :=
  r.join (g512_768_1_1 r d) (g768_925_1_1 r d) 7243 7353 (by decide +kernel)
theorem j1978 (r : Rules) (d : Data r) : r.good 7243 7278 113 7244 40360 :=
  r.join (j1976 r d) (j1977 r d) 7243 7278 (by decide +kernel)
theorem block48 (r : Rules) (d : Data r) : r.cover 7246 7275 :=
  r.finish (j1978 r d) 7246 7275 43 (by decide +kernel)
theorem j1979 (r : Rules) (d : Data r) : r.good 7248 7378 149 158 57 :=
  r.join (g33_35_48_49 r d) (g35_36_46_46 r d) 7248 7378 (by decide +kernel)
theorem j1980 (r : Rules) (d : Data r) : r.good 7248 7378 137 158 85 :=
  r.join (g31_33_52_53 r d) (j1979 r d) 7248 7378 (by decide +kernel)
theorem j1981 (r : Rules) (d : Data r) : r.good 7266 7334 163 174 29 :=
  r.join (g36_38_43_44 r d) (g38_39_42_42 r d) 7266 7334 (by decide +kernel)
theorem j1982 (r : Rules) (d : Data r) : r.good 7266 7334 163 194 118 :=
  r.join (j1981 r d) (j1964 r d) 7266 7334 (by decide +kernel)
theorem j1983 (r : Rules) (d : Data r) : r.good 7266 7334 137 194 203 :=
  r.join (j1980 r d) (j1982 r d) 7266 7334 (by decide +kernel)
theorem j1984 (r : Rules) (d : Data r) : r.good 7174 7384 197 212 91 :=
  r.join (g43_45_36_37 r d) (g45_46_34_34 r d) 7174 7384 (by decide +kernel)
theorem j1985 (r : Rules) (d : Data r) : r.good 7230 7408 239 258 63 :=
  r.join (g50_52_30_30 r d) (g52_54_28_29 r d) 7230 7408 (by decide +kernel)
theorem j1986 (r : Rules) (d : Data r) : r.good 7230 7358 223 258 188 :=
  r.join (g46_50_31_32 r d) (j1985 r d) 7230 7358 (by decide +kernel)
theorem j1987 (r : Rules) (d : Data r) : r.good 7199 7324 281 314 197 :=
  r.join (g58_60_25_26 r d) (g60_64_23_24 r d) 7199 7324 (by decide +kernel)
theorem j1988 (r : Rules) (d : Data r) : r.good 7202 7324 263 314 326 :=
  r.join (g54_58_26_27 r d) (j1987 r d) 7202 7324 (by decide +kernel)
theorem j1989 (r : Rules) (d : Data r) : r.good 7230 7324 223 314 514 :=
  r.join (j1986 r d) (j1988 r d) 7230 7324 (by decide +kernel)
theorem j1990 (r : Rules) (d : Data r) : r.good 7230 7324 197 314 605 :=
  r.join (j1984 r d) (j1989 r d) 7230 7324 (by decide +kernel)
theorem j1991 (r : Rules) (d : Data r) : r.good 7266 7324 137 314 808 :=
  r.join (j1983 r d) (j1990 r d) 7266 7324 (by decide +kernel)
theorem j1992 (r : Rules) (d : Data r) : r.good 7266 7324 113 314 863 :=
  r.join (j1960 r d) (j1991 r d) 7266 7324 (by decide +kernel)
theorem j1993 (r : Rules) (d : Data r) : r.good 7077 7607 317 338 100 :=
  r.join (g64_65_22_23 r d) (g65_67_21_22 r d) 7077 7607 (by decide +kernel)
theorem j1994 (r : Rules) (d : Data r) : r.good 7077 7607 317 354 201 :=
  r.join (j1993 r d) (g67_70_20_21 r d) 7077 7607 (by decide +kernel)
theorem j1995 (r : Rules) (d : Data r) : r.good 7087 7538 359 410 273 :=
  r.join (g70_73_19_20 r d) (j1929 r d) 7087 7538 (by decide +kernel)
theorem j1996 (r : Rules) (d : Data r) : r.good 7087 7538 317 410 474 :=
  r.join (j1994 r d) (j1995 r d) 7087 7538 (by decide +kernel)
theorem j1997 (r : Rules) (d : Data r) : r.good 7185 7632 449 500 319 :=
  r.join (g85_91_15_16 r d) (g91_94_14_15 r d) 7185 7632 (by decide +kernel)
theorem j1998 (r : Rules) (d : Data r) : r.good 7185 7541 419 500 529 :=
  r.join (g79_85_16_17 r d) (j1997 r d) 7185 7541 (by decide +kernel)
theorem j1999 (r : Rules) (d : Data r) : r.good 7185 7538 317 500 1003 :=
  r.join (j1996 r d) (j1998 r d) 7185 7538 (by decide +kernel)
theorem j2000 (r : Rules) (d : Data r) : r.good 7111 7544 503 578 398 :=
  r.join (g94_100_13_14 r d) (g100_105_12_13 r d) 7111 7544 (by decide +kernel)
theorem j2001 (r : Rules) (d : Data r) : r.good 7051 7630 587 692 707 :=
  r.join (g105_115_11_12 r d) (g115_124_10_11 r d) 7051 7630 (by decide +kernel)
theorem j2002 (r : Rules) (d : Data r) : r.good 7111 7544 503 692 1105 :=
  r.join (j2000 r d) (j2001 r d) 7111 7544 (by decide +kernel)
theorem j2003 (r : Rules) (d : Data r) : r.good 7185 7538 317 692 2108 :=
  r.join (j1999 r d) (j2002 r d) 7185 7538 (by decide +kernel)
theorem j2004 (r : Rules) (d : Data r) : r.good 7266 7324 113 692 2971 :=
  r.join (j1992 r d) (j2003 r d) 7266 7324 (by decide +kernel)
theorem j2005 (r : Rules) (d : Data r) : r.good 6904 7609 761 972 1170 :=
  r.join (g133_149_8_9 r d) (g149_163_7_8 r d) 6904 7609 (by decide +kernel)
theorem j2006 (r : Rules) (d : Data r) : r.good 6904 7609 701 972 1512 :=
  r.join (g124_133_9_10 r d) (j2005 r d) 6904 7609 (by decide +kernel)
theorem j2007 (r : Rules) (d : Data r) : r.good 7045 7815 977 1622 3842 :=
  r.join (g163_187_6_7 r d) (j1820 r d) 7045 7815 (by decide +kernel)
theorem j2008 (r : Rules) (d : Data r) : r.good 7045 7609 701 1622 5354 :=
  r.join (j2006 r d) (j2007 r d) 7045 7609 (by decide +kernel)
theorem j2009 (r : Rules) (d : Data r) : r.good 7266 7324 113 1622 8325 :=
  r.join (j2004 r d) (j2008 r d) 7266 7324 (by decide +kernel)
theorem j2010 (r : Rules) (d : Data r) : r.good 7266 7324 113 3674 19931 :=
  r.join (j2009 r d) (j1191 r d) 7266 7324 (by decide +kernel)
theorem j2011 (r : Rules) (d : Data r) : r.good 7253 7353 3677 7254 20560 :=
  r.join (g512_768_1_1 r d) (g768_927_1_1 r d) 7253 7353 (by decide +kernel)
theorem j2012 (r : Rules) (d : Data r) : r.good 7266 7324 113 7254 40491 :=
  r.join (j2010 r d) (j2011 r d) 7266 7324 (by decide +kernel)
theorem block49 (r : Rules) (d : Data r) : r.cover 7276 7306 :=
  r.finish (j2012 r d) 7276 7306 43 (by decide +kernel)
theorem j2013 (r : Rules) (d : Data r) : r.good 7239 7344 113 132 55 :=
  r.join (j1959 r d) (g30_31_55_56 r d) 7239 7344 (by decide +kernel)
theorem j2014 (r : Rules) (d : Data r) : r.good 7266 7347 163 174 59 :=
  r.join (g36_37_44_45 r d) (g37_39_42_43 r d) 7266 7347 (by decide +kernel)
theorem j2015 (r : Rules) (d : Data r) : r.good 7266 7338 163 194 148 :=
  r.join (j2014 r d) (j1964 r d) 7266 7338 (by decide +kernel)
theorem j2016 (r : Rules) (d : Data r) : r.good 7266 7338 137 194 233 :=
  r.join (j1980 r d) (j2015 r d) 7266 7338 (by decide +kernel)
theorem j2017 (r : Rules) (d : Data r) : r.good 7075 7586 281 294 97 :=
  r.join (g58_60_25_26 r d) (g60_61_24_25 r d) 7075 7586 (by decide +kernel)
theorem j2018 (r : Rules) (d : Data r) : r.good 7202 7363 263 294 226 :=
  r.join (g54_58_26_27 r d) (j2017 r d) 7202 7363 (by decide +kernel)
theorem j2019 (r : Rules) (d : Data r) : r.good 7230 7358 223 294 414 :=
  r.join (j1986 r d) (j2018 r d) 7230 7358 (by decide +kernel)
theorem j2020 (r : Rules) (d : Data r) : r.good 7230 7358 197 294 505 :=
  r.join (j1984 r d) (j2019 r d) 7230 7358 (by decide +kernel)
theorem j2021 (r : Rules) (d : Data r) : r.good 7266 7338 137 294 738 :=
  r.join (j2016 r d) (j2020 r d) 7266 7338 (by decide +kernel)
theorem j2022 (r : Rules) (d : Data r) : r.good 7266 7338 113 294 793 :=
  r.join (j2013 r d) (j2021 r d) 7266 7338 (by decide +kernel)
theorem j2023 (r : Rules) (d : Data r) : r.good 7291 7367 307 348 232 :=
  r.join (g61_65_23_23 r d) (g65_68_21_22 r d) 7291 7367 (by decide +kernel)
theorem j2024 (r : Rules) (d : Data r) : r.good 7146 7339 367 420 275 :=
  r.join (g71_77_18_19 r d) (g77_80_17_18 r d) 7146 7339 (by decide +kernel)
theorem j2025 (r : Rules) (d : Data r) : r.good 7180 7339 349 420 376 :=
  r.join (g68_71_20_21 r d) (j2024 r d) 7180 7339 (by decide +kernel)
theorem j2026 (r : Rules) (d : Data r) : r.good 7291 7339 307 420 608 :=
  r.join (j2023 r d) (j2025 r d) 7291 7339 (by decide +kernel)
theorem j2027 (r : Rules) (d : Data r) : r.good 7305 7577 421 488 422 :=
  r.join (g80_86_16_17 r d) (g86_92_15_16 r d) 7305 7577 (by decide +kernel)
theorem j2028 (r : Rules) (d : Data r) : r.good 7188 7364 491 600 581 :=
  r.join (g92_98_13_14 r d) (g98_108_12_13 r d) 7188 7364 (by decide +kernel)
theorem j2029 (r : Rules) (d : Data r) : r.good 7190 7812 601 720 710 :=
  r.join (g108_118_11_12 r d) (g118_127_10_11 r d) 7190 7812 (by decide +kernel)
theorem j2030 (r : Rules) (d : Data r) : r.good 7190 7364 491 720 1291 :=
  r.join (j2028 r d) (j2029 r d) 7190 7364 (by decide +kernel)
theorem j2031 (r : Rules) (d : Data r) : r.good 7305 7364 421 720 1713 :=
  r.join (j2027 r d) (j2030 r d) 7305 7364 (by decide +kernel)
theorem j2032 (r : Rules) (d : Data r) : r.good 7305 7339 307 720 2321 :=
  r.join (j2026 r d) (j2031 r d) 7305 7339 (by decide +kernel)
theorem j2033 (r : Rules) (d : Data r) : r.good 7305 7338 113 720 3114 :=
  r.join (j2022 r d) (j2032 r d) 7305 7338 (by decide +kernel)
theorem j2034 (r : Rules) (d : Data r) : r.good 7048 7869 787 984 1134 :=
  r.join (g136_151_8_9 r d) (g151_165_7_8 r d) 7048 7869 (by decide +kernel)
theorem j2035 (r : Rules) (d : Data r) : r.good 7048 7869 727 984 1477 :=
  r.join (g127_136_9_10 r d) (j2034 r d) 7048 7869 (by decide +kernel)
theorem j2036 (r : Rules) (d : Data r) : r.good 7048 7869 727 1622 5239 :=
  r.join (j2035 r d) (j1885 r d) 7048 7869 (by decide +kernel)
theorem j2037 (r : Rules) (d : Data r) : r.good 7305 7338 113 1622 8353 :=
  r.join (j2033 r d) (j2036 r d) 7305 7338 (by decide +kernel)
theorem j2038 (r : Rules) (d : Data r) : r.good 7305 7338 113 3674 19959 :=
  r.join (j2037 r d) (j1191 r d) 7305 7338 (by decide +kernel)
theorem j2039 (r : Rules) (d : Data r) : r.good 7307 7353 3677 7308 20714 :=
  r.join (g512_768_1_1 r d) (g768_930_1_1 r d) 7307 7353 (by decide +kernel)
theorem j2040 (r : Rules) (d : Data r) : r.good 7307 7338 113 7308 40673 :=
  r.join (j2038 r d) (j2039 r d) 7307 7338 (by decide +kernel)
theorem block50 (r : Rules) (d : Data r) : r.cover 7307 7336 :=
  r.finish (j2040 r d) 7307 7336 43 (by decide +kernel)
theorem j2041 (r : Rules) (d : Data r) : r.good 7336 7466 127 132 28 :=
  r.join (g29_30_57_58 r d) (g30_31_56_56 r d) 7336 7466 (by decide +kernel)
theorem j2042 (r : Rules) (d : Data r) : r.good 7248 7397 137 152 56 :=
  r.join (g31_33_52_53 r d) (g33_35_48_49 r d) 7248 7397 (by decide +kernel)
theorem j2043 (r : Rules) (d : Data r) : r.good 7335 7378 157 168 0 :=
  r.join (g35_37_45_46 r d) (g37_38_43_44 r d) 7335 7378 (by decide +kernel)
theorem j2044 (r : Rules) (d : Data r) : r.good 7335 7378 137 168 56 :=
  r.join (j2042 r d) (j2043 r d) 7335 7378 (by decide +kernel)
theorem j2045 (r : Rules) (d : Data r) : r.good 7334 7448 191 200 91 :=
  r.join (g41_43_38_38 r d) (g43_45_36_37 r d) 7334 7448 (by decide +kernel)
theorem j2046 (r : Rules) (d : Data r) : r.good 7334 7448 179 200 150 :=
  r.join (g39_41_40_41 r d) (j2045 r d) 7334 7448 (by decide +kernel)
theorem j2047 (r : Rules) (d : Data r) : r.good 7334 7438 173 200 179 :=
  r.join (g38_39_42_42 r d) (j2046 r d) 7334 7438 (by decide +kernel)
theorem j2048 (r : Rules) (d : Data r) : r.good 7335 7378 137 200 235 :=
  r.join (j2044 r d) (j2047 r d) 7335 7378 (by decide +kernel)
theorem j2049 (r : Rules) (d : Data r) : r.good 7264 7384 211 228 92 :=
  r.join (g45_46_34_34 r d) (g46_48_32_33 r d) 7264 7384 (by decide +kernel)
theorem j2050 (r : Rules) (d : Data r) : r.good 7230 7408 229 242 93 :=
  r.join (g48_50_31_32 r d) (g50_52_30_30 r d) 7230 7408 (by decide +kernel)
theorem j2051 (r : Rules) (d : Data r) : r.good 7263 7529 251 270 96 :=
  r.join (g52_54_28_29 r d) (g54_56_27_28 r d) 7263 7529 (by decide +kernel)
theorem j2052 (r : Rules) (d : Data r) : r.good 7263 7408 229 270 189 :=
  r.join (j2050 r d) (j2051 r d) 7263 7408 (by decide +kernel)
theorem j2053 (r : Rules) (d : Data r) : r.good 7202 7586 271 284 129 :=
  r.join (g56_58_26_27 r d) (g58_60_25_26 r d) 7202 7586 (by decide +kernel)
theorem j2054 (r : Rules) (d : Data r) : r.good 7325 7586 271 294 161 :=
  r.join (j2053 r d) (g60_61_25_25 r d) 7325 7586 (by decide +kernel)
theorem j2055 (r : Rules) (d : Data r) : r.good 7325 7408 229 294 350 :=
  r.join (j2052 r d) (j2054 r d) 7325 7408 (by decide +kernel)
theorem j2056 (r : Rules) (d : Data r) : r.good 7325 7384 211 294 442 :=
  r.join (j2049 r d) (j2055 r d) 7325 7384 (by decide +kernel)
theorem j2057 (r : Rules) (d : Data r) : r.good 7335 7378 137 294 677 :=
  r.join (j2048 r d) (j2056 r d) 7335 7378 (by decide +kernel)
theorem j2058 (r : Rules) (d : Data r) : r.good 7336 7378 127 294 705 :=
  r.join (j2041 r d) (j2057 r d) 7336 7378 (by decide +kernel)
theorem j2059 (r : Rules) (d : Data r) : r.good 7287 7612 331 360 201 :=
  r.join (g65_68_21_22 r d) (g68_71_20_21 r d) 7287 7612 (by decide +kernel)
theorem j2060 (r : Rules) (d : Data r) : r.good 7291 7367 307 360 333 :=
  r.join (g61_65_23_23 r d) (j2059 r d) 7291 7367 (by decide +kernel)
theorem j2061 (r : Rules) (d : Data r) : r.good 7146 7618 383 420 172 :=
  r.join (g74_77_18_19 r d) (g77_80_17_18 r d) 7146 7618 (by decide +kernel)
theorem j2062 (r : Rules) (d : Data r) : r.good 7201 7618 367 420 274 :=
  r.join (g71_74_19_20 r d) (j2061 r d) 7201 7618 (by decide +kernel)
theorem j2063 (r : Rules) (d : Data r) : r.good 7291 7367 307 420 607 :=
  r.join (j2060 r d) (j2062 r d) 7291 7367 (by decide +kernel)
theorem j2064 (r : Rules) (d : Data r) : r.good 7322 7573 491 600 581 :=
  r.join (g92_98_14_15 r d) (g98_108_12_13 r d) 7322 7573 (by decide +kernel)
theorem j2065 (r : Rules) (d : Data r) : r.good 7322 7573 491 720 1291 :=
  r.join (j2064 r d) (j2029 r d) 7322 7573 (by decide +kernel)
theorem j2066 (r : Rules) (d : Data r) : r.good 7322 7573 421 720 1713 :=
  r.join (j2027 r d) (j2065 r d) 7322 7573 (by decide +kernel)
theorem j2067 (r : Rules) (d : Data r) : r.good 7322 7367 307 720 2320 :=
  r.join (j2063 r d) (j2066 r d) 7322 7367 (by decide +kernel)
theorem j2068 (r : Rules) (d : Data r) : r.good 7336 7367 127 720 3025 :=
  r.join (j2058 r d) (j2067 r d) 7336 7367 (by decide +kernel)
theorem j2069 (r : Rules) (d : Data r) : r.good 7336 7367 127 1622 8264 :=
  r.join (j2068 r d) (j2036 r d) 7336 7367 (by decide +kernel)
theorem j2070 (r : Rules) (d : Data r) : r.good 7336 7367 127 3674 19870 :=
  r.join (j2069 r d) (j1191 r d) 7336 7367 (by decide +kernel)
theorem j2071 (r : Rules) (d : Data r) : r.good 7333 11030 3677 7334 20920 :=
  r.join (g512_768_1_2 r d) (g768_934_1_1 r d) 7333 11030 (by decide +kernel)
theorem j2072 (r : Rules) (d : Data r) : r.good 7336 7367 127 7334 40790 :=
  r.join (j2070 r d) (j2071 r d) 7336 7367 (by decide +kernel)
theorem block51 (r : Rules) (d : Data r) : r.cover 7337 7367 :=
  r.finish (j2072 r d) 7337 7367 43 (by decide +kernel)
theorem j2073 (r : Rules) (d : Data r) : r.good 7366 7466 127 132 28 :=
  r.join (g29_30_58_58 r d) (g30_31_56_56 r d) 7366 7466 (by decide +kernel)
theorem j2074 (r : Rules) (d : Data r) : r.good 7301 7398 149 152 56 :=
  r.join (g33_34_49_49 r d) (g34_35_48_48 r d) 7301 7398 (by decide +kernel)
theorem j2075 (r : Rules) (d : Data r) : r.good 7367 7397 137 152 112 :=
  r.join (g31_33_53_53 r d) (j2074 r d) 7367 7397 (by decide +kernel)
theorem j2076 (r : Rules) (d : Data r) : r.good 7348 7497 163 168 0 :=
  r.join (g36_37_45_45 r d) (g37_38_44_44 r d) 7348 7497 (by decide +kernel)
theorem j2077 (r : Rules) (d : Data r) : r.good 7348 7497 157 168 29 :=
  r.join (g35_36_46_47 r d) (j2076 r d) 7348 7497 (by decide +kernel)
theorem j2078 (r : Rules) (d : Data r) : r.good 7367 7397 137 168 141 :=
  r.join (j2075 r d) (j2077 r d) 7367 7397 (by decide +kernel)
theorem j2079 (r : Rules) (d : Data r) : r.good 7339 7438 173 180 58 :=
  r.join (g38_39_42_42 r d) (g39_40_41_41 r d) 7339 7438 (by decide +kernel)
theorem j2080 (r : Rules) (d : Data r) : r.good 7334 7420 181 194 59 :=
  r.join (g40_41_40_40 r d) (g41_43_38_38 r d) 7334 7420 (by decide +kernel)
theorem j2081 (r : Rules) (d : Data r) : r.good 7363 7485 197 212 91 :=
  r.join (g43_45_37_37 r d) (g45_46_34_35 r d) 7363 7485 (by decide +kernel)
theorem j2082 (r : Rules) (d : Data r) : r.good 7363 7420 181 212 150 :=
  r.join (j2080 r d) (j2081 r d) 7363 7420 (by decide +kernel)
theorem j2083 (r : Rules) (d : Data r) : r.good 7363 7420 173 212 208 :=
  r.join (j2079 r d) (j2082 r d) 7363 7420 (by decide +kernel)
theorem j2084 (r : Rules) (d : Data r) : r.good 7367 7397 137 212 349 :=
  r.join (j2078 r d) (j2083 r d) 7367 7397 (by decide +kernel)
theorem j2085 (r : Rules) (d : Data r) : r.good 7328 7455 227 234 93 :=
  r.join (g47_49_32_32 r d) (g49_50_31_31 r d) 7328 7455 (by decide +kernel)
theorem j2086 (r : Rules) (d : Data r) : r.good 7364 7452 251 264 64 :=
  r.join (g52_53_29_29 r d) (g53_55_28_28 r d) 7364 7452 (by decide +kernel)
theorem j2087 (r : Rules) (d : Data r) : r.good 7364 7408 239 264 95 :=
  r.join (g50_52_30_30 r d) (j2086 r d) 7364 7408 (by decide +kernel)
theorem j2088 (r : Rules) (d : Data r) : r.good 7364 7408 227 264 188 :=
  r.join (j2085 r d) (j2087 r d) 7364 7408 (by decide +kernel)
theorem j2089 (r : Rules) (d : Data r) : r.good 7358 7478 277 284 96 :=
  r.join (g57_59_26_26 r d) (g59_60_26_26 r d) 7358 7478 (by decide +kernel)
theorem j2090 (r : Rules) (d : Data r) : r.good 7358 7478 269 284 160 :=
  r.join (g55_57_27_27 r d) (j2089 r d) 7358 7478 (by decide +kernel)
theorem j2091 (r : Rules) (d : Data r) : r.good 7368 7617 293 308 65 :=
  r.join (g60_61_25_25 r d) (g61_62_24_24 r d) 7368 7617 (by decide +kernel)
theorem j2092 (r : Rules) (d : Data r) : r.good 7368 7463 293 314 131 :=
  r.join (j2091 r d) (g62_64_23_23 r d) 7368 7463 (by decide +kernel)
theorem j2093 (r : Rules) (d : Data r) : r.good 7368 7463 269 314 291 :=
  r.join (j2090 r d) (j2092 r d) 7368 7463 (by decide +kernel)
theorem j2094 (r : Rules) (d : Data r) : r.good 7368 7408 227 314 479 :=
  r.join (j2088 r d) (j2093 r d) 7368 7408 (by decide +kernel)
theorem j2095 (r : Rules) (d : Data r) : r.good 7368 7408 223 314 510 :=
  r.join (g46_47_33_33 r d) (j2094 r d) 7368 7408 (by decide +kernel)
theorem j2096 (r : Rules) (d : Data r) : r.good 7368 7397 137 314 859 :=
  r.join (j2084 r d) (j2095 r d) 7368 7397 (by decide +kernel)
theorem j2097 (r : Rules) (d : Data r) : r.good 7368 7397 127 314 887 :=
  r.join (j2073 r d) (j2096 r d) 7368 7397 (by decide +kernel)
theorem j2098 (r : Rules) (d : Data r) : r.good 7291 7607 317 332 66 :=
  r.join (g64_65_23_23 r d) (g65_66_22_22 r d) 7291 7607 (by decide +kernel)
theorem j2099 (r : Rules) (d : Data r) : r.good 7340 7412 337 368 202 :=
  r.join (g66_69_21_21 r d) (g69_72_20_20 r d) 7340 7412 (by decide +kernel)
theorem j2100 (r : Rules) (d : Data r) : r.good 7340 7412 317 368 268 :=
  r.join (j2098 r d) (j2099 r d) 7340 7412 (by decide +kernel)
theorem j2101 (r : Rules) (d : Data r) : r.good 7277 7459 373 390 102 :=
  r.join (g72_75_19_19 r d) (g75_76_18_19 r d) 7277 7459 (by decide +kernel)
theorem j2102 (r : Rules) (d : Data r) : r.good 7362 7459 373 410 205 :=
  r.join (j2101 r d) (g76_79_18_18 r d) 7362 7459 (by decide +kernel)
theorem j2103 (r : Rules) (d : Data r) : r.good 7362 7412 317 410 473 :=
  r.join (j2100 r d) (j2102 r d) 7362 7412 (by decide +kernel)
theorem j2104 (r : Rules) (d : Data r) : r.good 7361 7541 419 434 139 :=
  r.join (g79_82_17_17 r d) (g82_83_17_17 r d) 7361 7541 (by decide +kernel)
theorem j2105 (r : Rules) (d : Data r) : r.good 7312 7462 439 458 140 :=
  r.join (g83_86_16_16 r d) (g86_87_16_16 r d) 7312 7462 (by decide +kernel)
theorem j2106 (r : Rules) (d : Data r) : r.good 7361 7462 419 458 279 :=
  r.join (j2104 r d) (j2105 r d) 7361 7462 (by decide +kernel)
theorem j2107 (r : Rules) (d : Data r) : r.good 7365 7484 487 510 178 :=
  r.join (g91_93_15_15 r d) (g93_96_14_14 r d) 7365 7484 (by decide +kernel)
theorem j2108 (r : Rules) (d : Data r) : r.good 7365 7407 463 510 284 :=
  r.join (g88_91_15_15 r d) (j2107 r d) 7365 7407 (by decide +kernel)
theorem j2109 (r : Rules) (d : Data r) : r.good 7365 7407 461 510 319 :=
  r.join (g87_88_15_16 r d) (j2108 r d) 7365 7407 (by decide +kernel)
theorem j2110 (r : Rules) (d : Data r) : r.good 7365 7407 419 510 598 :=
  r.join (j2106 r d) (j2109 r d) 7365 7407 (by decide +kernel)
theorem j2111 (r : Rules) (d : Data r) : r.good 7365 7407 317 510 1071 :=
  r.join (j2103 r d) (j2110 r d) 7365 7407 (by decide +kernel)
theorem j2112 (r : Rules) (d : Data r) : r.good 7319 7881 563 570 72 :=
  r.join (g101_102_13_13 r d) (g102_103_12_13 r d) 7319 7881 (by decide +kernel)
theorem j2113 (r : Rules) (d : Data r) : r.good 7319 7573 541 570 181 :=
  r.join (g98_101_13_13 r d) (j2112 r d) 7319 7573 (by decide +kernel)
theorem j2114 (r : Rules) (d : Data r) : r.good 7322 7573 521 570 253 :=
  r.join (g96_98_14_14 r d) (j2113 r d) 7322 7573 (by decide +kernel)
theorem j2115 (r : Rules) (d : Data r) : r.good 7356 7422 571 614 293 :=
  r.join (g103_108_12_12 r d) (g108_111_12_12 r d) 7356 7422 (by decide +kernel)
theorem j2116 (r : Rules) (d : Data r) : r.good 7356 7422 521 614 546 :=
  r.join (j2114 r d) (j2115 r d) 7356 7422 (by decide +kernel)
theorem j2117 (r : Rules) (d : Data r) : r.good 7271 7763 647 662 149 :=
  r.join (g116_119_11_11 r d) (g119_120_11_11 r d) 7271 7763 (by decide +kernel)
theorem j2118 (r : Rules) (d : Data r) : r.good 7271 7403 617 662 334 :=
  r.join (g111_116_11_11 r d) (j2117 r d) 7271 7403 (by decide +kernel)
theorem j2119 (r : Rules) (d : Data r) : r.good 7356 7403 521 662 880 :=
  r.join (j2116 r d) (j2118 r d) 7356 7403 (by decide +kernel)
theorem j2120 (r : Rules) (d : Data r) : r.good 7365 7403 317 662 1951 :=
  r.join (j2111 r d) (j2119 r d) 7365 7403 (by decide +kernel)
theorem j2121 (r : Rules) (d : Data r) : r.good 7368 7397 127 662 2838 :=
  r.join (j2097 r d) (j2120 r d) 7368 7397 (by decide +kernel)
theorem j2122 (r : Rules) (d : Data r) : r.good 7330 7402 673 740 378 :=
  r.join (g120_129_10_10 r d) (g129_130_9_10 r d) 7330 7402 (by decide +kernel)
theorem j2123 (r : Rules) (d : Data r) : r.good 7299 7429 743 812 383 :=
  r.join (g130_138_9_9 r d) (g138_140_9_9 r d) 7299 7429 (by decide +kernel)
theorem j2124 (r : Rules) (d : Data r) : r.good 7330 7402 673 812 761 :=
  r.join (j2122 r d) (j2123 r d) 7330 7402 (by decide +kernel)
theorem j2125 (r : Rules) (d : Data r) : r.good 7352 7406 821 920 623 :=
  r.join (g140_141_8_9 r d) (g141_156_8_8 r d) 7352 7406 (by decide +kernel)
theorem j2126 (r : Rules) (d : Data r) : r.good 7357 8151 1019 1052 280 :=
  r.join (g169_175_7_7 r d) (g175_176_7_7 r d) 7357 8151 (by decide +kernel)
theorem j2127 (r : Rules) (d : Data r) : r.good 7357 7431 929 1052 795 :=
  r.join (g156_169_7_7 r d) (j2126 r d) 7357 7431 (by decide +kernel)
theorem j2128 (r : Rules) (d : Data r) : r.good 7357 7406 821 1052 1418 :=
  r.join (j2125 r d) (j2127 r d) 7357 7406 (by decide +kernel)
theorem j2129 (r : Rules) (d : Data r) : r.good 7357 7402 673 1052 2179 :=
  r.join (j2124 r d) (j2128 r d) 7357 7402 (by decide +kernel)
theorem j2130 (r : Rules) (d : Data r) : r.good 7302 7426 1061 1218 891 :=
  r.join (g176_196_6_6 r d) (g196_198_6_6 r d) 7302 7426 (by decide +kernel)
theorem j2131 (r : Rules) (d : Data r) : r.good 7338 8560 1223 1230 82 :=
  r.join (g198_199_6_6 r d) (g199_200_5_6 r d) 7338 8560 (by decide +kernel)
theorem j2132 (r : Rules) (d : Data r) : r.good 7338 7426 1061 1230 973 :=
  r.join (j2130 r d) (j2131 r d) 7338 7426 (by decide +kernel)
theorem j2133 (r : Rules) (d : Data r) : r.good 7295 7421 1237 1460 1247 :=
  r.join (g201_229_5_5 r d) (g229_231_5_5 r d) 7295 7421 (by decide +kernel)
theorem j2134 (r : Rules) (d : Data r) : r.good 7355 7404 1471 1622 1059 :=
  r.join (g231_232_5_5 r d) (g232_256_4_4 r d) 7355 7404 (by decide +kernel)
theorem j2135 (r : Rules) (d : Data r) : r.good 7355 7404 1237 1622 2306 :=
  r.join (j2133 r d) (j2134 r d) 7355 7404 (by decide +kernel)
theorem j2136 (r : Rules) (d : Data r) : r.good 7355 7404 1231 1622 2347 :=
  r.join (g200_201_5_6 r d) (j2135 r d) 7355 7404 (by decide +kernel)
theorem j2137 (r : Rules) (d : Data r) : r.good 7355 7404 1061 1622 3320 :=
  r.join (j2132 r d) (j2136 r d) 7355 7404 (by decide +kernel)
theorem j2138 (r : Rules) (d : Data r) : r.good 7357 7402 673 1622 5499 :=
  r.join (j2129 r d) (j2137 r d) 7357 7402 (by decide +kernel)
theorem j2139 (r : Rules) (d : Data r) : r.good 7368 7397 127 1622 8337 :=
  r.join (j2121 r d) (j2138 r d) 7368 7397 (by decide +kernel)
theorem j2140 (r : Rules) (d : Data r) : r.good 7324 9154 1831 1848 86 :=
  r.join (g280_281_4_4 r d) (g281_282_3_4 r d) 7324 9154 (by decide +kernel)
theorem j2141 (r : Rules) (d : Data r) : r.good 7324 8794 1759 1848 431 :=
  r.join (g272_280_4_4 r d) (j2140 r d) 7324 8794 (by decide +kernel)
theorem j2142 (r : Rules) (d : Data r) : r.good 7324 8134 1627 1848 1117 :=
  r.join (g256_272_4_4 r d) (j2141 r d) 7324 8134 (by decide +kernel)
theorem j2143 (r : Rules) (d : Data r) : r.good 7341 9187 2297 2460 1031 :=
  r.join (g340_362_3_3 r d) (g362_363_2_3 r d) 7341 9187 (by decide +kernel)
theorem j2144 (r : Rules) (d : Data r) : r.good 7341 7443 1861 2460 3586 :=
  r.join (g282_340_3_3 r d) (j2143 r d) 7341 7443 (by decide +kernel)
theorem j2145 (r : Rules) (d : Data r) : r.good 7341 7443 1627 2460 4703 :=
  r.join (j2142 r d) (j2144 r d) 7341 7443 (by decide +kernel)
theorem j2146 (r : Rules) (d : Data r) : r.good 7346 7400 1627 3674 11603 :=
  r.join (j2145 r d) (g363_512_2_2 r d) 7346 7400 (by decide +kernel)
theorem j2147 (r : Rules) (d : Data r) : r.good 7368 7397 127 3674 19940 :=
  r.join (j2139 r d) (j2146 r d) 7368 7397 (by decide +kernel)
theorem j2148 (r : Rules) (d : Data r) : r.good 7354 11030 3677 3692 94 :=
  r.join (g512_513_2_2 r d) (g513_514_1_2 r d) 7354 11030 (by decide +kernel)
theorem j2149 (r : Rules) (d : Data r) : r.good 7354 11030 3677 3698 141 :=
  r.join (j2148 r d) (g514_515_1_2 r d) 7354 11030 (by decide +kernel)
theorem j2150 (r : Rules) (d : Data r) : r.good 7354 7401 3677 5852 12497 :=
  r.join (j2149 r d) (g515_768_1_1 r d) 7354 7401 (by decide +kernel)
theorem j2151 (r : Rules) (d : Data r) : r.good 7354 7401 3677 7352 21021 :=
  r.join (j2150 r d) (g768_936_1_1 r d) 7354 7401 (by decide +kernel)
theorem j2152 (r : Rules) (d : Data r) : r.good 7368 7397 127 7352 40961 :=
  r.join (j2147 r d) (j2151 r d) 7368 7397 (by decide +kernel)
theorem block52 (r : Rules) (d : Data r) : r.cover 7368 7397 :=
  r.finish (j2152 r d) 7368 7397 43 (by decide +kernel)
theorem j2153 (r : Rules) (d : Data r) : r.good 7398 7466 131 138 56 :=
  r.join (g30_31_56_56 r d) (g31_32_54_54 r d) 7398 7466 (by decide +kernel)
theorem j2154 (r : Rules) (d : Data r) : r.good 7398 7466 127 138 56 :=
  r.join (g29_30_58_58 r d) (j2153 r d) 7398 7466 (by decide +kernel)
theorem j2155 (r : Rules) (d : Data r) : r.good 7367 7449 139 150 56 :=
  r.join (g32_33_53_53 r d) (g33_34_49_49 r d) 7367 7449 (by decide +kernel)
theorem j2156 (r : Rules) (d : Data r) : r.good 7379 7535 151 158 57 :=
  r.join (g34_35_48_49 r d) (g35_36_47_47 r d) 7379 7535 (by decide +kernel)
theorem j2157 (r : Rules) (d : Data r) : r.good 7379 7449 139 158 113 :=
  r.join (j2155 r d) (j2156 r d) 7379 7449 (by decide +kernel)
theorem j2158 (r : Rules) (d : Data r) : r.good 7348 7438 163 180 58 :=
  r.join (j2076 r d) (j2079 r d) 7348 7438 (by decide +kernel)
theorem j2159 (r : Rules) (d : Data r) : r.good 7379 7438 139 180 171 :=
  r.join (j2157 r d) (j2158 r d) 7379 7438 (by decide +kernel)
theorem j2160 (r : Rules) (d : Data r) : r.good 7334 7448 181 194 59 :=
  r.join (g40_41_40_41 r d) (g41_43_38_38 r d) 7334 7448 (by decide +kernel)
theorem j2161 (r : Rules) (d : Data r) : r.good 7385 7581 211 224 61 :=
  r.join (g45_46_35_35 r d) (g46_47_33_33 r d) 7385 7581 (by decide +kernel)
theorem j2162 (r : Rules) (d : Data r) : r.good 7385 7485 197 224 122 :=
  r.join (g43_45_37_37 r d) (j2161 r d) 7385 7485 (by decide +kernel)
theorem j2163 (r : Rules) (d : Data r) : r.good 7385 7448 181 224 181 :=
  r.join (j2160 r d) (j2162 r d) 7385 7448 (by decide +kernel)
theorem j2164 (r : Rules) (d : Data r) : r.good 7385 7438 139 224 352 :=
  r.join (j2159 r d) (j2163 r d) 7385 7438 (by decide +kernel)
theorem j2165 (r : Rules) (d : Data r) : r.good 7223 7455 233 240 31 :=
  r.join (g49_50_31_31 r d) (g50_51_30_31 r d) 7223 7455 (by decide +kernel)
theorem j2166 (r : Rules) (d : Data r) : r.good 7328 7455 227 240 93 :=
  r.join (g47_49_32_32 r d) (j2165 r d) 7328 7455 (by decide +kernel)
theorem j2167 (r : Rules) (d : Data r) : r.good 7364 7452 241 264 95 :=
  r.join (g51_52_30_30 r d) (j2086 r d) 7364 7452 (by decide +kernel)
theorem j2168 (r : Rules) (d : Data r) : r.good 7364 7452 227 264 188 :=
  r.join (j2166 r d) (j2167 r d) 7364 7452 (by decide +kernel)
theorem j2169 (r : Rules) (d : Data r) : r.good 7368 7452 227 314 479 :=
  r.join (j2168 r d) (j2093 r d) 7368 7452 (by decide +kernel)
theorem j2170 (r : Rules) (d : Data r) : r.good 7385 7438 139 314 831 :=
  r.join (j2164 r d) (j2169 r d) 7385 7438 (by decide +kernel)
theorem j2171 (r : Rules) (d : Data r) : r.good 7398 7438 127 314 887 :=
  r.join (j2154 r d) (j2170 r d) 7398 7438 (by decide +kernel)
theorem j2172 (r : Rules) (d : Data r) : r.good 7291 7607 317 338 99 :=
  r.join (j2098 r d) (g66_67_21_22 r d) 7291 7607 (by decide +kernel)
theorem j2173 (r : Rules) (d : Data r) : r.good 7340 7538 353 368 101 :=
  r.join (g69_70_20_21 r d) (g70_72_20_20 r d) 7340 7538 (by decide +kernel)
theorem j2174 (r : Rules) (d : Data r) : r.good 7340 7538 347 368 168 :=
  r.join (g67_69_21_21 r d) (j2173 r d) 7340 7538 (by decide +kernel)
theorem j2175 (r : Rules) (d : Data r) : r.good 7340 7538 317 368 267 :=
  r.join (j2172 r d) (j2174 r d) 7340 7538 (by decide +kernel)
theorem j2176 (r : Rules) (d : Data r) : r.good 7391 7459 373 390 136 :=
  r.join (g72_75_19_19 r d) (g75_76_19_19 r d) 7391 7459 (by decide +kernel)
theorem j2177 (r : Rules) (d : Data r) : r.good 7391 7459 373 410 239 :=
  r.join (j2176 r d) (g76_79_18_18 r d) 7391 7459 (by decide +kernel)
theorem j2178 (r : Rules) (d : Data r) : r.good 7391 7459 317 410 506 :=
  r.join (j2175 r d) (j2177 r d) 7391 7459 (by decide +kernel)
theorem j2179 (r : Rules) (d : Data r) : r.good 7376 7462 439 462 175 :=
  r.join (g83_86_16_16 r d) (g86_88_16_16 r d) 7376 7462 (by decide +kernel)
theorem j2180 (r : Rules) (d : Data r) : r.good 7376 7462 419 462 314 :=
  r.join (j2104 r d) (j2179 r d) 7376 7462 (by decide +kernel)
theorem j2181 (r : Rules) (d : Data r) : r.good 7305 7471 463 488 141 :=
  r.join (g88_89_15_16 r d) (g89_92_15_15 r d) 7305 7471 (by decide +kernel)
theorem j2182 (r : Rules) (d : Data r) : r.good 7365 7484 491 510 142 :=
  r.join (g92_93_15_15 r d) (g93_96_14_14 r d) 7365 7484 (by decide +kernel)
theorem j2183 (r : Rules) (d : Data r) : r.good 7365 7471 463 510 283 :=
  r.join (j2181 r d) (j2182 r d) 7365 7471 (by decide +kernel)
theorem j2184 (r : Rules) (d : Data r) : r.good 7376 7462 419 510 597 :=
  r.join (j2180 r d) (j2183 r d) 7376 7462 (by decide +kernel)
theorem j2185 (r : Rules) (d : Data r) : r.good 7391 7459 317 510 1103 :=
  r.join (j2178 r d) (j2184 r d) 7391 7459 (by decide +kernel)
theorem j2186 (r : Rules) (d : Data r) : r.good 7397 7573 541 572 218 :=
  r.join (g98_103_13_13 r d) (g103_104_12_13 r d) 7397 7573 (by decide +kernel)
theorem j2187 (r : Rules) (d : Data r) : r.good 7397 7573 521 572 290 :=
  r.join (g96_98_14_14 r d) (j2186 r d) 7397 7573 (by decide +kernel)
theorem j2188 (r : Rules) (d : Data r) : r.good 7356 7890 607 618 111 :=
  r.join (g109_111_12_12 r d) (g111_112_11_12 r d) 7356 7890 (by decide +kernel)
theorem j2189 (r : Rules) (d : Data r) : r.good 7356 7500 577 618 295 :=
  r.join (g104_109_12_12 r d) (j2188 r d) 7356 7500 (by decide +kernel)
theorem j2190 (r : Rules) (d : Data r) : r.good 7397 7500 521 618 585 :=
  r.join (j2187 r d) (j2189 r d) 7397 7500 (by decide +kernel)
theorem j2191 (r : Rules) (d : Data r) : r.good 7271 7571 631 662 260 :=
  r.join (g113_118_11_11 r d) (g118_120_11_11 r d) 7271 7571 (by decide +kernel)
theorem j2192 (r : Rules) (d : Data r) : r.good 7271 7571 619 662 297 :=
  r.join (g112_113_11_12 r d) (j2191 r d) 7271 7571 (by decide +kernel)
theorem j2193 (r : Rules) (d : Data r) : r.good 7271 7571 619 674 334 :=
  r.join (j2192 r d) (g120_121_10_11 r d) 7271 7571 (by decide +kernel)
theorem j2194 (r : Rules) (d : Data r) : r.good 7397 7500 521 674 919 :=
  r.join (j2190 r d) (j2193 r d) 7397 7500 (by decide +kernel)
theorem j2195 (r : Rules) (d : Data r) : r.good 7397 7459 317 674 2022 :=
  r.join (j2185 r d) (j2194 r d) 7397 7459 (by decide +kernel)
theorem j2196 (r : Rules) (d : Data r) : r.good 7398 7438 127 674 2909 :=
  r.join (j2171 r d) (j2195 r d) 7398 7438 (by decide +kernel)
theorem j2197 (r : Rules) (d : Data r) : r.good 7390 7429 677 798 646 :=
  r.join (g121_130_10_10 r d) (g130_138_9_9 r d) 7390 7429 (by decide +kernel)
theorem j2198 (r : Rules) (d : Data r) : r.good 7389 8209 821 824 76 :=
  r.join (g140_141_9_9 r d) (g141_142_8_9 r d) 7389 8209 (by decide +kernel)
theorem j2199 (r : Rules) (d : Data r) : r.good 7389 8089 809 824 153 :=
  r.join (g138_140_9_9 r d) (j2198 r d) 7389 8089 (by decide +kernel)
theorem j2200 (r : Rules) (d : Data r) : r.good 7390 7429 677 824 799 :=
  r.join (j2197 r d) (j2199 r d) 7390 7429 (by decide +kernel)
theorem j2201 (r : Rules) (d : Data r) : r.good 7352 7928 881 920 234 :=
  r.join (g150_154_8_8 r d) (g154_156_8_8 r d) 7352 7928 (by decide +kernel)
theorem j2202 (r : Rules) (d : Data r) : r.good 7352 7442 827 920 545 :=
  r.join (g142_150_8_8 r d) (j2201 r d) 7352 7442 (by decide +kernel)
theorem j2203 (r : Rules) (d : Data r) : r.good 7343 7431 929 1050 755 :=
  r.join (g156_169_7_7 r d) (g169_175_7_7 r d) 7343 7431 (by decide +kernel)
theorem j2204 (r : Rules) (d : Data r) : r.good 7352 7431 827 1050 1300 :=
  r.join (j2202 r d) (j2203 r d) 7352 7431 (by decide +kernel)
theorem j2205 (r : Rules) (d : Data r) : r.good 7390 7429 677 1050 2099 :=
  r.join (j2200 r d) (j2204 r d) 7390 7429 (by decide +kernel)
theorem j2206 (r : Rules) (d : Data r) : r.good 7357 8407 1051 1062 80 :=
  r.join (g175_176_7_7 r d) (g176_177_6_7 r d) 7357 8407 (by decide +kernel)
theorem j2207 (r : Rules) (d : Data r) : r.good 7386 7440 1063 1232 975 :=
  r.join (g177_197_6_6 r d) (g197_201_6_6 r d) 7386 7440 (by decide +kernel)
theorem j2208 (r : Rules) (d : Data r) : r.good 7255 7493 1237 1452 1163 :=
  r.join (g201_202_5_6 r d) (g202_229_5_5 r d) 7255 7493 (by decide +kernel)
theorem j2209 (r : Rules) (d : Data r) : r.good 7386 7440 1063 1452 2138 :=
  r.join (j2207 r d) (j2208 r d) 7386 7440 (by decide +kernel)
theorem j2210 (r : Rules) (d : Data r) : r.good 7355 8717 1453 1472 126 :=
  r.join (g229_231_5_5 r d) (g231_232_5_5 r d) 7355 8717 (by decide +kernel)
theorem j2211 (r : Rules) (d : Data r) : r.good 5932 8885 1481 1484 84 :=
  r.join (g232_233_4_5 r d) (g233_234_4_5 r d) 5932 8885 (by decide +kernel)
theorem j2212 (r : Rules) (d : Data r) : r.good 7355 8717 1453 1484 210 :=
  r.join (j2210 r d) (j2211 r d) 7355 8717 (by decide +kernel)
theorem j2213 (r : Rules) (d : Data r) : r.good 7355 7434 1453 1622 1143 :=
  r.join (j2212 r d) (g234_256_4_4 r d) 7355 7434 (by decide +kernel)
theorem j2214 (r : Rules) (d : Data r) : r.good 7386 7434 1063 1622 3281 :=
  r.join (j2209 r d) (j2213 r d) 7386 7434 (by decide +kernel)
theorem j2215 (r : Rules) (d : Data r) : r.good 7386 7434 1051 1622 3361 :=
  r.join (j2206 r d) (j2214 r d) 7386 7434 (by decide +kernel)
theorem j2216 (r : Rules) (d : Data r) : r.good 7390 7429 677 1622 5460 :=
  r.join (j2205 r d) (j2215 r d) 7390 7429 (by decide +kernel)
theorem j2217 (r : Rules) (d : Data r) : r.good 7398 7429 127 1622 8369 :=
  r.join (j2196 r d) (j2216 r d) 7398 7429 (by decide +kernel)
theorem j2218 (r : Rules) (d : Data r) : r.good 7388 8794 1759 1848 431 :=
  r.join (g272_280_4_4 r d) (g280_282_4_4 r d) 7388 8794 (by decide +kernel)
theorem j2219 (r : Rules) (d : Data r) : r.good 7388 8134 1627 1848 1117 :=
  r.join (g256_272_4_4 r d) (j2218 r d) 7388 8134 (by decide +kernel)
theorem j2220 (r : Rules) (d : Data r) : r.good 7341 7443 1861 2448 3541 :=
  r.join (g282_340_3_3 r d) (g340_362_3_3 r d) 7341 7443 (by decide +kernel)
theorem j2221 (r : Rules) (d : Data r) : r.good 7377 9835 2459 2468 90 :=
  r.join (g362_363_3_3 r d) (g363_364_2_3 r d) 7377 9835 (by decide +kernel)
theorem j2222 (r : Rules) (d : Data r) : r.good 7377 9835 2459 2474 135 :=
  r.join (j2221 r d) (g364_365_2_3 r d) 7377 9835 (by decide +kernel)
theorem j2223 (r : Rules) (d : Data r) : r.good 7377 7443 1861 2474 3676 :=
  r.join (j2220 r d) (j2222 r d) 7377 7443 (by decide +kernel)
theorem j2224 (r : Rules) (d : Data r) : r.good 7388 7443 1627 2474 4793 :=
  r.join (j2219 r d) (j2223 r d) 7388 7443 (by decide +kernel)
theorem j2225 (r : Rules) (d : Data r) : r.good 7388 7430 1627 3674 11603 :=
  r.join (j2224 r d) (g365_512_2_2 r d) 7388 7430 (by decide +kernel)
theorem j2226 (r : Rules) (d : Data r) : r.good 7398 7429 127 3674 19972 :=
  r.join (j2217 r d) (j2225 r d) 7398 7429 (by decide +kernel)
theorem j2227 (r : Rules) (d : Data r) : r.good 7394 11090 3697 3702 94 :=
  r.join (g514_515_2_2 r d) (g515_516_1_2 r d) 7394 11090 (by decide +kernel)
theorem j2228 (r : Rules) (d : Data r) : r.good 7394 11030 3677 3702 188 :=
  r.join (g512_514_2_2 r d) (j2227 r d) 7394 11030 (by decide +kernel)
theorem j2229 (r : Rules) (d : Data r) : r.good 7394 11030 3677 3710 235 :=
  r.join (j2228 r d) (g516_517_1_2 r d) 7394 11030 (by decide +kernel)
theorem j2230 (r : Rules) (d : Data r) : r.good 7394 7437 3677 5852 12496 :=
  r.join (j2229 r d) (g517_768_1_1 r d) 7394 7437 (by decide +kernel)
theorem j2231 (r : Rules) (d : Data r) : r.good 7394 7437 3677 7394 21123 :=
  r.join (j2230 r d) (g768_938_1_1 r d) 7394 7437 (by decide +kernel)
theorem j2232 (r : Rules) (d : Data r) : r.good 7398 7429 127 7394 41095 :=
  r.join (j2226 r d) (j2231 r d) 7398 7429 (by decide +kernel)
theorem block53 (r : Rules) (d : Data r) : r.cover 7398 7428 :=
  r.finish (j2232 r d) 7398 7428 43 (by decide +kernel)
theorem j2233 (r : Rules) (d : Data r) : r.good 7399 7449 149 158 86 :=
  r.join (g33_35_49_49 r d) (g35_36_47_47 r d) 7399 7449 (by decide +kernel)
theorem j2234 (r : Rules) (d : Data r) : r.good 7399 7449 139 158 114 :=
  r.join (g32_33_53_53 r d) (j2233 r d) 7399 7449 (by decide +kernel)
theorem j2235 (r : Rules) (d : Data r) : r.good 7348 7497 163 174 29 :=
  r.join (j2076 r d) (g38_39_42_43 r d) 7348 7497 (by decide +kernel)
theorem j2236 (r : Rules) (d : Data r) : r.good 7399 7449 139 174 143 :=
  r.join (j2234 r d) (j2235 r d) 7399 7449 (by decide +kernel)
theorem j2237 (r : Rules) (d : Data r) : r.good 7421 7448 179 194 89 :=
  r.join (g39_41_41_41 r d) (g41_43_38_38 r d) 7421 7448 (by decide +kernel)
theorem j2238 (r : Rules) (d : Data r) : r.good 7421 7448 179 224 211 :=
  r.join (j2237 r d) (j2162 r d) 7421 7448 (by decide +kernel)
theorem j2239 (r : Rules) (d : Data r) : r.good 7421 7448 139 224 354 :=
  r.join (j2236 r d) (j2238 r d) 7421 7448 (by decide +kernel)
theorem j2240 (r : Rules) (d : Data r) : r.good 7409 7455 227 240 93 :=
  r.join (g47_49_32_32 r d) (g49_51_31_31 r d) 7409 7455 (by decide +kernel)
theorem j2241 (r : Rules) (d : Data r) : r.good 7409 7452 227 264 188 :=
  r.join (j2240 r d) (j2167 r d) 7409 7452 (by decide +kernel)
theorem j2242 (r : Rules) (d : Data r) : r.good 7409 7452 227 314 479 :=
  r.join (j2241 r d) (j2093 r d) 7409 7452 (by decide +kernel)
theorem j2243 (r : Rules) (d : Data r) : r.good 7421 7448 139 314 833 :=
  r.join (j2239 r d) (j2242 r d) 7421 7448 (by decide +kernel)
theorem j2244 (r : Rules) (d : Data r) : r.good 7421 7448 127 314 889 :=
  r.join (j2154 r d) (j2243 r d) 7421 7448 (by decide +kernel)
theorem j2245 (r : Rules) (d : Data r) : r.good 7414 7607 317 338 100 :=
  r.join (g64_65_23_23 r d) (g65_67_22_22 r d) 7414 7607 (by decide +kernel)
theorem j2246 (r : Rules) (d : Data r) : r.good 7413 7538 347 368 169 :=
  r.join (g67_70_21_21 r d) (g70_72_20_20 r d) 7413 7538 (by decide +kernel)
theorem j2247 (r : Rules) (d : Data r) : r.good 7414 7538 317 368 269 :=
  r.join (j2245 r d) (j2246 r d) 7414 7538 (by decide +kernel)
theorem j2248 (r : Rules) (d : Data r) : r.good 7414 7459 317 410 508 :=
  r.join (j2247 r d) (j2177 r d) 7414 7459 (by decide +kernel)
theorem j2249 (r : Rules) (d : Data r) : r.good 7408 7462 433 464 246 :=
  r.join (g82_83_17_17 r d) (g83_89_16_16 r d) 7408 7462 (by decide +kernel)
theorem j2250 (r : Rules) (d : Data r) : r.good 7408 7462 419 464 350 :=
  r.join (g79_82_17_17 r d) (j2249 r d) 7408 7462 (by decide +kernel)
theorem j2251 (r : Rules) (d : Data r) : r.good 7365 7471 467 510 248 :=
  r.join (g89_92_15_15 r d) (j2182 r d) 7365 7471 (by decide +kernel)
theorem j2252 (r : Rules) (d : Data r) : r.good 7408 7462 419 510 598 :=
  r.join (j2250 r d) (j2251 r d) 7408 7462 (by decide +kernel)
theorem j2253 (r : Rules) (d : Data r) : r.good 7414 7459 317 510 1106 :=
  r.join (j2248 r d) (j2252 r d) 7414 7459 (by decide +kernel)
theorem j2254 (r : Rules) (d : Data r) : r.good 7423 7573 541 572 218 :=
  r.join (g98_103_13_13 r d) (g103_104_13_13 r d) 7423 7573 (by decide +kernel)
theorem j2255 (r : Rules) (d : Data r) : r.good 7423 7573 521 572 290 :=
  r.join (g96_98_14_14 r d) (j2254 r d) 7423 7573 (by decide +kernel)
theorem j2256 (r : Rules) (d : Data r) : r.good 7404 7500 577 618 295 :=
  r.join (g104_109_12_12 r d) (g109_112_12_12 r d) 7404 7500 (by decide +kernel)
theorem j2257 (r : Rules) (d : Data r) : r.good 7423 7500 521 618 585 :=
  r.join (j2255 r d) (j2256 r d) 7423 7500 (by decide +kernel)
theorem j2258 (r : Rules) (d : Data r) : r.good 7428 7571 619 654 223 :=
  r.join (g112_113_12_12 r d) (g113_118_11_11 r d) 7428 7571 (by decide +kernel)
theorem j2259 (r : Rules) (d : Data r) : r.good 7428 7571 619 674 335 :=
  r.join (j2258 r d) (g118_121_11_11 r d) 7428 7571 (by decide +kernel)
theorem j2260 (r : Rules) (d : Data r) : r.good 7428 7500 521 674 920 :=
  r.join (j2257 r d) (j2259 r d) 7428 7500 (by decide +kernel)
theorem j2261 (r : Rules) (d : Data r) : r.good 7428 7459 317 674 2026 :=
  r.join (j2253 r d) (j2260 r d) 7428 7459 (by decide +kernel)
theorem j2262 (r : Rules) (d : Data r) : r.good 7428 7448 127 674 2915 :=
  r.join (j2244 r d) (j2261 r d) 7428 7448 (by decide +kernel)
theorem j2263 (r : Rules) (d : Data r) : r.good 7390 7446 677 744 378 :=
  r.join (g121_130_10_10 r d) (g130_131_9_10 r d) 7390 7446 (by decide +kernel)
theorem j2264 (r : Rules) (d : Data r) : r.good 7407 8109 811 824 115 :=
  r.join (g139_141_9_9 r d) (g141_142_9_9 r d) 7407 8109 (by decide +kernel)
theorem j2265 (r : Rules) (d : Data r) : r.good 7407 7509 751 824 422 :=
  r.join (g131_139_9_9 r d) (j2264 r d) 7407 7509 (by decide +kernel)
theorem j2266 (r : Rules) (d : Data r) : r.good 7407 7446 677 824 800 :=
  r.join (j2263 r d) (j2265 r d) 7407 7446 (by decide +kernel)
theorem j2267 (r : Rules) (d : Data r) : r.good 7288 7460 829 912 467 :=
  r.join (g143_151_8_8 r d) (g151_155_8_8 r d) 7288 7460 (by decide +kernel)
theorem j2268 (r : Rules) (d : Data r) : r.good 7352 8270 919 930 78 :=
  r.join (g155_156_8_8 r d) (g156_157_7_8 r d) 7352 8270 (by decide +kernel)
theorem j2269 (r : Rules) (d : Data r) : r.good 7352 7460 829 930 545 :=
  r.join (j2267 r d) (j2268 r d) 7352 7460 (by decide +kernel)
theorem j2270 (r : Rules) (d : Data r) : r.good 7352 7460 827 930 583 :=
  r.join (g142_143_8_9 r d) (j2269 r d) 7352 7460 (by decide +kernel)
theorem j2271 (r : Rules) (d : Data r) : r.good 7407 7446 677 930 1383 :=
  r.join (j2266 r d) (j2270 r d) 7407 7446 (by decide +kernel)
theorem j2272 (r : Rules) (d : Data r) : r.good 7357 7495 937 1052 756 :=
  r.join (g157_170_7_7 r d) (g170_176_7_7 r d) 7357 7495 (by decide +kernel)
theorem j2273 (r : Rules) (d : Data r) : r.good 7427 8487 1061 1064 80 :=
  r.join (g176_177_7_7 r d) (g177_178_6_7 r d) 7427 8487 (by decide +kernel)
theorem j2274 (r : Rules) (d : Data r) : r.good 7427 7495 937 1064 836 :=
  r.join (j2272 r d) (j2273 r d) 7427 7495 (by decide +kernel)
theorem j2275 (r : Rules) (d : Data r) : r.good 7422 7493 1223 1452 1286 :=
  r.join (g198_202_6_6 r d) (g202_229_5_5 r d) 7422 7493 (by decide +kernel)
theorem j2276 (r : Rules) (d : Data r) : r.good 7422 7482 1069 1452 2098 :=
  r.join (g178_198_6_6 r d) (j2275 r d) 7422 7482 (by decide +kernel)
theorem j2277 (r : Rules) (d : Data r) : r.good 7415 8897 1483 1488 84 :=
  r.join (g233_234_5_5 r d) (g234_235_4_5 r d) 7415 8897 (by decide +kernel)
theorem j2278 (r : Rules) (d : Data r) : r.good 7415 8717 1453 1488 252 :=
  r.join (g229_233_5_5 r d) (j2277 r d) 7415 8717 (by decide +kernel)
theorem j2279 (r : Rules) (d : Data r) : r.good 7415 7444 1453 1622 1143 :=
  r.join (j2278 r d) (g235_256_4_4 r d) 7415 7444 (by decide +kernel)
theorem j2280 (r : Rules) (d : Data r) : r.good 7422 7444 1069 1622 3241 :=
  r.join (j2276 r d) (j2279 r d) 7422 7444 (by decide +kernel)
theorem j2281 (r : Rules) (d : Data r) : r.good 7427 7444 937 1622 4077 :=
  r.join (j2274 r d) (j2280 r d) 7427 7444 (by decide +kernel)
theorem j2282 (r : Rules) (d : Data r) : r.good 7427 7444 677 1622 5460 :=
  r.join (j2271 r d) (j2281 r d) 7427 7444 (by decide +kernel)
theorem j2283 (r : Rules) (d : Data r) : r.good 7428 7444 127 1622 8375 :=
  r.join (j2262 r d) (j2282 r d) 7428 7444 (by decide +kernel)
theorem j2284 (r : Rules) (d : Data r) : r.good 7419 9835 2459 2478 180 :=
  r.join (g362_365_3_3 r d) (g365_366_2_3 r d) 7419 9835 (by decide +kernel)
theorem j2285 (r : Rules) (d : Data r) : r.good 7419 7443 1861 2478 3721 :=
  r.join (j2220 r d) (j2284 r d) 7419 7443 (by decide +kernel)
theorem j2286 (r : Rules) (d : Data r) : r.good 7419 7443 1627 2478 4838 :=
  r.join (j2219 r d) (j2285 r d) 7419 7443 (by decide +kernel)
theorem j2287 (r : Rules) (d : Data r) : r.good 7419 7443 1627 3674 11603 :=
  r.join (j2286 r d) (g366_512_2_2 r d) 7419 7443 (by decide +kernel)
theorem j2288 (r : Rules) (d : Data r) : r.good 7428 7443 127 3674 19978 :=
  r.join (j2283 r d) (j2287 r d) 7428 7443 (by decide +kernel)
theorem j2289 (r : Rules) (d : Data r) : r.good 7418 11126 3709 3720 94 :=
  r.join (g516_517_2_2 r d) (g517_518_1_2 r d) 7418 11126 (by decide +kernel)
theorem j2290 (r : Rules) (d : Data r) : r.good 7418 11030 3677 3720 283 :=
  r.join (g512_516_2_2 r d) (j2289 r d) 7418 11030 (by decide +kernel)
theorem j2291 (r : Rules) (d : Data r) : r.good 7418 7453 3677 5852 12497 :=
  r.join (j2290 r d) (g518_768_1_1 r d) 7418 7453 (by decide +kernel)
theorem j2292 (r : Rules) (d : Data r) : r.good 7418 7453 3677 7418 21227 :=
  r.join (j2291 r d) (g768_940_1_1 r d) 7418 7453 (by decide +kernel)
theorem j2293 (r : Rules) (d : Data r) : r.good 7428 7443 127 7418 41205 :=
  r.join (j2288 r d) (j2292 r d) 7428 7443 (by decide +kernel)
theorem block54 (r : Rules) (d : Data r) : r.cover 7429 7443 :=
  r.finish (j2293 r d) 7429 7443 43 (by decide +kernel)
theorem j2294 (r : Rules) (d : Data r) : r.good 7367 7505 139 150 56 :=
  r.join (g32_33_53_53 r d) (g33_34_49_50 r d) 7367 7505 (by decide +kernel)
theorem j2295 (r : Rules) (d : Data r) : r.good 7399 7535 151 158 57 :=
  r.join (g34_35_49_49 r d) (g35_36_47_47 r d) 7399 7535 (by decide +kernel)
theorem j2296 (r : Rules) (d : Data r) : r.good 7399 7505 139 158 113 :=
  r.join (j2294 r d) (j2295 r d) 7399 7505 (by decide +kernel)
theorem j2297 (r : Rules) (d : Data r) : r.good 7439 7497 163 174 29 :=
  r.join (j2076 r d) (g38_39_43_43 r d) 7439 7497 (by decide +kernel)
theorem j2298 (r : Rules) (d : Data r) : r.good 7439 7497 139 174 142 :=
  r.join (j2296 r d) (j2297 r d) 7439 7497 (by decide +kernel)
theorem j2299 (r : Rules) (d : Data r) : r.good 7334 7526 191 194 30 :=
  r.join (g41_42_38_39 r d) (g42_43_38_38 r d) 7334 7526 (by decide +kernel)
theorem j2300 (r : Rules) (d : Data r) : r.good 7421 7517 179 194 89 :=
  r.join (g39_41_41_41 r d) (j2299 r d) 7421 7517 (by decide +kernel)
theorem j2301 (r : Rules) (d : Data r) : r.good 7421 7485 179 224 211 :=
  r.join (j2300 r d) (j2162 r d) 7421 7485 (by decide +kernel)
theorem j2302 (r : Rules) (d : Data r) : r.good 7439 7485 139 224 353 :=
  r.join (j2298 r d) (j2301 r d) 7439 7485 (by decide +kernel)
theorem j2303 (r : Rules) (d : Data r) : r.good 7409 7647 233 240 31 :=
  r.join (g49_50_31_32 r d) (g50_51_31_31 r d) 7409 7647 (by decide +kernel)
theorem j2304 (r : Rules) (d : Data r) : r.good 7409 7490 227 240 93 :=
  r.join (g47_49_32_32 r d) (j2303 r d) 7409 7490 (by decide +kernel)
theorem j2305 (r : Rules) (d : Data r) : r.good 7279 7529 251 258 32 :=
  r.join (g52_53_29_29 r d) (g53_54_28_29 r d) 7279 7529 (by decide +kernel)
theorem j2306 (r : Rules) (d : Data r) : r.good 7279 7470 241 258 63 :=
  r.join (g51_52_30_30 r d) (j2305 r d) 7279 7470 (by decide +kernel)
theorem j2307 (r : Rules) (d : Data r) : r.good 7409 7470 227 258 156 :=
  r.join (j2304 r d) (j2306 r d) 7409 7470 (by decide +kernel)
theorem j2308 (r : Rules) (d : Data r) : r.good 7368 7463 263 314 323 :=
  r.join (g54_55_28_28 r d) (j2093 r d) 7368 7463 (by decide +kernel)
theorem j2309 (r : Rules) (d : Data r) : r.good 7409 7463 227 314 479 :=
  r.join (j2307 r d) (j2308 r d) 7409 7463 (by decide +kernel)
theorem j2310 (r : Rules) (d : Data r) : r.good 7439 7463 139 314 832 :=
  r.join (j2302 r d) (j2309 r d) 7439 7463 (by decide +kernel)
theorem j2311 (r : Rules) (d : Data r) : r.good 7439 7463 127 314 888 :=
  r.join (j2154 r d) (j2310 r d) 7439 7463 (by decide +kernel)
theorem j2312 (r : Rules) (d : Data r) : r.good 7403 7907 659 678 149 :=
  r.join (g118_121_11_11 r d) (g121_122_10_11 r d) 7403 7907 (by decide +kernel)
theorem j2313 (r : Rules) (d : Data r) : r.good 7428 7571 619 678 372 :=
  r.join (j2258 r d) (j2312 r d) 7428 7571 (by decide +kernel)
theorem j2314 (r : Rules) (d : Data r) : r.good 7428 7500 521 678 957 :=
  r.join (j2257 r d) (j2313 r d) 7428 7500 (by decide +kernel)
theorem j2315 (r : Rules) (d : Data r) : r.good 7428 7459 317 678 2063 :=
  r.join (j2253 r d) (j2314 r d) 7428 7459 (by decide +kernel)
theorem j2316 (r : Rules) (d : Data r) : r.good 7439 7459 127 678 2951 :=
  r.join (j2311 r d) (j2315 r d) 7439 7459 (by decide +kernel)
theorem j2317 (r : Rules) (d : Data r) : r.good 7430 7509 683 810 648 :=
  r.join (g122_131_10_10 r d) (g131_139_9_9 r d) 7430 7509 (by decide +kernel)
theorem j2318 (r : Rules) (d : Data r) : r.good 7443 7460 811 882 465 :=
  r.join (g139_143_9_9 r d) (g143_151_8_8 r d) 7443 7460 (by decide +kernel)
theorem j2319 (r : Rules) (d : Data r) : r.good 7443 7460 683 882 1113 :=
  r.join (j2317 r d) (j2318 r d) 7443 7460 (by decide +kernel)
theorem j2320 (r : Rules) (d : Data r) : r.good 7432 7946 883 930 234 :=
  r.join (g151_155_8_8 r d) (g155_157_8_8 r d) 7432 7946 (by decide +kernel)
theorem j2321 (r : Rules) (d : Data r) : r.good 7432 7495 883 1052 990 :=
  r.join (j2320 r d) (j2272 r d) 7432 7495 (by decide +kernel)
theorem j2322 (r : Rules) (d : Data r) : r.good 7443 7460 683 1052 2103 :=
  r.join (j2319 r d) (j2321 r d) 7443 7460 (by decide +kernel)
theorem j2323 (r : Rules) (d : Data r) : r.good 7435 8897 1483 1490 126 :=
  r.join (g233_235_5_5 r d) (g235_236_4_5 r d) 7435 8897 (by decide +kernel)
theorem j2324 (r : Rules) (d : Data r) : r.good 7435 8717 1453 1490 294 :=
  r.join (g229_233_5_5 r d) (j2323 r d) 7435 8717 (by decide +kernel)
theorem j2325 (r : Rules) (d : Data r) : r.good 7435 7464 1453 1622 1143 :=
  r.join (j2324 r d) (g236_256_4_4 r d) 7435 7464 (by decide +kernel)
theorem j2326 (r : Rules) (d : Data r) : r.good 7435 7464 1069 1622 3241 :=
  r.join (j2276 r d) (j2325 r d) 7435 7464 (by decide +kernel)
theorem j2327 (r : Rules) (d : Data r) : r.good 7441 7464 1061 1622 3321 :=
  r.join (g176_178_7_7 r d) (j2326 r d) 7441 7464 (by decide +kernel)
theorem j2328 (r : Rules) (d : Data r) : r.good 7443 7460 683 1622 5424 :=
  r.join (j2322 r d) (j2327 r d) 7443 7460 (by decide +kernel)
theorem j2329 (r : Rules) (d : Data r) : r.good 7443 7459 127 1622 8375 :=
  r.join (j2316 r d) (j2328 r d) 7443 7459 (by decide +kernel)
theorem j2330 (r : Rules) (d : Data r) : r.good 7444 9154 1831 1862 129 :=
  r.join (g280_282_4_4 r d) (g282_283_4_4 r d) 7444 9154 (by decide +kernel)
theorem j2331 (r : Rules) (d : Data r) : r.good 7444 8794 1759 1862 474 :=
  r.join (g272_280_4_4 r d) (j2330 r d) 7444 8794 (by decide +kernel)
theorem j2332 (r : Rules) (d : Data r) : r.good 7444 8134 1627 1862 1160 :=
  r.join (g256_272_4_4 r d) (j2331 r d) 7444 8134 (by decide +kernel)
theorem j2333 (r : Rules) (d : Data r) : r.good 7431 9235 2309 2478 1122 :=
  r.join (g341_363_3_3 r d) (g363_366_3_3 r d) 7431 9235 (by decide +kernel)
theorem j2334 (r : Rules) (d : Data r) : r.good 7431 7467 1867 2478 3678 :=
  r.join (g283_341_3_3 r d) (j2333 r d) 7431 7467 (by decide +kernel)
theorem j2335 (r : Rules) (d : Data r) : r.good 7444 7467 1627 2478 4838 :=
  r.join (j2332 r d) (j2334 r d) 7444 7467 (by decide +kernel)
theorem j2336 (r : Rules) (d : Data r) : r.good 7444 7467 1627 3674 11603 :=
  r.join (j2335 r d) (g366_512_2_2 r d) 7444 7467 (by decide +kernel)
theorem j2337 (r : Rules) (d : Data r) : r.good 7444 7459 127 3674 19978 :=
  r.join (j2329 r d) (j2336 r d) 7444 7459 (by decide +kernel)
theorem j2338 (r : Rules) (d : Data r) : r.good 7438 11126 3709 3728 141 :=
  r.join (g516_518_2_2 r d) (g518_519_1_2 r d) 7438 11126 (by decide +kernel)
theorem j2339 (r : Rules) (d : Data r) : r.good 7438 11030 3677 3728 330 :=
  r.join (g512_516_2_2 r d) (j2338 r d) 7438 11030 (by decide +kernel)
theorem j2340 (r : Rules) (d : Data r) : r.good 7438 7465 3677 5852 12496 :=
  r.join (j2339 r d) (g519_768_1_1 r d) 7438 7465 (by decide +kernel)
theorem j2341 (r : Rules) (d : Data r) : r.good 7438 7465 3677 7434 21277 :=
  r.join (j2340 r d) (g768_941_1_1 r d) 7438 7465 (by decide +kernel)
theorem j2342 (r : Rules) (d : Data r) : r.good 7444 7459 127 7434 41255 :=
  r.join (j2337 r d) (j2341 r d) 7444 7459 (by decide +kernel)
theorem block55 (r : Rules) (d : Data r) : r.cover 7444 7458 :=
  r.finish (j2342 r d) 7444 7458 43 (by decide +kernel)
theorem j2343 (r : Rules) (d : Data r) : r.good 7398 7534 131 138 28 :=
  r.join (g30_31_56_57 r d) (g31_32_54_54 r d) 7398 7534 (by decide +kernel)
theorem j2344 (r : Rules) (d : Data r) : r.good 7398 7492 127 138 28 :=
  r.join (g29_30_58_58 r d) (j2343 r d) 7398 7492 (by decide +kernel)
end PiIntegral.Bulk

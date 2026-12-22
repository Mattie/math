module

public import classify.finite.GeneratedJoin1

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j1176 (r : Rules) (d : Data r) : r.good 6443 6893 367 398 170 :=
  r.join (g71_74_17_18 r d) (g74_77_16_17 r d) 6443 6893 (by decide +kernel)
theorem j1177 (r : Rules) (d : Data r) : r.good 6462 6893 349 398 271 :=
  r.join (g68_71_18_19 r d) (j1176 r d) 6462 6893 (by decide +kernel)
theorem j1178 (r : Rules) (d : Data r) : r.good 6657 6753 307 398 470 :=
  r.join (j1175 r d) (j1177 r d) 6657 6753 (by decide +kernel)
theorem j1179 (r : Rules) (d : Data r) : r.good 6539 7004 439 504 389 :=
  r.join (g83_89_14_15 r d) (g89_95_13_14 r d) 6539 7004 (by decide +kernel)
theorem j1180 (r : Rules) (d : Data r) : r.good 6539 6816 401 504 563 :=
  r.join (g77_83_15_16 r d) (j1179 r d) 6539 6816 (by decide +kernel)
theorem j1181 (r : Rules) (d : Data r) : r.good 6684 6755 509 614 584 :=
  r.join (g95_101_12_13 r d) (g101_111_10_11 r d) 6684 6755 (by decide +kernel)
theorem j1182 (r : Rules) (d : Data r) : r.good 6684 6755 401 614 1147 :=
  r.join (j1180 r d) (j1181 r d) 6684 6755 (by decide +kernel)
theorem j1183 (r : Rules) (d : Data r) : r.good 6684 6753 307 614 1617 :=
  r.join (j1178 r d) (j1182 r d) 6684 6753 (by decide +kernel)
theorem j1184 (r : Rules) (d : Data r) : r.good 6697 6712 107 614 2492 :=
  r.join (j1174 r d) (j1183 r d) 6697 6712 (by decide +kernel)
theorem j1185 (r : Rules) (d : Data r) : r.good 6376 7280 743 888 889 :=
  r.join (g130_138_8_9 r d) (g138_153_7_8 r d) 6376 7280 (by decide +kernel)
theorem j1186 (r : Rules) (d : Data r) : r.good 6651 6786 617 888 1603 :=
  r.join (g111_130_9_10 r d) (j1185 r d) 6651 6786 (by decide +kernel)
theorem j1187 (r : Rules) (d : Data r) : r.good 6484 7373 1087 1622 3202 :=
  r.join (g179_199_5_6 r d) (g199_256_4_5 r d) 6484 7373 (by decide +kernel)
theorem j1188 (r : Rules) (d : Data r) : r.good 6484 7255 907 1622 4237 :=
  r.join (g153_179_6_7 r d) (j1187 r d) 6484 7255 (by decide +kernel)
theorem j1189 (r : Rules) (d : Data r) : r.good 6651 6786 617 1622 5840 :=
  r.join (j1186 r d) (j1188 r d) 6651 6786 (by decide +kernel)
theorem j1190 (r : Rules) (d : Data r) : r.good 6697 6712 107 1622 8332 :=
  r.join (j1184 r d) (j1189 r d) 6697 6712 (by decide +kernel)
theorem j1191 (r : Rules) (d : Data r) : r.good 6393 8134 1627 3674 11606 :=
  r.join (g256_320_3_4 r d) (g320_512_1_3 r d) 6393 8134 (by decide +kernel)
theorem j1192 (r : Rules) (d : Data r) : r.good 6697 6712 107 3674 19938 :=
  r.join (j1190 r d) (j1191 r d) 6697 6712 (by decide +kernel)
theorem j1193 (r : Rules) (d : Data r) : r.good 6691 7353 3677 6692 17240 :=
  r.join (g512_768_1_1 r d) (g768_862_1_1 r d) 6691 7353 (by decide +kernel)
theorem j1194 (r : Rules) (d : Data r) : r.good 6697 6712 107 6692 37178 :=
  r.join (j1192 r d) (j1193 r d) 6697 6712 (by decide +kernel)
theorem block25 (r : Rules) (d : Data r) : r.cover 6697 6711 :=
  r.finish (j1194 r d) 6697 6711 43 (by decide +kernel)
theorem j1195 (r : Rules) (d : Data r) : r.good 6683 6750 137 164 142 :=
  r.join (g31_33_48_49 r d) (j1161 r d) 6683 6750 (by decide +kernel)
theorem j1196 (r : Rules) (d : Data r) : r.good 6697 6746 137 194 259 :=
  r.join (j1195 r d) (j1165 r d) 6697 6746 (by decide +kernel)
theorem j1197 (r : Rules) (d : Data r) : r.good 6575 6747 241 264 95 :=
  r.join (g51_53_26_27 r d) (g53_55_25_26 r d) 6575 6747 (by decide +kernel)
theorem j1198 (r : Rules) (d : Data r) : r.good 6692 6747 227 264 189 :=
  r.join (g47_51_28_29 r d) (j1197 r d) 6692 6747 (by decide +kernel)
theorem j1199 (r : Rules) (d : Data r) : r.good 6463 6791 277 294 129 :=
  r.join (g57_59_23_24 r d) (g59_61_22_23 r d) 6463 6791 (by decide +kernel)
theorem j1200 (r : Rules) (d : Data r) : r.good 6504 6791 269 294 161 :=
  r.join (g55_57_24_25 r d) (j1199 r d) 6504 6791 (by decide +kernel)
theorem j1201 (r : Rules) (d : Data r) : r.good 6692 6747 227 294 350 :=
  r.join (j1198 r d) (j1200 r d) 6692 6747 (by decide +kernel)
theorem j1202 (r : Rules) (d : Data r) : r.good 6692 6747 197 294 473 :=
  r.join (j1167 r d) (j1201 r d) 6692 6747 (by decide +kernel)
theorem j1203 (r : Rules) (d : Data r) : r.good 6697 6746 137 294 732 :=
  r.join (j1196 r d) (j1202 r d) 6697 6746 (by decide +kernel)
theorem j1204 (r : Rules) (d : Data r) : r.good 6697 6730 107 294 842 :=
  r.join (j1160 r d) (j1203 r d) 6697 6730 (by decide +kernel)
theorem j1205 (r : Rules) (d : Data r) : r.good 6704 6893 367 420 240 :=
  r.join (g71_74_17_18 r d) (g74_80_16_17 r d) 6704 6893 (by decide +kernel)
theorem j1206 (r : Rules) (d : Data r) : r.good 6704 6893 349 420 341 :=
  r.join (g68_71_18_19 r d) (j1205 r d) 6704 6893 (by decide +kernel)
theorem j1207 (r : Rules) (d : Data r) : r.good 6704 6753 307 420 540 :=
  r.join (j1175 r d) (j1206 r d) 6704 6753 (by decide +kernel)
theorem j1208 (r : Rules) (d : Data r) : r.good 6523 6798 487 594 580 :=
  r.join (g91_97_12_13 r d) (g97_107_11_12 r d) 6523 6798 (by decide +kernel)
theorem j1209 (r : Rules) (d : Data r) : r.good 6470 7182 599 710 709 :=
  r.join (g107_117_10_11 r d) (g117_126_9_10 r d) 6470 7182 (by decide +kernel)
theorem j1210 (r : Rules) (d : Data r) : r.good 6523 6798 487 710 1289 :=
  r.join (j1208 r d) (j1209 r d) 6523 6798 (by decide +kernel)
theorem j1211 (r : Rules) (d : Data r) : r.good 6706 6735 421 710 1676 :=
  r.join (g80_91_14_15 r d) (j1210 r d) 6706 6735 (by decide +kernel)
theorem j1212 (r : Rules) (d : Data r) : r.good 6706 6735 307 710 2216 :=
  r.join (j1207 r d) (j1211 r d) 6706 6735 (by decide +kernel)
theorem j1213 (r : Rules) (d : Data r) : r.good 6706 6730 107 710 3058 :=
  r.join (j1204 r d) (j1212 r d) 6706 6730 (by decide +kernel)
theorem j1214 (r : Rules) (d : Data r) : r.good 6616 7189 719 938 1239 :=
  r.join (g126_143_8_9 r d) (g143_158_7_8 r d) 6616 7189 (by decide +kernel)
theorem j1215 (r : Rules) (d : Data r) : r.good 6484 7493 1103 1622 3041 :=
  r.join (g183_202_5_6 r d) (g202_256_4_5 r d) 6484 7493 (by decide +kernel)
theorem j1216 (r : Rules) (d : Data r) : r.good 6582 7493 941 1622 4040 :=
  r.join (g158_183_6_7 r d) (j1215 r d) 6582 7493 (by decide +kernel)
theorem j1217 (r : Rules) (d : Data r) : r.good 6616 7189 719 1622 5279 :=
  r.join (j1214 r d) (j1216 r d) 6616 7189 (by decide +kernel)
theorem j1218 (r : Rules) (d : Data r) : r.good 6706 6730 107 1622 8337 :=
  r.join (j1213 r d) (j1217 r d) 6706 6730 (by decide +kernel)
theorem j1219 (r : Rules) (d : Data r) : r.good 6706 6730 107 3674 19943 :=
  r.join (j1218 r d) (j1191 r d) 6706 6730 (by decide +kernel)
theorem j1220 (r : Rules) (d : Data r) : r.good 6709 7353 3677 6710 17393 :=
  r.join (g512_768_1_1 r d) (g768_865_1_1 r d) 6709 7353 (by decide +kernel)
theorem j1221 (r : Rules) (d : Data r) : r.good 6709 6730 107 6710 37336 :=
  r.join (j1219 r d) (j1220 r d) 6709 6730 (by decide +kernel)
theorem block26 (r : Rules) (d : Data r) : r.cover 6712 6726 :=
  r.finish (j1221 r d) 6712 6726 43 (by decide +kernel)
theorem j1222 (r : Rules) (d : Data r) : r.good 6649 6757 107 110 27 :=
  r.join (g26_27_62_63 r d) (g27_28_61_61 r d) 6649 6757 (by decide +kernel)
theorem j1223 (r : Rules) (d : Data r) : r.good 6667 6779 113 128 54 :=
  r.join (g28_29_59_59 r d) (g29_30_52_53 r d) 6667 6779 (by decide +kernel)
theorem j1224 (r : Rules) (d : Data r) : r.good 6681 6779 113 132 82 :=
  r.join (j1223 r d) (g30_31_51_51 r d) 6681 6779 (by decide +kernel)
theorem j1225 (r : Rules) (d : Data r) : r.good 6681 6757 107 132 109 :=
  r.join (j1222 r d) (j1224 r d) 6681 6757 (by decide +kernel)
theorem j1226 (r : Rules) (d : Data r) : r.good 6697 6746 107 294 841 :=
  r.join (j1225 r d) (j1203 r d) 6697 6746 (by decide +kernel)
theorem j1227 (r : Rules) (d : Data r) : r.good 6539 7004 421 504 493 :=
  r.join (g80_83_15_16 r d) (j1179 r d) 6539 7004 (by decide +kernel)
theorem j1228 (r : Rules) (d : Data r) : r.good 6684 6755 421 614 1077 :=
  r.join (j1227 r d) (j1181 r d) 6684 6755 (by decide +kernel)
theorem j1229 (r : Rules) (d : Data r) : r.good 6704 6753 307 614 1617 :=
  r.join (j1207 r d) (j1228 r d) 6704 6753 (by decide +kernel)
theorem j1230 (r : Rules) (d : Data r) : r.good 6704 6746 107 614 2458 :=
  r.join (j1226 r d) (j1229 r d) 6704 6746 (by decide +kernel)
theorem j1231 (r : Rules) (d : Data r) : r.good 6704 6746 107 1622 8298 :=
  r.join (j1230 r d) (j1189 r d) 6704 6746 (by decide +kernel)
theorem j1232 (r : Rules) (d : Data r) : r.good 6704 6746 107 3674 19904 :=
  r.join (j1231 r d) (j1191 r d) 6704 6746 (by decide +kernel)
theorem j1233 (r : Rules) (d : Data r) : r.good 6719 7353 3677 6720 17444 :=
  r.join (g512_768_1_1 r d) (g768_866_1_1 r d) 6719 7353 (by decide +kernel)
theorem j1234 (r : Rules) (d : Data r) : r.good 6719 6746 107 6720 37348 :=
  r.join (j1232 r d) (j1233 r d) 6719 6746 (by decide +kernel)
theorem block27 (r : Rules) (d : Data r) : r.cover 6727 6742 :=
  r.finish (j1234 r d) 6727 6742 43 (by decide +kernel)
theorem j1235 (r : Rules) (d : Data r) : r.good 6741 6757 107 110 53 :=
  r.join (g26_27_63_63 r d) (g27_28_61_61 r d) 6741 6757 (by decide +kernel)
theorem j1236 (r : Rules) (d : Data r) : r.good 6731 6779 113 128 54 :=
  r.join (g28_29_59_59 r d) (g29_30_53_53 r d) 6731 6779 (by decide +kernel)
theorem j1237 (r : Rules) (d : Data r) : r.good 6731 6779 113 132 82 :=
  r.join (j1236 r d) (g30_31_51_51 r d) 6731 6779 (by decide +kernel)
theorem j1238 (r : Rules) (d : Data r) : r.good 6741 6757 107 132 135 :=
  r.join (j1235 r d) (j1237 r d) 6741 6757 (by decide +kernel)
theorem j1239 (r : Rules) (d : Data r) : r.good 6644 6853 149 158 86 :=
  r.join (g33_35_44_45 r d) (g35_36_42_43 r d) 6644 6853 (by decide +kernel)
theorem j1240 (r : Rules) (d : Data r) : r.good 6672 6849 137 158 142 :=
  r.join (g31_33_48_49 r d) (j1239 r d) 6672 6849 (by decide +kernel)
theorem j1241 (r : Rules) (d : Data r) : r.good 6680 6845 163 174 58 :=
  r.join (g36_38_40_41 r d) (g38_39_38_39 r d) 6680 6845 (by decide +kernel)
theorem j1242 (r : Rules) (d : Data r) : r.good 6697 6801 179 194 59 :=
  r.join (g39_41_37_37 r d) (g41_43_34_35 r d) 6697 6801 (by decide +kernel)
theorem j1243 (r : Rules) (d : Data r) : r.good 6697 6801 163 194 117 :=
  r.join (j1241 r d) (j1242 r d) 6697 6801 (by decide +kernel)
theorem j1244 (r : Rules) (d : Data r) : r.good 6697 6801 137 194 259 :=
  r.join (j1240 r d) (j1243 r d) 6697 6801 (by decide +kernel)
theorem j1245 (r : Rules) (d : Data r) : r.good 6583 6912 211 228 92 :=
  r.join (g45_46_31_32 r d) (g46_48_29_30 r d) 6583 6912 (by decide +kernel)
theorem j1246 (r : Rules) (d : Data r) : r.good 6583 6894 197 228 153 :=
  r.join (g43_45_33_34 r d) (j1245 r d) 6583 6894 (by decide +kernel)
theorem j1247 (r : Rules) (d : Data r) : r.good 6524 6869 229 242 93 :=
  r.join (g48_50_28_29 r d) (g50_52_27_28 r d) 6524 6869 (by decide +kernel)
theorem j1248 (r : Rules) (d : Data r) : r.good 6725 6776 229 270 157 :=
  r.join (j1247 r d) (g52_56_25_26 r d) 6725 6776 (by decide +kernel)
theorem j1249 (r : Rules) (d : Data r) : r.good 6739 6774 271 294 161 :=
  r.join (g56_60_23_24 r d) (g60_61_23_23 r d) 6739 6774 (by decide +kernel)
theorem j1250 (r : Rules) (d : Data r) : r.good 6739 6774 229 294 318 :=
  r.join (j1248 r d) (j1249 r d) 6739 6774 (by decide +kernel)
theorem j1251 (r : Rules) (d : Data r) : r.good 6739 6774 197 294 471 :=
  r.join (j1246 r d) (j1250 r d) 6739 6774 (by decide +kernel)
theorem j1252 (r : Rules) (d : Data r) : r.good 6739 6774 137 294 730 :=
  r.join (j1244 r d) (j1251 r d) 6739 6774 (by decide +kernel)
theorem j1253 (r : Rules) (d : Data r) : r.good 6741 6757 107 294 865 :=
  r.join (j1238 r d) (j1252 r d) 6741 6757 (by decide +kernel)
theorem j1254 (r : Rules) (d : Data r) : r.good 6657 6950 307 348 166 :=
  r.join (g61_65_21_22 r d) (g65_68_19_20 r d) 6657 6950 (by decide +kernel)
theorem j1255 (r : Rules) (d : Data r) : r.good 6704 6893 307 420 507 :=
  r.join (j1254 r d) (j1206 r d) 6704 6893 (by decide +kernel)
theorem j1256 (r : Rules) (d : Data r) : r.good 6735 6854 421 488 387 :=
  r.join (g80_86_15_16 r d) (g86_92_13_14 r d) 6735 6854 (by decide +kernel)
theorem j1257 (r : Rules) (d : Data r) : r.good 6589 6873 491 600 581 :=
  r.join (g92_98_12_13 r d) (g98_108_11_12 r d) 6589 6873 (by decide +kernel)
theorem j1258 (r : Rules) (d : Data r) : r.good 6530 7211 601 720 710 :=
  r.join (g108_118_10_11 r d) (g118_127_9_10 r d) 6530 7211 (by decide +kernel)
theorem j1259 (r : Rules) (d : Data r) : r.good 6589 6873 491 720 1291 :=
  r.join (j1257 r d) (j1258 r d) 6589 6873 (by decide +kernel)
theorem j1260 (r : Rules) (d : Data r) : r.good 6735 6854 421 720 1678 :=
  r.join (j1256 r d) (j1259 r d) 6735 6854 (by decide +kernel)
theorem j1261 (r : Rules) (d : Data r) : r.good 6735 6854 307 720 2185 :=
  r.join (j1255 r d) (j1260 r d) 6735 6854 (by decide +kernel)
theorem j1262 (r : Rules) (d : Data r) : r.good 6741 6757 107 720 3050 :=
  r.join (j1253 r d) (j1261 r d) 6741 6757 (by decide +kernel)
theorem j1263 (r : Rules) (d : Data r) : r.good 6632 7269 727 938 1201 :=
  r.join (g127_144_8_9 r d) (g144_158_7_8 r d) 6632 7269 (by decide +kernel)
theorem j1264 (r : Rules) (d : Data r) : r.good 6632 7269 727 1622 5241 :=
  r.join (j1263 r d) (j1216 r d) 6632 7269 (by decide +kernel)
theorem j1265 (r : Rules) (d : Data r) : r.good 6741 6757 107 1622 8291 :=
  r.join (j1262 r d) (j1264 r d) 6741 6757 (by decide +kernel)
theorem j1266 (r : Rules) (d : Data r) : r.good 6741 6757 107 3674 19897 :=
  r.join (j1265 r d) (j1191 r d) 6741 6757 (by decide +kernel)
theorem j1267 (r : Rules) (d : Data r) : r.good 6737 7353 3677 6738 17546 :=
  r.join (g512_768_1_1 r d) (g768_868_1_1 r d) 6737 7353 (by decide +kernel)
theorem j1268 (r : Rules) (d : Data r) : r.good 6741 6757 107 6738 37443 :=
  r.join (j1266 r d) (j1267 r d) 6741 6757 (by decide +kernel)
theorem block28 (r : Rules) (d : Data r) : r.cover 6743 6757 :=
  r.finish (j1268 r d) 6743 6757 43 (by decide +kernel)
theorem j1269 (r : Rules) (d : Data r) : r.good 6758 6847 107 110 53 :=
  r.join (g26_27_63_63 r d) (g27_28_62_62 r d) 6758 6847 (by decide +kernel)
theorem j1270 (r : Rules) (d : Data r) : r.good 6713 6811 131 138 56 :=
  r.join (g30_31_51_51 r d) (g31_32_49_49 r d) 6713 6811 (by decide +kernel)
theorem j1271 (r : Rules) (d : Data r) : r.good 6731 6779 113 138 110 :=
  r.join (j1236 r d) (j1270 r d) 6731 6779 (by decide +kernel)
theorem j1272 (r : Rules) (d : Data r) : r.good 6758 6779 107 138 163 :=
  r.join (j1269 r d) (j1271 r d) 6758 6779 (by decide +kernel)
theorem j1273 (r : Rules) (d : Data r) : r.good 6705 6810 139 150 56 :=
  r.join (g32_33_48_48 r d) (g33_34_45_45 r d) 6705 6810 (by decide +kernel)
theorem j1274 (r : Rules) (d : Data r) : r.good 6751 6794 151 158 57 :=
  r.join (g34_35_44_44 r d) (g35_36_43_43 r d) 6751 6794 (by decide +kernel)
theorem j1275 (r : Rules) (d : Data r) : r.good 6751 6794 139 158 113 :=
  r.join (j1273 r d) (j1274 r d) 6751 6794 (by decide +kernel)
theorem j1276 (r : Rules) (d : Data r) : r.good 6683 6845 163 168 29 :=
  r.join (g36_37_41_41 r d) (g37_38_40_40 r d) 6683 6845 (by decide +kernel)
theorem j1277 (r : Rules) (d : Data r) : r.good 6747 6845 163 174 58 :=
  r.join (j1276 r d) (g38_39_39_39 r d) 6747 6845 (by decide +kernel)
theorem j1278 (r : Rules) (d : Data r) : r.good 6751 6794 139 174 171 :=
  r.join (j1275 r d) (j1277 r d) 6751 6794 (by decide +kernel)
theorem j1279 (r : Rules) (d : Data r) : r.good 6755 6875 191 198 60 :=
  r.join (g41_43_35_35 r d) (g43_44_34_34 r d) 6755 6875 (by decide +kernel)
theorem j1280 (r : Rules) (d : Data r) : r.good 6755 6801 179 198 89 :=
  r.join (g39_41_37_37 r d) (j1279 r d) 6755 6801 (by decide +kernel)
theorem j1281 (r : Rules) (d : Data r) : r.good 6752 6962 199 212 60 :=
  r.join (g44_45_33_34 r d) (g45_46_32_32 r d) 6752 6962 (by decide +kernel)
theorem j1282 (r : Rules) (d : Data r) : r.good 6752 6912 199 224 91 :=
  r.join (j1281 r d) (g46_47_30_30 r d) 6752 6912 (by decide +kernel)
theorem j1283 (r : Rules) (d : Data r) : r.good 6755 6801 179 224 180 :=
  r.join (j1280 r d) (j1282 r d) 6755 6801 (by decide +kernel)
theorem j1284 (r : Rules) (d : Data r) : r.good 6755 6794 139 224 351 :=
  r.join (j1278 r d) (j1283 r d) 6755 6794 (by decide +kernel)
theorem j1285 (r : Rules) (d : Data r) : r.good 6757 6809 227 234 93 :=
  r.join (g47_49_29_29 r d) (g49_50_29_29 r d) 6757 6809 (by decide +kernel)
theorem j1286 (r : Rules) (d : Data r) : r.good 6725 6776 251 270 64 :=
  r.join (g52_54_26_26 r d) (g54_56_25_25 r d) 6725 6776 (by decide +kernel)
theorem j1287 (r : Rules) (d : Data r) : r.good 6748 6776 239 270 95 :=
  r.join (g50_52_28_28 r d) (j1286 r d) 6748 6776 (by decide +kernel)
theorem j1288 (r : Rules) (d : Data r) : r.good 6757 6776 227 270 188 :=
  r.join (j1285 r d) (j1287 r d) 6757 6776 (by decide +kernel)
theorem j1289 (r : Rules) (d : Data r) : r.good 6744 6774 271 282 96 :=
  r.join (g56_58_24_24 r d) (g58_59_24_24 r d) 6744 6774 (by decide +kernel)
theorem j1290 (r : Rules) (d : Data r) : r.good 6754 6841 307 314 99 :=
  r.join (g61_62_22_22 r d) (g62_64_21_21 r d) 6754 6841 (by decide +kernel)
theorem j1291 (r : Rules) (d : Data r) : r.good 6754 6791 283 314 164 :=
  r.join (g59_61_23_23 r d) (j1290 r d) 6754 6791 (by decide +kernel)
theorem j1292 (r : Rules) (d : Data r) : r.good 6754 6774 271 314 260 :=
  r.join (j1289 r d) (j1291 r d) 6754 6774 (by decide +kernel)
theorem j1293 (r : Rules) (d : Data r) : r.good 6757 6774 227 314 448 :=
  r.join (j1288 r d) (j1292 r d) 6757 6774 (by decide +kernel)
theorem j1294 (r : Rules) (d : Data r) : r.good 6757 6774 139 314 799 :=
  r.join (j1284 r d) (j1293 r d) 6757 6774 (by decide +kernel)
theorem j1295 (r : Rules) (d : Data r) : r.good 6758 6774 107 314 962 :=
  r.join (j1272 r d) (j1294 r d) 6758 6774 (by decide +kernel)
theorem j1296 (r : Rules) (d : Data r) : r.good 6740 6950 317 338 100 :=
  r.join (g64_65_21_21 r d) (g65_67_20_20 r d) 6740 6950 (by decide +kernel)
theorem j1297 (r : Rules) (d : Data r) : r.good 6740 6939 317 354 201 :=
  r.join (j1296 r d) (g67_70_19_19 r d) 6740 6939 (by decide +kernel)
theorem j1298 (r : Rules) (d : Data r) : r.good 6714 6820 359 390 170 :=
  r.join (g70_73_18_18 r d) (g73_76_17_17 r d) 6714 6820 (by decide +kernel)
theorem j1299 (r : Rules) (d : Data r) : r.good 6749 6816 397 420 103 :=
  r.join (g76_77_17_17 r d) (g77_80_16_16 r d) 6749 6816 (by decide +kernel)
theorem j1300 (r : Rules) (d : Data r) : r.good 6749 6816 359 420 273 :=
  r.join (j1298 r d) (j1299 r d) 6749 6816 (by decide +kernel)
theorem j1301 (r : Rules) (d : Data r) : r.good 6749 6816 317 420 474 :=
  r.join (j1297 r d) (j1300 r d) 6749 6816 (by decide +kernel)
theorem j1302 (r : Rules) (d : Data r) : r.good 6736 6895 421 440 139 :=
  r.join (g80_81_16_16 r d) (g81_84_15_15 r d) 6736 6895 (by decide +kernel)
theorem j1303 (r : Rules) (d : Data r) : r.good 6736 6895 421 450 209 :=
  r.join (j1302 r d) (g84_86_15_15 r d) 6736 6895 (by decide +kernel)
theorem j1304 (r : Rules) (d : Data r) : r.good 6706 6854 457 480 177 :=
  r.join (g86_89_14_14 r d) (g89_91_14_14 r d) 6706 6854 (by decide +kernel)
theorem j1305 (r : Rules) (d : Data r) : r.good 6617 6817 487 510 178 :=
  r.join (g91_94_13_13 r d) (g94_96_13_13 r d) 6617 6817 (by decide +kernel)
theorem j1306 (r : Rules) (d : Data r) : r.good 6706 6817 457 510 355 :=
  r.join (j1304 r d) (j1305 r d) 6706 6817 (by decide +kernel)
theorem j1307 (r : Rules) (d : Data r) : r.good 6736 6817 421 510 564 :=
  r.join (j1303 r d) (j1306 r d) 6736 6817 (by decide +kernel)
theorem j1308 (r : Rules) (d : Data r) : r.good 6749 6816 317 510 1038 :=
  r.join (j1301 r d) (j1307 r d) 6749 6816 (by decide +kernel)
theorem j1309 (r : Rules) (d : Data r) : r.good 6756 6772 521 564 217 :=
  r.join (g96_101_12_12 r d) (g101_102_12_12 r d) 6756 6772 (by decide +kernel)
theorem j1310 (r : Rules) (d : Data r) : r.good 6743 7187 599 614 147 :=
  r.join (g107_110_11_11 r d) (g110_111_11_11 r d) 6743 7187 (by decide +kernel)
theorem j1311 (r : Rules) (d : Data r) : r.good 6743 6827 569 614 330 :=
  r.join (g102_107_11_11 r d) (j1310 r d) 6743 6827 (by decide +kernel)
theorem j1312 (r : Rules) (d : Data r) : r.good 6756 6772 521 614 547 :=
  r.join (j1309 r d) (j1311 r d) 6756 6772 (by decide +kernel)
theorem j1313 (r : Rules) (d : Data r) : r.good 6730 6786 617 678 410 :=
  r.join (g111_121_10_10 r d) (g121_122_9_10 r d) 6730 6786 (by decide +kernel)
theorem j1314 (r : Rules) (d : Data r) : r.good 6756 6772 521 678 957 :=
  r.join (j1312 r d) (j1313 r d) 6756 6772 (by decide +kernel)
theorem j1315 (r : Rules) (d : Data r) : r.good 6756 6772 317 678 1995 :=
  r.join (j1308 r d) (j1314 r d) 6756 6772 (by decide +kernel)
theorem j1316 (r : Rules) (d : Data r) : r.good 6758 6772 107 678 2957 :=
  r.join (j1295 r d) (j1315 r d) 6758 6772 (by decide +kernel)
theorem j1317 (r : Rules) (d : Data r) : r.good 6488 6812 751 812 345 :=
  r.join (g131_132_8_9 r d) (g132_140_8_8 r d) 6488 6812 (by decide +kernel)
theorem j1318 (r : Rules) (d : Data r) : r.good 6687 6812 683 812 686 :=
  r.join (g122_131_9_9 r d) (j1317 r d) 6687 6812 (by decide +kernel)
theorem j1319 (r : Rules) (d : Data r) : r.good 6712 6823 839 942 586 :=
  r.join (g144_145_8_8 r d) (g145_159_7_7 r d) 6712 6823 (by decide +kernel)
theorem j1320 (r : Rules) (d : Data r) : r.good 6712 6823 821 942 741 :=
  r.join (g140_144_8_8 r d) (j1319 r d) 6712 6823 (by decide +kernel)
theorem j1321 (r : Rules) (d : Data r) : r.good 6712 6823 821 954 820 :=
  r.join (j1320 r d) (g159_161_7_7 r d) 6712 6823 (by decide +kernel)
theorem j1322 (r : Rules) (d : Data r) : r.good 6712 6812 683 954 1506 :=
  r.join (j1318 r d) (j1321 r d) 6712 6812 (by decide +kernel)
theorem j1323 (r : Rules) (d : Data r) : r.good 6738 6796 971 1124 1002 :=
  r.join (g162_186_6_6 r d) (g186_187_6_6 r d) 6738 6796 (by decide +kernel)
theorem j1324 (r : Rules) (d : Data r) : r.good 6738 6796 967 1124 1041 :=
  r.join (g161_162_6_7 r d) (j1323 r d) 6738 6796 (by decide +kernel)
theorem j1325 (r : Rules) (d : Data r) : r.good 6515 6773 1129 1304 1025 :=
  r.join (g187_205_5_5 r d) (g205_212_5_5 r d) 6515 6773 (by decide +kernel)
theorem j1326 (r : Rules) (d : Data r) : r.good 6635 7841 1307 1328 165 :=
  r.join (g212_215_5_5 r d) (g215_216_5_5 r d) 6635 7841 (by decide +kernel)
theorem j1327 (r : Rules) (d : Data r) : r.good 6635 6804 1307 1622 1852 :=
  r.join (j1326 r d) (g216_256_4_4 r d) 6635 6804 (by decide +kernel)
theorem j1328 (r : Rules) (d : Data r) : r.good 6635 6773 1129 1622 2877 :=
  r.join (j1325 r d) (j1327 r d) 6635 6773 (by decide +kernel)
theorem j1329 (r : Rules) (d : Data r) : r.good 6738 6773 967 1622 3918 :=
  r.join (j1324 r d) (j1328 r d) 6738 6773 (by decide +kernel)
theorem j1330 (r : Rules) (d : Data r) : r.good 6738 6773 683 1622 5424 :=
  r.join (j1322 r d) (j1329 r d) 6738 6773 (by decide +kernel)
theorem j1331 (r : Rules) (d : Data r) : r.good 6758 6772 107 1622 8381 :=
  r.join (j1316 r d) (j1330 r d) 6758 6772 (by decide +kernel)
theorem j1332 (r : Rules) (d : Data r) : r.good 6676 8334 1667 1694 127 :=
  r.join (g260_262_4_4 r d) (g262_263_3_4 r d) 6676 8334 (by decide +kernel)
theorem j1333 (r : Rules) (d : Data r) : r.good 6676 8134 1627 1694 297 :=
  r.join (g256_260_4_4 r d) (j1332 r d) 6676 8134 (by decide +kernel)
theorem j1334 (r : Rules) (d : Data r) : r.good 6753 8811 2203 2252 355 :=
  r.join (g326_332_3_3 r d) (g332_334_3_3 r d) 6753 8811 (by decide +kernel)
theorem j1335 (r : Rules) (d : Data r) : r.good 6753 6787 1697 2252 3106 :=
  r.join (g263_326_3_3 r d) (j1334 r d) 6753 6787 (by decide +kernel)
theorem j1336 (r : Rules) (d : Data r) : r.good 6753 6787 1627 2252 3403 :=
  r.join (j1333 r d) (j1335 r d) 6753 6787 (by decide +kernel)
theorem j1337 (r : Rules) (d : Data r) : r.good 6658 6800 2267 3330 6127 :=
  r.join (g334_423_2_2 r d) (g423_468_2_2 r d) 6658 6800 (by decide +kernel)
theorem j1338 (r : Rules) (d : Data r) : r.good 6746 9992 3331 3374 327 :=
  r.join (g468_474_2_2 r d) (g474_475_2_2 r d) 6746 9992 (by decide +kernel)
theorem j1339 (r : Rules) (d : Data r) : r.good 6746 6777 3331 3674 2071 :=
  r.join (j1338 r d) (g475_512_1_1 r d) 6746 6777 (by decide +kernel)
theorem j1340 (r : Rules) (d : Data r) : r.good 6746 6777 2267 3674 8198 :=
  r.join (j1337 r d) (j1339 r d) 6746 6777 (by decide +kernel)
theorem j1341 (r : Rules) (d : Data r) : r.good 6753 6777 1627 3674 11601 :=
  r.join (j1336 r d) (j1340 r d) 6753 6777 (by decide +kernel)
theorem j1342 (r : Rules) (d : Data r) : r.good 6758 6772 107 3674 19982 :=
  r.join (j1331 r d) (j1341 r d) 6758 6772 (by decide +kernel)
theorem j1343 (r : Rules) (d : Data r) : r.good 6758 6772 107 6738 37528 :=
  r.join (j1342 r d) (j1267 r d) 6758 6772 (by decide +kernel)
theorem block29 (r : Rules) (d : Data r) : r.cover 6758 6772 :=
  r.finish (j1343 r d) 6758 6772 43 (by decide +kernel)
theorem j1344 (r : Rules) (d : Data r) : r.good 6731 6857 113 128 54 :=
  r.join (g28_29_59_60 r d) (g29_30_53_53 r d) 6731 6857 (by decide +kernel)
theorem j1345 (r : Rules) (d : Data r) : r.good 6731 6811 113 138 110 :=
  r.join (j1344 r d) (j1270 r d) 6731 6811 (by decide +kernel)
theorem j1346 (r : Rules) (d : Data r) : r.good 6758 6811 107 138 163 :=
  r.join (j1269 r d) (j1345 r d) 6758 6811 (by decide +kernel)
theorem j1347 (r : Rules) (d : Data r) : r.good 6755 6801 179 194 59 :=
  r.join (g39_41_37_37 r d) (g41_43_35_35 r d) 6755 6801 (by decide +kernel)
theorem j1348 (r : Rules) (d : Data r) : r.good 6752 6912 211 224 61 :=
  r.join (g45_46_32_32 r d) (g46_47_30_30 r d) 6752 6912 (by decide +kernel)
theorem j1349 (r : Rules) (d : Data r) : r.good 6766 6894 197 224 122 :=
  r.join (g43_45_34_34 r d) (j1348 r d) 6766 6894 (by decide +kernel)
theorem j1350 (r : Rules) (d : Data r) : r.good 6766 6801 179 224 181 :=
  r.join (j1347 r d) (j1349 r d) 6766 6801 (by decide +kernel)
theorem j1351 (r : Rules) (d : Data r) : r.good 6766 6794 139 224 352 :=
  r.join (j1278 r d) (j1350 r d) 6766 6794 (by decide +kernel)
theorem j1352 (r : Rules) (d : Data r) : r.good 6682 6938 251 258 32 :=
  r.join (g52_53_26_27 r d) (g53_54_26_26 r d) 6682 6938 (by decide +kernel)
theorem j1353 (r : Rules) (d : Data r) : r.good 6748 6930 239 258 63 :=
  r.join (g50_52_28_28 r d) (j1352 r d) 6748 6930 (by decide +kernel)
theorem j1354 (r : Rules) (d : Data r) : r.good 6757 6809 227 258 156 :=
  r.join (j1285 r d) (j1353 r d) 6757 6809 (by decide +kernel)
theorem j1355 (r : Rules) (d : Data r) : r.good 6744 6924 271 282 96 :=
  r.join (g56_57_24_25 r d) (g57_59_24_24 r d) 6744 6924 (by decide +kernel)
theorem j1356 (r : Rules) (d : Data r) : r.good 6754 6791 271 314 260 :=
  r.join (j1355 r d) (j1291 r d) 6754 6791 (by decide +kernel)
theorem j1357 (r : Rules) (d : Data r) : r.good 6754 6791 263 314 292 :=
  r.join (g54_56_25_25 r d) (j1356 r d) 6754 6791 (by decide +kernel)
theorem j1358 (r : Rules) (d : Data r) : r.good 6757 6791 227 314 448 :=
  r.join (j1354 r d) (j1357 r d) 6757 6791 (by decide +kernel)
theorem j1359 (r : Rules) (d : Data r) : r.good 6766 6791 139 314 800 :=
  r.join (j1351 r d) (j1358 r d) 6766 6791 (by decide +kernel)
theorem j1360 (r : Rules) (d : Data r) : r.good 6766 6791 107 314 963 :=
  r.join (j1346 r d) (j1359 r d) 6766 6791 (by decide +kernel)
theorem j1361 (r : Rules) (d : Data r) : r.good 6736 6854 421 480 386 :=
  r.join (j1303 r d) (j1304 r d) 6736 6854 (by decide +kernel)
theorem j1362 (r : Rules) (d : Data r) : r.good 6749 6816 317 480 860 :=
  r.join (j1301 r d) (j1361 r d) 6749 6816 (by decide +kernel)
theorem j1363 (r : Rules) (d : Data r) : r.good 6773 6798 487 564 396 :=
  r.join (g91_97_13_13 r d) (g97_102_12_12 r d) 6773 6798 (by decide +kernel)
theorem j1364 (r : Rules) (d : Data r) : r.good 6677 6827 569 608 293 :=
  r.join (g102_107_11_11 r d) (g107_110_11_11 r d) 6677 6827 (by decide +kernel)
theorem j1365 (r : Rules) (d : Data r) : r.good 6773 6798 487 608 689 :=
  r.join (j1363 r d) (j1364 r d) 6773 6798 (by decide +kernel)
theorem j1366 (r : Rules) (d : Data r) : r.good 6743 7355 613 618 74 :=
  r.join (g110_111_11_11 r d) (g111_112_10_11 r d) 6743 7355 (by decide +kernel)
theorem j1367 (r : Rules) (d : Data r) : r.good 6770 6808 619 678 373 :=
  r.join (g112_121_10_10 r d) (g121_122_10_10 r d) 6770 6808 (by decide +kernel)
theorem j1368 (r : Rules) (d : Data r) : r.good 6770 6808 613 678 447 :=
  r.join (j1366 r d) (j1367 r d) 6770 6808 (by decide +kernel)
theorem j1369 (r : Rules) (d : Data r) : r.good 6773 6798 487 678 1136 :=
  r.join (j1365 r d) (j1368 r d) 6773 6798 (by decide +kernel)
theorem j1370 (r : Rules) (d : Data r) : r.good 6773 6798 317 678 1996 :=
  r.join (j1362 r d) (j1369 r d) 6773 6798 (by decide +kernel)
theorem j1371 (r : Rules) (d : Data r) : r.good 6773 6791 107 678 2959 :=
  r.join (j1360 r d) (j1370 r d) 6773 6791 (by decide +kernel)
theorem j1372 (r : Rules) (d : Data r) : r.good 6759 6829 683 752 379 :=
  r.join (g122_131_9_9 r d) (g131_132_9_9 r d) 6759 6829 (by decide +kernel)
theorem j1373 (r : Rules) (d : Data r) : r.good 6632 6812 757 830 462 :=
  r.join (g132_140_8_8 r d) (g140_144_8_8 r d) 6632 6812 (by decide +kernel)
theorem j1374 (r : Rules) (d : Data r) : r.good 6759 6812 683 830 841 :=
  r.join (j1372 r d) (j1373 r d) 6759 6812 (by decide +kernel)
theorem j1375 (r : Rules) (d : Data r) : r.good 6769 7575 947 968 118 :=
  r.join (g159_161_7_7 r d) (g161_162_7_7 r d) 6769 7575 (by decide +kernel)
theorem j1376 (r : Rules) (d : Data r) : r.good 6769 6823 839 968 704 :=
  r.join (j1319 r d) (j1375 r d) 6769 6823 (by decide +kernel)
theorem j1377 (r : Rules) (d : Data r) : r.good 6769 6812 683 968 1545 :=
  r.join (j1374 r d) (j1376 r d) 6769 6812 (by decide +kernel)
theorem j1378 (r : Rules) (d : Data r) : r.good 6738 7860 1123 1130 80 :=
  r.join (g186_187_6_6 r d) (g187_188_5_6 r d) 6738 7860 (by decide +kernel)
theorem j1379 (r : Rules) (d : Data r) : r.good 6738 6796 971 1130 1042 :=
  r.join (g162_186_6_6 r d) (j1378 r d) 6738 6796 (by decide +kernel)
theorem j1380 (r : Rules) (d : Data r) : r.good 6515 6905 1151 1304 985 :=
  r.join (g188_205_5_5 r d) (g205_212_5_5 r d) 6515 6905 (by decide +kernel)
theorem j1381 (r : Rules) (d : Data r) : r.good 6635 6804 1151 1622 2837 :=
  r.join (j1380 r d) (j1327 r d) 6635 6804 (by decide +kernel)
theorem j1382 (r : Rules) (d : Data r) : r.good 6738 6796 971 1622 3879 :=
  r.join (j1379 r d) (j1381 r d) 6738 6796 (by decide +kernel)
theorem j1383 (r : Rules) (d : Data r) : r.good 6769 6796 683 1622 5424 :=
  r.join (j1377 r d) (j1382 r d) 6769 6796 (by decide +kernel)
theorem j1384 (r : Rules) (d : Data r) : r.good 6773 6791 107 1622 8383 :=
  r.join (j1371 r d) (j1383 r d) 6773 6791 (by decide +kernel)
theorem j1385 (r : Rules) (d : Data r) : r.good 6772 8334 1667 1694 127 :=
  r.join (g260_262_4_4 r d) (g262_263_4_4 r d) 6772 8334 (by decide +kernel)
theorem j1386 (r : Rules) (d : Data r) : r.good 6772 8134 1627 1694 297 :=
  r.join (g256_260_4_4 r d) (j1385 r d) 6772 8134 (by decide +kernel)
theorem j1387 (r : Rules) (d : Data r) : r.good 6772 6787 1627 2252 3403 :=
  r.join (j1386 r d) (j1335 r d) 6772 6787 (by decide +kernel)
theorem j1388 (r : Rules) (d : Data r) : r.good 6742 8858 2953 3372 2372 :=
  r.join (g423_468_2_2 r d) (g468_474_2_2 r d) 6742 8858 (by decide +kernel)
theorem j1389 (r : Rules) (d : Data r) : r.good 6742 6800 2267 3372 6408 :=
  r.join (g334_423_2_2 r d) (j1388 r d) 6742 6800 (by decide +kernel)
theorem j1390 (r : Rules) (d : Data r) : r.good 6746 10118 3373 3390 92 :=
  r.join (g474_475_2_2 r d) (g475_476_1_2 r d) 6746 10118 (by decide +kernel)
theorem j1391 (r : Rules) (d : Data r) : r.good 6746 10118 3373 3392 138 :=
  r.join (j1390 r d) (g476_477_1_2 r d) 6746 10118 (by decide +kernel)
theorem j1392 (r : Rules) (d : Data r) : r.good 6746 6813 3373 3674 1788 :=
  r.join (j1391 r d) (g477_512_1_1 r d) 6746 6813 (by decide +kernel)
theorem j1393 (r : Rules) (d : Data r) : r.good 6746 6800 2267 3674 8196 :=
  r.join (j1389 r d) (j1392 r d) 6746 6800 (by decide +kernel)
theorem j1394 (r : Rules) (d : Data r) : r.good 6772 6787 1627 3674 11599 :=
  r.join (j1387 r d) (j1393 r d) 6772 6787 (by decide +kernel)
theorem j1395 (r : Rules) (d : Data r) : r.good 6773 6787 107 3674 19982 :=
  r.join (j1384 r d) (j1394 r d) 6773 6787 (by decide +kernel)
theorem j1396 (r : Rules) (d : Data r) : r.good 6763 7353 3677 6764 17647 :=
  r.join (g512_768_1_1 r d) (g768_870_1_1 r d) 6763 7353 (by decide +kernel)
theorem j1397 (r : Rules) (d : Data r) : r.good 6773 6787 107 6764 37629 :=
  r.join (j1395 r d) (j1396 r d) 6773 6787 (by decide +kernel)
theorem block30 (r : Rules) (d : Data r) : r.cover 6773 6787 :=
  r.finish (j1397 r d) 6773 6787 43 (by decide +kernel)
theorem j1398 (r : Rules) (d : Data r) : r.good 6780 6857 113 128 54 :=
  r.join (g28_29_60_60 r d) (g29_30_53_53 r d) 6780 6857 (by decide +kernel)
theorem j1399 (r : Rules) (d : Data r) : r.good 6713 6849 131 138 56 :=
  r.join (g30_31_51_52 r d) (g31_32_49_49 r d) 6713 6849 (by decide +kernel)
theorem j1400 (r : Rules) (d : Data r) : r.good 6780 6849 113 138 110 :=
  r.join (j1398 r d) (j1399 r d) 6780 6849 (by decide +kernel)
theorem j1401 (r : Rules) (d : Data r) : r.good 6780 6847 107 138 163 :=
  r.join (j1269 r d) (j1400 r d) 6780 6847 (by decide +kernel)
theorem j1402 (r : Rules) (d : Data r) : r.good 6705 6853 139 150 56 :=
  r.join (g32_33_48_49 r d) (g33_34_45_45 r d) 6705 6853 (by decide +kernel)
theorem j1403 (r : Rules) (d : Data r) : r.good 6751 6907 151 158 57 :=
  r.join (g34_35_44_45 r d) (g35_36_43_43 r d) 6751 6907 (by decide +kernel)
theorem j1404 (r : Rules) (d : Data r) : r.good 6751 6853 139 158 113 :=
  r.join (j1402 r d) (j1403 r d) 6751 6853 (by decide +kernel)
theorem j1405 (r : Rules) (d : Data r) : r.good 6747 6919 173 180 29 :=
  r.join (g38_39_39_39 r d) (g39_40_37_38 r d) 6747 6919 (by decide +kernel)
theorem j1406 (r : Rules) (d : Data r) : r.good 6747 6845 163 180 58 :=
  r.join (j1276 r d) (j1405 r d) 6747 6845 (by decide +kernel)
theorem j1407 (r : Rules) (d : Data r) : r.good 6751 6845 139 180 171 :=
  r.join (j1404 r d) (j1406 r d) 6751 6845 (by decide +kernel)
theorem j1408 (r : Rules) (d : Data r) : r.good 6755 6875 181 194 59 :=
  r.join (g40_41_37_37 r d) (g41_43_35_35 r d) 6755 6875 (by decide +kernel)
theorem j1409 (r : Rules) (d : Data r) : r.good 6766 6894 197 212 91 :=
  r.join (g43_45_34_34 r d) (g45_46_32_32 r d) 6766 6894 (by decide +kernel)
theorem j1410 (r : Rules) (d : Data r) : r.good 6690 6912 223 228 62 :=
  r.join (g46_47_30_30 r d) (g47_48_29_30 r d) 6690 6912 (by decide +kernel)
theorem j1411 (r : Rules) (d : Data r) : r.good 6766 6894 197 228 153 :=
  r.join (j1409 r d) (j1410 r d) 6766 6894 (by decide +kernel)
theorem j1412 (r : Rules) (d : Data r) : r.good 6766 6875 181 228 212 :=
  r.join (j1408 r d) (j1411 r d) 6766 6875 (by decide +kernel)
theorem j1413 (r : Rules) (d : Data r) : r.good 6766 6845 139 228 383 :=
  r.join (j1407 r d) (j1412 r d) 6766 6845 (by decide +kernel)
theorem j1414 (r : Rules) (d : Data r) : r.good 6757 6869 229 242 93 :=
  r.join (g48_50_29_29 r d) (g50_52_28_28 r d) 6757 6869 (by decide +kernel)
theorem j1415 (r : Rules) (d : Data r) : r.good 6777 6938 251 258 32 :=
  r.join (g52_53_27_27 r d) (g53_54_26_26 r d) 6777 6938 (by decide +kernel)
theorem j1416 (r : Rules) (d : Data r) : r.good 6777 6837 251 270 64 :=
  r.join (j1415 r d) (g54_56_25_25 r d) 6777 6837 (by decide +kernel)
theorem j1417 (r : Rules) (d : Data r) : r.good 6777 6837 229 270 157 :=
  r.join (j1414 r d) (j1416 r d) 6777 6837 (by decide +kernel)
theorem j1418 (r : Rules) (d : Data r) : r.good 6744 6924 277 284 96 :=
  r.join (g57_59_24_24 r d) (g59_60_23_24 r d) 6744 6924 (by decide +kernel)
theorem j1419 (r : Rules) (d : Data r) : r.good 6775 6924 271 284 128 :=
  r.join (g56_57_25_25 r d) (j1418 r d) 6775 6924 (by decide +kernel)
theorem j1420 (r : Rules) (d : Data r) : r.good 6754 7031 293 308 65 :=
  r.join (g60_61_23_23 r d) (g61_62_22_22 r d) 6754 7031 (by decide +kernel)
theorem j1421 (r : Rules) (d : Data r) : r.good 6754 6841 293 314 131 :=
  r.join (j1420 r d) (g62_64_21_21 r d) 6754 6841 (by decide +kernel)
theorem j1422 (r : Rules) (d : Data r) : r.good 6775 6841 271 314 259 :=
  r.join (j1419 r d) (j1421 r d) 6775 6841 (by decide +kernel)
theorem j1423 (r : Rules) (d : Data r) : r.good 6777 6837 229 314 416 :=
  r.join (j1417 r d) (j1422 r d) 6777 6837 (by decide +kernel)
theorem j1424 (r : Rules) (d : Data r) : r.good 6777 6837 139 314 799 :=
  r.join (j1413 r d) (j1423 r d) 6777 6837 (by decide +kernel)
theorem j1425 (r : Rules) (d : Data r) : r.good 6780 6837 107 314 962 :=
  r.join (j1401 r d) (j1424 r d) 6780 6837 (by decide +kernel)
theorem j1426 (r : Rules) (d : Data r) : r.good 6749 7145 397 402 68 :=
  r.join (g76_77_17_17 r d) (g77_78_16_17 r d) 6749 7145 (by decide +kernel)
theorem j1427 (r : Rules) (d : Data r) : r.good 6749 6820 359 402 238 :=
  r.join (j1298 r d) (j1426 r d) 6749 6820 (by decide +kernel)
theorem j1428 (r : Rules) (d : Data r) : r.good 6749 6820 317 402 439 :=
  r.join (j1297 r d) (j1427 r d) 6749 6820 (by decide +kernel)
theorem j1429 (r : Rules) (d : Data r) : r.good 6735 6895 431 450 175 :=
  r.join (g81_84_15_15 r d) (g84_86_15_15 r d) 6735 6895 (by decide +kernel)
theorem j1430 (r : Rules) (d : Data r) : r.good 6736 6895 409 450 244 :=
  r.join (g78_81_16_16 r d) (j1429 r d) 6736 6895 (by decide +kernel)
theorem j1431 (r : Rules) (d : Data r) : r.good 6539 6873 487 504 142 :=
  r.join (g91_92_13_14 r d) (g92_95_13_13 r d) 6539 6873 (by decide +kernel)
theorem j1432 (r : Rules) (d : Data r) : r.good 6706 6854 457 504 319 :=
  r.join (j1304 r d) (j1431 r d) 6706 6854 (by decide +kernel)
theorem j1433 (r : Rules) (d : Data r) : r.good 6736 6854 409 504 563 :=
  r.join (j1430 r d) (j1432 r d) 6736 6854 (by decide +kernel)
theorem j1434 (r : Rules) (d : Data r) : r.good 6749 6820 317 504 1002 :=
  r.join (j1428 r d) (j1433 r d) 6749 6820 (by decide +kernel)
theorem j1435 (r : Rules) (d : Data r) : r.good 6684 7032 523 558 145 :=
  r.join (g97_98_12_13 r d) (g98_101_12_12 r d) 6684 7032 (by decide +kernel)
theorem j1436 (r : Rules) (d : Data r) : r.good 6773 7032 509 558 217 :=
  r.join (g95_97_13_13 r d) (j1435 r d) 6773 7032 (by decide +kernel)
theorem j1437 (r : Rules) (d : Data r) : r.good 6787 6827 563 618 404 :=
  r.join (g101_102_12_12 r d) (g102_112_11_11 r d) 6787 6827 (by decide +kernel)
theorem j1438 (r : Rules) (d : Data r) : r.good 6770 6940 619 678 373 :=
  r.join (g112_113_10_11 r d) (g113_122_10_10 r d) 6770 6940 (by decide +kernel)
theorem j1439 (r : Rules) (d : Data r) : r.good 6787 6827 563 678 777 :=
  r.join (j1437 r d) (j1438 r d) 6787 6827 (by decide +kernel)
theorem j1440 (r : Rules) (d : Data r) : r.good 6787 6827 509 678 994 :=
  r.join (j1436 r d) (j1439 r d) 6787 6827 (by decide +kernel)
theorem j1441 (r : Rules) (d : Data r) : r.good 6787 6820 317 678 1996 :=
  r.join (j1434 r d) (j1440 r d) 6787 6820 (by decide +kernel)
theorem j1442 (r : Rules) (d : Data r) : r.good 6787 6820 107 678 2958 :=
  r.join (j1425 r d) (j1441 r d) 6787 6820 (by decide +kernel)
theorem j1443 (r : Rules) (d : Data r) : r.good 6568 6848 757 822 346 :=
  r.join (g132_133_8_9 r d) (g133_141_8_8 r d) 6568 6848 (by decide +kernel)
theorem j1444 (r : Rules) (d : Data r) : r.good 6759 6829 683 822 725 :=
  r.join (j1372 r d) (j1443 r d) 6759 6829 (by decide +kernel)
theorem j1445 (r : Rules) (d : Data r) : r.good 6712 6823 823 942 703 :=
  r.join (g141_145_8_8 r d) (g145_159_7_7 r d) 6712 6823 (by decide +kernel)
theorem j1446 (r : Rules) (d : Data r) : r.good 6769 6823 823 968 821 :=
  r.join (j1445 r d) (j1375 r d) 6769 6823 (by decide +kernel)
theorem j1447 (r : Rules) (d : Data r) : r.good 6769 6823 683 968 1546 :=
  r.join (j1444 r d) (j1446 r d) 6769 6823 (by decide +kernel)
theorem j1448 (r : Rules) (d : Data r) : r.good 6774 6838 977 1130 1003 :=
  r.join (g163_187_6_6 r d) (g187_188_6_6 r d) 6774 6838 (by decide +kernel)
theorem j1449 (r : Rules) (d : Data r) : r.good 6774 6838 971 1130 1042 :=
  r.join (g162_163_6_7 r d) (j1448 r d) 6774 6838 (by decide +kernel)
theorem j1450 (r : Rules) (d : Data r) : r.good 6605 7673 1279 1322 413 :=
  r.join (g205_212_5_5 r d) (g212_215_5_5 r d) 6605 7673 (by decide +kernel)
theorem j1451 (r : Rules) (d : Data r) : r.good 6605 6905 1151 1322 1109 :=
  r.join (g188_205_5_5 r d) (j1450 r d) 6605 6905 (by decide +kernel)
theorem j1452 (r : Rules) (d : Data r) : r.good 6635 7961 1327 1362 82 :=
  r.join (g215_216_5_5 r d) (g216_217_4_5 r d) 6635 7961 (by decide +kernel)
theorem j1453 (r : Rules) (d : Data r) : r.good 6635 6834 1327 1622 1728 :=
  r.join (j1452 r d) (g217_256_4_4 r d) 6635 6834 (by decide +kernel)
theorem j1454 (r : Rules) (d : Data r) : r.good 6635 6834 1151 1622 2837 :=
  r.join (j1451 r d) (j1453 r d) 6635 6834 (by decide +kernel)
theorem j1455 (r : Rules) (d : Data r) : r.good 6774 6834 971 1622 3879 :=
  r.join (j1449 r d) (j1454 r d) 6774 6834 (by decide +kernel)
theorem j1456 (r : Rules) (d : Data r) : r.good 6774 6823 683 1622 5425 :=
  r.join (j1447 r d) (j1455 r d) 6774 6823 (by decide +kernel)
theorem j1457 (r : Rules) (d : Data r) : r.good 6787 6820 107 1622 8383 :=
  r.join (j1442 r d) (j1456 r d) 6787 6820 (by decide +kernel)
theorem j1458 (r : Rules) (d : Data r) : r.good 6788 8134 1627 1700 384 :=
  r.join (g256_264_4_4 r d) (g264_265_3_4 r d) 6788 8134 (by decide +kernel)
theorem j1459 (r : Rules) (d : Data r) : r.good 6729 6835 1709 2244 2975 :=
  r.join (g265_327_3_3 r d) (g327_333_3_3 r d) 6729 6835 (by decide +kernel)
theorem j1460 (r : Rules) (d : Data r) : r.good 4538 9067 2267 2270 88 :=
  r.join (g334_335_2_3 r d) (g335_336_2_3 r d) 4538 9067 (by decide +kernel)
theorem j1461 (r : Rules) (d : Data r) : r.good 6753 9003 2251 2270 132 :=
  r.join (g333_334_3_3 r d) (j1460 r d) 6753 9003 (by decide +kernel)
theorem j1462 (r : Rules) (d : Data r) : r.good 6753 6835 1709 2270 3107 :=
  r.join (j1459 r d) (j1461 r d) 6753 6835 (by decide +kernel)
theorem j1463 (r : Rules) (d : Data r) : r.good 6788 6835 1627 2270 3491 :=
  r.join (j1458 r d) (j1462 r d) 6788 6835 (by decide +kernel)
theorem j1464 (r : Rules) (d : Data r) : r.good 6742 8870 2957 3372 2326 :=
  r.join (g424_468_2_2 r d) (g468_474_2_2 r d) 6742 8870 (by decide +kernel)
theorem j1465 (r : Rules) (d : Data r) : r.good 6742 6818 2273 3372 6319 :=
  r.join (g336_424_2_2 r d) (j1464 r d) 6742 6818 (by decide +kernel)
theorem j1466 (r : Rules) (d : Data r) : r.good 6782 10118 3373 3408 186 :=
  r.join (g474_477_2_2 r d) (g477_478_1_2 r d) 6782 10118 (by decide +kernel)
theorem j1467 (r : Rules) (d : Data r) : r.good 6782 6825 3373 3674 1789 :=
  r.join (j1466 r d) (g478_512_1_1 r d) 6782 6825 (by decide +kernel)
theorem j1468 (r : Rules) (d : Data r) : r.good 6782 6818 2273 3674 8108 :=
  r.join (j1465 r d) (j1467 r d) 6782 6818 (by decide +kernel)
theorem j1469 (r : Rules) (d : Data r) : r.good 6788 6818 1627 3674 11599 :=
  r.join (j1463 r d) (j1468 r d) 6788 6818 (by decide +kernel)
theorem j1470 (r : Rules) (d : Data r) : r.good 6788 6818 107 3674 19982 :=
  r.join (j1457 r d) (j1469 r d) 6788 6818 (by decide +kernel)
theorem j1471 (r : Rules) (d : Data r) : r.good 6781 7353 3677 6782 17749 :=
  r.join (g512_768_1_1 r d) (g768_872_1_1 r d) 6781 7353 (by decide +kernel)
theorem j1472 (r : Rules) (d : Data r) : r.good 6788 6818 107 6782 37731 :=
  r.join (j1470 r d) (j1471 r d) 6788 6818 (by decide +kernel)
theorem block31 (r : Rules) (d : Data r) : r.cover 6788 6818 :=
  r.finish (j1472 r d) 6788 6818 43 (by decide +kernel)
theorem j1473 (r : Rules) (d : Data r) : r.good 6812 6857 113 132 82 :=
  r.join (j1398 r d) (g30_31_52_52 r d) 6812 6857 (by decide +kernel)
theorem j1474 (r : Rules) (d : Data r) : r.good 6812 6847 107 132 135 :=
  r.join (j1269 r d) (j1473 r d) 6812 6847 (by decide +kernel)
theorem j1475 (r : Rules) (d : Data r) : r.good 6811 6849 137 152 113 :=
  r.join (g31_33_49_49 r d) (g33_35_45_45 r d) 6811 6849 (by decide +kernel)
theorem j1476 (r : Rules) (d : Data r) : r.good 6751 6845 157 168 58 :=
  r.join (g35_36_43_43 r d) (j1276 r d) 6751 6845 (by decide +kernel)
theorem j1477 (r : Rules) (d : Data r) : r.good 6811 6845 137 168 171 :=
  r.join (j1475 r d) (j1476 r d) 6811 6845 (by decide +kernel)
theorem j1478 (r : Rules) (d : Data r) : r.good 6802 6919 173 180 58 :=
  r.join (g38_39_39_39 r d) (g39_40_38_38 r d) 6802 6919 (by decide +kernel)
theorem j1479 (r : Rules) (d : Data r) : r.good 6766 6875 181 212 150 :=
  r.join (j1408 r d) (j1409 r d) 6766 6875 (by decide +kernel)
theorem j1480 (r : Rules) (d : Data r) : r.good 6802 6875 173 212 208 :=
  r.join (j1478 r d) (j1479 r d) 6802 6875 (by decide +kernel)
theorem j1481 (r : Rules) (d : Data r) : r.good 6811 6845 137 212 379 :=
  r.join (j1477 r d) (j1480 r d) 6811 6845 (by decide +kernel)
theorem j1482 (r : Rules) (d : Data r) : r.good 6792 6924 277 284 96 :=
  r.join (g57_59_24_24 r d) (g59_60_24_24 r d) 6792 6924 (by decide +kernel)
theorem j1483 (r : Rules) (d : Data r) : r.good 6792 6924 271 284 128 :=
  r.join (g56_57_25_25 r d) (j1482 r d) 6792 6924 (by decide +kernel)
theorem j1484 (r : Rules) (d : Data r) : r.good 6792 6841 271 314 259 :=
  r.join (j1483 r d) (j1421 r d) 6792 6841 (by decide +kernel)
theorem j1485 (r : Rules) (d : Data r) : r.good 6792 6837 229 314 416 :=
  r.join (j1417 r d) (j1484 r d) 6792 6837 (by decide +kernel)
theorem j1486 (r : Rules) (d : Data r) : r.good 6810 6837 223 314 478 :=
  r.join (g46_48_30_30 r d) (j1485 r d) 6810 6837 (by decide +kernel)
theorem j1487 (r : Rules) (d : Data r) : r.good 6811 6837 137 314 857 :=
  r.join (j1481 r d) (j1486 r d) 6811 6837 (by decide +kernel)
theorem j1488 (r : Rules) (d : Data r) : r.good 6812 6837 107 314 992 :=
  r.join (j1474 r d) (j1487 r d) 6812 6837 (by decide +kernel)
theorem j1489 (r : Rules) (d : Data r) : r.good 6707 6939 347 360 134 :=
  r.join (g67_70_19_19 r d) (g70_71_18_19 r d) 6707 6939 (by decide +kernel)
theorem j1490 (r : Rules) (d : Data r) : r.good 6740 6939 317 360 234 :=
  r.join (j1296 r d) (j1489 r d) 6740 6939 (by decide +kernel)
theorem j1491 (r : Rules) (d : Data r) : r.good 6714 6972 367 380 102 :=
  r.join (g71_73_18_18 r d) (g73_74_17_18 r d) 6714 6972 (by decide +kernel)
theorem j1492 (r : Rules) (d : Data r) : r.good 6817 6893 383 402 102 :=
  r.join (g74_77_17_17 r d) (g77_78_17_17 r d) 6817 6893 (by decide +kernel)
theorem j1493 (r : Rules) (d : Data r) : r.good 6817 6893 367 402 204 :=
  r.join (j1491 r d) (j1492 r d) 6817 6893 (by decide +kernel)
theorem j1494 (r : Rules) (d : Data r) : r.good 6817 6893 317 402 438 :=
  r.join (j1490 r d) (j1493 r d) 6817 6893 (by decide +kernel)
theorem j1495 (r : Rules) (d : Data r) : r.good 6736 6895 409 440 174 :=
  r.join (g78_81_16_16 r d) (g81_84_15_15 r d) 6736 6895 (by decide +kernel)
theorem j1496 (r : Rules) (d : Data r) : r.good 6818 6854 443 488 282 :=
  r.join (g84_86_15_15 r d) (g86_92_14_14 r d) 6818 6854 (by decide +kernel)
theorem j1497 (r : Rules) (d : Data r) : r.good 6818 6854 409 488 456 :=
  r.join (j1495 r d) (j1496 r d) 6818 6854 (by decide +kernel)
theorem j1498 (r : Rules) (d : Data r) : r.good 6818 6854 317 488 894 :=
  r.join (j1494 r d) (j1497 r d) 6818 6854 (by decide +kernel)
theorem j1499 (r : Rules) (d : Data r) : r.good 6756 7032 541 564 145 :=
  r.join (g98_101_12_12 r d) (g101_102_12_12 r d) 6756 7032 (by decide +kernel)
theorem j1500 (r : Rules) (d : Data r) : r.good 6799 6873 491 564 360 :=
  r.join (g92_98_13_13 r d) (j1499 r d) 6799 6873 (by decide +kernel)
theorem j1501 (r : Rules) (d : Data r) : r.good 6770 6940 631 684 373 :=
  r.join (g113_122_10_10 r d) (g122_123_9_10 r d) 6770 6940 (by decide +kernel)
theorem j1502 (r : Rules) (d : Data r) : r.good 6809 6851 571 684 741 :=
  r.join (g103_113_11_11 r d) (j1501 r d) 6809 6851 (by decide +kernel)
theorem j1503 (r : Rules) (d : Data r) : r.good 6809 6851 569 684 777 :=
  r.join (g102_103_11_12 r d) (j1502 r d) 6809 6851 (by decide +kernel)
theorem j1504 (r : Rules) (d : Data r) : r.good 6809 6851 491 684 1137 :=
  r.join (j1500 r d) (j1503 r d) 6809 6851 (by decide +kernel)
theorem j1505 (r : Rules) (d : Data r) : r.good 6818 6851 317 684 2031 :=
  r.join (j1498 r d) (j1504 r d) 6818 6851 (by decide +kernel)
theorem j1506 (r : Rules) (d : Data r) : r.good 6818 6837 107 684 3023 :=
  r.join (j1488 r d) (j1505 r d) 6818 6837 (by decide +kernel)
theorem j1507 (r : Rules) (d : Data r) : r.good 6813 6848 757 822 346 :=
  r.join (g132_133_9_9 r d) (g133_141_8_8 r d) 6813 6848 (by decide +kernel)
theorem j1508 (r : Rules) (d : Data r) : r.good 6813 6848 691 822 687 :=
  r.join (g123_132_9_9 r d) (j1507 r d) 6813 6848 (by decide +kernel)
theorem j1509 (r : Rules) (d : Data r) : r.good 6629 6855 853 948 587 :=
  r.join (g145_146_7_8 r d) (g146_160_7_7 r d) 6629 6855 (by decide +kernel)
theorem j1510 (r : Rules) (d : Data r) : r.good 6712 6855 823 948 742 :=
  r.join (g141_145_8_8 r d) (j1509 r d) 6712 6855 (by decide +kernel)
theorem j1511 (r : Rules) (d : Data r) : r.good 6797 6855 823 972 860 :=
  r.join (j1510 r d) (g160_163_7_7 r d) 6797 6855 (by decide +kernel)
theorem j1512 (r : Rules) (d : Data r) : r.good 6813 6848 691 972 1547 :=
  r.join (j1508 r d) (j1511 r d) 6813 6848 (by decide +kernel)
theorem j1513 (r : Rules) (d : Data r) : r.good 6805 7841 1307 1362 207 :=
  r.join (g212_215_5_5 r d) (g215_217_5_5 r d) 6805 7841 (by decide +kernel)
theorem j1514 (r : Rules) (d : Data r) : r.good 6805 6834 1307 1622 1853 :=
  r.join (j1513 r d) (g217_256_4_4 r d) 6805 6834 (by decide +kernel)
theorem j1515 (r : Rules) (d : Data r) : r.good 6805 6834 1151 1622 2838 :=
  r.join (j1380 r d) (j1514 r d) 6805 6834 (by decide +kernel)
theorem j1516 (r : Rules) (d : Data r) : r.good 6805 6834 977 1622 3841 :=
  r.join (j1448 r d) (j1515 r d) 6805 6834 (by decide +kernel)
theorem j1517 (r : Rules) (d : Data r) : r.good 6813 6834 691 1622 5388 :=
  r.join (j1512 r d) (j1516 r d) 6813 6834 (by decide +kernel)
theorem j1518 (r : Rules) (d : Data r) : r.good 6818 6834 107 1622 8411 :=
  r.join (j1506 r d) (j1517 r d) 6818 6834 (by decide +kernel)
theorem j1519 (r : Rules) (d : Data r) : r.good 6796 8134 1627 1700 384 :=
  r.join (g256_264_4_4 r d) (g264_265_4_4 r d) 6796 8134 (by decide +kernel)
theorem j1520 (r : Rules) (d : Data r) : r.good 6819 9003 2251 2274 177 :=
  r.join (g333_336_3_3 r d) (g336_337_3_3 r d) 6819 9003 (by decide +kernel)
theorem j1521 (r : Rules) (d : Data r) : r.good 6819 6835 1709 2274 3152 :=
  r.join (j1459 r d) (j1520 r d) 6819 6835 (by decide +kernel)
theorem j1522 (r : Rules) (d : Data r) : r.good 6819 6835 1627 2274 3536 :=
  r.join (j1519 r d) (j1521 r d) 6819 6835 (by decide +kernel)
theorem j1523 (r : Rules) (d : Data r) : r.good 6746 8888 2963 3374 2326 :=
  r.join (g425_469_2_2 r d) (g469_475_2_2 r d) 6746 8888 (by decide +kernel)
theorem j1524 (r : Rules) (d : Data r) : r.good 6746 6842 2281 3374 6320 :=
  r.join (g337_425_2_2 r d) (j1523 r d) 6746 6842 (by decide +kernel)
theorem j1525 (r : Rules) (d : Data r) : r.good 6814 10166 3389 3414 186 :=
  r.join (g475_478_2_2 r d) (g478_479_1_2 r d) 6814 10166 (by decide +kernel)
theorem j1526 (r : Rules) (d : Data r) : r.good 6814 6865 3389 3674 1742 :=
  r.join (j1525 r d) (g479_512_1_1 r d) 6814 6865 (by decide +kernel)
theorem j1527 (r : Rules) (d : Data r) : r.good 6814 6842 2281 3674 8062 :=
  r.join (j1524 r d) (j1526 r d) 6814 6842 (by decide +kernel)
theorem j1528 (r : Rules) (d : Data r) : r.good 6819 6835 1627 3674 11598 :=
  r.join (j1522 r d) (j1527 r d) 6819 6835 (by decide +kernel)
theorem j1529 (r : Rules) (d : Data r) : r.good 6819 6834 107 3674 20009 :=
  r.join (j1518 r d) (j1528 r d) 6819 6834 (by decide +kernel)
theorem j1530 (r : Rules) (d : Data r) : r.good 6803 7353 3677 6804 17902 :=
  r.join (g512_768_1_1 r d) (g768_875_1_1 r d) 6803 7353 (by decide +kernel)
theorem j1531 (r : Rules) (d : Data r) : r.good 6819 6834 107 6804 37911 :=
  r.join (j1529 r d) (j1530 r d) 6819 6834 (by decide +kernel)
theorem block32 (r : Rules) (d : Data r) : r.cover 6819 6833 :=
  r.finish (j1531 r d) 6819 6833 43 (by decide +kernel)
theorem j1532 (r : Rules) (d : Data r) : r.good 6812 6857 113 132 83 :=
  r.join (g28_29_60_60 r d) (g29_31_52_53 r d) 6812 6857 (by decide +kernel)
theorem j1533 (r : Rules) (d : Data r) : r.good 6812 6857 107 132 83 :=
  r.join (g26_28_62_64 r d) (j1532 r d) 6812 6857 (by decide +kernel)
theorem j1534 (r : Rules) (d : Data r) : r.good 6747 6907 157 174 58 :=
  r.join (g35_37_41_43 r d) (g37_39_39_41 r d) 6747 6907 (by decide +kernel)
theorem j1535 (r : Rules) (d : Data r) : r.good 6811 6849 137 174 171 :=
  r.join (j1475 r d) (j1534 r d) 6811 6849 (by decide +kernel)
theorem j1536 (r : Rules) (d : Data r) : r.good 6766 6894 179 200 121 :=
  r.join (g39_43_35_38 r d) (g43_45_34_34 r d) 6766 6894 (by decide +kernel)
theorem j1537 (r : Rules) (d : Data r) : r.good 6792 6938 233 284 224 :=
  r.join (g49_53_27_29 r d) (g53_60_24_26 r d) 6792 6938 (by decide +kernel)
theorem j1538 (r : Rules) (d : Data r) : r.good 6792 6938 211 284 348 :=
  r.join (g45_49_29_32 r d) (j1537 r d) 6792 6938 (by decide +kernel)
theorem j1539 (r : Rules) (d : Data r) : r.good 6792 6894 179 284 469 :=
  r.join (j1536 r d) (j1538 r d) 6792 6894 (by decide +kernel)
theorem j1540 (r : Rules) (d : Data r) : r.good 6811 6849 137 284 640 :=
  r.join (j1535 r d) (j1539 r d) 6811 6849 (by decide +kernel)
theorem j1541 (r : Rules) (d : Data r) : r.good 6812 6849 107 284 723 :=
  r.join (j1533 r d) (j1540 r d) 6812 6849 (by decide +kernel)
theorem j1542 (r : Rules) (d : Data r) : r.good 6740 6939 293 410 507 :=
  r.join (g60_67_20_23 r d) (g67_79_16_19 r d) 6740 6939 (by decide +kernel)
theorem j1543 (r : Rules) (d : Data r) : r.good 6787 7122 419 618 1187 :=
  r.join (g79_91_14_16 r d) (g91_112_11_14 r d) 6787 7122 (by decide +kernel)
theorem j1544 (r : Rules) (d : Data r) : r.good 6787 6939 293 618 1694 :=
  r.join (j1542 r d) (j1543 r d) 6787 6939 (by decide +kernel)
theorem j1545 (r : Rules) (d : Data r) : r.good 6812 6849 107 618 2417 :=
  r.join (j1541 r d) (j1544 r d) 6812 6849 (by decide +kernel)
theorem j1546 (r : Rules) (d : Data r) : r.good 6769 7429 743 1622 5127 :=
  r.join (g130_162_7_9 r d) (g162_256_4_7 r d) 6769 7429 (by decide +kernel)
theorem j1547 (r : Rules) (d : Data r) : r.good 6769 7427 619 1622 5804 :=
  r.join (g112_130_9_11 r d) (j1546 r d) 6769 7427 (by decide +kernel)
theorem j1548 (r : Rules) (d : Data r) : r.good 6812 6849 107 1622 8221 :=
  r.join (j1545 r d) (j1547 r d) 6812 6849 (by decide +kernel)
theorem j1549 (r : Rules) (d : Data r) : r.good 6812 6849 107 3674 19827 :=
  r.join (j1548 r d) (g256_512_1_4 r d) 6812 6849 (by decide +kernel)
theorem j1550 (r : Rules) (d : Data r) : r.good 6833 7353 3677 6834 18106 :=
  r.join (g512_768_1_1 r d) (g768_879_1_1 r d) 6833 7353 (by decide +kernel)
theorem j1551 (r : Rules) (d : Data r) : r.good 6833 6849 107 6834 37933 :=
  r.join (j1549 r d) (j1550 r d) 6833 6849 (by decide +kernel)
theorem block33 (r : Rules) (d : Data r) : r.cover 6834 6848 :=
  r.finish (j1551 r d) 6834 6848 43 (by decide +kernel)
theorem j1552 (r : Rules) (d : Data r) : r.good 6848 6954 107 110 26 :=
  r.join (g26_27_64_64 r d) (g27_28_62_63 r d) 6848 6954 (by decide +kernel)
theorem j1553 (r : Rules) (d : Data r) : r.good 6780 6892 113 128 54 :=
  r.join (g28_29_60_60 r d) (g29_30_53_54 r d) 6780 6892 (by decide +kernel)
theorem j1554 (r : Rules) (d : Data r) : r.good 6812 6892 113 132 82 :=
  r.join (j1553 r d) (g30_31_52_52 r d) 6812 6892 (by decide +kernel)
theorem j1555 (r : Rules) (d : Data r) : r.good 6848 6892 107 132 108 :=
  r.join (j1552 r d) (j1554 r d) 6848 6892 (by decide +kernel)
theorem j1556 (r : Rules) (d : Data r) : r.good 6811 6986 137 152 113 :=
  r.join (g31_33_49_50 r d) (g33_35_45_46 r d) 6811 6986 (by decide +kernel)
theorem j1557 (r : Rules) (d : Data r) : r.good 6847 6907 157 168 58 :=
  r.join (g35_37_42_43 r d) (g37_38_41_41 r d) 6847 6907 (by decide +kernel)
theorem j1558 (r : Rules) (d : Data r) : r.good 6847 6907 137 168 171 :=
  r.join (j1556 r d) (j1557 r d) 6847 6907 (by decide +kernel)
theorem j1559 (r : Rules) (d : Data r) : r.good 6755 7058 181 194 59 :=
  r.join (g40_41_37_38 r d) (g41_43_35_36 r d) 6755 7058 (by decide +kernel)
theorem j1560 (r : Rules) (d : Data r) : r.good 6766 6894 181 200 120 :=
  r.join (j1559 r d) (g43_45_34_34 r d) 6766 6894 (by decide +kernel)
theorem j1561 (r : Rules) (d : Data r) : r.good 6802 6894 173 200 179 :=
  r.join (g38_40_38_39 r d) (j1560 r d) 6802 6894 (by decide +kernel)
theorem j1562 (r : Rules) (d : Data r) : r.good 6847 6894 137 200 350 :=
  r.join (j1558 r d) (j1561 r d) 6847 6894 (by decide +kernel)
theorem j1563 (r : Rules) (d : Data r) : r.good 6748 6930 239 258 31 :=
  r.join (g50_52_28_28 r d) (g52_54_26_27 r d) 6748 6930 (by decide +kernel)
theorem j1564 (r : Rules) (d : Data r) : r.good 6757 6912 223 258 156 :=
  r.join (g46_50_29_30 r d) (j1563 r d) 6757 6912 (by decide +kernel)
theorem j1565 (r : Rules) (d : Data r) : r.good 6754 7031 293 314 98 :=
  r.join (g60_62_22_23 r d) (g62_64_21_22 r d) 6754 7031 (by decide +kernel)
theorem j1566 (r : Rules) (d : Data r) : r.good 6792 7031 271 314 227 :=
  r.join (g56_60_24_25 r d) (j1565 r d) 6792 7031 (by decide +kernel)
theorem j1567 (r : Rules) (d : Data r) : r.good 6792 7031 263 314 259 :=
  r.join (g54_56_25_26 r d) (j1566 r d) 6792 7031 (by decide +kernel)
theorem j1568 (r : Rules) (d : Data r) : r.good 6792 6912 223 314 415 :=
  r.join (j1564 r d) (j1567 r d) 6792 6912 (by decide +kernel)
theorem j1569 (r : Rules) (d : Data r) : r.good 6792 6912 211 314 445 :=
  r.join (g45_46_32_32 r d) (j1568 r d) 6792 6912 (by decide +kernel)
theorem j1570 (r : Rules) (d : Data r) : r.good 6847 6894 137 314 795 :=
  r.join (j1562 r d) (j1569 r d) 6847 6894 (by decide +kernel)
theorem j1571 (r : Rules) (d : Data r) : r.good 6848 6892 107 314 903 :=
  r.join (j1555 r d) (j1570 r d) 6848 6892 (by decide +kernel)
theorem j1572 (r : Rules) (d : Data r) : r.good 6613 7145 379 410 137 :=
  r.join (g73_76_17_18 r d) (g76_79_16_17 r d) 6613 7145 (by decide +kernel)
theorem j1573 (r : Rules) (d : Data r) : r.good 6714 6939 347 410 340 :=
  r.join (g67_73_18_19 r d) (j1572 r d) 6714 6939 (by decide +kernel)
theorem j1574 (r : Rules) (d : Data r) : r.good 6740 6939 317 410 440 :=
  r.join (g64_67_20_21 r d) (j1573 r d) 6740 6939 (by decide +kernel)
theorem j1575 (r : Rules) (d : Data r) : r.good 6706 7122 419 480 422 :=
  r.join (g79_85_15_16 r d) (g85_91_14_15 r d) 6706 7122 (by decide +kernel)
theorem j1576 (r : Rules) (d : Data r) : r.good 6740 6939 317 480 862 :=
  r.join (j1574 r d) (j1575 r d) 6740 6939 (by decide +kernel)
theorem j1577 (r : Rules) (d : Data r) : r.good 6773 7304 487 564 396 :=
  r.join (g91_97_13_14 r d) (g97_102_12_13 r d) 6773 7304 (by decide +kernel)
theorem j1578 (r : Rules) (d : Data r) : r.good 6787 7396 569 674 704 :=
  r.join (g102_112_11_12 r d) (g112_121_10_11 r d) 6787 7396 (by decide +kernel)
theorem j1579 (r : Rules) (d : Data r) : r.good 6787 7304 487 674 1100 :=
  r.join (j1577 r d) (j1578 r d) 6787 7304 (by decide +kernel)
theorem j1580 (r : Rules) (d : Data r) : r.good 6787 6939 317 674 1962 :=
  r.join (j1576 r d) (j1579 r d) 6787 6939 (by decide +kernel)
theorem j1581 (r : Rules) (d : Data r) : r.good 6848 6892 107 674 2865 :=
  r.join (j1571 r d) (j1580 r d) 6848 6892 (by decide +kernel)
theorem j1582 (r : Rules) (d : Data r) : r.good 6824 7429 743 948 1165 :=
  r.join (g130_146_8_9 r d) (g146_160_7_8 r d) 6824 7429 (by decide +kernel)
theorem j1583 (r : Rules) (d : Data r) : r.good 6824 7429 677 948 1505 :=
  r.join (g121_130_9_10 r d) (j1582 r d) 6824 7429 (by decide +kernel)
theorem j1584 (r : Rules) (d : Data r) : r.good 6484 7493 1109 1622 3000 :=
  r.join (g184_202_5_6 r d) (g202_256_4_5 r d) 6484 7493 (by decide +kernel)
theorem j1585 (r : Rules) (d : Data r) : r.good 6618 7493 953 1622 3960 :=
  r.join (g160_184_6_7 r d) (j1584 r d) 6618 7493 (by decide +kernel)
theorem j1586 (r : Rules) (d : Data r) : r.good 6824 7429 677 1622 5465 :=
  r.join (j1583 r d) (j1585 r d) 6824 7429 (by decide +kernel)
theorem j1587 (r : Rules) (d : Data r) : r.good 6848 6892 107 1622 8330 :=
  r.join (j1581 r d) (j1586 r d) 6848 6892 (by decide +kernel)
theorem j1588 (r : Rules) (d : Data r) : r.good 6848 6892 107 3674 19936 :=
  r.join (j1587 r d) (j1191 r d) 6848 6892 (by decide +kernel)
theorem j1589 (r : Rules) (d : Data r) : r.good 6841 7353 3677 6842 18157 :=
  r.join (g512_768_1_1 r d) (g768_880_1_1 r d) 6841 7353 (by decide +kernel)
theorem j1590 (r : Rules) (d : Data r) : r.good 6848 6892 107 6842 38093 :=
  r.join (j1588 r d) (j1589 r d) 6848 6892 (by decide +kernel)
theorem block34 (r : Rules) (d : Data r) : r.cover 6849 6879 :=
  r.finish (j1590 r d) 6849 6879 43 (by decide +kernel)
theorem j1591 (r : Rules) (d : Data r) : r.good 6812 6984 113 132 83 :=
  r.join (g28_29_60_61 r d) (g29_31_52_54 r d) 6812 6984 (by decide +kernel)
theorem j1592 (r : Rules) (d : Data r) : r.good 6867 6954 107 132 109 :=
  r.join (g26_28_63_64 r d) (j1591 r d) 6867 6954 (by decide +kernel)
theorem j1593 (r : Rules) (d : Data r) : r.good 6878 7013 157 182 118 :=
  r.join (g35_37_42_44 r d) (g37_41_38_41 r d) 6878 7013 (by decide +kernel)
theorem j1594 (r : Rules) (d : Data r) : r.good 6878 6986 137 182 231 :=
  r.join (j1556 r d) (j1593 r d) 6878 6986 (by decide +kernel)
theorem j1595 (r : Rules) (d : Data r) : r.good 6870 6938 211 284 348 :=
  r.join (g45_49_30_32 r d) (j1537 r d) 6870 6938 (by decide +kernel)
theorem j1596 (r : Rules) (d : Data r) : r.good 6870 6938 191 284 439 :=
  r.join (g41_45_34_36 r d) (j1595 r d) 6870 6938 (by decide +kernel)
theorem j1597 (r : Rules) (d : Data r) : r.good 6878 6938 137 284 670 :=
  r.join (j1594 r d) (j1596 r d) 6878 6938 (by decide +kernel)
theorem j1598 (r : Rules) (d : Data r) : r.good 6878 6938 107 284 779 :=
  r.join (j1592 r d) (j1597 r d) 6878 6938 (by decide +kernel)
theorem j1599 (r : Rules) (d : Data r) : r.good 6878 6938 107 618 2473 :=
  r.join (j1598 r d) (j1544 r d) 6878 6938 (by decide +kernel)
theorem j1600 (r : Rules) (d : Data r) : r.good 6484 7493 863 1622 4433 :=
  r.join (g148_202_5_8 r d) (g202_256_4_5 r d) 6484 7493 (by decide +kernel)
theorem j1601 (r : Rules) (d : Data r) : r.good 6872 7427 619 1622 5804 :=
  r.join (g112_148_8_11 r d) (j1600 r d) 6872 7427 (by decide +kernel)
theorem j1602 (r : Rules) (d : Data r) : r.good 6878 6938 107 1622 8277 :=
  r.join (j1599 r d) (j1601 r d) 6878 6938 (by decide +kernel)
theorem j1603 (r : Rules) (d : Data r) : r.good 6878 6938 107 3674 19883 :=
  r.join (j1602 r d) (g256_512_1_4 r d) 6878 6938 (by decide +kernel)
theorem j1604 (r : Rules) (d : Data r) : r.good 6871 7353 3677 6872 18361 :=
  r.join (g512_768_1_1 r d) (g768_884_1_1 r d) 6871 7353 (by decide +kernel)
theorem j1605 (r : Rules) (d : Data r) : r.good 6878 6938 107 6872 38244 :=
  r.join (j1603 r d) (j1604 r d) 6878 6938 (by decide +kernel)
theorem block35 (r : Rules) (d : Data r) : r.cover 6880 6909 :=
  r.finish (j1605 r d) 6880 6909 43 (by decide +kernel)
theorem j1606 (r : Rules) (d : Data r) : r.good 6893 6984 113 128 54 :=
  r.join (g28_29_61_61 r d) (g29_30_54_54 r d) 6893 6984 (by decide +kernel)
theorem j1607 (r : Rules) (d : Data r) : r.good 6893 6942 113 132 82 :=
  r.join (j1606 r d) (g30_31_52_52 r d) 6893 6942 (by decide +kernel)
theorem j1608 (r : Rules) (d : Data r) : r.good 6893 6942 107 132 108 :=
  r.join (g26_28_63_64 r d) (j1607 r d) 6893 6942 (by decide +kernel)
theorem j1609 (r : Rules) (d : Data r) : r.good 6908 7008 157 168 58 :=
  r.join (g35_36_44_44 r d) (g36_38_41_42 r d) 6908 7008 (by decide +kernel)
theorem j1610 (r : Rules) (d : Data r) : r.good 6908 6986 137 168 171 :=
  r.join (j1556 r d) (j1609 r d) 6908 6986 (by decide +kernel)
theorem j1611 (r : Rules) (d : Data r) : r.good 6766 7066 191 200 91 :=
  r.join (g41_43_35_36 r d) (g43_45_34_35 r d) 6766 7066 (by decide +kernel)
theorem j1612 (r : Rules) (d : Data r) : r.good 6878 6980 179 200 150 :=
  r.join (g39_41_38_38 r d) (j1611 r d) 6878 6980 (by decide +kernel)
theorem j1613 (r : Rules) (d : Data r) : r.good 6878 6980 173 200 179 :=
  r.join (g38_39_39_40 r d) (j1612 r d) 6878 6980 (by decide +kernel)
theorem j1614 (r : Rules) (d : Data r) : r.good 6908 6980 137 200 350 :=
  r.join (j1610 r d) (j1613 r d) 6908 6980 (by decide +kernel)
theorem j1615 (r : Rules) (d : Data r) : r.good 6810 6962 211 228 92 :=
  r.join (g45_46_32_32 r d) (g46_48_30_31 r d) 6810 6962 (by decide +kernel)
theorem j1616 (r : Rules) (d : Data r) : r.good 6757 7098 229 242 93 :=
  r.join (g48_50_29_30 r d) (g50_52_28_29 r d) 6757 7098 (by decide +kernel)
theorem j1617 (r : Rules) (d : Data r) : r.good 6725 7027 251 270 32 :=
  r.join (g52_54_26_27 r d) (g54_56_25_26 r d) 6725 7027 (by decide +kernel)
theorem j1618 (r : Rules) (d : Data r) : r.good 6757 7027 229 270 125 :=
  r.join (j1616 r d) (j1617 r d) 6757 7027 (by decide +kernel)
theorem j1619 (r : Rules) (d : Data r) : r.good 6886 7031 271 314 227 :=
  r.join (g56_60_24_25 r d) (g60_64_22_23 r d) 6886 7031 (by decide +kernel)
theorem j1620 (r : Rules) (d : Data r) : r.good 6886 7027 229 314 352 :=
  r.join (j1618 r d) (j1619 r d) 6886 7027 (by decide +kernel)
theorem j1621 (r : Rules) (d : Data r) : r.good 6886 6962 211 314 444 :=
  r.join (j1615 r d) (j1620 r d) 6886 6962 (by decide +kernel)
theorem j1622 (r : Rules) (d : Data r) : r.good 6908 6962 137 314 794 :=
  r.join (j1614 r d) (j1621 r d) 6908 6962 (by decide +kernel)
theorem j1623 (r : Rules) (d : Data r) : r.good 6908 6942 107 314 902 :=
  r.join (j1608 r d) (j1622 r d) 6908 6942 (by decide +kernel)
theorem j1624 (r : Rules) (d : Data r) : r.good 6740 6973 317 354 201 :=
  r.join (g64_67_20_21 r d) (g67_70_19_20 r d) 6740 6973 (by decide +kernel)
theorem j1625 (r : Rules) (d : Data r) : r.good 6714 7179 359 390 170 :=
  r.join (g70_73_18_19 r d) (g73_76_17_18 r d) 6714 7179 (by decide +kernel)
theorem j1626 (r : Rules) (d : Data r) : r.good 6740 6973 317 390 371 :=
  r.join (j1624 r d) (j1625 r d) 6740 6973 (by decide +kernel)
theorem j1627 (r : Rules) (d : Data r) : r.good 6706 7183 433 480 317 :=
  r.join (g82_85_15_16 r d) (g85_91_14_15 r d) 6706 7183 (by decide +kernel)
theorem j1628 (r : Rules) (d : Data r) : r.good 6896 7145 397 480 490 :=
  r.join (g76_82_16_17 r d) (j1627 r d) 6896 7145 (by decide +kernel)
theorem j1629 (r : Rules) (d : Data r) : r.good 6896 6973 317 480 861 :=
  r.join (j1626 r d) (j1628 r d) 6896 6973 (by decide +kernel)
theorem j1630 (r : Rules) (d : Data r) : r.good 6896 6973 317 674 1961 :=
  r.join (j1629 r d) (j1579 r d) 6896 6973 (by decide +kernel)
theorem j1631 (r : Rules) (d : Data r) : r.good 6908 6942 107 674 2863 :=
  r.join (j1623 r d) (j1630 r d) 6908 6942 (by decide +kernel)
theorem j1632 (r : Rules) (d : Data r) : r.good 6905 6994 1109 1622 3001 :=
  r.join (g184_220_5_6 r d) (g220_256_4_4 r d) 6905 6994 (by decide +kernel)
theorem j1633 (r : Rules) (d : Data r) : r.good 6905 6994 953 1622 3961 :=
  r.join (g160_184_6_7 r d) (j1632 r d) 6905 6994 (by decide +kernel)
theorem j1634 (r : Rules) (d : Data r) : r.good 6905 6994 677 1622 5466 :=
  r.join (j1583 r d) (j1633 r d) 6905 6994 (by decide +kernel)
theorem j1635 (r : Rules) (d : Data r) : r.good 6908 6942 107 1622 8329 :=
  r.join (j1631 r d) (j1634 r d) 6908 6942 (by decide +kernel)
theorem j1636 (r : Rules) (d : Data r) : r.good 6908 6942 107 3674 19935 :=
  r.join (j1635 r d) (j1191 r d) 6908 6942 (by decide +kernel)
theorem j1637 (r : Rules) (d : Data r) : r.good 6907 7353 3677 6908 18514 :=
  r.join (g512_768_1_1 r d) (g768_887_1_1 r d) 6907 7353 (by decide +kernel)
theorem j1638 (r : Rules) (d : Data r) : r.good 6908 6942 107 6908 38449 :=
  r.join (j1636 r d) (j1637 r d) 6908 6942 (by decide +kernel)
theorem block36 (r : Rules) (d : Data r) : r.cover 6910 6940 :=
  r.finish (j1638 r d) 6910 6940 43 (by decide +kernel)
theorem j1639 (r : Rules) (d : Data r) : r.good 6850 6986 131 138 56 :=
  r.join (g30_31_52_53 r d) (g31_32_50_50 r d) 6850 6986 (by decide +kernel)
theorem j1640 (r : Rules) (d : Data r) : r.good 6893 6984 113 138 110 :=
  r.join (j1606 r d) (j1639 r d) 6893 6984 (by decide +kernel)
theorem j1641 (r : Rules) (d : Data r) : r.good 6893 6975 109 138 110 :=
  r.join (g27_28_63_63 r d) (j1640 r d) 6893 6975 (by decide +kernel)
theorem j1642 (r : Rules) (d : Data r) : r.good 6854 7002 139 150 56 :=
  r.join (g32_33_49_50 r d) (g33_34_46_46 r d) 6854 7002 (by decide +kernel)
theorem j1643 (r : Rules) (d : Data r) : r.good 6908 7064 151 158 57 :=
  r.join (g34_35_45_46 r d) (g35_36_44_44 r d) 6908 7064 (by decide +kernel)
theorem j1644 (r : Rules) (d : Data r) : r.good 6908 7002 139 158 113 :=
  r.join (j1642 r d) (j1643 r d) 6908 7002 (by decide +kernel)
theorem j1645 (r : Rules) (d : Data r) : r.good 6847 7008 163 168 58 :=
  r.join (g36_37_42_42 r d) (g37_38_41_41 r d) 6847 7008 (by decide +kernel)
theorem j1646 (r : Rules) (d : Data r) : r.good 6920 7008 163 174 87 :=
  r.join (j1645 r d) (g38_39_40_40 r d) 6920 7008 (by decide +kernel)
theorem j1647 (r : Rules) (d : Data r) : r.good 6920 7002 139 174 200 :=
  r.join (j1644 r d) (j1646 r d) 6920 7002 (by decide +kernel)
theorem j1648 (r : Rules) (d : Data r) : r.good 6876 7066 191 194 60 :=
  r.join (g41_42_36_36 r d) (g42_43_35_36 r d) 6876 7066 (by decide +kernel)
theorem j1649 (r : Rules) (d : Data r) : r.good 6878 6980 179 194 119 :=
  r.join (g39_41_38_38 r d) (j1648 r d) 6878 6980 (by decide +kernel)
theorem j1650 (r : Rules) (d : Data r) : r.good 6766 7163 199 212 60 :=
  r.join (g44_45_34_35 r d) (g45_46_32_33 r d) 6766 7163 (by decide +kernel)
theorem j1651 (r : Rules) (d : Data r) : r.good 6913 7135 199 224 91 :=
  r.join (j1650 r d) (g46_47_31_31 r d) 6913 7135 (by decide +kernel)
theorem j1652 (r : Rules) (d : Data r) : r.good 6913 7091 197 224 121 :=
  r.join (g43_44_35_35 r d) (j1651 r d) 6913 7091 (by decide +kernel)
theorem j1653 (r : Rules) (d : Data r) : r.good 6913 6980 179 224 240 :=
  r.join (j1649 r d) (j1652 r d) 6913 6980 (by decide +kernel)
theorem j1654 (r : Rules) (d : Data r) : r.good 6920 6980 139 224 440 :=
  r.join (j1647 r d) (j1653 r d) 6920 6980 (by decide +kernel)
theorem j1655 (r : Rules) (d : Data r) : r.good 6931 6989 227 240 93 :=
  r.join (g47_49_30_30 r d) (g49_51_29_29 r d) 6931 6989 (by decide +kernel)
theorem j1656 (r : Rules) (d : Data r) : r.good 6939 7027 251 264 32 :=
  r.join (g52_54_27_27 r d) (g54_55_26_26 r d) 6939 7027 (by decide +kernel)
theorem j1657 (r : Rules) (d : Data r) : r.good 6939 6988 241 264 63 :=
  r.join (g51_52_28_28 r d) (j1656 r d) 6939 6988 (by decide +kernel)
theorem j1658 (r : Rules) (d : Data r) : r.good 6939 6988 227 264 156 :=
  r.join (j1655 r d) (j1657 r d) 6939 6988 (by decide +kernel)
theorem j1659 (r : Rules) (d : Data r) : r.good 6925 7024 277 284 97 :=
  r.join (g57_58_25_25 r d) (g58_60_24_24 r d) 6925 7024 (by decide +kernel)
theorem j1660 (r : Rules) (d : Data r) : r.good 6925 6993 269 284 129 :=
  r.join (g55_57_25_25 r d) (j1659 r d) 6925 6993 (by decide +kernel)
theorem j1661 (r : Rules) (d : Data r) : r.good 6886 7060 307 314 66 :=
  r.join (g61_63_22_22 r d) (g63_64_22_22 r d) 6886 7060 (by decide +kernel)
theorem j1662 (r : Rules) (d : Data r) : r.good 6886 7031 293 314 98 :=
  r.join (g60_61_23_23 r d) (j1661 r d) 6886 7031 (by decide +kernel)
theorem j1663 (r : Rules) (d : Data r) : r.good 6925 6993 269 314 227 :=
  r.join (j1660 r d) (j1662 r d) 6925 6993 (by decide +kernel)
theorem j1664 (r : Rules) (d : Data r) : r.good 6939 6988 227 314 383 :=
  r.join (j1658 r d) (j1663 r d) 6939 6988 (by decide +kernel)
theorem j1665 (r : Rules) (d : Data r) : r.good 6939 6980 139 314 823 :=
  r.join (j1654 r d) (j1664 r d) 6939 6980 (by decide +kernel)
theorem j1666 (r : Rules) (d : Data r) : r.good 6939 6975 109 314 933 :=
  r.join (j1641 r d) (j1665 r d) 6939 6975 (by decide +kernel)
theorem j1667 (r : Rules) (d : Data r) : r.good 6657 6973 317 332 66 :=
  r.join (g64_65_21_21 r d) (g65_66_20_21 r d) 6657 6973 (by decide +kernel)
theorem j1668 (r : Rules) (d : Data r) : r.good 6940 6973 317 348 133 :=
  r.join (j1667 r d) (g66_68_20_20 r d) 6940 6973 (by decide +kernel)
theorem j1669 (r : Rules) (d : Data r) : r.good 6940 6973 317 360 234 :=
  r.join (j1668 r d) (g68_71_19_19 r d) 6940 6973 (by decide +kernel)
theorem j1670 (r : Rules) (d : Data r) : r.good 6894 6972 367 384 136 :=
  r.join (g71_74_18_18 r d) (g74_75_18_18 r d) 6894 6972 (by decide +kernel)
theorem j1671 (r : Rules) (d : Data r) : r.good 6817 7001 389 410 69 :=
  r.join (g75_78_17_17 r d) (g78_79_16_17 r d) 6817 7001 (by decide +kernel)
theorem j1672 (r : Rules) (d : Data r) : r.good 6894 6972 367 410 205 :=
  r.join (j1670 r d) (j1671 r d) 6894 6972 (by decide +kernel)
theorem j1673 (r : Rules) (d : Data r) : r.good 6940 6972 317 410 439 :=
  r.join (j1669 r d) (j1672 r d) 6940 6972 (by decide +kernel)
theorem j1674 (r : Rules) (d : Data r) : r.good 6928 7122 419 434 139 :=
  r.join (g79_82_16_16 r d) (g82_83_16_16 r d) 6928 7122 (by decide +kernel)
theorem j1675 (r : Rules) (d : Data r) : r.good 6915 7023 439 462 175 :=
  r.join (g83_86_15_15 r d) (g86_88_15_15 r d) 6915 7023 (by decide +kernel)
theorem j1676 (r : Rules) (d : Data r) : r.good 6928 7023 419 462 314 :=
  r.join (j1674 r d) (j1675 r d) 6928 7023 (by decide +kernel)
theorem j1677 (r : Rules) (d : Data r) : r.good 6818 7004 463 488 141 :=
  r.join (g88_89_14_15 r d) (g89_92_14_14 r d) 6818 7004 (by decide +kernel)
theorem j1678 (r : Rules) (d : Data r) : r.good 6874 6985 491 510 142 :=
  r.join (g92_93_14_14 r d) (g93_96_13_13 r d) 6874 6985 (by decide +kernel)
theorem j1679 (r : Rules) (d : Data r) : r.good 6874 6985 463 510 283 :=
  r.join (j1677 r d) (j1678 r d) 6874 6985 (by decide +kernel)
theorem j1680 (r : Rules) (d : Data r) : r.good 6928 6985 419 510 597 :=
  r.join (j1676 r d) (j1679 r d) 6928 6985 (by decide +kernel)
theorem j1681 (r : Rules) (d : Data r) : r.good 6940 6972 317 510 1036 :=
  r.join (j1673 r d) (j1680 r d) 6940 6972 (by decide +kernel)
theorem j1682 (r : Rules) (d : Data r) : r.good 6828 7032 521 570 254 :=
  r.join (g96_98_13_13 r d) (g98_103_12_12 r d) 6828 7032 (by decide +kernel)
theorem j1683 (r : Rules) (d : Data r) : r.good 6924 7043 571 608 257 :=
  r.join (g103_105_12_12 r d) (g105_110_11_11 r d) 6924 7043 (by decide +kernel)
theorem j1684 (r : Rules) (d : Data r) : r.good 6924 7032 521 608 511 :=
  r.join (j1682 r d) (j1683 r d) 6924 7032 (by decide +kernel)
theorem j1685 (r : Rules) (d : Data r) : r.good 6941 7355 613 632 148 :=
  r.join (g110_113_11_11 r d) (g113_114_11_11 r d) 6941 7355 (by decide +kernel)
theorem j1686 (r : Rules) (d : Data r) : r.good 6910 7050 641 692 374 :=
  r.join (g114_123_10_10 r d) (g123_124_10_10 r d) 6910 7050 (by decide +kernel)
theorem j1687 (r : Rules) (d : Data r) : r.good 6941 7050 613 692 522 :=
  r.join (j1685 r d) (j1686 r d) 6941 7050 (by decide +kernel)
theorem j1688 (r : Rules) (d : Data r) : r.good 6941 7032 521 692 1033 :=
  r.join (j1684 r d) (j1687 r d) 6941 7032 (by decide +kernel)
theorem j1689 (r : Rules) (d : Data r) : r.good 6941 6972 317 692 2069 :=
  r.join (j1681 r d) (j1688 r d) 6941 6972 (by decide +kernel)
theorem j1690 (r : Rules) (d : Data r) : r.good 6941 6972 109 692 3002 :=
  r.join (j1666 r d) (j1689 r d) 6941 6972 (by decide +kernel)
theorem j1691 (r : Rules) (d : Data r) : r.good 6921 7609 761 774 114 :=
  r.join (g133_135_9_9 r d) (g135_136_8_9 r d) 6921 7609 (by decide +kernel)
theorem j1692 (r : Rules) (d : Data r) : r.good 6921 7009 701 774 456 :=
  r.join (g124_133_9_9 r d) (j1691 r d) 6921 7009 (by decide +kernel)
theorem j1693 (r : Rules) (d : Data r) : r.good 6904 7550 839 864 194 :=
  r.join (g144_148_8_8 r d) (g148_149_8_8 r d) 6904 7550 (by decide +kernel)
theorem j1694 (r : Rules) (d : Data r) : r.good 6904 7082 787 864 503 :=
  r.join (g136_144_8_8 r d) (j1693 r d) 6904 7082 (by decide +kernel)
theorem j1695 (r : Rules) (d : Data r) : r.good 6921 7009 701 864 959 :=
  r.join (j1692 r d) (j1694 r d) 6921 7009 (by decide +kernel)
theorem j1696 (r : Rules) (d : Data r) : r.good 6937 7015 877 992 670 :=
  r.join (g149_163_7_7 r d) (g163_166_7_7 r d) 6937 7015 (by decide +kernel)
theorem j1697 (r : Rules) (d : Data r) : r.good 6918 6978 997 1154 965 :=
  r.join (g166_189_6_6 r d) (g189_190_6_6 r d) 6918 6978 (by decide +kernel)
theorem j1698 (r : Rules) (d : Data r) : r.good 6937 6978 877 1154 1635 :=
  r.join (j1696 r d) (j1697 r d) 6937 6978 (by decide +kernel)
theorem j1699 (r : Rules) (d : Data r) : r.good 6905 6994 1289 1622 2060 :=
  r.join (g207_220_5_5 r d) (g220_256_4_4 r d) 6905 6994 (by decide +kernel)
theorem j1700 (r : Rules) (d : Data r) : r.good 6905 6977 1163 1622 2757 :=
  r.join (g190_207_5_5 r d) (j1699 r d) 6905 6977 (by decide +kernel)
theorem j1701 (r : Rules) (d : Data r) : r.good 6937 6977 877 1622 4392 :=
  r.join (j1698 r d) (j1700 r d) 6937 6977 (by decide +kernel)
theorem j1702 (r : Rules) (d : Data r) : r.good 6937 6977 701 1622 5351 :=
  r.join (j1695 r d) (j1701 r d) 6937 6977 (by decide +kernel)
theorem j1703 (r : Rules) (d : Data r) : r.good 6941 6972 109 1622 8353 :=
  r.join (j1690 r d) (j1702 r d) 6941 6972 (by decide +kernel)
theorem j1704 (r : Rules) (d : Data r) : r.good 6932 8664 1733 1742 86 :=
  r.join (g268_269_4_4 r d) (g269_270_3_4 r d) 6932 8664 (by decide +kernel)
theorem j1705 (r : Rules) (d : Data r) : r.good 6932 8494 1699 1742 257 :=
  r.join (g264_268_4_4 r d) (j1704 r d) 6932 8494 (by decide +kernel)
theorem j1706 (r : Rules) (d : Data r) : r.good 6932 8134 1627 1742 599 :=
  r.join (g256_264_4_4 r d) (j1705 r d) 6932 8134 (by decide +kernel)
theorem j1707 (r : Rules) (d : Data r) : r.good 6933 6987 1747 2312 3207 :=
  r.join (g270_331_3_3 r d) (g331_343_3_3 r d) 6933 6987 (by decide +kernel)
theorem j1708 (r : Rules) (d : Data r) : r.good 6933 6987 1627 2312 3806 :=
  r.join (j1706 r d) (j1707 r d) 6933 6987 (by decide +kernel)
theorem j1709 (r : Rules) (d : Data r) : r.good 6898 8996 2999 3450 2469 :=
  r.join (g428_470_2_2 r d) (g470_481_2_2 r d) 6898 8996 (by decide +kernel)
theorem j1710 (r : Rules) (d : Data r) : r.good 6898 6998 2333 3450 6334 :=
  r.join (g343_428_2_2 r d) (j1709 r d) 6898 6998 (by decide +kernel)
theorem j1711 (r : Rules) (d : Data r) : r.good 6938 10370 3457 3470 235 :=
  r.join (g481_485_2_2 r d) (g485_486_2_2 r d) 6938 10370 (by decide +kernel)
theorem j1712 (r : Rules) (d : Data r) : r.good 6938 6981 3457 3674 1462 :=
  r.join (j1711 r d) (g486_512_1_1 r d) 6938 6981 (by decide +kernel)
theorem j1713 (r : Rules) (d : Data r) : r.good 6938 6981 2333 3674 7796 :=
  r.join (j1710 r d) (j1712 r d) 6938 6981 (by decide +kernel)
theorem j1714 (r : Rules) (d : Data r) : r.good 6938 6981 1627 3674 11602 :=
  r.join (j1708 r d) (j1713 r d) 6938 6981 (by decide +kernel)
theorem j1715 (r : Rules) (d : Data r) : r.good 6941 6972 109 3674 19955 :=
  r.join (j1703 r d) (j1714 r d) 6941 6972 (by decide +kernel)
theorem j1716 (r : Rules) (d : Data r) : r.good 6917 7353 3677 6918 18616 :=
  r.join (g512_768_1_1 r d) (g768_889_1_1 r d) 6917 7353 (by decide +kernel)
theorem j1717 (r : Rules) (d : Data r) : r.good 6941 6972 109 6918 38571 :=
  r.join (j1715 r d) (j1716 r d) 6941 6972 (by decide +kernel)
theorem block37 (r : Rules) (d : Data r) : r.cover 6941 6970 :=
  r.finish (j1717 r d) 6941 6970 43 (by decide +kernel)
theorem j1718 (r : Rules) (d : Data r) : r.good 6943 7084 109 132 83 :=
  r.join (g27_29_61_64 r d) (g29_31_53_55 r d) 6943 7084 (by decide +kernel)
theorem j1719 (r : Rules) (d : Data r) : r.good 6950 7002 137 152 85 :=
  r.join (g31_33_50_51 r d) (g33_35_46_46 r d) 6950 7002 (by decide +kernel)
theorem j1720 (r : Rules) (d : Data r) : r.good 6950 7002 137 182 203 :=
  r.join (j1719 r d) (j1593 r d) 6950 7002 (by decide +kernel)
theorem j1721 (r : Rules) (d : Data r) : r.good 6792 7195 233 284 192 :=
  r.join (g49_53_27_30 r d) (g53_60_24_27 r d) 6792 7195 (by decide +kernel)
theorem j1722 (r : Rules) (d : Data r) : r.good 6870 7173 211 284 316 :=
  r.join (g45_49_30_33 r d) (j1721 r d) 6870 7173 (by decide +kernel)
theorem j1723 (r : Rules) (d : Data r) : r.good 6965 7066 191 284 407 :=
  r.join (g41_45_35_36 r d) (j1722 r d) 6965 7066 (by decide +kernel)
theorem j1724 (r : Rules) (d : Data r) : r.good 6965 7002 137 284 610 :=
  r.join (j1720 r d) (j1723 r d) 6965 7002 (by decide +kernel)
theorem j1725 (r : Rules) (d : Data r) : r.good 6965 7002 109 284 693 :=
  r.join (j1718 r d) (j1724 r d) 6965 7002 (by decide +kernel)
theorem j1726 (r : Rules) (d : Data r) : r.good 6953 7031 293 410 542 :=
  r.join (g60_67_20_23 r d) (g67_79_17_20 r d) 6953 7031 (by decide +kernel)
theorem j1727 (r : Rules) (d : Data r) : r.good 6953 7031 293 618 1729 :=
  r.join (j1726 r d) (j1543 r d) 6953 7031 (by decide +kernel)
theorem j1728 (r : Rules) (d : Data r) : r.good 6965 7002 109 618 2422 :=
  r.join (j1725 r d) (j1727 r d) 6965 7002 (by decide +kernel)
theorem j1729 (r : Rules) (d : Data r) : r.good 6965 7002 109 1622 8226 :=
  r.join (j1728 r d) (j1601 r d) 6965 7002 (by decide +kernel)
theorem j1730 (r : Rules) (d : Data r) : r.good 6965 7002 109 3674 19832 :=
  r.join (j1729 r d) (g256_512_1_4 r d) 6965 7002 (by decide +kernel)
theorem j1731 (r : Rules) (d : Data r) : r.good 6971 7353 3677 6972 18922 :=
  r.join (g512_768_1_1 r d) (g768_895_1_1 r d) 6971 7353 (by decide +kernel)
theorem j1732 (r : Rules) (d : Data r) : r.good 6971 7002 109 6972 38754 :=
  r.join (j1730 r d) (j1731 r d) 6971 7002 (by decide +kernel)
theorem block38 (r : Rules) (d : Data r) : r.cover 6971 7001 :=
  r.finish (j1732 r d) 6971 7001 43 (by decide +kernel)
theorem j1733 (r : Rules) (d : Data r) : r.good 6950 7123 137 152 56 :=
  r.join (g31_33_50_51 r d) (g33_35_46_47 r d) 6950 7123 (by decide +kernel)
theorem j1734 (r : Rules) (d : Data r) : r.good 6920 7064 157 174 58 :=
  r.join (g35_37_42_44 r d) (g37_39_40_42 r d) 6920 7064 (by decide +kernel)
theorem j1735 (r : Rules) (d : Data r) : r.good 6950 7064 137 174 114 :=
  r.join (j1733 r d) (j1734 r d) 6950 7064 (by decide +kernel)
theorem j1736 (r : Rules) (d : Data r) : r.good 6965 7091 179 200 121 :=
  r.join (g39_43_36_39 r d) (g43_45_35_35 r d) 6965 7091 (by decide +kernel)
theorem j1737 (r : Rules) (d : Data r) : r.good 6965 7091 179 284 437 :=
  r.join (j1736 r d) (j1722 r d) 6965 7091 (by decide +kernel)
theorem j1738 (r : Rules) (d : Data r) : r.good 6965 7064 137 284 551 :=
  r.join (j1735 r d) (j1737 r d) 6965 7064 (by decide +kernel)
theorem j1739 (r : Rules) (d : Data r) : r.good 6965 7064 109 284 634 :=
  r.join (j1718 r d) (j1738 r d) 6965 7064 (by decide +kernel)
theorem j1740 (r : Rules) (d : Data r) : r.good 6965 7031 109 618 2363 :=
  r.join (j1739 r d) (j1727 r d) 6965 7031 (by decide +kernel)
theorem j1741 (r : Rules) (d : Data r) : r.good 6965 7031 109 1622 8167 :=
  r.join (j1740 r d) (j1601 r d) 6965 7031 (by decide +kernel)
theorem j1742 (r : Rules) (d : Data r) : r.good 6965 7031 109 3674 19773 :=
  r.join (j1741 r d) (g256_512_1_4 r d) 6965 7031 (by decide +kernel)
theorem j1743 (r : Rules) (d : Data r) : r.good 7001 7353 3677 7002 19178 :=
  r.join (g512_768_1_1 r d) (g768_900_1_1 r d) 7001 7353 (by decide +kernel)
theorem j1744 (r : Rules) (d : Data r) : r.good 7001 7031 109 7002 38951 :=
  r.join (j1742 r d) (j1743 r d) 7001 7031 (by decide +kernel)
theorem block39 (r : Rules) (d : Data r) : r.cover 7002 7031 :=
  r.finish (j1744 r d) 7002 7031 43 (by decide +kernel)
theorem j1745 (r : Rules) (d : Data r) : r.good 7006 7084 109 132 83 :=
  r.join (g27_29_62_64 r d) (g29_31_53_55 r d) 7006 7084 (by decide +kernel)
theorem j1746 (r : Rules) (d : Data r) : r.good 7009 7064 157 174 58 :=
  r.join (g35_37_43_44 r d) (g37_39_40_42 r d) 7009 7064 (by decide +kernel)
theorem j1747 (r : Rules) (d : Data r) : r.good 7009 7064 157 194 118 :=
  r.join (j1746 r d) (g39_43_36_39 r d) 7009 7064 (by decide +kernel)
theorem j1748 (r : Rules) (d : Data r) : r.good 7009 7064 137 194 174 :=
  r.join (j1733 r d) (j1747 r d) 7009 7064 (by decide +kernel)
theorem j1749 (r : Rules) (d : Data r) : r.good 7028 7173 211 252 187 :=
  r.join (g45_49_30_33 r d) (g49_53_28_30 r d) 7028 7173 (by decide +kernel)
theorem j1750 (r : Rules) (d : Data r) : r.good 6886 7195 257 314 227 :=
  r.join (g53_60_24_27 r d) (g60_64_22_24 r d) 6886 7195 (by decide +kernel)
theorem j1751 (r : Rules) (d : Data r) : r.good 7028 7173 211 314 414 :=
  r.join (j1749 r d) (j1750 r d) 7028 7173 (by decide +kernel)
theorem j1752 (r : Rules) (d : Data r) : r.good 7028 7091 197 314 475 :=
  r.join (g43_45_35_35 r d) (j1751 r d) 7028 7091 (by decide +kernel)
theorem j1753 (r : Rules) (d : Data r) : r.good 7028 7064 137 314 649 :=
  r.join (j1748 r d) (j1752 r d) 7028 7064 (by decide +kernel)
theorem j1754 (r : Rules) (d : Data r) : r.good 7028 7064 109 314 732 :=
  r.join (j1745 r d) (j1753 r d) 7028 7064 (by decide +kernel)
theorem j1755 (r : Rules) (d : Data r) : r.good 6896 7179 359 492 733 :=
  r.join (g70_82_16_19 r d) (g82_93_14_16 r d) 6896 7179 (by decide +kernel)
theorem j1756 (r : Rules) (d : Data r) : r.good 6896 7179 317 492 934 :=
  r.join (g64_70_19_22 r d) (j1755 r d) 6896 7179 (by decide +kernel)
theorem j1757 (r : Rules) (d : Data r) : r.good 6941 7179 317 632 1702 :=
  r.join (j1756 r d) (g93_114_11_14 r d) 6941 7179 (by decide +kernel)
theorem j1758 (r : Rules) (d : Data r) : r.good 7028 7064 109 632 2434 :=
  r.join (j1754 r d) (j1757 r d) 7028 7064 (by decide +kernel)
theorem j1759 (r : Rules) (d : Data r) : r.good 6484 7553 881 1622 4355 :=
  r.join (g150_203_5_8 r d) (g203_256_4_5 r d) 6484 7553 (by decide +kernel)
theorem j1760 (r : Rules) (d : Data r) : r.good 7016 7553 641 1622 5730 :=
  r.join (g114_150_8_11 r d) (j1759 r d) 7016 7553 (by decide +kernel)
end PiIntegral.Bulk

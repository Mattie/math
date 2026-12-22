module

public import classify.finite.GeneratedJoin6

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j4110 (r : Rules) (d : Data r) : r.good 8706 9926 1103 1622 3040 :=
  r.join (g183_202_7_8 r d) (j4109 r d) 8706 9926 (by decide +kernel)
theorem j4111 (r : Rules) (d : Data r) : r.good 8776 9409 941 1622 4039 :=
  r.join (g158_183_8_9 r d) (j4110 r d) 8776 9409 (by decide +kernel)
theorem j4112 (r : Rules) (d : Data r) : r.good 8776 9228 727 1622 5201 :=
  r.join (j4108 r d) (j4111 r d) 8776 9228 (by decide +kernel)
theorem j4113 (r : Rules) (d : Data r) : r.good 8799 8861 137 1622 8246 :=
  r.join (j4106 r d) (j4112 r d) 8799 8861 (by decide +kernel)
theorem j4114 (r : Rules) (d : Data r) : r.good 8799 8861 137 3674 19851 :=
  r.join (j4113 r d) (j4079 r d) 8799 8861 (by decide +kernel)
theorem j4115 (r : Rules) (d : Data r) : r.good 8799 8861 137 8168 45422 :=
  r.join (j4114 r d) (j3518 r d) 8799 8861 (by decide +kernel)
theorem j4116 (r : Rules) (d : Data r) : r.good 8799 8861 137 8784 49076 :=
  r.join (j4115 r d) (g1024_1094_1_1 r d) 8799 8861 (by decide +kernel)
theorem block91 (r : Rules) (d : Data r) : r.cover 8800 8860 :=
  r.finish (j4116 r d) 8800 8860 44 (by decide +kernel)
theorem j4117 (r : Rules) (d : Data r) : r.good 8758 8939 139 152 56 :=
  r.join (g32_33_63_64 r d) (g33_35_58_59 r d) 8758 8939 (by decide +kernel)
theorem j4118 (r : Rules) (d : Data r) : r.good 8823 8948 157 174 58 :=
  r.join (g35_37_54_56 r d) (g37_39_51_53 r d) 8823 8948 (by decide +kernel)
theorem j4119 (r : Rules) (d : Data r) : r.good 8823 8939 139 174 114 :=
  r.join (j4117 r d) (j4118 r d) 8823 8939 (by decide +kernel)
theorem j4120 (r : Rules) (d : Data r) : r.good 8756 8976 191 224 153 :=
  r.join (g41_45_44_46 r d) (g45_47_39_42 r d) 8756 8976 (by decide +kernel)
theorem j4121 (r : Rules) (d : Data r) : r.good 8756 8949 179 224 182 :=
  r.join (g39_41_48_49 r d) (j4120 r d) 8756 8949 (by decide +kernel)
theorem j4122 (r : Rules) (d : Data r) : r.good 8823 8939 139 224 296 :=
  r.join (j4119 r d) (j4121 r d) 8823 8939 (by decide +kernel)
theorem j4123 (r : Rules) (d : Data r) : r.good 8843 9079 227 252 126 :=
  r.join (g47_51_37_39 r d) (g51_53_35_37 r d) 8843 9079 (by decide +kernel)
theorem j4124 (r : Rules) (d : Data r) : r.good 8773 8994 257 314 358 :=
  r.join (g53_60_31_34 r d) (g60_64_28_30 r d) 8773 8994 (by decide +kernel)
theorem j4125 (r : Rules) (d : Data r) : r.good 8843 8994 227 314 484 :=
  r.join (j4123 r d) (j4124 r d) 8843 8994 (by decide +kernel)
theorem j4126 (r : Rules) (d : Data r) : r.good 8843 8939 139 314 780 :=
  r.join (j4122 r d) (j4125 r d) 8843 8939 (by decide +kernel)
theorem j4127 (r : Rules) (d : Data r) : r.good 8825 8974 317 390 372 :=
  r.join (g64_70_25_28 r d) (g70_76_22_24 r d) 8825 8974 (by decide +kernel)
theorem j4128 (r : Rules) (d : Data r) : r.good 8825 8974 317 462 791 :=
  r.join (j4127 r d) (g76_88_19_22 r d) 8825 8974 (by decide +kernel)
theorem j4129 (r : Rules) (d : Data r) : r.good 8656 9259 463 660 1095 :=
  r.join (g88_99_16_19 r d) (g99_119_13_16 r d) 8656 9259 (by decide +kernel)
theorem j4130 (r : Rules) (d : Data r) : r.good 8825 8974 317 660 1886 :=
  r.join (j4128 r d) (j4129 r d) 8825 8974 (by decide +kernel)
theorem j4131 (r : Rules) (d : Data r) : r.good 8843 8939 139 660 2666 :=
  r.join (j4126 r d) (j4130 r d) 8843 8939 (by decide +kernel)
theorem j4132 (r : Rules) (d : Data r) : r.good 8105 9080 797 1622 4818 :=
  r.join (g137_167_8_11 r d) (g167_256_5_8 r d) 8105 9080 (by decide +kernel)
theorem j4133 (r : Rules) (d : Data r) : r.good 8657 9080 661 1622 5463 :=
  r.join (g119_137_11_13 r d) (j4132 r d) 8657 9080 (by decide +kernel)
theorem j4134 (r : Rules) (d : Data r) : r.good 8843 8939 139 1622 8129 :=
  r.join (j4131 r d) (j4133 r d) 8843 8939 (by decide +kernel)
theorem j4135 (r : Rules) (d : Data r) : r.good 8843 8939 139 3674 19735 :=
  r.join (j4134 r d) (g256_512_2_5 r d) 8843 8939 (by decide +kernel)
theorem j4136 (r : Rules) (d : Data r) : r.good 8843 8939 139 8168 45306 :=
  r.join (j4135 r d) (j3518 r d) 8843 8939 (by decide +kernel)
theorem j4137 (r : Rules) (d : Data r) : r.good 8861 8939 139 8862 49432 :=
  r.join (j4136 r d) (g1024_1103_1_1 r d) 8861 8939 (by decide +kernel)
theorem block92 (r : Rules) (d : Data r) : r.cover 8861 8921 :=
  r.finish (j4137 r d) 8861 8921 44 (by decide +kernel)
theorem j4138 (r : Rules) (d : Data r) : r.good 8909 9088 149 158 57 :=
  r.join (g33_35_59_60 r d) (g35_36_56_57 r d) 8909 9088 (by decide +kernel)
theorem j4139 (r : Rules) (d : Data r) : r.good 8909 9034 139 158 85 :=
  r.join (g32_33_64_64 r d) (j4138 r d) 8909 9034 (by decide +kernel)
theorem j4140 (r : Rules) (d : Data r) : r.good 8851 9017 163 168 58 :=
  r.join (g36_37_54_55 r d) (g37_38_53_53 r d) 8851 9017 (by decide +kernel)
theorem j4141 (r : Rules) (d : Data r) : r.good 8851 8995 163 174 87 :=
  r.join (j4140 r d) (g38_39_51_51 r d) 8851 8995 (by decide +kernel)
theorem j4142 (r : Rules) (d : Data r) : r.good 8909 8995 139 174 172 :=
  r.join (j4139 r d) (j4141 r d) 8909 8995 (by decide +kernel)
theorem j4143 (r : Rules) (d : Data r) : r.good 8878 9128 179 194 59 :=
  r.join (g39_41_49_50 r d) (g41_43_46_47 r d) 8878 9128 (by decide +kernel)
theorem j4144 (r : Rules) (d : Data r) : r.good 8862 9072 211 228 61 :=
  r.join (g45_46_42_42 r d) (g46_48_39_40 r d) 8862 9072 (by decide +kernel)
theorem j4145 (r : Rules) (d : Data r) : r.good 8862 9061 197 228 91 :=
  r.join (g43_45_44_45 r d) (j4144 r d) 8862 9061 (by decide +kernel)
theorem j4146 (r : Rules) (d : Data r) : r.good 8878 9061 179 228 150 :=
  r.join (j4143 r d) (j4145 r d) 8878 9061 (by decide +kernel)
theorem j4147 (r : Rules) (d : Data r) : r.good 8909 8995 139 228 322 :=
  r.join (j4142 r d) (j4146 r d) 8909 8995 (by decide +kernel)
theorem j4148 (r : Rules) (d : Data r) : r.good 8917 9081 229 242 125 :=
  r.join (g48_50_38_39 r d) (g50_52_37_37 r d) 8917 9081 (by decide +kernel)
theorem j4149 (r : Rules) (d : Data r) : r.good 8877 9035 251 270 96 :=
  r.join (g52_54_34_35 r d) (g54_56_33_34 r d) 8877 9035 (by decide +kernel)
theorem j4150 (r : Rules) (d : Data r) : r.good 8917 9035 229 270 221 :=
  r.join (j4148 r d) (j4149 r d) 8917 9035 (by decide +kernel)
theorem j4151 (r : Rules) (d : Data r) : r.good 8864 8991 271 284 129 :=
  r.join (g56_58_32_33 r d) (g58_60_31_31 r d) 8864 8991 (by decide +kernel)
theorem j4152 (r : Rules) (d : Data r) : r.good 8903 9018 293 314 131 :=
  r.join (g60_62_29_30 r d) (g62_64_28_28 r d) 8903 9018 (by decide +kernel)
theorem j4153 (r : Rules) (d : Data r) : r.good 8903 8991 271 314 260 :=
  r.join (j4151 r d) (j4152 r d) 8903 8991 (by decide +kernel)
theorem j4154 (r : Rules) (d : Data r) : r.good 8917 8991 229 314 481 :=
  r.join (j4150 r d) (j4153 r d) 8917 8991 (by decide +kernel)
theorem j4155 (r : Rules) (d : Data r) : r.good 8917 8991 139 314 803 :=
  r.join (j4147 r d) (j4154 r d) 8917 8991 (by decide +kernel)
theorem j4156 (r : Rules) (d : Data r) : r.good 8876 9192 317 338 100 :=
  r.join (g64_65_28_28 r d) (g65_67_26_27 r d) 8876 9192 (by decide +kernel)
theorem j4157 (r : Rules) (d : Data r) : r.good 8825 9021 347 368 134 :=
  r.join (g67_70_25_25 r d) (g70_72_24_25 r d) 8825 9021 (by decide +kernel)
theorem j4158 (r : Rules) (d : Data r) : r.good 8876 9021 317 368 234 :=
  r.join (j4156 r d) (j4157 r d) 8876 9021 (by decide +kernel)
theorem j4159 (r : Rules) (d : Data r) : r.good 8822 9324 373 402 205 :=
  r.join (g72_75_23_24 r d) (g75_78_22_23 r d) 8822 9324 (by decide +kernel)
theorem j4160 (r : Rules) (d : Data r) : r.good 8876 9021 317 402 439 :=
  r.join (j4158 r d) (j4159 r d) 8876 9021 (by decide +kernel)
theorem j4161 (r : Rules) (d : Data r) : r.good 8873 9100 443 510 426 :=
  r.join (g84_90_19_20 r d) (g90_96_17_18 r d) 8873 9100 (by decide +kernel)
theorem j4162 (r : Rules) (d : Data r) : r.good 8873 8997 409 510 635 :=
  r.join (g78_84_20_21 r d) (j4161 r d) 8873 8997 (by decide +kernel)
theorem j4163 (r : Rules) (d : Data r) : r.good 8876 8997 317 510 1074 :=
  r.join (j4160 r d) (j4162 r d) 8876 8997 (by decide +kernel)
theorem j4164 (r : Rules) (d : Data r) : r.good 8912 9007 521 614 548 :=
  r.join (g96_101_16_17 r d) (g101_111_14_15 r d) 8912 9007 (by decide +kernel)
theorem j4165 (r : Rules) (d : Data r) : r.good 8912 9007 521 674 921 :=
  r.join (j4164 r d) (g111_121_13_14 r d) 8912 9007 (by decide +kernel)
theorem j4166 (r : Rules) (d : Data r) : r.good 8912 8997 317 674 1995 :=
  r.join (j4163 r d) (j4165 r d) 8912 8997 (by decide +kernel)
theorem j4167 (r : Rules) (d : Data r) : r.good 8917 8991 139 674 2798 :=
  r.join (j4155 r d) (j4166 r d) 8917 8991 (by decide +kernel)
theorem j4168 (r : Rules) (d : Data r) : r.good 8870 9658 743 888 851 :=
  r.join (g130_138_11_12 r d) (g138_153_10_11 r d) 8870 9658 (by decide +kernel)
theorem j4169 (r : Rules) (d : Data r) : r.good 8870 9477 677 888 1191 :=
  r.join (g121_130_12_13 r d) (j4168 r d) 8870 9477 (by decide +kernel)
theorem j4170 (r : Rules) (d : Data r) : r.good 8682 9831 1229 1622 2389 :=
  r.join (g199_228_6_7 r d) (g228_256_5_6 r d) 8682 9831 (by decide +kernel)
theorem j4171 (r : Rules) (d : Data r) : r.good 8682 9782 1087 1622 3202 :=
  r.join (g179_199_7_8 r d) (j4170 r d) 8682 9782 (by decide +kernel)
theorem j4172 (r : Rules) (d : Data r) : r.good 8682 9069 907 1622 4237 :=
  r.join (g153_179_8_9 r d) (j4171 r d) 8682 9069 (by decide +kernel)
theorem j4173 (r : Rules) (d : Data r) : r.good 8870 9069 677 1622 5428 :=
  r.join (j4169 r d) (j4172 r d) 8870 9069 (by decide +kernel)
theorem j4174 (r : Rules) (d : Data r) : r.good 8917 8991 139 1622 8226 :=
  r.join (j4167 r d) (j4173 r d) 8917 8991 (by decide +kernel)
theorem j4175 (r : Rules) (d : Data r) : r.good 8917 8991 139 3674 19831 :=
  r.join (j4174 r d) (j4079 r d) 8917 8991 (by decide +kernel)
theorem j4176 (r : Rules) (d : Data r) : r.good 8917 8991 139 8168 45402 :=
  r.join (j4175 r d) (j3518 r d) 8917 8991 (by decide +kernel)
theorem j4177 (r : Rules) (d : Data r) : r.good 8917 8991 139 8894 49737 :=
  r.join (j4176 r d) (g1024_1107_1_1 r d) 8917 8991 (by decide +kernel)
theorem block93 (r : Rules) (d : Data r) : r.cover 8922 8982 :=
  r.finish (j4177 r d) 8922 8982 44 (by decide +kernel)
theorem j4178 (r : Rules) (d : Data r) : r.good 8949 9088 149 158 57 :=
  r.join (g33_35_59_60 r d) (g35_36_57_57 r d) 8949 9088 (by decide +kernel)
theorem j4179 (r : Rules) (d : Data r) : r.good 8965 9127 163 168 58 :=
  r.join (g36_37_55_55 r d) (g37_38_53_54 r d) 8965 9127 (by decide +kernel)
theorem j4180 (r : Rules) (d : Data r) : r.good 8965 9127 163 174 58 :=
  r.join (j4179 r d) (g38_39_51_52 r d) 8965 9127 (by decide +kernel)
theorem j4181 (r : Rules) (d : Data r) : r.good 8965 9088 149 174 115 :=
  r.join (j4178 r d) (j4180 r d) 8965 9088 (by decide +kernel)
theorem j4182 (r : Rules) (d : Data r) : r.good 8955 9061 197 228 91 :=
  r.join (g43_45_45_45 r d) (j4144 r d) 8955 9061 (by decide +kernel)
theorem j4183 (r : Rules) (d : Data r) : r.good 8955 9061 179 228 150 :=
  r.join (j4143 r d) (j4182 r d) 8955 9061 (by decide +kernel)
theorem j4184 (r : Rules) (d : Data r) : r.good 8965 9061 149 228 265 :=
  r.join (j4181 r d) (j4183 r d) 8965 9061 (by decide +kernel)
theorem j4185 (r : Rules) (d : Data r) : r.good 8942 9251 251 264 95 :=
  r.join (g52_53_35_36 r d) (g53_55_34_35 r d) 8942 9251 (by decide +kernel)
theorem j4186 (r : Rules) (d : Data r) : r.good 8942 9081 229 264 220 :=
  r.join (j4148 r d) (j4185 r d) 8942 9081 (by decide +kernel)
theorem j4187 (r : Rules) (d : Data r) : r.good 8790 9055 277 294 129 :=
  r.join (g57_59_31_32 r d) (g59_61_30_31 r d) 8790 9055 (by decide +kernel)
theorem j4188 (r : Rules) (d : Data r) : r.good 8943 9055 269 294 193 :=
  r.join (g55_57_33_33 r d) (j4187 r d) 8943 9055 (by decide +kernel)
theorem j4189 (r : Rules) (d : Data r) : r.good 8943 9055 229 294 413 :=
  r.join (j4186 r d) (j4188 r d) 8943 9055 (by decide +kernel)
theorem j4190 (r : Rules) (d : Data r) : r.good 8965 9055 149 294 678 :=
  r.join (j4184 r d) (j4189 r d) 8965 9055 (by decide +kernel)
theorem j4191 (r : Rules) (d : Data r) : r.good 8825 9267 331 354 168 :=
  r.join (g65_67_26_27 r d) (g67_70_25_26 r d) 8825 9267 (by decide +kernel)
theorem j4192 (r : Rules) (d : Data r) : r.good 8876 9209 307 354 300 :=
  r.join (g61_65_28_29 r d) (j4191 r d) 8876 9209 (by decide +kernel)
theorem j4193 (r : Rules) (d : Data r) : r.good 8947 9095 379 410 206 :=
  r.join (g73_76_23_23 r d) (g76_79_21_22 r d) 8947 9095 (by decide +kernel)
theorem j4194 (r : Rules) (d : Data r) : r.good 8952 9095 359 410 274 :=
  r.join (g70_73_24_25 r d) (j4193 r d) 8952 9095 (by decide +kernel)
theorem j4195 (r : Rules) (d : Data r) : r.good 8952 9095 307 410 574 :=
  r.join (j4192 r d) (j4194 r d) 8952 9095 (by decide +kernel)
theorem j4196 (r : Rules) (d : Data r) : r.good 8982 9259 449 500 318 :=
  r.join (g85_88_19_20 r d) (g88_94_18_19 r d) 8982 9259 (by decide +kernel)
theorem j4197 (r : Rules) (d : Data r) : r.good 8982 9217 419 500 528 :=
  r.join (g79_85_20_21 r d) (j4196 r d) 8982 9217 (by decide +kernel)
theorem j4198 (r : Rules) (d : Data r) : r.good 8752 9053 503 578 398 :=
  r.join (g94_100_16_17 r d) (g100_105_15_16 r d) 8752 9053 (by decide +kernel)
theorem j4199 (r : Rules) (d : Data r) : r.good 8983 9391 587 692 670 :=
  r.join (g105_115_14_15 r d) (g115_124_13_14 r d) 8983 9391 (by decide +kernel)
theorem j4200 (r : Rules) (d : Data r) : r.good 8983 9053 503 692 1068 :=
  r.join (j4198 r d) (j4199 r d) 8983 9053 (by decide +kernel)
theorem j4201 (r : Rules) (d : Data r) : r.good 8983 9053 419 692 1596 :=
  r.join (j4197 r d) (j4200 r d) 8983 9053 (by decide +kernel)
theorem j4202 (r : Rules) (d : Data r) : r.good 8983 9053 307 692 2170 :=
  r.join (j4195 r d) (j4201 r d) 8983 9053 (by decide +kernel)
theorem j4203 (r : Rules) (d : Data r) : r.good 8983 9053 149 692 2848 :=
  r.join (j4190 r d) (j4202 r d) 8983 9053 (by decide +kernel)
theorem j4204 (r : Rules) (d : Data r) : r.good 8739 9131 761 972 1170 :=
  r.join (g133_149_10_11 r d) (g149_163_9_10 r d) 8739 9131 (by decide +kernel)
theorem j4205 (r : Rules) (d : Data r) : r.good 8739 9112 701 972 1474 :=
  r.join (g124_133_11_12 r d) (j4204 r d) 8739 9112 (by decide +kernel)
theorem j4206 (r : Rules) (d : Data r) : r.good 8598 9703 1213 1622 2512 :=
  r.join (g196_226_6_7 r d) (g226_256_5_6 r d) 8598 9703 (by decide +kernel)
theorem j4207 (r : Rules) (d : Data r) : r.good 8598 9458 1051 1622 3363 :=
  r.join (g175_196_7_8 r d) (j4206 r d) 8598 9458 (by decide +kernel)
theorem j4208 (r : Rules) (d : Data r) : r.good 8598 9458 977 1622 3842 :=
  r.join (g163_175_8_9 r d) (j4207 r d) 8598 9458 (by decide +kernel)
theorem j4209 (r : Rules) (d : Data r) : r.good 8739 9112 701 1622 5316 :=
  r.join (j4205 r d) (j4208 r d) 8739 9112 (by decide +kernel)
theorem j4210 (r : Rules) (d : Data r) : r.good 8983 9053 149 1622 8164 :=
  r.join (j4203 r d) (j4209 r d) 8983 9053 (by decide +kernel)
theorem j4211 (r : Rules) (d : Data r) : r.good 8983 9053 149 3674 19769 :=
  r.join (j4210 r d) (j4079 r d) 8983 9053 (by decide +kernel)
theorem j4212 (r : Rules) (d : Data r) : r.good 8983 9053 149 8168 45340 :=
  r.join (j4211 r d) (j3518 r d) 8983 9053 (by decide +kernel)
theorem j4213 (r : Rules) (d : Data r) : r.good 8983 9053 149 8972 50096 :=
  r.join (j4212 r d) (g1024_1115_1_1 r d) 8983 9053 (by decide +kernel)
theorem block94 (r : Rules) (d : Data r) : r.cover 8983 9043 :=
  r.finish (j4213 r d) 8983 9043 44 (by decide +kernel)
theorem j4214 (r : Rules) (d : Data r) : r.good 8996 9105 157 174 87 :=
  r.join (g35_37_55_57 r d) (g37_39_52_54 r d) 8996 9105 (by decide +kernel)
theorem j4215 (r : Rules) (d : Data r) : r.good 8996 9105 149 174 115 :=
  r.join (g33_35_59_61 r d) (j4214 r d) 8996 9105 (by decide +kernel)
theorem j4216 (r : Rules) (d : Data r) : r.good 8955 9167 191 224 122 :=
  r.join (g41_45_45_47 r d) (g45_47_40_43 r d) 8955 9167 (by decide +kernel)
theorem j4217 (r : Rules) (d : Data r) : r.good 8955 9128 179 224 151 :=
  r.join (g39_41_49_50 r d) (j4216 r d) 8955 9128 (by decide +kernel)
theorem j4218 (r : Rules) (d : Data r) : r.good 8996 9105 149 224 266 :=
  r.join (j4215 r d) (j4217 r d) 8996 9105 (by decide +kernel)
theorem j4219 (r : Rules) (d : Data r) : r.good 8942 9157 227 264 158 :=
  r.join (g47_51_37_40 r d) (g51_55_34_37 r d) 8942 9157 (by decide +kernel)
theorem j4220 (r : Rules) (d : Data r) : r.good 9019 9145 269 312 260 :=
  r.join (g55_59_32_33 r d) (g59_63_29_32 r d) 9019 9145 (by decide +kernel)
theorem j4221 (r : Rules) (d : Data r) : r.good 9019 9145 227 312 418 :=
  r.join (j4219 r d) (j4220 r d) 9019 9145 (by decide +kernel)
theorem j4222 (r : Rules) (d : Data r) : r.good 9019 9105 149 312 684 :=
  r.join (j4218 r d) (j4221 r d) 9019 9105 (by decide +kernel)
theorem j4223 (r : Rules) (d : Data r) : r.good 8998 9368 347 410 375 :=
  r.join (g67_73_24_26 r d) (g73_79_22_24 r d) 8998 9368 (by decide +kernel)
theorem j4224 (r : Rules) (d : Data r) : r.good 8998 9368 313 410 508 :=
  r.join (g63_67_26_29 r d) (j4223 r d) 8998 9368 (by decide +kernel)
theorem j4225 (r : Rules) (d : Data r) : r.good 9008 9252 487 678 1102 :=
  r.join (g91_102_16_18 r d) (g102_122_13_16 r d) 9008 9252 (by decide +kernel)
theorem j4226 (r : Rules) (d : Data r) : r.good 9008 9217 419 678 1524 :=
  r.join (g79_91_18_21 r d) (j4225 r d) 9008 9217 (by decide +kernel)
theorem j4227 (r : Rules) (d : Data r) : r.good 9008 9217 313 678 2032 :=
  r.join (j4224 r d) (j4226 r d) 9008 9217 (by decide +kernel)
theorem j4228 (r : Rules) (d : Data r) : r.good 9019 9105 149 678 2716 :=
  r.join (j4222 r d) (j4227 r d) 9019 9105 (by decide +kernel)
theorem j4229 (r : Rules) (d : Data r) : r.good 8105 9170 811 1622 4740 :=
  r.join (g139_169_8_11 r d) (g169_256_5_8 r d) 8105 9170 (by decide +kernel)
theorem j4230 (r : Rules) (d : Data r) : r.good 8899 9170 683 1622 5350 :=
  r.join (g122_139_11_13 r d) (j4229 r d) 8899 9170 (by decide +kernel)
theorem j4231 (r : Rules) (d : Data r) : r.good 9019 9105 149 1622 8066 :=
  r.join (j4228 r d) (j4230 r d) 9019 9105 (by decide +kernel)
theorem j4232 (r : Rules) (d : Data r) : r.good 9019 9105 149 3674 19672 :=
  r.join (j4231 r d) (g256_512_2_5 r d) 9019 9105 (by decide +kernel)
theorem j4233 (r : Rules) (d : Data r) : r.good 9019 9105 149 8168 45243 :=
  r.join (j4232 r d) (j3518 r d) 9019 9105 (by decide +kernel)
theorem j4234 (r : Rules) (d : Data r) : r.good 9043 9105 149 9044 50419 :=
  r.join (j4233 r d) (g1024_1123_1_1 r d) 9043 9105 (by decide +kernel)
theorem block95 (r : Rules) (d : Data r) : r.cover 9044 9104 :=
  r.finish (j4234 r d) 9044 9104 44 (by decide +kernel)
theorem j4235 (r : Rules) (d : Data r) : r.good 8996 9184 157 174 87 :=
  r.join (g35_37_55_58 r d) (g37_39_52_54 r d) 8996 9184 (by decide +kernel)
theorem j4236 (r : Rules) (d : Data r) : r.good 9060 9184 149 174 144 :=
  r.join (g33_35_60_61 r d) (j4235 r d) 9060 9184 (by decide +kernel)
theorem j4237 (r : Rules) (d : Data r) : r.good 9050 9167 179 224 151 :=
  r.join (g39_41_50_51 r d) (j4216 r d) 9050 9167 (by decide +kernel)
theorem j4238 (r : Rules) (d : Data r) : r.good 9060 9167 149 224 295 :=
  r.join (j4236 r d) (j4237 r d) 9060 9167 (by decide +kernel)
theorem j4239 (r : Rules) (d : Data r) : r.good 9082 9306 227 252 157 :=
  r.join (g47_51_38_40 r d) (g51_53_36_38 r d) 9082 9306 (by decide +kernel)
theorem j4240 (r : Rules) (d : Data r) : r.good 9077 9251 257 314 358 :=
  r.join (g53_60_32_35 r d) (g60_64_29_31 r d) 9077 9251 (by decide +kernel)
theorem j4241 (r : Rules) (d : Data r) : r.good 9082 9251 227 314 515 :=
  r.join (j4239 r d) (j4240 r d) 9082 9251 (by decide +kernel)
theorem j4242 (r : Rules) (d : Data r) : r.good 9082 9167 149 314 810 :=
  r.join (j4238 r d) (j4241 r d) 9082 9167 (by decide +kernel)
theorem j4243 (r : Rules) (d : Data r) : r.good 8947 9192 317 390 372 :=
  r.join (g64_70_25_28 r d) (g70_76_23_25 r d) 8947 9192 (by decide +kernel)
theorem j4244 (r : Rules) (d : Data r) : r.good 9051 9525 397 492 597 :=
  r.join (g76_82_21_23 r d) (g82_93_18_21 r d) 9051 9525 (by decide +kernel)
theorem j4245 (r : Rules) (d : Data r) : r.good 9051 9192 317 492 969 :=
  r.join (j4243 r d) (j4244 r d) 9051 9192 (by decide +kernel)
theorem j4246 (r : Rules) (d : Data r) : r.good 8879 9231 499 684 1067 :=
  r.join (g93_104_15_18 r d) (g104_123_13_15 r d) 8879 9231 (by decide +kernel)
theorem j4247 (r : Rules) (d : Data r) : r.good 9051 9192 317 684 2036 :=
  r.join (j4245 r d) (j4246 r d) 9051 9192 (by decide +kernel)
theorem j4248 (r : Rules) (d : Data r) : r.good 9082 9167 149 684 2846 :=
  r.join (j4242 r d) (j4247 r d) 9082 9167 (by decide +kernel)
theorem j4249 (r : Rules) (d : Data r) : r.good 8105 9170 821 1622 4702 :=
  r.join (g140_169_8_11 r d) (g169_256_5_8 r d) 8105 9170 (by decide +kernel)
theorem j4250 (r : Rules) (d : Data r) : r.good 8921 9170 691 1622 5313 :=
  r.join (g123_140_11_13 r d) (j4249 r d) 8921 9170 (by decide +kernel)
theorem j4251 (r : Rules) (d : Data r) : r.good 9082 9167 149 1622 8159 :=
  r.join (j4248 r d) (j4250 r d) 9082 9167 (by decide +kernel)
theorem j4252 (r : Rules) (d : Data r) : r.good 9082 9167 149 3674 19765 :=
  r.join (j4251 r d) (g256_512_2_5 r d) 9082 9167 (by decide +kernel)
theorem j4253 (r : Rules) (d : Data r) : r.good 9082 9167 149 8168 45336 :=
  r.join (j4252 r d) (j3518 r d) 9082 9167 (by decide +kernel)
theorem j4254 (r : Rules) (d : Data r) : r.good 9103 9167 149 9104 50775 :=
  r.join (j4253 r d) (g1024_1128_1_1 r d) 9103 9167 (by decide +kernel)
theorem block96 (r : Rules) (d : Data r) : r.cover 9105 9165 :=
  r.finish (j4254 r d) 9105 9165 44 (by decide +kernel)
theorem j4255 (r : Rules) (d : Data r) : r.good 9128 9262 157 174 87 :=
  r.join (g35_37_56_58 r d) (g37_39_52_55 r d) 9128 9262 (by decide +kernel)
theorem j4256 (r : Rules) (d : Data r) : r.good 9128 9237 149 174 144 :=
  r.join (g33_35_60_61 r d) (j4255 r d) 9128 9237 (by decide +kernel)
theorem j4257 (r : Rules) (d : Data r) : r.good 9154 9307 179 200 89 :=
  r.join (g39_41_50_51 r d) (g41_45_46_48 r d) 9154 9307 (by decide +kernel)
theorem j4258 (r : Rules) (d : Data r) : r.good 9154 9237 149 200 233 :=
  r.join (j4256 r d) (j4257 r d) 9154 9237 (by decide +kernel)
theorem j4259 (r : Rules) (d : Data r) : r.good 9160 9283 211 252 188 :=
  r.join (g45_49_40_43 r d) (g49_53_36_39 r d) 9160 9283 (by decide +kernel)
theorem j4260 (r : Rules) (d : Data r) : r.good 9160 9251 211 314 546 :=
  r.join (j4259 r d) (j4240 r d) 9160 9251 (by decide +kernel)
theorem j4261 (r : Rules) (d : Data r) : r.good 9160 9237 149 314 779 :=
  r.join (j4258 r d) (j4260 r d) 9160 9237 (by decide +kernel)
theorem j4262 (r : Rules) (d : Data r) : r.good 9099 9368 317 410 475 :=
  r.join (g64_67_27_29 r d) (j4223 r d) 9099 9368 (by decide +kernel)
theorem j4263 (r : Rules) (d : Data r) : r.good 9101 9368 317 480 897 :=
  r.join (j4262 r d) (g79_91_19_22 r d) 9101 9368 (by decide +kernel)
theorem j4264 (r : Rules) (d : Data r) : r.good 9101 9252 317 678 1999 :=
  r.join (j4263 r d) (j4225 r d) 9101 9252 (by decide +kernel)
theorem j4265 (r : Rules) (d : Data r) : r.good 9160 9237 149 678 2778 :=
  r.join (j4261 r d) (j4264 r d) 9160 9237 (by decide +kernel)
theorem j4266 (r : Rules) (d : Data r) : r.good 9117 9561 683 1014 1788 :=
  r.join (g122_139_11_13 r d) (g139_169_9_11 r d) 9117 9561 (by decide +kernel)
theorem j4267 (r : Rules) (d : Data r) : r.good 9149 9232 1019 1622 3604 :=
  r.join (g169_213_7_9 r d) (g213_256_5_6 r d) 9149 9232 (by decide +kernel)
theorem j4268 (r : Rules) (d : Data r) : r.good 9149 9232 683 1622 5392 :=
  r.join (j4266 r d) (j4267 r d) 9149 9232 (by decide +kernel)
theorem j4269 (r : Rules) (d : Data r) : r.good 9160 9232 149 1622 8170 :=
  r.join (j4265 r d) (j4268 r d) 9160 9232 (by decide +kernel)
theorem j4270 (r : Rules) (d : Data r) : r.good 9160 9232 149 3674 19776 :=
  r.join (j4269 r d) (g256_512_2_5 r d) 9160 9232 (by decide +kernel)
theorem j4271 (r : Rules) (d : Data r) : r.good 9160 9232 149 8168 45347 :=
  r.join (j4270 r d) (j3518 r d) 9160 9232 (by decide +kernel)
theorem j4272 (r : Rules) (d : Data r) : r.good 9161 9232 149 9162 51154 :=
  r.join (j4271 r d) (g1024_1135_1_1 r d) 9161 9232 (by decide +kernel)
theorem block97 (r : Rules) (d : Data r) : r.cover 9166 9225 :=
  r.finish (j4272 r d) 9166 9225 44 (by decide +kernel)
theorem j4273 (r : Rules) (d : Data r) : r.good 9169 9351 157 174 58 :=
  r.join (g35_37_56_59 r d) (g37_39_53_55 r d) 9169 9351 (by decide +kernel)
theorem j4274 (r : Rules) (d : Data r) : r.good 9211 9351 149 174 115 :=
  r.join (g33_35_61_62 r d) (j4273 r d) 9211 9351 (by decide +kernel)
theorem j4275 (r : Rules) (d : Data r) : r.good 9154 9358 191 224 122 :=
  r.join (g41_45_46_48 r d) (g45_47_41_44 r d) 9154 9358 (by decide +kernel)
theorem j4276 (r : Rules) (d : Data r) : r.good 9154 9307 179 224 151 :=
  r.join (g39_41_50_51 r d) (j4275 r d) 9154 9307 (by decide +kernel)
theorem j4277 (r : Rules) (d : Data r) : r.good 9211 9307 149 224 266 :=
  r.join (j4274 r d) (j4276 r d) 9211 9307 (by decide +kernel)
theorem j4278 (r : Rules) (d : Data r) : r.good 9205 9306 227 264 189 :=
  r.join (g47_51_38_40 r d) (g51_55_35_38 r d) 9205 9306 (by decide +kernel)
theorem j4279 (r : Rules) (d : Data r) : r.good 9019 9338 269 312 260 :=
  r.join (g55_59_32_34 r d) (g59_63_29_32 r d) 9019 9338 (by decide +kernel)
theorem j4280 (r : Rules) (d : Data r) : r.good 9205 9306 227 312 449 :=
  r.join (j4278 r d) (j4279 r d) 9205 9306 (by decide +kernel)
theorem j4281 (r : Rules) (d : Data r) : r.good 9211 9306 149 312 715 :=
  r.join (j4277 r d) (j4280 r d) 9211 9306 (by decide +kernel)
theorem j4282 (r : Rules) (d : Data r) : r.good 9178 9333 313 390 405 :=
  r.join (g63_70_26_29 r d) (g70_76_23_25 r d) 9178 9333 (by decide +kernel)
theorem j4283 (r : Rules) (d : Data r) : r.good 9226 9298 463 660 1095 :=
  r.join (g88_99_17_20 r d) (g99_119_14_16 r d) 9226 9298 (by decide +kernel)
theorem j4284 (r : Rules) (d : Data r) : r.good 9226 9298 397 660 1514 :=
  r.join (g76_88_20_23 r d) (j4283 r d) 9226 9298 (by decide +kernel)
theorem j4285 (r : Rules) (d : Data r) : r.good 9226 9298 313 660 1919 :=
  r.join (j4282 r d) (j4284 r d) 9226 9298 (by decide +kernel)
theorem j4286 (r : Rules) (d : Data r) : r.good 9226 9298 149 660 2634 :=
  r.join (j4281 r d) (j4285 r d) 9226 9298 (by decide +kernel)
theorem j4287 (r : Rules) (d : Data r) : r.good 8973 9563 661 998 1821 :=
  r.join (g119_137_11_14 r d) (g137_167_9_11 r d) 8973 9563 (by decide +kernel)
theorem j4288 (r : Rules) (d : Data r) : r.good 9121 10089 1009 1622 3683 :=
  r.join (g167_212_7_9 r d) (g212_256_5_7 r d) 9121 10089 (by decide +kernel)
theorem j4289 (r : Rules) (d : Data r) : r.good 9121 9563 661 1622 5504 :=
  r.join (j4287 r d) (j4288 r d) 9121 9563 (by decide +kernel)
theorem j4290 (r : Rules) (d : Data r) : r.good 9226 9298 149 1622 8138 :=
  r.join (j4286 r d) (j4289 r d) 9226 9298 (by decide +kernel)
theorem j4291 (r : Rules) (d : Data r) : r.good 9226 9298 149 3674 19744 :=
  r.join (j4290 r d) (g256_512_2_5 r d) 9226 9298 (by decide +kernel)
theorem j4292 (r : Rules) (d : Data r) : r.good 9226 9298 149 8168 45315 :=
  r.join (j4291 r d) (j3518 r d) 9226 9298 (by decide +kernel)
theorem j4293 (r : Rules) (d : Data r) : r.good 9226 9298 149 9222 51491 :=
  r.join (j4292 r d) (g1024_1142_1_1 r d) 9226 9298 (by decide +kernel)
theorem block98 (r : Rules) (d : Data r) : r.cover 9226 9286 :=
  r.finish (j4293 r d) 9226 9286 44 (by decide +kernel)
theorem j4294 (r : Rules) (d : Data r) : r.good 9231 9358 179 224 151 :=
  r.join (g39_41_51_52 r d) (j4275 r d) 9231 9358 (by decide +kernel)
theorem j4295 (r : Rules) (d : Data r) : r.good 9231 9351 149 224 266 :=
  r.join (j4274 r d) (j4294 r d) 9231 9351 (by decide +kernel)
theorem j4296 (r : Rules) (d : Data r) : r.good 9205 9398 227 264 189 :=
  r.join (g47_51_38_41 r d) (g51_55_35_38 r d) 9205 9398 (by decide +kernel)
theorem j4297 (r : Rules) (d : Data r) : r.good 9273 9414 269 294 194 :=
  r.join (g55_59_33_34 r d) (g59_61_31_33 r d) 9273 9414 (by decide +kernel)
theorem j4298 (r : Rules) (d : Data r) : r.good 9273 9398 227 294 383 :=
  r.join (j4296 r d) (j4297 r d) 9273 9398 (by decide +kernel)
theorem j4299 (r : Rules) (d : Data r) : r.good 9273 9351 149 294 649 :=
  r.join (j4295 r d) (j4298 r d) 9273 9351 (by decide +kernel)
theorem j4300 (r : Rules) (d : Data r) : r.good 9131 9541 331 398 373 :=
  r.join (g65_71_25_28 r d) (g71_77_23_25 r d) 9131 9541 (by decide +kernel)
theorem j4301 (r : Rules) (d : Data r) : r.good 9193 9516 307 398 505 :=
  r.join (g61_65_29_30 r d) (j4300 r d) 9193 9516 (by decide +kernel)
theorem j4302 (r : Rules) (d : Data r) : r.good 9260 9623 401 504 634 :=
  r.join (g77_89_20_23 r d) (g89_95_18_20 r d) 9260 9623 (by decide +kernel)
theorem j4303 (r : Rules) (d : Data r) : r.good 9113 9487 509 702 1071 :=
  r.join (g95_106_15_18 r d) (g106_125_13_15 r d) 9113 9487 (by decide +kernel)
theorem j4304 (r : Rules) (d : Data r) : r.good 9260 9487 401 702 1705 :=
  r.join (j4302 r d) (j4303 r d) 9260 9487 (by decide +kernel)
theorem j4305 (r : Rules) (d : Data r) : r.good 9260 9487 307 702 2210 :=
  r.join (j4301 r d) (j4304 r d) 9260 9487 (by decide +kernel)
theorem j4306 (r : Rules) (d : Data r) : r.good 9273 9351 149 702 2859 :=
  r.join (j4299 r d) (j4305 r d) 9273 9351 (by decide +kernel)
theorem j4307 (r : Rules) (d : Data r) : r.good 9189 9923 709 1022 1755 :=
  r.join (g125_142_11_13 r d) (g142_171_9_11 r d) 9189 9923 (by decide +kernel)
theorem j4308 (r : Rules) (d : Data r) : r.good 9233 10309 1031 1622 3523 :=
  r.join (g171_214_7_9 r d) (g214_256_5_7 r d) 9233 10309 (by decide +kernel)
theorem j4309 (r : Rules) (d : Data r) : r.good 9233 9923 709 1622 5278 :=
  r.join (j4307 r d) (j4308 r d) 9233 9923 (by decide +kernel)
theorem j4310 (r : Rules) (d : Data r) : r.good 9273 9351 149 1622 8137 :=
  r.join (j4306 r d) (j4309 r d) 9273 9351 (by decide +kernel)
theorem j4311 (r : Rules) (d : Data r) : r.good 9273 9351 149 3674 19743 :=
  r.join (j4310 r d) (g256_512_2_5 r d) 9273 9351 (by decide +kernel)
theorem j4312 (r : Rules) (d : Data r) : r.good 9273 9351 149 8168 45314 :=
  r.join (j4311 r d) (j3518 r d) 9273 9351 (by decide +kernel)
theorem j4313 (r : Rules) (d : Data r) : r.good 9283 9351 149 9284 51859 :=
  r.join (j4312 r d) (g1024_1149_1_1 r d) 9283 9351 (by decide +kernel)
theorem block99 (r : Rules) (d : Data r) : r.cover 9287 9347 :=
  r.finish (j4313 r d) 9287 9347 44 (by decide +kernel)
theorem j4314 (r : Rules) (d : Data r) : r.good 9263 9512 151 158 28 :=
  r.join (g34_35_61_62 r d) (g35_36_59_60 r d) 9263 9512 (by decide +kernel)
theorem j4315 (r : Rules) (d : Data r) : r.good 9263 9512 149 158 56 :=
  r.join (g33_34_62_63 r d) (j4314 r d) 9263 9512 (by decide +kernel)
theorem j4316 (r : Rules) (d : Data r) : r.good 9291 9518 163 168 58 :=
  r.join (g36_37_57_58 r d) (g37_38_55_56 r d) 9291 9518 (by decide +kernel)
theorem j4317 (r : Rules) (d : Data r) : r.good 9342 9514 163 174 87 :=
  r.join (j4316 r d) (g38_39_54_54 r d) 9342 9514 (by decide +kernel)
theorem j4318 (r : Rules) (d : Data r) : r.good 9342 9512 149 174 143 :=
  r.join (j4315 r d) (j4317 r d) 9342 9512 (by decide +kernel)
theorem j4319 (r : Rules) (d : Data r) : r.good 9264 9549 191 198 90 :=
  r.join (g41_43_48_49 r d) (g43_44_47_48 r d) 9264 9549 (by decide +kernel)
theorem j4320 (r : Rules) (d : Data r) : r.good 9264 9486 179 198 119 :=
  r.join (g39_41_51_52 r d) (j4319 r d) 9264 9486 (by decide +kernel)
theorem j4321 (r : Rules) (d : Data r) : r.good 9284 9494 199 212 60 :=
  r.join (g44_45_46_47 r d) (g45_46_44_44 r d) 9284 9494 (by decide +kernel)
theorem j4322 (r : Rules) (d : Data r) : r.good 9307 9494 199 228 122 :=
  r.join (j4321 r d) (g46_48_41_42 r d) 9307 9494 (by decide +kernel)
theorem j4323 (r : Rules) (d : Data r) : r.good 9307 9486 179 228 241 :=
  r.join (j4320 r d) (j4322 r d) 9307 9486 (by decide +kernel)
theorem j4324 (r : Rules) (d : Data r) : r.good 9342 9486 149 228 384 :=
  r.join (j4318 r d) (j4323 r d) 9342 9486 (by decide +kernel)
theorem j4325 (r : Rules) (d : Data r) : r.good 9320 9559 229 242 125 :=
  r.join (g48_50_40_41 r d) (g50_52_38_39 r d) 9320 9559 (by decide +kernel)
theorem j4326 (r : Rules) (d : Data r) : r.good 9252 9537 251 264 95 :=
  r.join (g52_54_36_37 r d) (g54_55_35_36 r d) 9252 9537 (by decide +kernel)
theorem j4327 (r : Rules) (d : Data r) : r.good 9320 9537 229 264 220 :=
  r.join (j4325 r d) (j4326 r d) 9320 9537 (by decide +kernel)
theorem j4328 (r : Rules) (d : Data r) : r.good 9273 9683 269 282 128 :=
  r.join (g55_57_34_35 r d) (g57_59_33_34 r d) 9273 9683 (by decide +kernel)
theorem j4329 (r : Rules) (d : Data r) : r.good 9339 9621 283 294 64 :=
  r.join (g59_60_33_33 r d) (g60_61_31_32 r d) 9339 9621 (by decide +kernel)
theorem j4330 (r : Rules) (d : Data r) : r.good 9339 9621 269 294 192 :=
  r.join (j4328 r d) (j4329 r d) 9339 9621 (by decide +kernel)
theorem j4331 (r : Rules) (d : Data r) : r.good 9339 9537 229 294 412 :=
  r.join (j4327 r d) (j4330 r d) 9339 9537 (by decide +kernel)
theorem j4332 (r : Rules) (d : Data r) : r.good 9342 9486 149 294 796 :=
  r.join (j4324 r d) (j4331 r d) 9342 9486 (by decide +kernel)
theorem j4333 (r : Rules) (d : Data r) : r.good 9178 9598 331 354 168 :=
  r.join (g65_67_27_28 r d) (g67_70_26_27 r d) 9178 9598 (by decide +kernel)
theorem j4334 (r : Rules) (d : Data r) : r.good 9193 9516 307 354 300 :=
  r.join (g61_65_29_30 r d) (j4333 r d) 9193 9516 (by decide +kernel)
theorem j4335 (r : Rules) (d : Data r) : r.good 9336 9474 379 410 206 :=
  r.join (g73_76_24_24 r d) (g76_79_22_23 r d) 9336 9474 (by decide +kernel)
theorem j4336 (r : Rules) (d : Data r) : r.good 9336 9474 359 410 308 :=
  r.join (g70_73_25_26 r d) (j4335 r d) 9336 9474 (by decide +kernel)
theorem j4337 (r : Rules) (d : Data r) : r.good 9336 9474 359 444 518 :=
  r.join (j4336 r d) (g79_85_21_22 r d) 9336 9474 (by decide +kernel)
theorem j4338 (r : Rules) (d : Data r) : r.good 9336 9474 307 444 818 :=
  r.join (j4334 r d) (j4337 r d) 9336 9474 (by decide +kernel)
theorem j4339 (r : Rules) (d : Data r) : r.good 9101 9722 463 500 213 :=
  r.join (g88_91_19_20 r d) (g91_94_18_19 r d) 9101 9722 (by decide +kernel)
theorem j4340 (r : Rules) (d : Data r) : r.good 9220 9722 449 500 318 :=
  r.join (g85_88_20_21 r d) (j4339 r d) 9220 9722 (by decide +kernel)
theorem j4341 (r : Rules) (d : Data r) : r.good 9299 9556 503 578 398 :=
  r.join (g94_100_17_18 r d) (g100_105_16_17 r d) 9299 9556 (by decide +kernel)
theorem j4342 (r : Rules) (d : Data r) : r.good 9254 9807 613 702 523 :=
  r.join (g110_120_14_15 r d) (g120_125_13_14 r d) 9254 9807 (by decide +kernel)
theorem j4343 (r : Rules) (d : Data r) : r.good 9254 9807 587 702 707 :=
  r.join (g105_110_15_16 r d) (j4342 r d) 9254 9807 (by decide +kernel)
theorem j4344 (r : Rules) (d : Data r) : r.good 9299 9556 503 702 1105 :=
  r.join (j4341 r d) (j4343 r d) 9299 9556 (by decide +kernel)
theorem j4345 (r : Rules) (d : Data r) : r.good 9299 9556 449 702 1423 :=
  r.join (j4340 r d) (j4344 r d) 9299 9556 (by decide +kernel)
theorem j4346 (r : Rules) (d : Data r) : r.good 9336 9474 307 702 2241 :=
  r.join (j4338 r d) (j4345 r d) 9336 9474 (by decide +kernel)
theorem j4347 (r : Rules) (d : Data r) : r.good 9342 9474 149 702 3037 :=
  r.join (j4332 r d) (j4346 r d) 9342 9474 (by decide +kernel)
theorem j4348 (r : Rules) (d : Data r) : r.good 9132 9925 709 824 612 :=
  r.join (g125_134_12_13 r d) (g134_142_11_12 r d) 9132 9925 (by decide +kernel)
theorem j4349 (r : Rules) (d : Data r) : r.good 9290 9923 827 1020 1102 :=
  r.join (g142_157_10_11 r d) (g157_170_9_10 r d) 9290 9923 (by decide +kernel)
theorem j4350 (r : Rules) (d : Data r) : r.good 9290 9923 709 1020 1714 :=
  r.join (j4348 r d) (j4349 r d) 9290 9923 (by decide +kernel)
theorem j4351 (r : Rules) (d : Data r) : r.good 8682 9847 1231 1622 2347 :=
  r.join (g200_228_6_7 r d) (g228_256_5_6 r d) 8682 9847 (by decide +kernel)
theorem j4352 (r : Rules) (d : Data r) : r.good 8682 9836 1093 1622 3120 :=
  r.join (g181_200_7_8 r d) (j4351 r d) 8682 9836 (by decide +kernel)
theorem j4353 (r : Rules) (d : Data r) : r.good 8728 9836 1021 1622 3561 :=
  r.join (g170_181_8_9 r d) (j4352 r d) 8728 9836 (by decide +kernel)
theorem j4354 (r : Rules) (d : Data r) : r.good 9290 9836 709 1622 5275 :=
  r.join (j4350 r d) (j4353 r d) 9290 9836 (by decide +kernel)
theorem j4355 (r : Rules) (d : Data r) : r.good 9342 9474 149 1622 8312 :=
  r.join (j4347 r d) (j4354 r d) 9342 9474 (by decide +kernel)
theorem j4356 (r : Rules) (d : Data r) : r.good 9342 9474 149 3674 19917 :=
  r.join (j4355 r d) (j4079 r d) 9342 9474 (by decide +kernel)
theorem j4357 (r : Rules) (d : Data r) : r.good 9342 9474 149 8168 45488 :=
  r.join (j4356 r d) (j3518 r d) 9342 9474 (by decide +kernel)
theorem j4358 (r : Rules) (d : Data r) : r.good 9343 9474 149 9344 52402 :=
  r.join (j4357 r d) (g1024_1156_1_1 r d) 9343 9474 (by decide +kernel)
theorem block100 (r : Rules) (d : Data r) : r.cover 9348 9469 :=
  r.finish (j4358 r d) 9348 9469 44 (by decide +kernel)
theorem j4359 (r : Rules) (d : Data r) : r.good 9420 9663 151 158 28 :=
  r.join (g34_35_62_63 r d) (g35_36_60_61 r d) 9420 9663 (by decide +kernel)
theorem j4360 (r : Rules) (d : Data r) : r.good 9420 9663 149 158 56 :=
  r.join (g33_34_63_64 r d) (j4359 r d) 9420 9663 (by decide +kernel)
theorem j4361 (r : Rules) (d : Data r) : r.good 9454 9616 163 168 58 :=
  r.join (g36_37_58_58 r d) (g37_38_56_57 r d) 9454 9616 (by decide +kernel)
theorem j4362 (r : Rules) (d : Data r) : r.good 9454 9616 163 174 58 :=
  r.join (j4361 r d) (g38_39_54_55 r d) 9454 9616 (by decide +kernel)
theorem j4363 (r : Rules) (d : Data r) : r.good 9454 9616 149 174 114 :=
  r.join (j4360 r d) (j4362 r d) 9454 9616 (by decide +kernel)
theorem j4364 (r : Rules) (d : Data r) : r.good 9457 9665 179 194 89 :=
  r.join (g39_41_52_53 r d) (g41_43_49_50 r d) 9457 9665 (by decide +kernel)
theorem j4365 (r : Rules) (d : Data r) : r.good 9366 9705 211 224 61 :=
  r.join (g45_46_44_45 r d) (g46_47_42_43 r d) 9366 9705 (by decide +kernel)
theorem j4366 (r : Rules) (d : Data r) : r.good 9366 9652 197 224 122 :=
  r.join (g43_45_47_48 r d) (j4365 r d) 9366 9652 (by decide +kernel)
theorem j4367 (r : Rules) (d : Data r) : r.good 9457 9652 179 224 211 :=
  r.join (j4364 r d) (j4366 r d) 9457 9652 (by decide +kernel)
theorem j4368 (r : Rules) (d : Data r) : r.good 9457 9616 149 224 325 :=
  r.join (j4363 r d) (j4367 r d) 9457 9616 (by decide +kernel)
theorem j4369 (r : Rules) (d : Data r) : r.good 9389 9760 227 234 93 :=
  r.join (g47_49_41_42 r d) (g49_50_40_41 r d) 9389 9760 (by decide +kernel)
theorem j4370 (r : Rules) (d : Data r) : r.good 9399 9788 239 252 94 :=
  r.join (g50_52_39_40 r d) (g52_53_37_38 r d) 9399 9788 (by decide +kernel)
theorem j4371 (r : Rules) (d : Data r) : r.good 9399 9760 227 252 187 :=
  r.join (j4369 r d) (j4370 r d) 9399 9760 (by decide +kernel)
theorem j4372 (r : Rules) (d : Data r) : r.good 9376 9621 283 312 131 :=
  r.join (g59_61_32_33 r d) (g61_63_30_31 r d) 9376 9621 (by decide +kernel)
theorem j4373 (r : Rules) (d : Data r) : r.good 9376 9621 269 312 259 :=
  r.join (j4328 r d) (j4372 r d) 9376 9621 (by decide +kernel)
theorem j4374 (r : Rules) (d : Data r) : r.good 9468 9621 257 312 323 :=
  r.join (g53_55_36_37 r d) (j4373 r d) 9468 9621 (by decide +kernel)
theorem j4375 (r : Rules) (d : Data r) : r.good 9468 9621 227 312 510 :=
  r.join (j4371 r d) (j4374 r d) 9468 9621 (by decide +kernel)
theorem j4376 (r : Rules) (d : Data r) : r.good 9468 9616 149 312 835 :=
  r.join (j4368 r d) (j4375 r d) 9468 9616 (by decide +kernel)
theorem j4377 (r : Rules) (d : Data r) : r.good 9369 9598 331 360 201 :=
  r.join (g65_68_27_28 r d) (g68_71_26_27 r d) 9369 9598 (by decide +kernel)
theorem j4378 (r : Rules) (d : Data r) : r.good 9369 9598 313 360 267 :=
  r.join (g63_65_29_30 r d) (j4377 r d) 9369 9598 (by decide +kernel)
theorem j4379 (r : Rules) (d : Data r) : r.good 9407 9853 379 410 206 :=
  r.join (g73_76_24_25 r d) (g76_79_23_24 r d) 9407 9853 (by decide +kernel)
theorem j4380 (r : Rules) (d : Data r) : r.good 9407 9853 367 410 274 :=
  r.join (g71_73_25_26 r d) (j4379 r d) 9407 9853 (by decide +kernel)
theorem j4381 (r : Rules) (d : Data r) : r.good 9407 9636 367 444 484 :=
  r.join (j4380 r d) (g79_85_21_22 r d) 9407 9636 (by decide +kernel)
theorem j4382 (r : Rules) (d : Data r) : r.good 9407 9598 313 444 751 :=
  r.join (j4378 r d) (j4381 r d) 9407 9598 (by decide +kernel)
theorem j4383 (r : Rules) (d : Data r) : r.good 9220 9722 449 480 211 :=
  r.join (g85_88_20_21 r d) (g88_91_19_20 r d) 9220 9722 (by decide +kernel)
theorem j4384 (r : Rules) (d : Data r) : r.good 9299 9936 523 578 290 :=
  r.join (g97_100_17_18 r d) (g100_105_16_17 r d) 9299 9936 (by decide +kernel)
theorem j4385 (r : Rules) (d : Data r) : r.good 9378 9739 487 578 505 :=
  r.join (g91_97_18_19 r d) (j4384 r d) 9378 9739 (by decide +kernel)
theorem j4386 (r : Rules) (d : Data r) : r.good 9378 9739 487 702 1212 :=
  r.join (j4385 r d) (j4343 r d) 9378 9739 (by decide +kernel)
theorem j4387 (r : Rules) (d : Data r) : r.good 9378 9722 449 702 1423 :=
  r.join (j4383 r d) (j4386 r d) 9378 9722 (by decide +kernel)
theorem j4388 (r : Rules) (d : Data r) : r.good 9407 9598 313 702 2174 :=
  r.join (j4382 r d) (j4387 r d) 9407 9598 (by decide +kernel)
theorem j4389 (r : Rules) (d : Data r) : r.good 9468 9598 149 702 3009 :=
  r.join (j4376 r d) (j4388 r d) 9468 9598 (by decide +kernel)
theorem j4390 (r : Rules) (d : Data r) : r.good 8826 10327 1291 1622 2018 :=
  r.join (g208_232_6_7 r d) (g232_256_5_6 r d) 8826 10327 (by decide +kernel)
theorem j4391 (r : Rules) (d : Data r) : r.good 9023 10327 1181 1622 2675 :=
  r.join (g192_208_7_8 r d) (j4390 r d) 9023 10327 (by decide +kernel)
theorem j4392 (r : Rules) (d : Data r) : r.good 9368 10209 1021 1622 3562 :=
  r.join (g170_192_8_9 r d) (j4391 r d) 9368 10209 (by decide +kernel)
theorem j4393 (r : Rules) (d : Data r) : r.good 9368 9923 709 1622 5276 :=
  r.join (j4350 r d) (j4392 r d) 9368 9923 (by decide +kernel)
theorem j4394 (r : Rules) (d : Data r) : r.good 9468 9598 149 1622 8285 :=
  r.join (j4389 r d) (j4393 r d) 9468 9598 (by decide +kernel)
theorem j4395 (r : Rules) (d : Data r) : r.good 9468 9598 149 3674 19890 :=
  r.join (j4394 r d) (j4079 r d) 9468 9598 (by decide +kernel)
theorem j4396 (r : Rules) (d : Data r) : r.good 9468 9598 149 8168 45461 :=
  r.join (j4395 r d) (j3518 r d) 9468 9598 (by decide +kernel)
theorem j4397 (r : Rules) (d : Data r) : r.good 9468 9598 149 9468 53220 :=
  r.join (j4396 r d) (g1024_1172_1_1 r d) 9468 9598 (by decide +kernel)
theorem block101 (r : Rules) (d : Data r) : r.cover 9470 9591 :=
  r.finish (j4397 r d) 9470 9591 44 (by decide +kernel)
theorem j4398 (r : Rules) (d : Data r) : r.good 9577 9733 151 158 28 :=
  r.join (g34_35_63_64 r d) (g35_36_61_61 r d) 9577 9733 (by decide +kernel)
theorem j4399 (r : Rules) (d : Data r) : r.good 9519 9779 163 168 58 :=
  r.join (g36_37_58_59 r d) (g37_38_57_58 r d) 9519 9779 (by decide +kernel)
theorem j4400 (r : Rules) (d : Data r) : r.good 9515 9844 173 180 29 :=
  r.join (g38_39_55_56 r d) (g39_40_53_54 r d) 9515 9844 (by decide +kernel)
theorem j4401 (r : Rules) (d : Data r) : r.good 9519 9779 163 180 87 :=
  r.join (j4399 r d) (j4400 r d) 9519 9779 (by decide +kernel)
theorem j4402 (r : Rules) (d : Data r) : r.good 9577 9733 151 180 115 :=
  r.join (j4398 r d) (j4401 r d) 9577 9733 (by decide +kernel)
theorem j4403 (r : Rules) (d : Data r) : r.good 9457 9740 181 194 60 :=
  r.join (g40_41_52_53 r d) (g41_43_49_50 r d) 9457 9740 (by decide +kernel)
theorem j4404 (r : Rules) (d : Data r) : r.good 9534 9811 211 228 92 :=
  r.join (g45_46_45_46 r d) (g46_48_42_43 r d) 9534 9811 (by decide +kernel)
theorem j4405 (r : Rules) (d : Data r) : r.good 9552 9811 197 228 122 :=
  r.join (g43_45_48_49 r d) (j4404 r d) 9552 9811 (by decide +kernel)
theorem j4406 (r : Rules) (d : Data r) : r.good 9552 9740 181 228 182 :=
  r.join (j4403 r d) (j4405 r d) 9552 9740 (by decide +kernel)
theorem j4407 (r : Rules) (d : Data r) : r.good 9577 9733 151 228 297 :=
  r.join (j4402 r d) (j4406 r d) 9577 9733 (by decide +kernel)
theorem j4408 (r : Rules) (d : Data r) : r.good 9553 9798 229 242 125 :=
  r.join (g48_50_41_42 r d) (g50_52_39_40 r d) 9553 9798 (by decide +kernel)
theorem j4409 (r : Rules) (d : Data r) : r.good 9509 9730 251 270 127 :=
  r.join (g52_54_37_38 r d) (g54_56_35_36 r d) 9509 9730 (by decide +kernel)
theorem j4410 (r : Rules) (d : Data r) : r.good 9553 9730 229 270 252 :=
  r.join (j4408 r d) (j4409 r d) 9553 9730 (by decide +kernel)
theorem j4411 (r : Rules) (d : Data r) : r.good 9418 9755 271 284 129 :=
  r.join (g56_58_34_35 r d) (g58_60_33_34 r d) 9418 9755 (by decide +kernel)
theorem j4412 (r : Rules) (d : Data r) : r.good 9418 9755 271 294 161 :=
  r.join (j4411 r d) (g60_61_32_33 r d) 9418 9755 (by decide +kernel)
theorem j4413 (r : Rules) (d : Data r) : r.good 9553 9730 229 294 413 :=
  r.join (j4410 r d) (j4412 r d) 9553 9730 (by decide +kernel)
theorem j4414 (r : Rules) (d : Data r) : r.good 9577 9730 151 294 710 :=
  r.join (j4407 r d) (j4413 r d) 9577 9730 (by decide +kernel)
theorem j4415 (r : Rules) (d : Data r) : r.good 9510 9823 307 338 199 :=
  r.join (g61_65_30_31 r d) (g65_67_28_29 r d) 9510 9823 (by decide +kernel)
theorem j4416 (r : Rules) (d : Data r) : r.good 9542 9715 347 368 169 :=
  r.join (g67_70_27_27 r d) (g70_72_26_27 r d) 9542 9715 (by decide +kernel)
theorem j4417 (r : Rules) (d : Data r) : r.good 9542 9715 307 368 368 :=
  r.join (j4415 r d) (j4416 r d) 9542 9715 (by decide +kernel)
theorem j4418 (r : Rules) (d : Data r) : r.good 9575 9724 373 402 205 :=
  r.join (g72_75_25_26 r d) (g75_78_23_24 r d) 9575 9724 (by decide +kernel)
theorem j4419 (r : Rules) (d : Data r) : r.good 9262 9815 409 440 209 :=
  r.join (g78_81_22_23 r d) (g81_84_21_22 r d) 9262 9815 (by decide +kernel)
theorem j4420 (r : Rules) (d : Data r) : r.good 9575 9724 373 440 414 :=
  r.join (j4418 r d) (j4419 r d) 9575 9724 (by decide +kernel)
theorem j4421 (r : Rules) (d : Data r) : r.good 9575 9715 307 440 782 :=
  r.join (j4417 r d) (j4420 r d) 9575 9715 (by decide +kernel)
theorem j4422 (r : Rules) (d : Data r) : r.good 9329 9979 479 510 214 :=
  r.join (g90_93_19_20 r d) (g93_96_18_19 r d) 9329 9979 (by decide +kernel)
theorem j4423 (r : Rules) (d : Data r) : r.good 9340 9745 443 510 426 :=
  r.join (g84_90_20_21 r d) (j4422 r d) 9340 9745 (by decide +kernel)
theorem j4424 (r : Rules) (d : Data r) : r.good 9392 10080 563 614 367 :=
  r.join (g101_106_16_17 r d) (g106_111_15_16 r d) 9392 10080 (by decide +kernel)
theorem j4425 (r : Rules) (d : Data r) : r.good 9469 9898 521 614 548 :=
  r.join (g96_101_17_18 r d) (j4424 r d) 9469 9898 (by decide +kernel)
theorem j4426 (r : Rules) (d : Data r) : r.good 9422 9871 617 710 524 :=
  r.join (g111_121_14_15 r d) (g121_126_13_14 r d) 9422 9871 (by decide +kernel)
theorem j4427 (r : Rules) (d : Data r) : r.good 9469 9871 521 710 1072 :=
  r.join (j4425 r d) (j4426 r d) 9469 9871 (by decide +kernel)
theorem j4428 (r : Rules) (d : Data r) : r.good 9469 9745 443 710 1498 :=
  r.join (j4423 r d) (j4427 r d) 9469 9745 (by decide +kernel)
theorem j4429 (r : Rules) (d : Data r) : r.good 9575 9715 307 710 2280 :=
  r.join (j4421 r d) (j4428 r d) 9575 9715 (by decide +kernel)
theorem j4430 (r : Rules) (d : Data r) : r.good 9577 9715 151 710 2990 :=
  r.join (j4414 r d) (j4429 r d) 9577 9715 (by decide +kernel)
theorem j4431 (r : Rules) (d : Data r) : r.good 9228 10048 719 828 613 :=
  r.join (g126_135_12_13 r d) (g135_143_11_12 r d) 9228 10048 (by decide +kernel)
theorem j4432 (r : Rules) (d : Data r) : r.good 9370 9947 829 1022 1103 :=
  r.join (g143_158_10_11 r d) (g158_171_9_10 r d) 9370 9947 (by decide +kernel)
theorem j4433 (r : Rules) (d : Data r) : r.good 9370 9947 719 1022 1716 :=
  r.join (j4431 r d) (j4432 r d) 9370 9947 (by decide +kernel)
theorem j4434 (r : Rules) (d : Data r) : r.good 9448 10309 1031 1292 1545 :=
  r.join (g171_193_8_9 r d) (g193_209_7_8 r d) 9448 10309 (by decide +kernel)
theorem j4435 (r : Rules) (d : Data r) : r.good 8886 10375 1297 1622 1977 :=
  r.join (g209_233_6_7 r d) (g233_256_5_6 r d) 8886 10375 (by decide +kernel)
theorem j4436 (r : Rules) (d : Data r) : r.good 9448 10309 1031 1622 3522 :=
  r.join (j4434 r d) (j4435 r d) 9448 10309 (by decide +kernel)
theorem j4437 (r : Rules) (d : Data r) : r.good 9448 9947 719 1622 5238 :=
  r.join (j4433 r d) (j4436 r d) 9448 9947 (by decide +kernel)
theorem j4438 (r : Rules) (d : Data r) : r.good 9577 9715 151 1622 8228 :=
  r.join (j4430 r d) (j4437 r d) 9577 9715 (by decide +kernel)
theorem j4439 (r : Rules) (d : Data r) : r.good 9577 9715 151 3674 19833 :=
  r.join (j4438 r d) (j4079 r d) 9577 9715 (by decide +kernel)
theorem j4440 (r : Rules) (d : Data r) : r.good 9577 9715 151 8168 45404 :=
  r.join (j4439 r d) (j3518 r d) 9577 9715 (by decide +kernel)
theorem j4441 (r : Rules) (d : Data r) : r.good 9587 9715 151 9588 53745 :=
  r.join (j4440 r d) (g1024_1183_1_1 r d) 9587 9715 (by decide +kernel)
theorem block102 (r : Rules) (d : Data r) : r.cover 9592 9713 :=
  r.finish (j4441 r d) 9592 9713 44 (by decide +kernel)
theorem j4442 (r : Rules) (d : Data r) : r.good 9686 9779 163 180 87 :=
  r.join (g36_38_58_59 r d) (g38_40_54_56 r d) 9686 9779 (by decide +kernel)
theorem j4443 (r : Rules) (d : Data r) : r.good 9686 9779 151 180 115 :=
  r.join (g34_36_61_64 r d) (j4442 r d) 9686 9779 (by decide +kernel)
theorem j4444 (r : Rules) (d : Data r) : r.good 9589 9916 191 224 90 :=
  r.join (g41_45_48_51 r d) (g45_47_43_46 r d) 9589 9916 (by decide +kernel)
theorem j4445 (r : Rules) (d : Data r) : r.good 9593 9916 181 224 90 :=
  r.join (g40_41_53_54 r d) (j4444 r d) 9593 9916 (by decide +kernel)
theorem j4446 (r : Rules) (d : Data r) : r.good 9686 9779 151 224 205 :=
  r.join (j4443 r d) (j4445 r d) 9686 9779 (by decide +kernel)
theorem j4447 (r : Rules) (d : Data r) : r.good 9560 9880 227 252 125 :=
  r.join (g47_51_40_43 r d) (g51_53_38_40 r d) 9560 9880 (by decide +kernel)
theorem j4448 (r : Rules) (d : Data r) : r.good 9669 9971 257 294 226 :=
  r.join (g53_57_35_38 r d) (g57_61_33_35 r d) 9669 9971 (by decide +kernel)
theorem j4449 (r : Rules) (d : Data r) : r.good 9669 9880 227 294 351 :=
  r.join (j4447 r d) (j4448 r d) 9669 9880 (by decide +kernel)
theorem j4450 (r : Rules) (d : Data r) : r.good 9686 9779 151 294 556 :=
  r.join (j4446 r d) (j4449 r d) 9686 9779 (by decide +kernel)
theorem j4451 (r : Rules) (d : Data r) : r.good 9693 9908 331 398 373 :=
  r.join (g65_71_27_29 r d) (g71_77_24_26 r d) 9693 9908 (by decide +kernel)
theorem j4452 (r : Rules) (d : Data r) : r.good 9693 9823 307 398 505 :=
  r.join (g61_65_30_31 r d) (j4451 r d) 9693 9823 (by decide +kernel)
theorem j4453 (r : Rules) (d : Data r) : r.good 9526 10024 401 500 599 :=
  r.join (g77_83_22_24 r d) (g83_94_19_22 r d) 9526 10024 (by decide +kernel)
theorem j4454 (r : Rules) (d : Data r) : r.good 9674 9978 503 692 1069 :=
  r.join (g94_105_16_19 r d) (g105_124_14_16 r d) 9674 9978 (by decide +kernel)
theorem j4455 (r : Rules) (d : Data r) : r.good 9674 9978 401 692 1668 :=
  r.join (j4453 r d) (j4454 r d) 9674 9978 (by decide +kernel)
theorem j4456 (r : Rules) (d : Data r) : r.good 9693 9823 307 692 2173 :=
  r.join (j4452 r d) (j4455 r d) 9693 9823 (by decide +kernel)
theorem j4457 (r : Rules) (d : Data r) : r.good 9693 9779 151 692 2729 :=
  r.join (j4450 r d) (j4456 r d) 9693 9779 (by decide +kernel)
theorem j4458 (r : Rules) (d : Data r) : r.good 8981 10306 937 1622 4080 :=
  r.join (g157_207_7_10 r d) (g207_256_5_7 r d) 8981 10306 (by decide +kernel)
theorem j4459 (r : Rules) (d : Data r) : r.good 9290 9813 701 1622 5317 :=
  r.join (g124_157_10_13 r d) (j4458 r d) 9290 9813 (by decide +kernel)
theorem j4460 (r : Rules) (d : Data r) : r.good 9693 9779 151 1622 8046 :=
  r.join (j4457 r d) (j4459 r d) 9693 9779 (by decide +kernel)
theorem j4461 (r : Rules) (d : Data r) : r.good 7977 10651 1627 3674 11605 :=
  r.join (g256_384_3_6 r d) (g384_512_2_3 r d) 7977 10651 (by decide +kernel)
theorem j4462 (r : Rules) (d : Data r) : r.good 9693 9779 151 3674 19651 :=
  r.join (j4460 r d) (j4461 r d) 9693 9779 (by decide +kernel)
theorem j4463 (r : Rules) (d : Data r) : r.good 9693 9779 151 8168 45222 :=
  r.join (j4462 r d) (j3518 r d) 9693 9779 (by decide +kernel)
theorem j4464 (r : Rules) (d : Data r) : r.good 9697 9779 151 9698 54251 :=
  r.join (j4463 r d) (g1024_1196_1_1 r d) 9697 9779 (by decide +kernel)
theorem block103 (r : Rules) (d : Data r) : r.cover 9714 9774 :=
  r.finish (j4464 r d) 9714 9774 44 (by decide +kernel)
theorem j4465 (r : Rules) (d : Data r) : r.good 9688 9852 157 174 58 :=
  r.join (g35_37_59_62 r d) (g37_39_56_58 r d) 9688 9852 (by decide +kernel)
theorem j4466 (r : Rules) (d : Data r) : r.good 9751 9916 191 224 90 :=
  r.join (g41_45_49_51 r d) (g45_47_43_46 r d) 9751 9916 (by decide +kernel)
theorem j4467 (r : Rules) (d : Data r) : r.good 9774 9844 179 224 149 :=
  r.join (g39_41_54_54 r d) (j4466 r d) 9774 9844 (by decide +kernel)
theorem j4468 (r : Rules) (d : Data r) : r.good 9774 9844 157 224 207 :=
  r.join (j4465 r d) (j4467 r d) 9774 9844 (by decide +kernel)
theorem j4469 (r : Rules) (d : Data r) : r.good 9731 9880 227 264 125 :=
  r.join (g47_51_40_43 r d) (g51_55_37_40 r d) 9731 9880 (by decide +kernel)
theorem j4470 (r : Rules) (d : Data r) : r.good 9641 9904 269 312 260 :=
  r.join (g55_59_34_36 r d) (g59_63_31_34 r d) 9641 9904 (by decide +kernel)
theorem j4471 (r : Rules) (d : Data r) : r.good 9731 9880 227 312 385 :=
  r.join (j4469 r d) (j4470 r d) 9731 9880 (by decide +kernel)
theorem j4472 (r : Rules) (d : Data r) : r.good 9774 9844 157 312 592 :=
  r.join (j4468 r d) (j4471 r d) 9774 9844 (by decide +kernel)
theorem j4473 (r : Rules) (d : Data r) : r.good 9773 10015 313 374 302 :=
  r.join (g63_67_29_31 r d) (g67_73_26_28 r d) 9773 10015 (by decide +kernel)
theorem j4474 (r : Rules) (d : Data r) : r.good 9746 9853 379 510 773 :=
  r.join (g73_85_22_25 r d) (g85_96_19_21 r d) 9746 9853 (by decide +kernel)
theorem j4475 (r : Rules) (d : Data r) : r.good 9746 9853 379 644 1433 :=
  r.join (j4474 r d) (g96_116_15_18 r d) 9746 9853 (by decide +kernel)
theorem j4476 (r : Rules) (d : Data r) : r.good 9773 9853 313 644 1735 :=
  r.join (j4473 r d) (j4475 r d) 9773 9853 (by decide +kernel)
theorem j4477 (r : Rules) (d : Data r) : r.good 9774 9844 157 644 2327 :=
  r.join (j4472 r d) (j4476 r d) 9774 9844 (by decide +kernel)
theorem j4478 (r : Rules) (d : Data r) : r.good 9726 9909 769 1622 4933 :=
  r.join (g134_165_9_12 r d) (g165_256_6_9 r d) 9726 9909 (by decide +kernel)
theorem j4479 (r : Rules) (d : Data r) : r.good 9726 9909 647 1622 5575 :=
  r.join (g116_134_12_15 r d) (j4478 r d) 9726 9909 (by decide +kernel)
theorem j4480 (r : Rules) (d : Data r) : r.good 9774 9844 157 1622 7902 :=
  r.join (j4477 r d) (j4479 r d) 9774 9844 (by decide +kernel)
theorem j4481 (r : Rules) (d : Data r) : r.good 9774 9844 157 3674 19507 :=
  r.join (j4480 r d) (j4461 r d) 9774 9844 (by decide +kernel)
theorem j4482 (r : Rules) (d : Data r) : r.good 9774 9844 157 8168 45078 :=
  r.join (j4481 r d) (j3518 r d) 9774 9844 (by decide +kernel)
theorem j4483 (r : Rules) (d : Data r) : r.good 9774 9844 157 9770 54531 :=
  r.join (j4482 r d) (g1024_1204_1_1 r d) 9774 9844 (by decide +kernel)
theorem block104 (r : Rules) (d : Data r) : r.cover 9775 9835 :=
  r.finish (j4483 r d) 9775 9835 44 (by decide +kernel)
theorem j4484 (r : Rules) (d : Data r) : r.good 9780 10019 163 168 58 :=
  r.join (g36_37_60_61 r d) (g37_38_58_59 r d) 9780 10019 (by decide +kernel)
theorem j4485 (r : Rules) (d : Data r) : r.good 9780 10019 163 174 58 :=
  r.join (j4484 r d) (g38_39_56_57 r d) 9780 10019 (by decide +kernel)
theorem j4486 (r : Rules) (d : Data r) : r.good 9780 10019 157 174 58 :=
  r.join (g35_36_62_63 r d) (j4485 r d) 9780 10019 (by decide +kernel)
theorem j4487 (r : Rules) (d : Data r) : r.good 9741 10035 191 194 30 :=
  r.join (g41_42_51_52 r d) (g42_43_50_51 r d) 9741 10035 (by decide +kernel)
theorem j4488 (r : Rules) (d : Data r) : r.good 9774 10023 179 194 89 :=
  r.join (g39_41_54_55 r d) (j4487 r d) 9774 10023 (by decide +kernel)
theorem j4489 (r : Rules) (d : Data r) : r.good 9761 10034 211 228 92 :=
  r.join (g45_46_46_47 r d) (g46_48_43_44 r d) 9761 10034 (by decide +kernel)
theorem j4490 (r : Rules) (d : Data r) : r.good 9761 10034 197 228 122 :=
  r.join (g43_45_49_50 r d) (j4489 r d) 9761 10034 (by decide +kernel)
theorem j4491 (r : Rules) (d : Data r) : r.good 9774 10023 179 228 211 :=
  r.join (j4488 r d) (j4490 r d) 9774 10023 (by decide +kernel)
theorem j4492 (r : Rules) (d : Data r) : r.good 9780 10019 157 228 269 :=
  r.join (j4486 r d) (j4491 r d) 9780 10019 (by decide +kernel)
theorem j4493 (r : Rules) (d : Data r) : r.good 9786 10037 229 242 125 :=
  r.join (g48_50_42_43 r d) (g50_52_40_41 r d) 9786 10037 (by decide +kernel)
theorem j4494 (r : Rules) (d : Data r) : r.good 9766 9993 251 270 95 :=
  r.join (g52_54_38_39 r d) (g54_56_36_37 r d) 9766 9993 (by decide +kernel)
theorem j4495 (r : Rules) (d : Data r) : r.good 9786 9993 229 270 220 :=
  r.join (j4493 r d) (j4494 r d) 9786 9993 (by decide +kernel)
theorem j4496 (r : Rules) (d : Data r) : r.good 9695 10026 271 284 129 :=
  r.join (g56_58_35_36 r d) (g58_60_34_35 r d) 9695 10026 (by decide +kernel)
theorem j4497 (r : Rules) (d : Data r) : r.good 9824 9961 293 314 131 :=
  r.join (g60_62_32_33 r d) (g62_64_31_32 r d) 9824 9961 (by decide +kernel)
theorem j4498 (r : Rules) (d : Data r) : r.good 9824 9961 271 314 260 :=
  r.join (j4496 r d) (j4497 r d) 9824 9961 (by decide +kernel)
theorem j4499 (r : Rules) (d : Data r) : r.good 9824 9961 229 314 480 :=
  r.join (j4495 r d) (j4498 r d) 9824 9961 (by decide +kernel)
theorem j4500 (r : Rules) (d : Data r) : r.good 9824 9961 157 314 749 :=
  r.join (j4492 r d) (j4499 r d) 9824 9961 (by decide +kernel)
theorem j4501 (r : Rules) (d : Data r) : r.good 9827 10143 317 338 100 :=
  r.join (g64_65_31_31 r d) (g65_67_29_30 r d) 9827 10143 (by decide +kernel)
theorem j4502 (r : Rules) (d : Data r) : r.good 9827 10062 317 354 201 :=
  r.join (j4501 r d) (g67_70_27_28 r d) 9827 10062 (by decide +kernel)
theorem j4503 (r : Rules) (d : Data r) : r.good 9816 10232 379 410 172 :=
  r.join (g73_76_25_26 r d) (g76_79_24_25 r d) 9816 10232 (by decide +kernel)
theorem j4504 (r : Rules) (d : Data r) : r.good 9816 10051 359 410 274 :=
  r.join (g70_73_26_27 r d) (j4503 r d) 9816 10051 (by decide +kernel)
theorem j4505 (r : Rules) (d : Data r) : r.good 9827 10051 317 410 475 :=
  r.join (j4502 r d) (j4504 r d) 9827 10051 (by decide +kernel)
theorem j4506 (r : Rules) (d : Data r) : r.good 9746 10055 419 462 315 :=
  r.join (g79_85_22_23 r d) (g85_88_21_22 r d) 9746 10055 (by decide +kernel)
theorem j4507 (r : Rules) (d : Data r) : r.good 9580 10185 463 500 213 :=
  r.join (g88_91_20_21 r d) (g91_94_19_20 r d) 9580 10185 (by decide +kernel)
theorem j4508 (r : Rules) (d : Data r) : r.good 9746 10055 419 500 528 :=
  r.join (j4506 r d) (j4507 r d) 9746 10055 (by decide +kernel)
theorem j4509 (r : Rules) (d : Data r) : r.good 9827 10051 317 500 1003 :=
  r.join (j4505 r d) (j4508 r d) 9827 10051 (by decide +kernel)
theorem j4510 (r : Rules) (d : Data r) : r.good 9738 10392 523 572 254 :=
  r.join (g97_99_18_19 r d) (g99_104_17_18 r d) 9738 10392 (by decide +kernel)
theorem j4511 (r : Rules) (d : Data r) : r.good 9738 10059 503 572 361 :=
  r.join (g94_97_18_19 r d) (j4510 r d) 9738 10059 (by decide +kernel)
theorem j4512 (r : Rules) (d : Data r) : r.good 9562 10255 607 684 485 :=
  r.join (g109_114_15_16 r d) (g114_123_14_15 r d) 9562 10255 (by decide +kernel)
theorem j4513 (r : Rules) (d : Data r) : r.good 9616 10255 577 684 669 :=
  r.join (g104_109_16_17 r d) (j4512 r d) 9616 10255 (by decide +kernel)
theorem j4514 (r : Rules) (d : Data r) : r.good 9738 10059 503 684 1030 :=
  r.join (j4511 r d) (j4513 r d) 9738 10059 (by decide +kernel)
theorem j4515 (r : Rules) (d : Data r) : r.good 9827 10051 317 684 2033 :=
  r.join (j4509 r d) (j4514 r d) 9827 10051 (by decide +kernel)
theorem j4516 (r : Rules) (d : Data r) : r.good 9827 9961 157 684 2782 :=
  r.join (j4500 r d) (j4515 r d) 9827 9961 (by decide +kernel)
theorem j4517 (r : Rules) (d : Data r) : r.good 9763 10364 691 812 610 :=
  r.join (g123_132_13_14 r d) (g132_140_12_13 r d) 9763 10364 (by decide +kernel)
theorem j4518 (r : Rules) (d : Data r) : r.good 9670 10355 821 968 860 :=
  r.join (g140_148_11_12 r d) (g148_162_10_11 r d) 9670 10355 (by decide +kernel)
theorem j4519 (r : Rules) (d : Data r) : r.good 9763 10355 691 968 1470 :=
  r.join (j4517 r d) (j4518 r d) 9763 10355 (by decide +kernel)
theorem j4520 (r : Rules) (d : Data r) : r.good 9726 10423 1201 1622 2552 :=
  r.join (g195_211_7_8 r d) (g211_256_6_7 r d) 9726 10423 (by decide +kernel)
theorem j4521 (r : Rules) (d : Data r) : r.good 9726 10423 1049 1622 3402 :=
  r.join (g174_195_8_9 r d) (j4520 r d) 9726 10423 (by decide +kernel)
theorem j4522 (r : Rules) (d : Data r) : r.good 9726 10423 971 1622 3880 :=
  r.join (g162_174_9_10 r d) (j4521 r d) 9726 10423 (by decide +kernel)
theorem j4523 (r : Rules) (d : Data r) : r.good 9763 10355 691 1622 5350 :=
  r.join (j4519 r d) (j4522 r d) 9763 10355 (by decide +kernel)
theorem j4524 (r : Rules) (d : Data r) : r.good 9827 9961 157 1622 8132 :=
  r.join (j4516 r d) (j4523 r d) 9827 9961 (by decide +kernel)
theorem j4525 (r : Rules) (d : Data r) : r.good 9395 11333 1627 2334 3853 :=
  r.join (g256_288_5_6 r d) (g288_344_4_5 r d) 9395 11333 (by decide +kernel)
theorem j4526 (r : Rules) (d : Data r) : r.good 8913 11694 2339 3674 7752 :=
  r.join (g344_428_3_4 r d) (g428_512_2_3 r d) 8913 11694 (by decide +kernel)
theorem j4527 (r : Rules) (d : Data r) : r.good 9395 11333 1627 3674 11605 :=
  r.join (j4525 r d) (j4526 r d) 9395 11333 (by decide +kernel)
theorem j4528 (r : Rules) (d : Data r) : r.good 9827 9961 157 3674 19737 :=
  r.join (j4524 r d) (j4527 r d) 9827 9961 (by decide +kernel)
theorem j4529 (r : Rules) (d : Data r) : r.good 9827 9961 157 8168 45308 :=
  r.join (j4528 r d) (j3518 r d) 9827 9961 (by decide +kernel)
theorem j4530 (r : Rules) (d : Data r) : r.good 9833 9961 157 9834 55185 :=
  r.join (j4529 r d) (g1024_1212_1_1 r d) 9833 9961 (by decide +kernel)
theorem block105 (r : Rules) (d : Data r) : r.cover 9836 9957 :=
  r.finish (j4530 r d) 9836 9957 44 (by decide +kernel)
theorem j4531 (r : Rules) (d : Data r) : r.good 9943 10186 157 174 59 :=
  r.join (g35_37_61_64 r d) (g37_39_57_60 r d) 9943 10186 (by decide +kernel)
theorem j4532 (r : Rules) (d : Data r) : r.good 9950 10122 191 224 90 :=
  r.join (g41_45_50_52 r d) (g45_47_44_47 r d) 9950 10122 (by decide +kernel)
theorem j4533 (r : Rules) (d : Data r) : r.good 9955 10122 179 224 149 :=
  r.join (g39_41_55_56 r d) (j4532 r d) 9955 10122 (by decide +kernel)
theorem j4534 (r : Rules) (d : Data r) : r.good 9955 10122 157 224 208 :=
  r.join (j4531 r d) (j4533 r d) 9955 10122 (by decide +kernel)
theorem j4535 (r : Rules) (d : Data r) : r.good 9799 10121 227 252 157 :=
  r.join (g47_51_41_44 r d) (g51_53_39_41 r d) 9799 10121 (by decide +kernel)
theorem j4536 (r : Rules) (d : Data r) : r.good 9756 10248 257 294 194 :=
  r.join (g53_57_36_39 r d) (g57_61_33_36 r d) 9756 10248 (by decide +kernel)
theorem j4537 (r : Rules) (d : Data r) : r.good 9799 10121 227 294 351 :=
  r.join (j4535 r d) (j4536 r d) 9799 10121 (by decide +kernel)
theorem j4538 (r : Rules) (d : Data r) : r.good 9955 10121 157 294 559 :=
  r.join (j4534 r d) (j4537 r d) 9955 10121 (by decide +kernel)
theorem j4539 (r : Rules) (d : Data r) : r.good 9925 10260 331 398 407 :=
  r.join (g65_71_27_30 r d) (g71_77_25_27 r d) 9925 10260 (by decide +kernel)
theorem j4540 (r : Rules) (d : Data r) : r.good 9925 10130 307 398 506 :=
  r.join (g61_65_31_32 r d) (j4539 r d) 9925 10130 (by decide +kernel)
theorem j4541 (r : Rules) (d : Data r) : r.good 9526 10096 401 500 564 :=
  r.join (g77_83_22_25 r d) (g83_94_19_22 r d) 9526 10096 (by decide +kernel)
theorem j4542 (r : Rules) (d : Data r) : r.good 9809 10562 503 692 1069 :=
  r.join (g94_105_17_20 r d) (g105_124_14_17 r d) 9809 10562 (by decide +kernel)
theorem j4543 (r : Rules) (d : Data r) : r.good 9809 10096 401 692 1633 :=
  r.join (j4541 r d) (j4542 r d) 9809 10096 (by decide +kernel)
theorem j4544 (r : Rules) (d : Data r) : r.good 9925 10096 307 692 2139 :=
  r.join (j4540 r d) (j4543 r d) 9925 10096 (by decide +kernel)
theorem j4545 (r : Rules) (d : Data r) : r.good 9955 10096 157 692 2698 :=
  r.join (j4538 r d) (j4544 r d) 9955 10096 (by decide +kernel)
theorem j4546 (r : Rules) (d : Data r) : r.good 9726 10209 823 1622 4663 :=
  r.join (g141_170_9_12 r d) (g170_256_6_9 r d) 9726 10209 (by decide +kernel)
theorem j4547 (r : Rules) (d : Data r) : r.good 9852 10209 701 1622 5275 :=
  r.join (g124_141_12_14 r d) (j4546 r d) 9852 10209 (by decide +kernel)
theorem j4548 (r : Rules) (d : Data r) : r.good 9955 10096 157 1622 7973 :=
  r.join (j4545 r d) (j4547 r d) 9955 10096 (by decide +kernel)
theorem j4549 (r : Rules) (d : Data r) : r.good 9955 10096 157 3674 19578 :=
  r.join (j4548 r d) (j4461 r d) 9955 10096 (by decide +kernel)
theorem j4550 (r : Rules) (d : Data r) : r.good 9955 10096 157 8168 45149 :=
  r.join (j4549 r d) (j3518 r d) 9955 10096 (by decide +kernel)
theorem j4551 (r : Rules) (d : Data r) : r.good 9955 10096 157 9950 55769 :=
  r.join (j4550 r d) (g1024_1226_1_1 r d) 9955 10096 (by decide +kernel)
theorem block106 (r : Rules) (d : Data r) : r.cover 9958 10079 :=
  r.finish (j4551 r d) 9958 10079 44 (by decide +kernel)
theorem j4552 (r : Rules) (d : Data r) : r.good 10020 10268 163 168 58 :=
  r.join (g36_37_61_62 r d) (g37_38_60_61 r d) 10020 10268 (by decide +kernel)
theorem j4553 (r : Rules) (d : Data r) : r.good 10034 10206 163 174 87 :=
  r.join (j4552 r d) (g38_39_58_58 r d) 10034 10206 (by decide +kernel)
theorem j4554 (r : Rules) (d : Data r) : r.good 10048 10204 157 174 116 :=
  r.join (g35_36_64_64 r d) (j4553 r d) 10048 10204 (by decide +kernel)
theorem j4555 (r : Rules) (d : Data r) : r.good 10036 10202 179 194 89 :=
  r.join (g39_41_55_56 r d) (g41_43_52_53 r d) 10036 10202 (by decide +kernel)
theorem j4556 (r : Rules) (d : Data r) : r.good 9988 10257 211 228 61 :=
  r.join (g45_46_47_48 r d) (g46_48_44_45 r d) 9988 10257 (by decide +kernel)
theorem j4557 (r : Rules) (d : Data r) : r.good 9988 10243 197 228 122 :=
  r.join (g43_45_50_51 r d) (j4556 r d) 9988 10243 (by decide +kernel)
theorem j4558 (r : Rules) (d : Data r) : r.good 10036 10202 179 228 211 :=
  r.join (j4555 r d) (j4557 r d) 10036 10202 (by decide +kernel)
theorem j4559 (r : Rules) (d : Data r) : r.good 10048 10202 157 228 327 :=
  r.join (j4554 r d) (j4558 r d) 10048 10202 (by decide +kernel)
theorem j4560 (r : Rules) (d : Data r) : r.good 10019 10276 229 242 125 :=
  r.join (g48_50_43_44 r d) (g50_52_41_42 r d) 10019 10276 (by decide +kernel)
theorem j4561 (r : Rules) (d : Data r) : r.good 10023 10256 251 270 63 :=
  r.join (g52_54_39_40 r d) (g54_56_37_38 r d) 10023 10256 (by decide +kernel)
theorem j4562 (r : Rules) (d : Data r) : r.good 10023 10256 229 270 188 :=
  r.join (j4560 r d) (j4561 r d) 10023 10256 (by decide +kernel)
theorem j4563 (r : Rules) (d : Data r) : r.good 9972 10297 271 284 129 :=
  r.join (g56_58_36_37 r d) (g58_60_35_36 r d) 9972 10297 (by decide +kernel)
theorem j4564 (r : Rules) (d : Data r) : r.good 9962 10254 293 312 98 :=
  r.join (g60_61_34_34 r d) (g61_63_32_33 r d) 9962 10254 (by decide +kernel)
theorem j4565 (r : Rules) (d : Data r) : r.good 9972 10254 271 312 227 :=
  r.join (j4563 r d) (j4564 r d) 9972 10254 (by decide +kernel)
theorem j4566 (r : Rules) (d : Data r) : r.good 10023 10254 229 312 415 :=
  r.join (j4562 r d) (j4565 r d) 10023 10254 (by decide +kernel)
theorem j4567 (r : Rules) (d : Data r) : r.good 10048 10202 157 312 742 :=
  r.join (j4559 r d) (j4566 r d) 10048 10202 (by decide +kernel)
theorem j4568 (r : Rules) (d : Data r) : r.good 10063 10260 331 360 201 :=
  r.join (g65_68_29_30 r d) (g68_71_28_29 r d) 10063 10260 (by decide +kernel)
theorem j4569 (r : Rules) (d : Data r) : r.good 10063 10260 313 360 234 :=
  r.join (g63_65_31_32 r d) (j4568 r d) 10063 10260 (by decide +kernel)
theorem j4570 (r : Rules) (d : Data r) : r.good 10056 10340 383 420 172 :=
  r.join (g74_77_25_26 r d) (g77_80_24_25 r d) 10056 10340 (by decide +kernel)
theorem j4571 (r : Rules) (d : Data r) : r.good 10056 10275 367 420 274 :=
  r.join (g71_74_26_27 r d) (j4570 r d) 10056 10275 (by decide +kernel)
theorem j4572 (r : Rules) (d : Data r) : r.good 10056 10275 367 434 378 :=
  r.join (j4571 r d) (g80_83_23_24 r d) 10056 10275 (by decide +kernel)
theorem j4573 (r : Rules) (d : Data r) : r.good 10063 10260 313 434 612 :=
  r.join (j4569 r d) (j4572 r d) 10063 10260 (by decide +kernel)
theorem j4574 (r : Rules) (d : Data r) : r.good 10060 10273 457 504 320 :=
  r.join (g86_89_21_22 r d) (g89_95_20_21 r d) 10060 10273 (by decide +kernel)
theorem j4575 (r : Rules) (d : Data r) : r.good 10060 10273 439 504 425 :=
  r.join (g83_86_22_23 r d) (j4574 r d) 10060 10273 (by decide +kernel)
theorem j4576 (r : Rules) (d : Data r) : r.good 9937 10278 509 570 290 :=
  r.join (g95_98_19_20 r d) (g98_103_17_18 r d) 9937 10278 (by decide +kernel)
theorem j4577 (r : Rules) (d : Data r) : r.good 10066 10543 631 720 525 :=
  r.join (g113_118_15_16 r d) (g118_127_14_15 r d) 10066 10543 (by decide +kernel)
theorem j4578 (r : Rules) (d : Data r) : r.good 10066 10277 571 720 893 :=
  r.join (g103_113_16_17 r d) (j4577 r d) 10066 10277 (by decide +kernel)
theorem j4579 (r : Rules) (d : Data r) : r.good 10066 10277 509 720 1183 :=
  r.join (j4576 r d) (j4578 r d) 10066 10277 (by decide +kernel)
theorem j4580 (r : Rules) (d : Data r) : r.good 10066 10273 439 720 1608 :=
  r.join (j4575 r d) (j4579 r d) 10066 10273 (by decide +kernel)
theorem j4581 (r : Rules) (d : Data r) : r.good 10066 10260 313 720 2220 :=
  r.join (j4573 r d) (j4580 r d) 10066 10260 (by decide +kernel)
theorem j4582 (r : Rules) (d : Data r) : r.good 10066 10202 157 720 2962 :=
  r.join (j4567 r d) (j4581 r d) 10066 10202 (by decide +kernel)
theorem j4583 (r : Rules) (d : Data r) : r.good 9830 10230 787 984 1134 :=
  r.join (g136_151_11_12 r d) (g151_165_10_11 r d) 9830 10230 (by decide +kernel)
theorem j4584 (r : Rules) (d : Data r) : r.good 10049 10230 727 984 1439 :=
  r.join (g127_136_13_14 r d) (j4583 r d) 10049 10230 (by decide +kernel)
theorem j4585 (r : Rules) (d : Data r) : r.good 10073 10952 1217 1622 2429 :=
  r.join (g197_227_7_8 r d) (g227_256_6_7 r d) 10073 10952 (by decide +kernel)
theorem j4586 (r : Rules) (d : Data r) : r.good 10073 10629 1063 1622 3240 :=
  r.join (g177_197_8_9 r d) (j4585 r d) 10073 10629 (by decide +kernel)
theorem j4587 (r : Rules) (d : Data r) : r.good 10073 10629 991 1622 3720 :=
  r.join (g165_177_9_10 r d) (j4586 r d) 10073 10629 (by decide +kernel)
theorem j4588 (r : Rules) (d : Data r) : r.good 10073 10230 727 1622 5159 :=
  r.join (j4584 r d) (j4587 r d) 10073 10230 (by decide +kernel)
theorem j4589 (r : Rules) (d : Data r) : r.good 10073 10202 157 1622 8121 :=
  r.join (j4582 r d) (j4588 r d) 10073 10202 (by decide +kernel)
theorem j4590 (r : Rules) (d : Data r) : r.good 10073 10202 157 3674 19726 :=
  r.join (j4589 r d) (j4527 r d) 10073 10202 (by decide +kernel)
theorem j4591 (r : Rules) (d : Data r) : r.good 10073 10202 157 8168 45297 :=
  r.join (j4590 r d) (j3518 r d) 10073 10202 (by decide +kernel)
theorem j4592 (r : Rules) (d : Data r) : r.good 10079 10202 157 10080 56449 :=
  r.join (j4591 r d) (g1024_1236_1_1 r d) 10079 10202 (by decide +kernel)
theorem block107 (r : Rules) (d : Data r) : r.cover 10080 10200 :=
  r.finish (j4592 r d) 10080 10200 44 (by decide +kernel)
theorem j4593 (r : Rules) (d : Data r) : r.good 10187 10353 163 168 29 :=
  r.join (g36_37_62_63 r d) (g37_38_61_61 r d) 10187 10353 (by decide +kernel)
theorem j4594 (r : Rules) (d : Data r) : r.good 10034 10379 173 180 58 :=
  r.join (g38_39_58_59 r d) (g39_40_56_57 r d) 10034 10379 (by decide +kernel)
theorem j4595 (r : Rules) (d : Data r) : r.good 10187 10353 163 180 87 :=
  r.join (j4593 r d) (j4594 r d) 10187 10353 (by decide +kernel)
theorem j4596 (r : Rules) (d : Data r) : r.good 10136 10497 181 192 29 :=
  r.join (g40_41_56_57 r d) (g41_42_53_54 r d) 10136 10497 (by decide +kernel)
theorem j4597 (r : Rules) (d : Data r) : r.good 10047 10421 193 198 30 :=
  r.join (g42_43_52_53 r d) (g43_44_51_52 r d) 10047 10421 (by decide +kernel)
theorem j4598 (r : Rules) (d : Data r) : r.good 10136 10421 181 198 59 :=
  r.join (j4596 r d) (j4597 r d) 10136 10421 (by decide +kernel)
theorem j4599 (r : Rules) (d : Data r) : r.good 10149 10338 199 212 60 :=
  r.join (g44_45_51_51 r d) (g45_46_48_48 r d) 10149 10338 (by decide +kernel)
theorem j4600 (r : Rules) (d : Data r) : r.good 10035 10441 223 228 31 :=
  r.join (g46_47_45_46 r d) (g47_48_44_45 r d) 10035 10441 (by decide +kernel)
theorem j4601 (r : Rules) (d : Data r) : r.good 10149 10338 199 228 91 :=
  r.join (j4599 r d) (j4600 r d) 10149 10338 (by decide +kernel)
theorem j4602 (r : Rules) (d : Data r) : r.good 10149 10338 181 228 150 :=
  r.join (j4598 r d) (j4601 r d) 10149 10338 (by decide +kernel)
theorem j4603 (r : Rules) (d : Data r) : r.good 10187 10338 163 228 237 :=
  r.join (j4595 r d) (j4602 r d) 10187 10338 (by decide +kernel)
theorem j4604 (r : Rules) (d : Data r) : r.good 10076 10484 229 234 62 :=
  r.join (g48_49_44_45 r d) (g49_50_43_44 r d) 10076 10484 (by decide +kernel)
theorem j4605 (r : Rules) (d : Data r) : r.good 10122 10362 239 242 31 :=
  r.join (g50_51_42_43 r d) (g51_52_42_42 r d) 10122 10362 (by decide +kernel)
theorem j4606 (r : Rules) (d : Data r) : r.good 10122 10362 229 242 93 :=
  r.join (j4604 r d) (j4605 r d) 10122 10362 (by decide +kernel)
theorem j4607 (r : Rules) (d : Data r) : r.good 10040 10536 251 258 31 :=
  r.join (g52_53_40_41 r d) (g53_54_39_40 r d) 10040 10536 (by decide +kernel)
theorem j4608 (r : Rules) (d : Data r) : r.good 9994 10490 263 270 32 :=
  r.join (g54_55_38_39 r d) (g55_56_37_38 r d) 9994 10490 (by decide +kernel)
theorem j4609 (r : Rules) (d : Data r) : r.good 10040 10490 251 270 63 :=
  r.join (j4607 r d) (j4608 r d) 10040 10490 (by decide +kernel)
theorem j4610 (r : Rules) (d : Data r) : r.good 10122 10362 229 270 156 :=
  r.join (j4606 r d) (j4609 r d) 10122 10362 (by decide +kernel)
theorem j4611 (r : Rules) (d : Data r) : r.good 10027 10525 271 278 64 :=
  r.join (g56_57_37_38 r d) (g57_58_36_37 r d) 10027 10525 (by decide +kernel)
theorem j4612 (r : Rules) (d : Data r) : r.good 10188 10396 271 284 129 :=
  r.join (j4611 r d) (g58_60_36_36 r d) 10188 10396 (by decide +kernel)
theorem j4613 (r : Rules) (d : Data r) : r.good 10131 10437 293 308 65 :=
  r.join (g60_61_34_35 r d) (g61_62_33_33 r d) 10131 10437 (by decide +kernel)
theorem j4614 (r : Rules) (d : Data r) : r.good 10131 10437 293 312 98 :=
  r.join (j4613 r d) (g62_63_32_33 r d) 10131 10437 (by decide +kernel)
theorem j4615 (r : Rules) (d : Data r) : r.good 10188 10396 271 312 227 :=
  r.join (j4612 r d) (j4614 r d) 10188 10396 (by decide +kernel)
theorem j4616 (r : Rules) (d : Data r) : r.good 10188 10362 229 312 383 :=
  r.join (j4610 r d) (j4615 r d) 10188 10362 (by decide +kernel)
theorem j4617 (r : Rules) (d : Data r) : r.good 10188 10338 163 312 620 :=
  r.join (j4603 r d) (j4616 r d) 10188 10338 (by decide +kernel)
theorem j4618 (r : Rules) (d : Data r) : r.good 10144 10328 313 332 33 :=
  r.join (g63_65_32_32 r d) (g65_66_30_31 r d) 10144 10328 (by decide +kernel)
theorem j4619 (r : Rules) (d : Data r) : r.good 10121 10409 347 354 100 :=
  r.join (g67_69_29_29 r d) (g69_70_28_29 r d) 10121 10409 (by decide +kernel)
theorem j4620 (r : Rules) (d : Data r) : r.good 10121 10409 337 354 133 :=
  r.join (g66_67_30_30 r d) (j4619 r d) 10121 10409 (by decide +kernel)
theorem j4621 (r : Rules) (d : Data r) : r.good 10144 10328 313 354 166 :=
  r.join (j4618 r d) (j4620 r d) 10144 10328 (by decide +kernel)
theorem j4622 (r : Rules) (d : Data r) : r.good 10052 10410 359 368 67 :=
  r.join (g70_71_28_28 r d) (g71_72_27_28 r d) 10052 10410 (by decide +kernel)
theorem j4623 (r : Rules) (d : Data r) : r.good 10071 10443 373 380 68 :=
  r.join (g72_73_27_27 r d) (g73_74_26_27 r d) 10071 10443 (by decide +kernel)
theorem j4624 (r : Rules) (d : Data r) : r.good 10114 10340 373 390 136 :=
  r.join (j4623 r d) (g74_76_26_26 r d) 10114 10340 (by decide +kernel)
theorem j4625 (r : Rules) (d : Data r) : r.good 10114 10340 359 390 203 :=
  r.join (j4622 r d) (j4624 r d) 10114 10340 (by decide +kernel)
theorem j4626 (r : Rules) (d : Data r) : r.good 10144 10328 313 390 369 :=
  r.join (j4621 r d) (j4625 r d) 10144 10328 (by decide +kernel)
theorem j4627 (r : Rules) (d : Data r) : r.good 10025 10425 397 402 34 :=
  r.join (g76_77_25_26 r d) (g77_78_25_25 r d) 10025 10425 (by decide +kernel)
theorem j4628 (r : Rules) (d : Data r) : r.good 10025 10425 397 410 68 :=
  r.join (j4627 r d) (g78_79_24_25 r d) 10025 10425 (by decide +kernel)
theorem j4629 (r : Rules) (d : Data r) : r.good 10189 10343 431 444 140 :=
  r.join (g81_84_23_23 r d) (g84_85_23_23 r d) 10189 10343 (by decide +kernel)
theorem j4630 (r : Rules) (d : Data r) : r.good 10189 10343 419 444 209 :=
  r.join (g79_81_24_24 r d) (j4629 r d) 10189 10343 (by decide +kernel)
theorem j4631 (r : Rules) (d : Data r) : r.good 10186 10648 463 468 70 :=
  r.join (g88_89_22_22 r d) (g89_90_21_22 r d) 10186 10648 (by decide +kernel)
theorem j4632 (r : Rules) (d : Data r) : r.good 10186 10537 463 480 105 :=
  r.join (j4631 r d) (g90_91_21_21 r d) 10186 10537 (by decide +kernel)
theorem j4633 (r : Rules) (d : Data r) : r.good 10186 10326 449 480 210 :=
  r.join (g85_88_22_22 r d) (j4632 r d) 10186 10326 (by decide +kernel)
theorem j4634 (r : Rules) (d : Data r) : r.good 10189 10326 419 480 419 :=
  r.join (j4630 r d) (j4633 r d) 10189 10326 (by decide +kernel)
theorem j4635 (r : Rules) (d : Data r) : r.good 10189 10326 397 480 487 :=
  r.join (j4628 r d) (j4634 r d) 10189 10326 (by decide +kernel)
theorem j4636 (r : Rules) (d : Data r) : r.good 10189 10326 313 480 856 :=
  r.join (j4626 r d) (j4635 r d) 10189 10326 (by decide +kernel)
theorem j4637 (r : Rules) (d : Data r) : r.good 10180 10478 491 510 142 :=
  r.join (g92_93_20_21 r d) (g93_96_20_20 r d) 10180 10478 (by decide +kernel)
theorem j4638 (r : Rules) (d : Data r) : r.good 10180 10478 487 510 177 :=
  r.join (g91_92_20_21 r d) (j4637 r d) 10180 10478 (by decide +kernel)
theorem j4639 (r : Rules) (d : Data r) : r.good 9937 10419 521 542 108 :=
  r.join (g96_98_19_19 r d) (g98_99_18_19 r d) 9937 10419 (by decide +kernel)
theorem j4640 (r : Rules) (d : Data r) : r.good 9707 10810 569 572 72 :=
  r.join (g102_103_17_18 r d) (g103_104_17_18 r d) 9707 10810 (by decide +kernel)
theorem j4641 (r : Rules) (d : Data r) : r.good 10134 10392 547 572 181 :=
  r.join (g99_102_18_18 r d) (j4640 r d) 10134 10392 (by decide +kernel)
theorem j4642 (r : Rules) (d : Data r) : r.good 10134 10392 521 572 289 :=
  r.join (j4639 r d) (j4641 r d) 10134 10392 (by decide +kernel)
theorem j4643 (r : Rules) (d : Data r) : r.good 10183 10385 577 600 146 :=
  r.join (g104_107_17_17 r d) (g107_108_17_17 r d) 10183 10385 (by decide +kernel)
theorem j4644 (r : Rules) (d : Data r) : r.good 9712 10817 601 608 72 :=
  r.join (g108_109_16_17 r d) (g109_110_16_17 r d) 9712 10817 (by decide +kernel)
theorem j4645 (r : Rules) (d : Data r) : r.good 10183 10385 577 608 218 :=
  r.join (j4643 r d) (j4644 r d) 10183 10385 (by decide +kernel)
theorem j4646 (r : Rules) (d : Data r) : r.good 10183 10385 521 608 507 :=
  r.join (j4642 r d) (j4645 r d) 10183 10385 (by decide +kernel)
theorem j4647 (r : Rules) (d : Data r) : r.good 10096 10420 613 632 148 :=
  r.join (g110_113_16_16 r d) (g113_114_16_16 r d) 10096 10420 (by decide +kernel)
theorem j4648 (r : Rules) (d : Data r) : r.good 9645 10896 641 644 74 :=
  r.join (g114_115_15_16 r d) (g115_116_15_16 r d) 9645 10896 (by decide +kernel)
theorem j4649 (r : Rules) (d : Data r) : r.good 10096 10420 613 644 222 :=
  r.join (j4647 r d) (j4648 r d) 10096 10420 (by decide +kernel)
theorem j4650 (r : Rules) (d : Data r) : r.good 10155 10351 647 678 224 :=
  r.join (g116_121_15_15 r d) (g121_122_15_15 r d) 10155 10351 (by decide +kernel)
theorem j4651 (r : Rules) (d : Data r) : r.good 10178 10364 683 728 226 :=
  r.join (g122_123_14_15 r d) (g123_128_14_14 r d) 10178 10364 (by decide +kernel)
theorem j4652 (r : Rules) (d : Data r) : r.good 10178 10351 647 728 450 :=
  r.join (j4650 r d) (j4651 r d) 10178 10351 (by decide +kernel)
theorem j4653 (r : Rules) (d : Data r) : r.good 10178 10351 613 728 672 :=
  r.join (j4649 r d) (j4652 r d) 10178 10351 (by decide +kernel)
theorem j4654 (r : Rules) (d : Data r) : r.good 10183 10351 521 728 1179 :=
  r.join (j4646 r d) (j4653 r d) 10183 10351 (by decide +kernel)
theorem j4655 (r : Rules) (d : Data r) : r.good 10183 10351 487 728 1356 :=
  r.join (j4638 r d) (j4654 r d) 10183 10351 (by decide +kernel)
theorem j4656 (r : Rules) (d : Data r) : r.good 10189 10326 313 728 2212 :=
  r.join (j4636 r d) (j4655 r d) 10189 10326 (by decide +kernel)
theorem j4657 (r : Rules) (d : Data r) : r.good 10189 10326 163 728 2832 :=
  r.join (j4617 r d) (j4656 r d) 10189 10326 (by decide +kernel)
theorem j4658 (r : Rules) (d : Data r) : r.good 10049 10653 761 774 114 :=
  r.join (g133_135_13_13 r d) (g135_136_13_13 r d) 10049 10653 (by decide +kernel)
theorem j4659 (r : Rules) (d : Data r) : r.good 10049 10345 739 774 228 :=
  r.join (g129_133_13_13 r d) (j4658 r d) 10049 10345 (by decide +kernel)
theorem j4660 (r : Rules) (d : Data r) : r.good 10049 10345 733 774 266 :=
  r.join (g128_129_13_14 r d) (j4659 r d) 10049 10345 (by decide +kernel)
theorem j4661 (r : Rules) (d : Data r) : r.good 10049 10345 733 788 304 :=
  r.join (j4660 r d) (g136_137_12_13 r d) 10049 10345 (by decide +kernel)
theorem j4662 (r : Rules) (d : Data r) : r.good 10068 10360 797 854 347 :=
  r.join (g137_145_12_12 r d) (g145_146_11_12 r d) 10068 10360 (by decide +kernel)
theorem j4663 (r : Rules) (d : Data r) : r.good 9449 11140 857 860 76 :=
  r.join (g146_147_11_12 r d) (g147_148_11_12 r d) 9449 11140 (by decide +kernel)
theorem j4664 (r : Rules) (d : Data r) : r.good 10068 10360 797 860 423 :=
  r.join (j4662 r d) (j4663 r d) 10068 10360 (by decide +kernel)
theorem j4665 (r : Rules) (d : Data r) : r.good 10109 10355 863 920 313 :=
  r.join (g148_155_11_11 r d) (g155_156_11_11 r d) 10109 10355 (by decide +kernel)
theorem j4666 (r : Rules) (d : Data r) : r.good 9370 11147 929 938 78 :=
  r.join (g156_157_10_11 r d) (g157_158_10_11 r d) 9370 11147 (by decide +kernel)
theorem j4667 (r : Rules) (d : Data r) : r.good 10109 10355 863 938 391 :=
  r.join (j4665 r d) (j4666 r d) 10109 10355 (by decide +kernel)
theorem j4668 (r : Rules) (d : Data r) : r.good 10109 10355 797 938 814 :=
  r.join (j4664 r d) (j4667 r d) 10109 10355 (by decide +kernel)
theorem j4669 (r : Rules) (d : Data r) : r.good 10109 10345 733 938 1118 :=
  r.join (j4661 r d) (j4668 r d) 10109 10345 (by decide +kernel)
theorem j4670 (r : Rules) (d : Data r) : r.good 10190 10900 991 1020 198 :=
  r.join (g165_168_10_10 r d) (g168_170_10_10 r d) 10190 10900 (by decide +kernel)
theorem j4671 (r : Rules) (d : Data r) : r.good 10190 10350 941 1020 475 :=
  r.join (g158_165_10_10 r d) (j4670 r d) 10190 10350 (by decide +kernel)
theorem j4672 (r : Rules) (d : Data r) : r.good 9279 11230 1021 1032 79 :=
  r.join (g170_171_9_10 r d) (g171_172_9_10 r d) 9279 11230 (by decide +kernel)
theorem j4673 (r : Rules) (d : Data r) : r.good 10161 10329 1033 1130 644 :=
  r.join (g172_183_9_9 r d) (g183_188_9_9 r d) 10161 10329 (by decide +kernel)
theorem j4674 (r : Rules) (d : Data r) : r.good 10161 10329 1021 1130 723 :=
  r.join (j4672 r d) (j4673 r d) 10161 10329 (by decide +kernel)
theorem j4675 (r : Rules) (d : Data r) : r.good 10190 10329 941 1130 1198 :=
  r.join (j4671 r d) (j4674 r d) 10190 10329 (by decide +kernel)
theorem j4676 (r : Rules) (d : Data r) : r.good 10190 10329 733 1130 2316 :=
  r.join (j4669 r d) (j4675 r d) 10190 10329 (by decide +kernel)
theorem j4677 (r : Rules) (d : Data r) : r.good 9992 10952 1217 1250 246 :=
  r.join (g197_201_8_8 r d) (g201_203_8_8 r d) 9992 10952 (by decide +kernel)
theorem j4678 (r : Rules) (d : Data r) : r.good 9992 10358 1151 1250 613 :=
  r.join (g188_197_8_8 r d) (j4677 r d) 9992 10358 (by decide +kernel)
theorem j4679 (r : Rules) (d : Data r) : r.good 8953 11492 1277 1280 82 :=
  r.join (g204_205_7_8 r d) (g205_206_7_8 r d) 8953 11492 (by decide +kernel)
theorem j4680 (r : Rules) (d : Data r) : r.good 8981 11492 1277 1284 123 :=
  r.join (j4679 r d) (g206_207_7_8 r d) 8981 11492 (by decide +kernel)
theorem j4681 (r : Rules) (d : Data r) : r.good 10072 11330 1259 1284 164 :=
  r.join (g203_204_8_8 r d) (j4680 r d) 10072 11330 (by decide +kernel)
theorem j4682 (r : Rules) (d : Data r) : r.good 10072 10358 1151 1284 777 :=
  r.join (j4678 r d) (j4681 r d) 10072 10358 (by decide +kernel)
theorem j4683 (r : Rules) (d : Data r) : r.good 9667 10327 1289 1382 539 :=
  r.join (g207_208_7_8 r d) (g208_220_7_7 r d) 9667 10327 (by decide +kernel)
theorem j4684 (r : Rules) (d : Data r) : r.good 10171 11191 1399 1454 419 :=
  r.join (g220_229_7_7 r d) (g229_230_7_7 r d) 10171 11191 (by decide +kernel)
theorem j4685 (r : Rules) (d : Data r) : r.good 8826 11671 1459 1472 84 :=
  r.join (g230_231_6_7 r d) (g231_232_6_7 r d) 8826 11671 (by decide +kernel)
theorem j4686 (r : Rules) (d : Data r) : r.good 9726 10366 1459 1622 1101 :=
  r.join (j4685 r d) (g232_256_6_6 r d) 9726 10366 (by decide +kernel)
theorem j4687 (r : Rules) (d : Data r) : r.good 10171 10366 1399 1622 1520 :=
  r.join (j4684 r d) (j4686 r d) 10171 10366 (by decide +kernel)
theorem j4688 (r : Rules) (d : Data r) : r.good 10171 10327 1289 1622 2059 :=
  r.join (j4683 r d) (j4687 r d) 10171 10327 (by decide +kernel)
theorem j4689 (r : Rules) (d : Data r) : r.good 10171 10327 1151 1622 2836 :=
  r.join (j4682 r d) (j4688 r d) 10171 10327 (by decide +kernel)
theorem j4690 (r : Rules) (d : Data r) : r.good 10190 10327 733 1622 5152 :=
  r.join (j4676 r d) (j4689 r d) 10190 10327 (by decide +kernel)
theorem j4691 (r : Rules) (d : Data r) : r.good 10190 10326 163 1622 7984 :=
  r.join (j4657 r d) (j4690 r d) 10190 10326 (by decide +kernel)
theorem j4692 (r : Rules) (d : Data r) : r.good 10194 11892 1699 1710 84 :=
  r.join (g264_265_6_6 r d) (g265_266_5_6 r d) 10194 11892 (by decide +kernel)
end PiIntegral.Bulk

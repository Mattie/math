module

public import classify.finite.GeneratedJoin4

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j2931 (r : Rules) (d : Data r) : r.good 7825 7886 127 710 3094 :=
  r.join (j2904 r d) (j2930 r d) 7825 7886 (by decide +kernel)
theorem j2932 (r : Rules) (d : Data r) : r.good 7730 7908 719 774 381 :=
  r.join (g126_135_10_10 r d) (g135_136_10_10 r d) 7730 7908 (by decide +kernel)
theorem j2933 (r : Rules) (d : Data r) : r.good 7767 7969 797 864 464 :=
  r.join (g137_145_9_9 r d) (g145_149_9_9 r d) 7767 7969 (by decide +kernel)
theorem j2934 (r : Rules) (d : Data r) : r.good 7767 7969 787 864 502 :=
  r.join (g136_137_9_10 r d) (j2933 r d) 7767 7969 (by decide +kernel)
theorem j2935 (r : Rules) (d : Data r) : r.good 7767 7908 719 864 883 :=
  r.join (j2932 r d) (j2934 r d) 7767 7908 (by decide +kernel)
theorem j2936 (r : Rules) (d : Data r) : r.good 7816 8792 977 984 78 :=
  r.join (g163_164_8_8 r d) (g164_165_7_8 r d) 7816 8792 (by decide +kernel)
theorem j2937 (r : Rules) (d : Data r) : r.good 7816 7892 877 984 629 :=
  r.join (g149_163_8_8 r d) (j2936 r d) 7816 7892 (by decide +kernel)
theorem j2938 (r : Rules) (d : Data r) : r.good 7763 8503 1063 1110 322 :=
  r.join (g177_182_7_7 r d) (g182_185_7_7 r d) 7763 8503 (by decide +kernel)
theorem j2939 (r : Rules) (d : Data r) : r.good 7763 7927 991 1110 802 :=
  r.join (g165_177_7_7 r d) (j2938 r d) 7763 7927 (by decide +kernel)
theorem j2940 (r : Rules) (d : Data r) : r.good 7816 7892 877 1110 1431 :=
  r.join (j2937 r d) (j2939 r d) 7816 7892 (by decide +kernel)
theorem j2941 (r : Rules) (d : Data r) : r.good 7816 7892 719 1110 2314 :=
  r.join (j2935 r d) (j2940 r d) 7816 7892 (by decide +kernel)
theorem j2942 (r : Rules) (d : Data r) : r.good 7819 8935 1117 1124 80 :=
  r.join (g185_186_7_7 r d) (g186_187_6_7 r d) 7819 8935 (by decide +kernel)
theorem j2943 (r : Rules) (d : Data r) : r.good 7818 7902 1129 1304 1025 :=
  r.join (g187_205_6_6 r d) (g205_212_6_6 r d) 7818 7902 (by decide +kernel)
theorem j2944 (r : Rules) (d : Data r) : r.good 7435 7913 1307 1488 962 :=
  r.join (g212_213_5_6 r d) (g213_235_5_5 r d) 7435 7913 (by decide +kernel)
theorem j2945 (r : Rules) (d : Data r) : r.good 7818 7902 1129 1488 1987 :=
  r.join (j2943 r d) (j2944 r d) 7818 7902 (by decide +kernel)
theorem j2946 (r : Rules) (d : Data r) : r.good 7795 8933 1489 1560 422 :=
  r.join (g235_241_5_5 r d) (g241_245_5_5 r d) 7795 8933 (by decide +kernel)
theorem j2947 (r : Rules) (d : Data r) : r.good 6284 9401 1567 1572 84 :=
  r.join (g245_246_4_5 r d) (g246_247_4_5 r d) 6284 9401 (by decide +kernel)
theorem j2948 (r : Rules) (d : Data r) : r.good 6484 7894 1567 1622 467 :=
  r.join (j2947 r d) (g247_256_4_4 r d) 6484 7894 (by decide +kernel)
theorem j2949 (r : Rules) (d : Data r) : r.good 7795 7894 1489 1622 889 :=
  r.join (j2946 r d) (j2948 r d) 7795 7894 (by decide +kernel)
theorem j2950 (r : Rules) (d : Data r) : r.good 7818 7894 1129 1622 2876 :=
  r.join (j2945 r d) (j2949 r d) 7818 7894 (by decide +kernel)
theorem j2951 (r : Rules) (d : Data r) : r.good 7819 7894 1117 1622 2956 :=
  r.join (j2942 r d) (j2950 r d) 7819 7894 (by decide +kernel)
theorem j2952 (r : Rules) (d : Data r) : r.good 7819 7892 719 1622 5270 :=
  r.join (j2941 r d) (j2951 r d) 7819 7892 (by decide +kernel)
theorem j2953 (r : Rules) (d : Data r) : r.good 7825 7886 127 1622 8364 :=
  r.join (j2931 r d) (j2952 r d) 7825 7886 (by decide +kernel)
theorem j2954 (r : Rules) (d : Data r) : r.good 7804 9444 1889 1952 348 :=
  r.join (g288_295_4_4 r d) (g295_296_4_4 r d) 7804 9444 (by decide +kernel)
theorem j2955 (r : Rules) (d : Data r) : r.good 7804 8134 1627 1952 1728 :=
  r.join (g256_288_4_4 r d) (j2954 r d) 7804 8134 (by decide +kernel)
theorem j2956 (r : Rules) (d : Data r) : r.good 7773 9507 2377 2592 1171 :=
  r.join (g350_371_3_3 r d) (g371_376_3_3 r d) 7773 9507 (by decide +kernel)
theorem j2957 (r : Rules) (d : Data r) : r.good 7773 7891 1973 2592 3563 :=
  r.join (g296_350_3_3 r d) (j2956 r d) 7773 7891 (by decide +kernel)
theorem j2958 (r : Rules) (d : Data r) : r.good 7779 10371 2593 2610 90 :=
  r.join (g376_377_3_3 r d) (g377_378_2_3 r d) 7779 10371 (by decide +kernel)
theorem j2959 (r : Rules) (d : Data r) : r.good 5242 10467 2617 2622 90 :=
  r.join (g378_379_2_3 r d) (g379_380_2_3 r d) 5242 10467 (by decide +kernel)
theorem j2960 (r : Rules) (d : Data r) : r.good 7779 10371 2593 2622 180 :=
  r.join (j2958 r d) (j2959 r d) 7779 10371 (by decide +kernel)
theorem j2961 (r : Rules) (d : Data r) : r.good 7779 7891 1973 2622 3743 :=
  r.join (j2957 r d) (j2960 r d) 7779 7891 (by decide +kernel)
theorem j2962 (r : Rules) (d : Data r) : r.good 7804 7891 1627 2622 5471 :=
  r.join (j2955 r d) (j2961 r d) 7804 7891 (by decide +kernel)
theorem j2963 (r : Rules) (d : Data r) : r.good 7804 7891 1627 3674 11601 :=
  r.join (j2962 r d) (g380_512_2_2 r d) 7804 7891 (by decide +kernel)
theorem j2964 (r : Rules) (d : Data r) : r.good 7825 7886 127 3674 19965 :=
  r.join (j2953 r d) (j2963 r d) 7825 7886 (by decide +kernel)
theorem j2965 (r : Rules) (d : Data r) : r.good 3919 11750 3917 3920 94 :=
  r.join (g540_541_1_2 r d) (g541_542_1_2 r d) 3919 11750 (by decide +kernel)
theorem j2966 (r : Rules) (d : Data r) : r.good 3929 11768 3923 3930 94 :=
  r.join (g542_543_1_2 r d) (g543_544_1_2 r d) 3929 11768 (by decide +kernel)
theorem j2967 (r : Rules) (d : Data r) : r.good 3929 11750 3917 3930 188 :=
  r.join (j2965 r d) (j2966 r d) 3929 11750 (by decide +kernel)
theorem j2968 (r : Rules) (d : Data r) : r.good 7822 11642 3881 3930 378 :=
  r.join (g536_540_2_2 r d) (j2967 r d) 7822 11642 (by decide +kernel)
theorem j2969 (r : Rules) (d : Data r) : r.good 7822 11462 3821 3930 759 :=
  r.join (g528_536_2_2 r d) (j2968 r d) 7822 11462 (by decide +kernel)
theorem j2970 (r : Rules) (d : Data r) : r.good 7822 11030 3677 3930 1518 :=
  r.join (g512_528_2_2 r d) (j2969 r d) 7822 11030 (by decide +kernel)
theorem j2971 (r : Rules) (d : Data r) : r.good 7822 11030 3677 3932 1565 :=
  r.join (j2970 r d) (g544_545_1_2 r d) 7822 11030 (by decide +kernel)
theorem j2972 (r : Rules) (d : Data r) : r.good 7822 7885 3677 5852 12493 :=
  r.join (j2971 r d) (g545_768_1_1 r d) 7822 7885 (by decide +kernel)
theorem j2973 (r : Rules) (d : Data r) : r.good 7823 7885 3677 7824 23699 :=
  r.join (j2972 r d) (g768_988_1_1 r d) 7823 7885 (by decide +kernel)
theorem j2974 (r : Rules) (d : Data r) : r.good 7825 7885 127 7824 43664 :=
  r.join (j2964 r d) (j2973 r d) 7825 7885 (by decide +kernel)
theorem block70 (r : Rules) (d : Data r) : r.cover 7825 7885 :=
  r.finish (j2974 r d) 7825 7885 43 (by decide +kernel)
theorem j2975 (r : Rules) (d : Data r) : r.good 7860 7990 131 138 28 :=
  r.join (g30_31_60_60 r d) (g31_32_57_58 r d) 7860 7990 (by decide +kernel)
theorem j2976 (r : Rules) (d : Data r) : r.good 7874 7990 127 138 55 :=
  r.join (g29_30_62_62 r d) (j2975 r d) 7874 7990 (by decide +kernel)
theorem j2977 (r : Rules) (d : Data r) : r.good 7852 8006 149 158 86 :=
  r.join (g33_35_52_53 r d) (g35_36_50_50 r d) 7852 8006 (by decide +kernel)
theorem j2978 (r : Rules) (d : Data r) : r.good 7852 8006 139 158 86 :=
  r.join (g32_33_56_57 r d) (j2977 r d) 7852 8006 (by decide +kernel)
theorem j2979 (r : Rules) (d : Data r) : r.good 7876 7957 163 180 117 :=
  r.join (g36_38_47_48 r d) (g38_40_44_45 r d) 7876 7957 (by decide +kernel)
theorem j2980 (r : Rules) (d : Data r) : r.good 7876 7957 139 180 203 :=
  r.join (j2978 r d) (j2979 r d) 7876 7957 (by decide +kernel)
theorem j2981 (r : Rules) (d : Data r) : r.good 7783 7963 181 194 59 :=
  r.join (g40_41_43_43 r d) (g41_43_40_41 r d) 7783 7963 (by decide +kernel)
theorem j2982 (r : Rules) (d : Data r) : r.good 7807 8017 211 228 61 :=
  r.join (g45_46_37_37 r d) (g46_48_34_35 r d) 7807 8017 (by decide +kernel)
theorem j2983 (r : Rules) (d : Data r) : r.good 7807 8017 197 228 91 :=
  r.join (g43_45_39_40 r d) (j2982 r d) 7807 8017 (by decide +kernel)
theorem j2984 (r : Rules) (d : Data r) : r.good 7807 7963 181 228 150 :=
  r.join (j2981 r d) (j2983 r d) 7807 7963 (by decide +kernel)
theorem j2985 (r : Rules) (d : Data r) : r.good 7876 7957 139 228 353 :=
  r.join (j2980 r d) (j2984 r d) 7876 7957 (by decide +kernel)
theorem j2986 (r : Rules) (d : Data r) : r.good 7712 8014 229 242 62 :=
  r.join (g48_50_33_34 r d) (g50_52_32_33 r d) 7712 8014 (by decide +kernel)
theorem j2987 (r : Rules) (d : Data r) : r.good 7801 8031 251 270 96 :=
  r.join (g52_54_30_31 r d) (g54_56_29_30 r d) 7801 8031 (by decide +kernel)
theorem j2988 (r : Rules) (d : Data r) : r.good 7801 8014 229 270 158 :=
  r.join (j2986 r d) (j2987 r d) 7801 8014 (by decide +kernel)
theorem j2989 (r : Rules) (d : Data r) : r.good 7756 8129 271 284 129 :=
  r.join (g56_58_28_29 r d) (g58_60_27_28 r d) 7756 8129 (by decide +kernel)
theorem j2990 (r : Rules) (d : Data r) : r.good 7756 8129 271 294 161 :=
  r.join (j2989 r d) (g60_61_26_27 r d) 7756 8129 (by decide +kernel)
theorem j2991 (r : Rules) (d : Data r) : r.good 7801 8014 229 294 319 :=
  r.join (j2988 r d) (j2990 r d) 7801 8014 (by decide +kernel)
theorem j2992 (r : Rules) (d : Data r) : r.good 7876 7957 139 294 672 :=
  r.join (j2985 r d) (j2991 r d) 7876 7957 (by decide +kernel)
theorem j2993 (r : Rules) (d : Data r) : r.good 7876 7957 127 294 727 :=
  r.join (j2976 r d) (j2992 r d) 7876 7957 (by decide +kernel)
theorem j2994 (r : Rules) (d : Data r) : r.good 7751 7981 307 338 199 :=
  r.join (g61_65_24_25 r d) (g65_67_23_24 r d) 7751 7981 (by decide +kernel)
theorem j2995 (r : Rules) (d : Data r) : r.good 7833 7958 347 410 409 :=
  r.join (g67_73_21_22 r d) (g73_79_19_20 r d) 7833 7958 (by decide +kernel)
theorem j2996 (r : Rules) (d : Data r) : r.good 7833 7958 347 444 619 :=
  r.join (j2995 r d) (g79_85_17_18 r d) 7833 7958 (by decide +kernel)
theorem j2997 (r : Rules) (d : Data r) : r.good 7833 7958 307 444 818 :=
  r.join (j2994 r d) (j2996 r d) 7833 7958 (by decide +kernel)
theorem j2998 (r : Rules) (d : Data r) : r.good 7882 8278 487 564 396 :=
  r.join (g91_97_15_16 r d) (g97_102_14_15 r d) 7882 8278 (by decide +kernel)
theorem j2999 (r : Rules) (d : Data r) : r.good 7882 7965 487 674 1100 :=
  r.join (j2998 r d) (j2504 r d) 7882 7965 (by decide +kernel)
theorem j3000 (r : Rules) (d : Data r) : r.good 7882 7965 449 674 1312 :=
  r.join (g85_91_16_17 r d) (j2999 r d) 7882 7965 (by decide +kernel)
theorem j3001 (r : Rules) (d : Data r) : r.good 7882 7958 307 674 2130 :=
  r.join (j2997 r d) (j3000 r d) 7882 7958 (by decide +kernel)
theorem j3002 (r : Rules) (d : Data r) : r.good 7882 7957 127 674 2857 :=
  r.join (j2993 r d) (j3001 r d) 7882 7957 (by decide +kernel)
theorem j3003 (r : Rules) (d : Data r) : r.good 7255 8717 1249 1622 2265 :=
  r.join (g202_229_5_6 r d) (g229_256_4_5 r d) 7255 8717 (by decide +kernel)
theorem j3004 (r : Rules) (d : Data r) : r.good 7422 8717 1109 1622 2999 :=
  r.join (g184_202_6_7 r d) (j3003 r d) 7422 8717 (by decide +kernel)
theorem j3005 (r : Rules) (d : Data r) : r.good 7721 8576 953 1622 3959 :=
  r.join (g160_184_7_8 r d) (j3004 r d) 7721 8576 (by decide +kernel)
theorem j3006 (r : Rules) (d : Data r) : r.good 7721 8123 677 1622 5464 :=
  r.join (j2826 r d) (j3005 r d) 7721 8123 (by decide +kernel)
theorem j3007 (r : Rules) (d : Data r) : r.good 7882 7957 127 1622 8321 :=
  r.join (j3002 r d) (j3006 r d) 7882 7957 (by decide +kernel)
theorem j3008 (r : Rules) (d : Data r) : r.good 7882 7957 127 3674 19927 :=
  r.join (j3007 r d) (j2514 r d) 7882 7957 (by decide +kernel)
theorem j3009 (r : Rules) (d : Data r) : r.good 7883 11030 3677 7884 24118 :=
  r.join (g512_768_1_2 r d) (g768_996_1_1 r d) 7883 11030 (by decide +kernel)
theorem j3010 (r : Rules) (d : Data r) : r.good 7883 7957 127 7884 44045 :=
  r.join (j3008 r d) (j3009 r d) 7883 7957 (by decide +kernel)
theorem block71 (r : Rules) (d : Data r) : r.cover 7886 7946 :=
  r.finish (j3010 r d) 7886 7946 43 (by decide +kernel)
theorem j3011 (r : Rules) (d : Data r) : r.good 7946 8082 131 138 56 :=
  r.join (g30_31_60_61 r d) (g31_32_58_58 r d) 7946 8082 (by decide +kernel)
theorem j3012 (r : Rules) (d : Data r) : r.good 7946 8082 127 138 83 :=
  r.join (g29_30_62_63 r d) (j3011 r d) 7946 8082 (by decide +kernel)
theorem j3013 (r : Rules) (d : Data r) : r.good 7923 8045 139 150 28 :=
  r.join (g32_33_57_57 r d) (g33_34_53_53 r d) 7923 8045 (by decide +kernel)
theorem j3014 (r : Rules) (d : Data r) : r.good 7852 8153 151 158 57 :=
  r.join (g34_35_52_53 r d) (g35_36_50_51 r d) 7852 8153 (by decide +kernel)
theorem j3015 (r : Rules) (d : Data r) : r.good 7923 8045 139 158 85 :=
  r.join (j3013 r d) (j3014 r d) 7923 8045 (by decide +kernel)
theorem j3016 (r : Rules) (d : Data r) : r.good 7849 8015 163 168 58 :=
  r.join (g36_37_48_49 r d) (g37_38_47_47 r d) 7849 8015 (by decide +kernel)
theorem j3017 (r : Rules) (d : Data r) : r.good 7876 8054 173 180 29 :=
  r.join (g38_39_45_46 r d) (g39_40_44_44 r d) 7876 8054 (by decide +kernel)
theorem j3018 (r : Rules) (d : Data r) : r.good 7876 8015 163 180 87 :=
  r.join (j3016 r d) (j3017 r d) 7876 8015 (by decide +kernel)
theorem j3019 (r : Rules) (d : Data r) : r.good 7923 8015 139 180 172 :=
  r.join (j3015 r d) (j3018 r d) 7923 8015 (by decide +kernel)
theorem j3020 (r : Rules) (d : Data r) : r.good 7913 8021 191 198 60 :=
  r.join (g41_43_41_41 r d) (g43_44_40_40 r d) 7913 8021 (by decide +kernel)
theorem j3021 (r : Rules) (d : Data r) : r.good 7913 8021 181 198 60 :=
  r.join (g40_41_43_44 r d) (j3020 r d) 7913 8021 (by decide +kernel)
theorem j3022 (r : Rules) (d : Data r) : r.good 7807 8017 199 212 30 :=
  r.join (g44_45_39_40 r d) (g45_46_37_37 r d) 7807 8017 (by decide +kernel)
theorem j3023 (r : Rules) (d : Data r) : r.good 7945 8017 199 228 92 :=
  r.join (j3022 r d) (g46_48_35_35 r d) 7945 8017 (by decide +kernel)
theorem j3024 (r : Rules) (d : Data r) : r.good 7945 8017 181 228 152 :=
  r.join (j3021 r d) (j3023 r d) 7945 8017 (by decide +kernel)
theorem j3025 (r : Rules) (d : Data r) : r.good 7945 8015 139 228 324 :=
  r.join (j3019 r d) (j3024 r d) 7945 8015 (by decide +kernel)
theorem j3026 (r : Rules) (d : Data r) : r.good 7887 8125 239 242 31 :=
  r.join (g50_51_33_33 r d) (g51_52_32_33 r d) 7887 8125 (by decide +kernel)
theorem j3027 (r : Rules) (d : Data r) : r.good 7922 8014 229 242 62 :=
  r.join (g48_50_34_34 r d) (j3026 r d) 7922 8014 (by decide +kernel)
theorem j3028 (r : Rules) (d : Data r) : r.good 7781 8031 251 258 63 :=
  r.join (g52_53_31_31 r d) (g53_54_30_31 r d) 7781 8031 (by decide +kernel)
theorem j3029 (r : Rules) (d : Data r) : r.good 7890 8031 251 264 95 :=
  r.join (j3028 r d) (g54_55_30_30 r d) 7890 8031 (by decide +kernel)
theorem j3030 (r : Rules) (d : Data r) : r.good 7922 8014 229 264 157 :=
  r.join (j3027 r d) (j3029 r d) 7922 8014 (by decide +kernel)
theorem j3031 (r : Rules) (d : Data r) : r.good 7924 8032 277 284 96 :=
  r.join (g57_59_28_28 r d) (g59_60_28_28 r d) 7924 8032 (by decide +kernel)
theorem j3032 (r : Rules) (d : Data r) : r.good 7924 8032 269 284 160 :=
  r.join (g55_57_29_29 r d) (j3031 r d) 7924 8032 (by decide +kernel)
theorem j3033 (r : Rules) (d : Data r) : r.good 7911 8203 293 308 32 :=
  r.join (g60_61_27_27 r d) (g61_62_25_26 r d) 7911 8203 (by decide +kernel)
theorem j3034 (r : Rules) (d : Data r) : r.good 7911 8085 293 314 98 :=
  r.join (j3033 r d) (g62_64_25_25 r d) 7911 8085 (by decide +kernel)
theorem j3035 (r : Rules) (d : Data r) : r.good 7924 8032 269 314 258 :=
  r.join (j3032 r d) (j3034 r d) 7924 8032 (by decide +kernel)
theorem j3036 (r : Rules) (d : Data r) : r.good 7924 8014 229 314 415 :=
  r.join (j3030 r d) (j3035 r d) 7924 8014 (by decide +kernel)
theorem j3037 (r : Rules) (d : Data r) : r.good 7945 8014 139 314 739 :=
  r.join (j3025 r d) (j3036 r d) 7945 8014 (by decide +kernel)
theorem j3038 (r : Rules) (d : Data r) : r.good 7946 8014 127 314 822 :=
  r.join (j3012 r d) (j3037 r d) 7946 8014 (by decide +kernel)
theorem j3039 (r : Rules) (d : Data r) : r.good 7944 8241 317 332 66 :=
  r.join (g64_65_25_25 r d) (g65_66_24_24 r d) 7944 8241 (by decide +kernel)
theorem j3040 (r : Rules) (d : Data r) : r.good 7751 8087 337 348 66 :=
  r.join (g66_67_23_23 r d) (g67_68_22_23 r d) 7751 8087 (by decide +kernel)
theorem j3041 (r : Rules) (d : Data r) : r.good 7944 8087 317 348 132 :=
  r.join (j3039 r d) (j3040 r d) 7944 8087 (by decide +kernel)
theorem j3042 (r : Rules) (d : Data r) : r.good 7944 8026 317 360 233 :=
  r.join (j3041 r d) (g68_71_22_22 r d) 7944 8026 (by decide +kernel)
theorem j3043 (r : Rules) (d : Data r) : r.good 7833 8073 367 380 102 :=
  r.join (g71_73_21_21 r d) (g73_74_20_21 r d) 7833 8073 (by decide +kernel)
theorem j3044 (r : Rules) (d : Data r) : r.good 7771 8019 401 420 103 :=
  r.join (g77_79_19_19 r d) (g79_80_18_19 r d) 7771 8019 (by decide +kernel)
theorem j3045 (r : Rules) (d : Data r) : r.good 7940 8019 383 420 206 :=
  r.join (g74_77_20_20 r d) (j3044 r d) 7940 8019 (by decide +kernel)
theorem j3046 (r : Rules) (d : Data r) : r.good 7940 8019 367 420 308 :=
  r.join (j3043 r d) (j3045 r d) 7940 8019 (by decide +kernel)
theorem j3047 (r : Rules) (d : Data r) : r.good 7944 8019 317 420 541 :=
  r.join (j3042 r d) (j3046 r d) 7944 8019 (by decide +kernel)
theorem j3048 (r : Rules) (d : Data r) : r.good 7902 8188 421 440 139 :=
  r.join (g80_81_18_19 r d) (g81_84_18_18 r d) 7902 8188 (by decide +kernel)
theorem j3049 (r : Rules) (d : Data r) : r.good 7837 8081 443 462 140 :=
  r.join (g84_85_17_18 r d) (g85_88_17_17 r d) 7837 8081 (by decide +kernel)
theorem j3050 (r : Rules) (d : Data r) : r.good 7902 8081 421 462 279 :=
  r.join (j3048 r d) (j3049 r d) 7902 8081 (by decide +kernel)
theorem j3051 (r : Rules) (d : Data r) : r.good 7856 8142 479 500 142 :=
  r.join (g90_93_16_16 r d) (g93_94_15_16 r d) 7856 8142 (by decide +kernel)
theorem j3052 (r : Rules) (d : Data r) : r.good 7939 8142 463 500 212 :=
  r.join (g88_90_17_17 r d) (j3051 r d) 7939 8142 (by decide +kernel)
theorem j3053 (r : Rules) (d : Data r) : r.good 7939 8081 421 500 491 :=
  r.join (j3050 r d) (j3052 r d) 7939 8081 (by decide +kernel)
theorem j3054 (r : Rules) (d : Data r) : r.good 7944 8019 317 500 1032 :=
  r.join (j3047 r d) (j3053 r d) 7944 8019 (by decide +kernel)
theorem j3055 (r : Rules) (d : Data r) : r.good 7845 8114 523 558 145 :=
  r.join (g97_98_15_15 r d) (g98_101_14_14 r d) 7845 8114 (by decide +kernel)
theorem j3056 (r : Rules) (d : Data r) : r.good 7845 8047 503 558 252 :=
  r.join (g94_97_15_15 r d) (j3055 r d) 7845 8047 (by decide +kernel)
theorem j3057 (r : Rules) (d : Data r) : r.good 7423 8534 569 572 72 :=
  r.join (g102_103_13_14 r d) (g103_104_13_14 r d) 7423 8534 (by decide +kernel)
theorem j3058 (r : Rules) (d : Data r) : r.good 7882 8444 563 572 108 :=
  r.join (g101_102_14_14 r d) (j3057 r d) 7882 8444 (by decide +kernel)
theorem j3059 (r : Rules) (d : Data r) : r.good 7882 8077 563 602 292 :=
  r.join (j3058 r d) (g104_109_13_13 r d) 7882 8077 (by decide +kernel)
theorem j3060 (r : Rules) (d : Data r) : r.good 7882 8047 503 602 544 :=
  r.join (j3056 r d) (j3059 r d) 7882 8047 (by decide +kernel)
theorem j3061 (r : Rules) (d : Data r) : r.good 7891 8497 607 614 73 :=
  r.join (g109_110_13_13 r d) (g110_111_12_13 r d) 7891 8497 (by decide +kernel)
theorem j3062 (r : Rules) (d : Data r) : r.good 7932 8410 647 662 149 :=
  r.join (g116_119_12_12 r d) (g119_120_12_12 r d) 7932 8410 (by decide +kernel)
theorem j3063 (r : Rules) (d : Data r) : r.good 7932 8020 617 662 334 :=
  r.join (g111_116_12_12 r d) (j3062 r d) 7932 8020 (by decide +kernel)
theorem j3064 (r : Rules) (d : Data r) : r.good 7909 8507 709 728 113 :=
  r.join (g125_127_11_11 r d) (g127_128_10_11 r d) 7909 8507 (by decide +kernel)
theorem j3065 (r : Rules) (d : Data r) : r.good 7909 8075 673 728 301 :=
  r.join (g120_125_11_11 r d) (j3064 r d) 7909 8075 (by decide +kernel)
theorem j3066 (r : Rules) (d : Data r) : r.good 7932 8020 617 728 635 :=
  r.join (j3063 r d) (j3065 r d) 7932 8020 (by decide +kernel)
theorem j3067 (r : Rules) (d : Data r) : r.good 7932 8020 607 728 708 :=
  r.join (j3061 r d) (j3066 r d) 7932 8020 (by decide +kernel)
theorem j3068 (r : Rules) (d : Data r) : r.good 7932 8020 503 728 1252 :=
  r.join (j3060 r d) (j3067 r d) 7932 8020 (by decide +kernel)
theorem j3069 (r : Rules) (d : Data r) : r.good 7944 8019 317 728 2284 :=
  r.join (j3054 r d) (j3068 r d) 7944 8019 (by decide +kernel)
theorem j3070 (r : Rules) (d : Data r) : r.good 7946 8014 127 728 3106 :=
  r.join (j3038 r d) (j3069 r d) 7946 8014 (by decide +kernel)
theorem j3071 (r : Rules) (d : Data r) : r.good 7870 8656 787 798 76 :=
  r.join (g136_137_10_10 r d) (g137_138_9_10 r d) 7870 8656 (by decide +kernel)
theorem j3072 (r : Rules) (d : Data r) : r.good 7870 8062 733 798 381 :=
  r.join (g128_136_10_10 r d) (j3071 r d) 7870 8062 (by decide +kernel)
theorem j3073 (r : Rules) (d : Data r) : r.good 7893 8089 809 878 466 :=
  r.join (g138_146_9_9 r d) (g146_150_9_9 r d) 7893 8089 (by decide +kernel)
theorem j3074 (r : Rules) (d : Data r) : r.good 7947 8809 881 888 117 :=
  r.join (g150_152_9_9 r d) (g152_153_8_9 r d) 7947 8809 (by decide +kernel)
theorem j3075 (r : Rules) (d : Data r) : r.good 7947 8089 809 888 583 :=
  r.join (j3073 r d) (j3074 r d) 7947 8089 (by decide +kernel)
theorem j3076 (r : Rules) (d : Data r) : r.good 7947 8062 733 888 964 :=
  r.join (j3072 r d) (j3075 r d) 7947 8062 (by decide +kernel)
theorem j3077 (r : Rules) (d : Data r) : r.good 7483 8071 997 1070 519 :=
  r.join (g166_167_7_8 r d) (g167_179_7_7 r d) 7483 8071 (by decide +kernel)
theorem j3078 (r : Rules) (d : Data r) : r.good 7928 8071 907 1070 1033 :=
  r.join (g153_166_8_8 r d) (j3077 r d) 7928 8071 (by decide +kernel)
theorem j3079 (r : Rules) (d : Data r) : r.good 7903 8871 1109 1130 161 :=
  r.join (g184_187_7_7 r d) (g187_188_7_7 r d) 7903 8871 (by decide +kernel)
theorem j3080 (r : Rules) (d : Data r) : r.good 7903 8695 1087 1130 362 :=
  r.join (g179_184_7_7 r d) (j3079 r d) 7903 8695 (by decide +kernel)
theorem j3081 (r : Rules) (d : Data r) : r.good 7928 8071 907 1130 1395 :=
  r.join (j3078 r d) (j3080 r d) 7928 8071 (by decide +kernel)
theorem j3082 (r : Rules) (d : Data r) : r.good 7947 8062 733 1130 2359 :=
  r.join (j3076 r d) (j3081 r d) 7947 8062 (by decide +kernel)
theorem j3083 (r : Rules) (d : Data r) : r.good 7818 8056 1151 1304 985 :=
  r.join (g188_205_6_6 r d) (g205_212_6_6 r d) 7818 8056 (by decide +kernel)
theorem j3084 (r : Rules) (d : Data r) : r.good 7926 9148 1307 1328 165 :=
  r.join (g212_215_6_6 r d) (g215_216_5_6 r d) 7926 9148 (by decide +kernel)
theorem j3085 (r : Rules) (d : Data r) : r.good 7926 8165 1307 1490 1003 :=
  r.join (j3084 r d) (g216_236_5_5 r d) 7926 8165 (by decide +kernel)
theorem j3086 (r : Rules) (d : Data r) : r.good 7926 8056 1151 1490 1988 :=
  r.join (j3083 r d) (j3085 r d) 7926 8056 (by decide +kernel)
theorem j3087 (r : Rules) (d : Data r) : r.good 7915 8957 1493 1584 550 :=
  r.join (g236_246_5_5 r d) (g246_249_5_5 r d) 7915 8957 (by decide +kernel)
theorem j3088 (r : Rules) (d : Data r) : r.good 6404 9581 1597 1602 84 :=
  r.join (g249_250_4_5 r d) (g250_251_4_5 r d) 6404 9581 (by decide +kernel)
theorem j3089 (r : Rules) (d : Data r) : r.good 6484 8034 1597 1622 297 :=
  r.join (j3088 r d) (g251_256_4_4 r d) 6484 8034 (by decide +kernel)
theorem j3090 (r : Rules) (d : Data r) : r.good 7915 8034 1493 1622 847 :=
  r.join (j3087 r d) (j3089 r d) 7915 8034 (by decide +kernel)
theorem j3091 (r : Rules) (d : Data r) : r.good 7926 8034 1151 1622 2835 :=
  r.join (j3086 r d) (j3090 r d) 7926 8034 (by decide +kernel)
theorem j3092 (r : Rules) (d : Data r) : r.good 7947 8034 733 1622 5194 :=
  r.join (j3082 r d) (j3091 r d) 7947 8034 (by decide +kernel)
theorem j3093 (r : Rules) (d : Data r) : r.good 7947 8014 127 1622 8300 :=
  r.join (j3070 r d) (j3092 r d) 7947 8014 (by decide +kernel)
theorem j3094 (r : Rules) (d : Data r) : r.good 7916 9894 1979 1988 86 :=
  r.join (g297_298_4_4 r d) (g298_299_3_4 r d) 7916 9894 (by decide +kernel)
theorem j3095 (r : Rules) (d : Data r) : r.good 7916 9754 1951 1988 173 :=
  r.join (g295_297_4_4 r d) (j3094 r d) 7916 9754 (by decide +kernel)
theorem j3096 (r : Rules) (d : Data r) : r.good 5997 9984 1997 2000 86 :=
  r.join (g300_301_3_4 r d) (g301_302_3_4 r d) 5997 9984 (by decide +kernel)
theorem j3097 (r : Rules) (d : Data r) : r.good 5997 9964 1993 2000 129 :=
  r.join (g299_300_3_4 r d) (j3096 r d) 5997 9964 (by decide +kernel)
theorem j3098 (r : Rules) (d : Data r) : r.good 7916 9754 1951 2000 302 :=
  r.join (j3095 r d) (j3097 r d) 7916 9754 (by decide +kernel)
theorem j3099 (r : Rules) (d : Data r) : r.good 7916 9444 1889 2000 607 :=
  r.join (g288_295_4_4 r d) (j3098 r d) 7916 9444 (by decide +kernel)
theorem j3100 (r : Rules) (d : Data r) : r.good 7916 8134 1627 2000 1987 :=
  r.join (g256_288_4_4 r d) (j3099 r d) 7916 8134 (by decide +kernel)
theorem j3101 (r : Rules) (d : Data r) : r.good 7863 9595 2399 2622 1128 :=
  r.join (g355_375_3_3 r d) (g375_380_3_3 r d) 7863 9595 (by decide +kernel)
theorem j3102 (r : Rules) (d : Data r) : r.good 7863 8011 2003 2622 3482 :=
  r.join (g302_355_3_3 r d) (j3101 r d) 7863 8011 (by decide +kernel)
theorem j3103 (r : Rules) (d : Data r) : r.good 5318 10627 2657 2660 90 :=
  r.join (g382_383_2_3 r d) (g383_384_2_3 r d) 5318 10627 (by decide +kernel)
theorem j3104 (r : Rules) (d : Data r) : r.good 7941 10531 2633 2660 180 :=
  r.join (g380_382_3_3 r d) (j3103 r d) 7941 10531 (by decide +kernel)
theorem j3105 (r : Rules) (d : Data r) : r.good 7941 8011 2003 2660 3662 :=
  r.join (j3102 r d) (j3104 r d) 7941 8011 (by decide +kernel)
theorem j3106 (r : Rules) (d : Data r) : r.good 7941 8011 1627 2660 5649 :=
  r.join (j3100 r d) (j3105 r d) 7941 8011 (by decide +kernel)
theorem j3107 (r : Rules) (d : Data r) : r.good 7346 8012 2663 3674 5948 :=
  r.join (g384_385_2_3 r d) (g385_512_2_2 r d) 7346 8012 (by decide +kernel)
theorem j3108 (r : Rules) (d : Data r) : r.good 7941 8011 1627 3674 11597 :=
  r.join (j3106 r d) (j3107 r d) 7941 8011 (by decide +kernel)
theorem j3109 (r : Rules) (d : Data r) : r.good 7947 8011 127 3674 19897 :=
  r.join (j3093 r d) (j3108 r d) 7947 8011 (by decide +kernel)
theorem j3110 (r : Rules) (d : Data r) : r.good 4001 11966 3989 4002 94 :=
  r.join (g548_549_1_2 r d) (g549_550_1_2 r d) 4001 11966 (by decide +kernel)
theorem j3111 (r : Rules) (d : Data r) : r.good 4003 11966 3989 4004 141 :=
  r.join (j3110 r d) (g550_551_1_2 r d) 4003 11966 (by decide +kernel)
theorem j3112 (r : Rules) (d : Data r) : r.good 7934 11792 3931 4004 332 :=
  r.join (g544_548_2_2 r d) (j3111 r d) 7934 11792 (by decide +kernel)
theorem j3113 (r : Rules) (d : Data r) : r.good 7934 11030 3677 4004 1854 :=
  r.join (g512_544_2_2 r d) (j3112 r d) 7934 11030 (by decide +kernel)
theorem j3114 (r : Rules) (d : Data r) : r.good 7934 8013 3677 5852 12495 :=
  r.join (j3113 r d) (g551_768_1_1 r d) 7934 8013 (by decide +kernel)
theorem j3115 (r : Rules) (d : Data r) : r.good 7937 8013 3677 7938 24426 :=
  r.join (j3114 r d) (g768_1002_1_1 r d) 7937 8013 (by decide +kernel)
theorem j3116 (r : Rules) (d : Data r) : r.good 7947 8011 127 7938 44323 :=
  r.join (j3109 r d) (j3115 r d) 7947 8011 (by decide +kernel)
theorem block72 (r : Rules) (d : Data r) : r.cover 7947 8007 :=
  r.finish (j3116 r d) 7947 8007 43 (by decide +kernel)
theorem j3117 (r : Rules) (d : Data r) : r.good 8001 8121 127 132 55 :=
  r.join (g29_30_63_63 r d) (g30_31_61_61 r d) 8001 8121 (by decide +kernel)
theorem j3118 (r : Rules) (d : Data r) : r.good 8003 8045 137 152 57 :=
  r.join (g31_33_57_58 r d) (g33_35_53_53 r d) 8003 8045 (by decide +kernel)
theorem j3119 (r : Rules) (d : Data r) : r.good 8007 8149 157 164 58 :=
  r.join (g35_36_51_51 r d) (g36_37_49_49 r d) 8007 8149 (by decide +kernel)
theorem j3120 (r : Rules) (d : Data r) : r.good 8007 8045 137 164 115 :=
  r.join (j3118 r d) (j3119 r d) 8007 8045 (by decide +kernel)
theorem j3121 (r : Rules) (d : Data r) : r.good 7958 8130 167 174 29 :=
  r.join (g37_38_47_48 r d) (g38_39_46_46 r d) 7958 8130 (by decide +kernel)
theorem j3122 (r : Rules) (d : Data r) : r.good 7964 8054 179 194 59 :=
  r.join (g39_41_44_44 r d) (g41_43_41_42 r d) 7964 8054 (by decide +kernel)
theorem j3123 (r : Rules) (d : Data r) : r.good 7964 8054 167 194 88 :=
  r.join (j3121 r d) (j3122 r d) 7964 8054 (by decide +kernel)
theorem j3124 (r : Rules) (d : Data r) : r.good 8007 8045 137 194 203 :=
  r.join (j3120 r d) (j3123 r d) 8007 8045 (by decide +kernel)
theorem j3125 (r : Rules) (d : Data r) : r.good 7945 8228 211 228 61 :=
  r.join (g45_46_37_38 r d) (g46_48_35_36 r d) 7945 8228 (by decide +kernel)
theorem j3126 (r : Rules) (d : Data r) : r.good 7960 8076 197 228 122 :=
  r.join (g43_45_40_40 r d) (j3125 r d) 7960 8076 (by decide +kernel)
theorem j3127 (r : Rules) (d : Data r) : r.good 7953 8125 229 242 62 :=
  r.join (g48_50_34_35 r d) (g50_52_33_33 r d) 7953 8125 (by decide +kernel)
theorem j3128 (r : Rules) (d : Data r) : r.good 7967 8152 251 270 127 :=
  r.join (g52_54_31_32 r d) (g54_56_29_30 r d) 7967 8152 (by decide +kernel)
theorem j3129 (r : Rules) (d : Data r) : r.good 7967 8125 229 270 189 :=
  r.join (j3127 r d) (j3128 r d) 7967 8125 (by decide +kernel)
theorem j3130 (r : Rules) (d : Data r) : r.good 7982 8129 271 308 161 :=
  r.join (g56_60_28_29 r d) (g60_62_26_27 r d) 7982 8129 (by decide +kernel)
theorem j3131 (r : Rules) (d : Data r) : r.good 7982 8125 229 308 350 :=
  r.join (j3129 r d) (j3130 r d) 7982 8125 (by decide +kernel)
theorem j3132 (r : Rules) (d : Data r) : r.good 7982 8076 197 308 472 :=
  r.join (j3126 r d) (j3131 r d) 7982 8076 (by decide +kernel)
theorem j3133 (r : Rules) (d : Data r) : r.good 8007 8045 137 308 675 :=
  r.join (j3124 r d) (j3132 r d) 8007 8045 (by decide +kernel)
theorem j3134 (r : Rules) (d : Data r) : r.good 8007 8045 127 308 730 :=
  r.join (j3117 r d) (j3133 r d) 8007 8045 (by decide +kernel)
theorem j3135 (r : Rules) (d : Data r) : r.good 7707 8087 337 368 202 :=
  r.join (g66_69_22_23 r d) (g69_72_21_22 r d) 7707 8087 (by decide +kernel)
theorem j3136 (r : Rules) (d : Data r) : r.good 7944 8085 311 368 334 :=
  r.join (g62_66_24_25 r d) (j3135 r d) 7944 8085 (by decide +kernel)
theorem j3137 (r : Rules) (d : Data r) : r.good 7999 8168 389 458 417 :=
  r.join (g75_81_19_20 r d) (g81_87_17_18 r d) 7999 8168 (by decide +kernel)
theorem j3138 (r : Rules) (d : Data r) : r.good 7999 8168 373 458 519 :=
  r.join (g72_75_20_21 r d) (j3137 r d) 7999 8168 (by decide +kernel)
theorem j3139 (r : Rules) (d : Data r) : r.good 7999 8085 311 458 853 :=
  r.join (j3136 r d) (j3138 r d) 7999 8085 (by decide +kernel)
theorem j3140 (r : Rules) (d : Data r) : r.good 7856 8297 461 510 320 :=
  r.join (g87_93_16_17 r d) (g93_96_15_16 r d) 7856 8297 (by decide +kernel)
theorem j3141 (r : Rules) (d : Data r) : r.good 7969 8335 521 614 548 :=
  r.join (g96_101_14_15 r d) (g101_111_13_14 r d) 7969 8335 (by decide +kernel)
theorem j3142 (r : Rules) (d : Data r) : r.good 7716 8410 617 702 523 :=
  r.join (g111_116_12_13 r d) (g116_125_11_12 r d) 7716 8410 (by decide +kernel)
theorem j3143 (r : Rules) (d : Data r) : r.good 7969 8335 521 702 1071 :=
  r.join (j3141 r d) (j3142 r d) 7969 8335 (by decide +kernel)
theorem j3144 (r : Rules) (d : Data r) : r.good 7969 8297 461 702 1391 :=
  r.join (j3140 r d) (j3143 r d) 7969 8297 (by decide +kernel)
theorem j3145 (r : Rules) (d : Data r) : r.good 7999 8085 311 702 2244 :=
  r.join (j3139 r d) (j3144 r d) 7999 8085 (by decide +kernel)
theorem j3146 (r : Rules) (d : Data r) : r.good 8007 8045 127 702 2974 :=
  r.join (j3134 r d) (j3145 r d) 8007 8045 (by decide +kernel)
theorem j3147 (r : Rules) (d : Data r) : r.good 7893 8458 769 978 1171 :=
  r.join (g134_150_9_10 r d) (g150_164_8_9 r d) 7893 8458 (by decide +kernel)
theorem j3148 (r : Rules) (d : Data r) : r.good 7893 8458 709 978 1513 :=
  r.join (g125_134_10_11 r d) (j3147 r d) 7893 8458 (by decide +kernel)
theorem j3149 (r : Rules) (d : Data r) : r.good 7295 8825 1279 1622 2142 :=
  r.join (g205_231_5_6 r d) (g231_256_4_5 r d) 7295 8825 (by decide +kernel)
theorem j3150 (r : Rules) (d : Data r) : r.good 7662 8825 1129 1622 2878 :=
  r.join (g187_205_6_7 r d) (j3149 r d) 7662 8825 (by decide +kernel)
theorem j3151 (r : Rules) (d : Data r) : r.good 7861 8825 983 1622 3801 :=
  r.join (g164_187_7_8 r d) (j3150 r d) 7861 8825 (by decide +kernel)
theorem j3152 (r : Rules) (d : Data r) : r.good 7893 8458 709 1622 5314 :=
  r.join (j3148 r d) (j3151 r d) 7893 8458 (by decide +kernel)
theorem j3153 (r : Rules) (d : Data r) : r.good 8007 8045 127 1622 8288 :=
  r.join (j3146 r d) (j3152 r d) 8007 8045 (by decide +kernel)
theorem j3154 (r : Rules) (d : Data r) : r.good 7977 8134 1627 3674 11605 :=
  r.join (g256_384_3_4 r d) (g384_512_2_3 r d) 7977 8134 (by decide +kernel)
theorem j3155 (r : Rules) (d : Data r) : r.good 8007 8045 127 3674 19893 :=
  r.join (j3153 r d) (j3154 r d) 8007 8045 (by decide +kernel)
theorem j3156 (r : Rules) (d : Data r) : r.good 7993 11030 3677 7994 24636 :=
  r.join (g512_768_1_2 r d) (g768_1006_1_1 r d) 7993 11030 (by decide +kernel)
theorem j3157 (r : Rules) (d : Data r) : r.good 8007 8045 127 7994 44529 :=
  r.join (j3155 r d) (j3156 r d) 8007 8045 (by decide +kernel)
theorem block73 (r : Rules) (d : Data r) : r.cover 8008 8038 :=
  r.finish (j3157 r d) 8008 8038 43 (by decide +kernel)
theorem j3158 (r : Rules) (d : Data r) : r.good 8003 8082 137 152 57 :=
  r.join (g31_33_57_58 r d) (g33_35_53_54 r d) 8003 8082 (by decide +kernel)
theorem j3159 (r : Rules) (d : Data r) : r.good 8016 8149 157 168 87 :=
  r.join (g35_36_51_51 r d) (g36_38_48_49 r d) 8016 8149 (by decide +kernel)
theorem j3160 (r : Rules) (d : Data r) : r.good 8016 8082 137 168 144 :=
  r.join (j3158 r d) (j3159 r d) 8016 8082 (by decide +kernel)
theorem j3161 (r : Rules) (d : Data r) : r.good 7960 8076 191 200 91 :=
  r.join (g41_43_41_42 r d) (g43_45_40_40 r d) 7960 8076 (by decide +kernel)
theorem j3162 (r : Rules) (d : Data r) : r.good 7964 8076 179 200 120 :=
  r.join (g39_41_44_45 r d) (j3161 r d) 7964 8076 (by decide +kernel)
theorem j3163 (r : Rules) (d : Data r) : r.good 7964 8076 173 200 120 :=
  r.join (g38_39_46_46 r d) (j3162 r d) 7964 8076 (by decide +kernel)
theorem j3164 (r : Rules) (d : Data r) : r.good 8016 8076 137 200 264 :=
  r.join (j3160 r d) (j3163 r d) 8016 8076 (by decide +kernel)
theorem j3165 (r : Rules) (d : Data r) : r.good 8018 8228 211 228 61 :=
  r.join (g45_46_38_38 r d) (g46_48_35_36 r d) 8018 8228 (by decide +kernel)
theorem j3166 (r : Rules) (d : Data r) : r.good 7967 8125 229 258 125 :=
  r.join (j3127 r d) (g52_54_31_32 r d) 7967 8125 (by decide +kernel)
theorem j3167 (r : Rules) (d : Data r) : r.good 7982 8148 281 308 97 :=
  r.join (g58_60_28_28 r d) (g60_62_26_27 r d) 7982 8148 (by decide +kernel)
theorem j3168 (r : Rules) (d : Data r) : r.good 8033 8148 263 308 226 :=
  r.join (g54_58_29_30 r d) (j3167 r d) 8033 8148 (by decide +kernel)
theorem j3169 (r : Rules) (d : Data r) : r.good 8033 8125 229 308 351 :=
  r.join (j3166 r d) (j3168 r d) 8033 8125 (by decide +kernel)
theorem j3170 (r : Rules) (d : Data r) : r.good 8033 8125 211 308 412 :=
  r.join (j3165 r d) (j3169 r d) 8033 8125 (by decide +kernel)
theorem j3171 (r : Rules) (d : Data r) : r.good 8033 8076 137 308 676 :=
  r.join (j3164 r d) (j3170 r d) 8033 8076 (by decide +kernel)
theorem j3172 (r : Rules) (d : Data r) : r.good 8033 8076 127 308 731 :=
  r.join (j3117 r d) (j3171 r d) 8033 8076 (by decide +kernel)
theorem j3173 (r : Rules) (d : Data r) : r.good 8027 8085 311 350 233 :=
  r.join (g62_66_24_25 r d) (g66_69_23_23 r d) 8027 8085 (by decide +kernel)
theorem j3174 (r : Rules) (d : Data r) : r.good 8020 8118 353 402 307 :=
  r.join (g69_72_21_22 r d) (g72_78_20_21 r d) 8020 8118 (by decide +kernel)
theorem j3175 (r : Rules) (d : Data r) : r.good 8020 8118 353 440 516 :=
  r.join (j3174 r d) (g78_84_18_19 r d) 8020 8118 (by decide +kernel)
theorem j3176 (r : Rules) (d : Data r) : r.good 8027 8085 311 440 749 :=
  r.join (j3173 r d) (j3175 r d) 8027 8085 (by decide +kernel)
theorem j3177 (r : Rules) (d : Data r) : r.good 7939 8142 443 510 426 :=
  r.join (g84_90_17_18 r d) (g90_96_15_16 r d) 7939 8142 (by decide +kernel)
theorem j3178 (r : Rules) (d : Data r) : r.good 7969 8142 443 702 1497 :=
  r.join (j3177 r d) (j3143 r d) 7969 8142 (by decide +kernel)
theorem j3179 (r : Rules) (d : Data r) : r.good 8027 8085 311 702 2246 :=
  r.join (j3176 r d) (j3178 r d) 8027 8085 (by decide +kernel)
theorem j3180 (r : Rules) (d : Data r) : r.good 8033 8076 127 702 2977 :=
  r.join (j3172 r d) (j3179 r d) 8033 8076 (by decide +kernel)
theorem j3181 (r : Rules) (d : Data r) : r.good 8033 8076 127 1622 8291 :=
  r.join (j3180 r d) (j3152 r d) 8033 8076 (by decide +kernel)
theorem j3182 (r : Rules) (d : Data r) : r.good 8033 8076 127 3674 19896 :=
  r.join (j3181 r d) (j3154 r d) 8033 8076 (by decide +kernel)
theorem j3183 (r : Rules) (d : Data r) : r.good 8039 11030 3677 8040 24843 :=
  r.join (g512_768_1_2 r d) (g768_1010_1_1 r d) 8039 11030 (by decide +kernel)
theorem j3184 (r : Rules) (d : Data r) : r.good 8039 8076 127 8040 44739 :=
  r.join (j3182 r d) (j3183 r d) 8039 8076 (by decide +kernel)
theorem block74 (r : Rules) (d : Data r) : r.cover 8039 8068 :=
  r.finish (j3184 r d) 8039 8068 43 (by decide +kernel)
theorem j3185 (r : Rules) (d : Data r) : r.good 8062 8194 137 152 85 :=
  r.join (g31_33_58_59 r d) (g33_35_53_54 r d) 8062 8194 (by decide +kernel)
theorem j3186 (r : Rules) (d : Data r) : r.good 7987 8163 157 174 87 :=
  r.join (g35_37_49_51 r d) (g37_39_46_48 r d) 7987 8163 (by decide +kernel)
theorem j3187 (r : Rules) (d : Data r) : r.good 7987 8163 157 182 116 :=
  r.join (j3186 r d) (g39_41_44_45 r d) 7987 8163 (by decide +kernel)
theorem j3188 (r : Rules) (d : Data r) : r.good 8062 8163 137 182 201 :=
  r.join (j3185 r d) (j3187 r d) 8062 8163 (by decide +kernel)
theorem j3189 (r : Rules) (d : Data r) : r.good 8032 8154 211 252 61 :=
  r.join (g45_49_35_38 r d) (g49_53_32_34 r d) 8032 8154 (by decide +kernel)
theorem j3190 (r : Rules) (d : Data r) : r.good 7924 8203 257 314 325 :=
  r.join (g53_60_28_31 r d) (g60_64_25_27 r d) 7924 8203 (by decide +kernel)
theorem j3191 (r : Rules) (d : Data r) : r.good 8032 8154 211 314 386 :=
  r.join (j3189 r d) (j3190 r d) 8032 8154 (by decide +kernel)
theorem j3192 (r : Rules) (d : Data r) : r.good 8032 8154 191 314 477 :=
  r.join (g41_45_40_42 r d) (j3191 r d) 8032 8154 (by decide +kernel)
theorem j3193 (r : Rules) (d : Data r) : r.good 8062 8154 137 314 678 :=
  r.join (j3188 r d) (j3192 r d) 8062 8154 (by decide +kernel)
theorem j3194 (r : Rules) (d : Data r) : r.good 8062 8127 127 314 734 :=
  r.join (g29_31_61_63 r d) (j3193 r d) 8062 8127 (by decide +kernel)
theorem j3195 (r : Rules) (d : Data r) : r.good 7780 8241 317 390 406 :=
  r.join (g64_70_22_25 r d) (g70_76_20_22 r d) 7780 8241 (by decide +kernel)
theorem j3196 (r : Rules) (d : Data r) : r.good 7837 8241 317 462 825 :=
  r.join (j3195 r d) (g76_88_17_20 r d) 7837 8241 (by decide +kernel)
theorem j3197 (r : Rules) (d : Data r) : r.good 7908 8204 463 660 1133 :=
  r.join (g88_99_14_17 r d) (g99_119_12_14 r d) 7908 8204 (by decide +kernel)
theorem j3198 (r : Rules) (d : Data r) : r.good 7908 8204 317 660 1958 :=
  r.join (j3196 r d) (j3197 r d) 7908 8204 (by decide +kernel)
theorem j3199 (r : Rules) (d : Data r) : r.good 8062 8127 127 660 2692 :=
  r.join (j3194 r d) (j3198 r d) 8062 8127 (by decide +kernel)
theorem j3200 (r : Rules) (d : Data r) : r.good 7976 8592 661 998 1821 :=
  r.join (g119_137_10_12 r d) (g137_167_8_10 r d) 7976 8592 (by decide +kernel)
theorem j3201 (r : Rules) (d : Data r) : r.good 7818 9080 1009 1622 3683 :=
  r.join (g167_212_6_8 r d) (g212_256_4_6 r d) 7818 9080 (by decide +kernel)
theorem j3202 (r : Rules) (d : Data r) : r.good 7976 8592 661 1622 5504 :=
  r.join (j3200 r d) (j3201 r d) 7976 8592 (by decide +kernel)
theorem j3203 (r : Rules) (d : Data r) : r.good 8062 8127 127 1622 8196 :=
  r.join (j3199 r d) (j3202 r d) 8062 8127 (by decide +kernel)
theorem j3204 (r : Rules) (d : Data r) : r.good 8062 8127 127 3674 19802 :=
  r.join (j3203 r d) (g256_512_2_4 r d) 8062 8127 (by decide +kernel)
theorem j3205 (r : Rules) (d : Data r) : r.good 8069 11030 3677 8070 24999 :=
  r.join (g512_768_1_2 r d) (g768_1013_1_1 r d) 8069 11030 (by decide +kernel)
theorem j3206 (r : Rules) (d : Data r) : r.good 8069 8127 127 8070 44801 :=
  r.join (j3204 r d) (j3205 r d) 8069 8127 (by decide +kernel)
theorem block75 (r : Rules) (d : Data r) : r.cover 8069 8099 :=
  r.finish (j3206 r d) 8069 8099 43 (by decide +kernel)
theorem j3207 (r : Rules) (d : Data r) : r.good 8001 8252 127 132 55 :=
  r.join (g29_30_63_64 r d) (g30_31_61_62 r d) 8001 8252 (by decide +kernel)
theorem j3208 (r : Rules) (d : Data r) : r.good 8062 8149 137 168 172 :=
  r.join (j3185 r d) (j3159 r d) 8062 8149 (by decide +kernel)
theorem j3209 (r : Rules) (d : Data r) : r.good 7964 8144 181 194 30 :=
  r.join (g40_41_44_44 r d) (g41_43_41_42 r d) 7964 8144 (by decide +kernel)
theorem j3210 (r : Rules) (d : Data r) : r.good 7964 8144 181 200 91 :=
  r.join (j3209 r d) (g43_45_40_41 r d) 7964 8144 (by decide +kernel)
theorem j3211 (r : Rules) (d : Data r) : r.good 8055 8130 173 200 120 :=
  r.join (g38_40_45_46 r d) (j3210 r d) 8055 8130 (by decide +kernel)
theorem j3212 (r : Rules) (d : Data r) : r.good 8062 8130 137 200 292 :=
  r.join (j3208 r d) (j3211 r d) 8062 8130 (by decide +kernel)
theorem j3213 (r : Rules) (d : Data r) : r.good 7953 8243 229 242 62 :=
  r.join (g48_50_34_35 r d) (g50_52_33_34 r d) 7953 8243 (by decide +kernel)
theorem j3214 (r : Rules) (d : Data r) : r.good 7967 8243 229 258 125 :=
  r.join (j3213 r d) (g52_54_31_32 r d) 7967 8243 (by decide +kernel)
theorem j3215 (r : Rules) (d : Data r) : r.good 8033 8148 263 284 194 :=
  r.join (g54_58_29_30 r d) (g58_60_28_28 r d) 8033 8148 (by decide +kernel)
theorem j3216 (r : Rules) (d : Data r) : r.good 7982 8203 293 314 98 :=
  r.join (g60_62_26_27 r d) (g62_64_25_26 r d) 7982 8203 (by decide +kernel)
theorem j3217 (r : Rules) (d : Data r) : r.good 8033 8148 263 314 292 :=
  r.join (j3215 r d) (j3216 r d) 8033 8148 (by decide +kernel)
theorem j3218 (r : Rules) (d : Data r) : r.good 8033 8148 229 314 417 :=
  r.join (j3214 r d) (j3217 r d) 8033 8148 (by decide +kernel)
theorem j3219 (r : Rules) (d : Data r) : r.good 8033 8148 211 314 478 :=
  r.join (j3165 r d) (j3218 r d) 8033 8148 (by decide +kernel)
theorem j3220 (r : Rules) (d : Data r) : r.good 8062 8130 137 314 770 :=
  r.join (j3212 r d) (j3219 r d) 8062 8130 (by decide +kernel)
theorem j3221 (r : Rules) (d : Data r) : r.good 8062 8130 127 314 825 :=
  r.join (j3207 r d) (j3220 r d) 8062 8130 (by decide +kernel)
theorem j3222 (r : Rules) (d : Data r) : r.good 8088 8241 317 354 201 :=
  r.join (g64_67_24_25 r d) (g67_70_22_23 r d) 8088 8241 (by decide +kernel)
theorem j3223 (r : Rules) (d : Data r) : r.good 7780 8336 379 410 206 :=
  r.join (g73_76_20_21 r d) (g76_79_19_20 r d) 7780 8336 (by decide +kernel)
theorem j3224 (r : Rules) (d : Data r) : r.good 7833 8256 359 410 308 :=
  r.join (g70_73_21_22 r d) (j3223 r d) 7833 8256 (by decide +kernel)
theorem j3225 (r : Rules) (d : Data r) : r.good 8088 8241 317 410 509 :=
  r.join (j3222 r d) (j3224 r d) 8088 8241 (by decide +kernel)
theorem j3226 (r : Rules) (d : Data r) : r.good 7984 8333 449 500 318 :=
  r.join (g85_88_17_18 r d) (g88_94_16_17 r d) 7984 8333 (by decide +kernel)
theorem j3227 (r : Rules) (d : Data r) : r.good 7984 8333 419 500 528 :=
  r.join (g79_85_18_19 r d) (j3226 r d) 7984 8333 (by decide +kernel)
theorem j3228 (r : Rules) (d : Data r) : r.good 8088 8241 317 500 1037 :=
  r.join (j3225 r d) (j3227 r d) 8088 8241 (by decide +kernel)
theorem j3229 (r : Rules) (d : Data r) : r.good 7882 8367 503 564 288 :=
  r.join (g94_97_15_16 r d) (g97_102_14_15 r d) 7882 8367 (by decide +kernel)
theorem j3230 (r : Rules) (d : Data r) : r.good 8076 8665 619 710 524 :=
  r.join (g112_121_12_13 r d) (g121_126_11_12 r d) 8076 8665 (by decide +kernel)
theorem j3231 (r : Rules) (d : Data r) : r.good 8076 8534 569 710 892 :=
  r.join (g102_112_13_14 r d) (j3230 r d) 8076 8534 (by decide +kernel)
theorem j3232 (r : Rules) (d : Data r) : r.good 8076 8367 503 710 1180 :=
  r.join (j3229 r d) (j3231 r d) 8076 8367 (by decide +kernel)
theorem j3233 (r : Rules) (d : Data r) : r.good 8088 8241 317 710 2217 :=
  r.join (j3228 r d) (j3232 r d) 8088 8241 (by decide +kernel)
theorem j3234 (r : Rules) (d : Data r) : r.good 8088 8130 127 710 3042 :=
  r.join (j3221 r d) (j3233 r d) 8088 8130 (by decide +kernel)
theorem j3235 (r : Rules) (d : Data r) : r.good 7929 8502 773 984 1172 :=
  r.join (g135_151_9_10 r d) (g151_165_8_9 r d) 7929 8502 (by decide +kernel)
theorem j3236 (r : Rules) (d : Data r) : r.good 7929 8502 719 984 1515 :=
  r.join (g126_135_10_11 r d) (j3235 r d) 7929 8502 (by decide +kernel)
theorem j3237 (r : Rules) (d : Data r) : r.good 7662 8825 1151 1622 2838 :=
  r.join (g188_205_6_7 r d) (j3149 r d) 7662 8825 (by decide +kernel)
theorem j3238 (r : Rules) (d : Data r) : r.good 7903 8825 991 1622 3762 :=
  r.join (g165_188_7_8 r d) (j3237 r d) 7903 8825 (by decide +kernel)
theorem j3239 (r : Rules) (d : Data r) : r.good 7929 8502 719 1622 5277 :=
  r.join (j3236 r d) (j3238 r d) 7929 8502 (by decide +kernel)
theorem j3240 (r : Rules) (d : Data r) : r.good 8088 8130 127 1622 8319 :=
  r.join (j3234 r d) (j3239 r d) 8088 8130 (by decide +kernel)
theorem j3241 (r : Rules) (d : Data r) : r.good 8088 8130 127 3674 19924 :=
  r.join (j3240 r d) (j3154 r d) 8088 8130 (by decide +kernel)
theorem j3242 (r : Rules) (d : Data r) : r.good 8093 11030 3677 8094 25207 :=
  r.join (g512_768_1_2 r d) (g768_1017_1_1 r d) 8093 11030 (by decide +kernel)
theorem j3243 (r : Rules) (d : Data r) : r.good 8093 8130 127 8094 45131 :=
  r.join (j3241 r d) (j3242 r d) 8093 8130 (by decide +kernel)
theorem block76 (r : Rules) (d : Data r) : r.cover 8100 8129 :=
  r.finish (j3243 r d) 8100 8129 43 (by decide +kernel)
theorem j3244 (r : Rules) (d : Data r) : r.good 8128 8252 127 132 55 :=
  r.join (g29_30_64_64 r d) (g30_31_62_62 r d) 8128 8252 (by decide +kernel)
theorem j3245 (r : Rules) (d : Data r) : r.good 8007 8312 157 164 58 :=
  r.join (g35_36_51_52 r d) (g36_37_49_50 r d) 8007 8312 (by decide +kernel)
theorem j3246 (r : Rules) (d : Data r) : r.good 8062 8194 137 164 143 :=
  r.join (j3185 r d) (j3245 r d) 8062 8194 (by decide +kernel)
theorem j3247 (r : Rules) (d : Data r) : r.good 8016 8303 167 174 29 :=
  r.join (g37_38_48_49 r d) (g38_39_46_47 r d) 8016 8303 (by decide +kernel)
theorem j3248 (r : Rules) (d : Data r) : r.good 8106 8212 191 200 91 :=
  r.join (g41_43_42_42 r d) (g43_45_40_41 r d) 8106 8212 (by decide +kernel)
theorem j3249 (r : Rules) (d : Data r) : r.good 8106 8212 179 200 120 :=
  r.join (g39_41_44_45 r d) (j3248 r d) 8106 8212 (by decide +kernel)
theorem j3250 (r : Rules) (d : Data r) : r.good 8106 8212 167 200 149 :=
  r.join (j3247 r d) (j3249 r d) 8106 8212 (by decide +kernel)
theorem j3251 (r : Rules) (d : Data r) : r.good 8106 8194 137 200 292 :=
  r.join (j3246 r d) (j3250 r d) 8106 8194 (by decide +kernel)
theorem j3252 (r : Rules) (d : Data r) : r.good 8070 8282 251 270 127 :=
  r.join (g52_54_31_32 r d) (g54_56_30_31 r d) 8070 8282 (by decide +kernel)
theorem j3253 (r : Rules) (d : Data r) : r.good 8070 8243 229 270 189 :=
  r.join (j3213 r d) (j3252 r d) 8070 8243 (by decide +kernel)
theorem j3254 (r : Rules) (d : Data r) : r.good 8033 8400 271 284 129 :=
  r.join (g56_58_29_30 r d) (g58_60_28_29 r d) 8033 8400 (by decide +kernel)
theorem j3255 (r : Rules) (d : Data r) : r.good 8033 8203 271 314 227 :=
  r.join (j3254 r d) (j3216 r d) 8033 8203 (by decide +kernel)
theorem j3256 (r : Rules) (d : Data r) : r.good 8070 8203 229 314 416 :=
  r.join (j3253 r d) (j3255 r d) 8070 8203 (by decide +kernel)
theorem j3257 (r : Rules) (d : Data r) : r.good 8070 8203 211 314 477 :=
  r.join (j3165 r d) (j3256 r d) 8070 8203 (by decide +kernel)
theorem j3258 (r : Rules) (d : Data r) : r.good 8106 8194 137 314 769 :=
  r.join (j3251 r d) (j3257 r d) 8106 8194 (by decide +kernel)
theorem j3259 (r : Rules) (d : Data r) : r.good 8128 8194 127 314 824 :=
  r.join (j3244 r d) (j3258 r d) 8128 8194 (by decide +kernel)
theorem j3260 (r : Rules) (d : Data r) : r.good 8119 8241 317 354 201 :=
  r.join (g64_67_24_25 r d) (g67_70_23_23 r d) 8119 8241 (by decide +kernel)
theorem j3261 (r : Rules) (d : Data r) : r.good 8119 8241 317 410 509 :=
  r.join (j3260 r d) (j3224 r d) 8119 8241 (by decide +kernel)
theorem j3262 (r : Rules) (d : Data r) : r.good 8119 8241 317 500 1037 :=
  r.join (j3261 r d) (j3227 r d) 8119 8241 (by decide +kernel)
theorem j3263 (r : Rules) (d : Data r) : r.good 8076 8534 569 674 704 :=
  r.join (g102_112_13_14 r d) (g112_121_12_13 r d) 8076 8534 (by decide +kernel)
theorem j3264 (r : Rules) (d : Data r) : r.good 8076 8367 503 674 992 :=
  r.join (j3229 r d) (j3263 r d) 8076 8367 (by decide +kernel)
theorem j3265 (r : Rules) (d : Data r) : r.good 8119 8241 317 674 2029 :=
  r.join (j3262 r d) (j3264 r d) 8119 8241 (by decide +kernel)
theorem j3266 (r : Rules) (d : Data r) : r.good 8128 8194 127 674 2853 :=
  r.join (j3259 r d) (j3265 r d) 8128 8194 (by decide +kernel)
theorem j3267 (r : Rules) (d : Data r) : r.good 7983 8898 743 888 889 :=
  r.join (g130_138_10_11 r d) (g138_153_9_10 r d) 7983 8898 (by decide +kernel)
theorem j3268 (r : Rules) (d : Data r) : r.good 8129 8800 677 888 1229 :=
  r.join (g121_130_11_12 r d) (j3267 r d) 8129 8800 (by decide +kernel)
theorem j3269 (r : Rules) (d : Data r) : r.good 8057 8972 907 1152 1439 :=
  r.join (g153_166_8_9 r d) (g166_189_7_8 r d) 8057 8972 (by decide +kernel)
theorem j3270 (r : Rules) (d : Data r) : r.good 8105 8980 1153 1622 2797 :=
  r.join (g189_206_6_7 r d) (g206_256_5_6 r d) 8105 8980 (by decide +kernel)
theorem j3271 (r : Rules) (d : Data r) : r.good 8105 8972 907 1622 4236 :=
  r.join (j3269 r d) (j3270 r d) 8105 8972 (by decide +kernel)
theorem j3272 (r : Rules) (d : Data r) : r.good 8129 8800 677 1622 5465 :=
  r.join (j3268 r d) (j3271 r d) 8129 8800 (by decide +kernel)
theorem j3273 (r : Rules) (d : Data r) : r.good 8129 8194 127 1622 8318 :=
  r.join (j3266 r d) (j3272 r d) 8129 8194 (by decide +kernel)
theorem j3274 (r : Rules) (d : Data r) : r.good 7516 9444 1627 2334 3853 :=
  r.join (g256_288_4_5 r d) (g288_344_3_4 r d) 7516 9444 (by decide +kernel)
theorem j3275 (r : Rules) (d : Data r) : r.good 7516 9355 1627 3674 11606 :=
  r.join (j3274 r d) (g344_512_2_3 r d) 7516 9355 (by decide +kernel)
theorem j3276 (r : Rules) (d : Data r) : r.good 8129 8194 127 3674 19924 :=
  r.join (j3273 r d) (j3275 r d) 8129 8194 (by decide +kernel)
theorem j3277 (r : Rules) (d : Data r) : r.good 8123 11030 3677 8124 25415 :=
  r.join (g512_768_1_2 r d) (g768_1021_1_1 r d) 8123 11030 (by decide +kernel)
theorem j3278 (r : Rules) (d : Data r) : r.good 8129 8194 127 8124 45339 :=
  r.join (j3276 r d) (j3277 r d) 8129 8194 (by decide +kernel)
theorem block77 (r : Rules) (d : Data r) : r.cover 8130 8190 :=
  r.finish (j3278 r d) 8130 8190 43 (by decide +kernel)
theorem j3279 (r : Rules) (d : Data r) : r.good 8122 8252 131 138 56 :=
  r.join (g30_31_62_62 r d) (g31_32_59_60 r d) 8122 8252 (by decide +kernel)
theorem j3280 (r : Rules) (d : Data r) : r.good 8128 8252 127 138 83 :=
  r.join (g29_30_64_64 r d) (j3279 r d) 8128 8252 (by decide +kernel)
theorem j3281 (r : Rules) (d : Data r) : r.good 8062 8339 139 150 28 :=
  r.join (g32_33_58_59 r d) (g33_34_54_55 r d) 8062 8339 (by decide +kernel)
theorem j3282 (r : Rules) (d : Data r) : r.good 8164 8304 151 158 57 :=
  r.join (g34_35_54_54 r d) (g35_36_52_52 r d) 8164 8304 (by decide +kernel)
theorem j3283 (r : Rules) (d : Data r) : r.good 8164 8304 139 158 85 :=
  r.join (j3281 r d) (j3282 r d) 8164 8304 (by decide +kernel)
theorem j3284 (r : Rules) (d : Data r) : r.good 8183 8312 163 168 58 :=
  r.join (g36_37_50_50 r d) (g37_38_49_49 r d) 8183 8312 (by decide +kernel)
theorem j3285 (r : Rules) (d : Data r) : r.good 8131 8303 173 180 29 :=
  r.join (g38_39_47_47 r d) (g39_40_45_46 r d) 8131 8303 (by decide +kernel)
theorem j3286 (r : Rules) (d : Data r) : r.good 8183 8303 163 180 87 :=
  r.join (j3284 r d) (j3285 r d) 8183 8303 (by decide +kernel)
theorem j3287 (r : Rules) (d : Data r) : r.good 8183 8303 139 180 172 :=
  r.join (j3283 r d) (j3286 r d) 8183 8303 (by decide +kernel)
theorem j3288 (r : Rules) (d : Data r) : r.good 8145 8325 181 192 29 :=
  r.join (g40_41_45_45 r d) (g41_42_42_43 r d) 8145 8325 (by decide +kernel)
theorem j3289 (r : Rules) (d : Data r) : r.good 8145 8298 181 194 59 :=
  r.join (j3288 r d) (g42_43_42_42 r d) 8145 8298 (by decide +kernel)
theorem j3290 (r : Rules) (d : Data r) : r.good 8172 8250 211 228 61 :=
  r.join (g45_46_38_39 r d) (g46_48_36_36 r d) 8172 8250 (by decide +kernel)
theorem j3291 (r : Rules) (d : Data r) : r.good 8172 8250 197 228 122 :=
  r.join (g43_45_41_41 r d) (j3290 r d) 8172 8250 (by decide +kernel)
theorem j3292 (r : Rules) (d : Data r) : r.good 8172 8250 181 228 181 :=
  r.join (j3289 r d) (j3291 r d) 8172 8250 (by decide +kernel)
theorem j3293 (r : Rules) (d : Data r) : r.good 8183 8250 139 228 353 :=
  r.join (j3287 r d) (j3292 r d) 8183 8250 (by decide +kernel)
theorem j3294 (r : Rules) (d : Data r) : r.good 8155 8387 229 234 0 :=
  r.join (g48_49_35_36 r d) (g49_50_35_35 r d) 8155 8387 (by decide +kernel)
theorem j3295 (r : Rules) (d : Data r) : r.good 8126 8364 239 242 62 :=
  r.join (g50_51_34_34 r d) (g51_52_33_34 r d) 8126 8364 (by decide +kernel)
theorem j3296 (r : Rules) (d : Data r) : r.good 8155 8364 229 242 62 :=
  r.join (j3294 r d) (j3295 r d) 8155 8364 (by decide +kernel)
theorem j3297 (r : Rules) (d : Data r) : r.good 8032 8282 251 258 63 :=
  r.join (g52_53_32_32 r d) (g53_54_31_32 r d) 8032 8282 (by decide +kernel)
theorem j3298 (r : Rules) (d : Data r) : r.good 8153 8282 251 264 95 :=
  r.join (j3297 r d) (g54_55_31_31 r d) 8153 8282 (by decide +kernel)
theorem j3299 (r : Rules) (d : Data r) : r.good 8155 8282 229 264 157 :=
  r.join (j3296 r d) (j3298 r d) 8155 8282 (by decide +kernel)
theorem j3300 (r : Rules) (d : Data r) : r.good 8149 8309 277 284 96 :=
  r.join (g57_59_29_29 r d) (g59_60_28_29 r d) 8149 8309 (by decide +kernel)
theorem j3301 (r : Rules) (d : Data r) : r.good 8149 8309 269 284 160 :=
  r.join (g55_57_30_30 r d) (j3300 r d) 8149 8309 (by decide +kernel)
theorem j3302 (r : Rules) (d : Data r) : r.good 8138 8288 307 314 66 :=
  r.join (g61_63_26_26 r d) (g63_64_26_26 r d) 8138 8288 (by decide +kernel)
theorem j3303 (r : Rules) (d : Data r) : r.good 8138 8288 293 314 98 :=
  r.join (g60_61_27_28 r d) (j3302 r d) 8138 8288 (by decide +kernel)
theorem j3304 (r : Rules) (d : Data r) : r.good 8149 8288 269 314 258 :=
  r.join (j3301 r d) (j3303 r d) 8149 8288 (by decide +kernel)
theorem j3305 (r : Rules) (d : Data r) : r.good 8155 8282 229 314 415 :=
  r.join (j3299 r d) (j3304 r d) 8155 8282 (by decide +kernel)
theorem j3306 (r : Rules) (d : Data r) : r.good 8183 8250 139 314 768 :=
  r.join (j3293 r d) (j3305 r d) 8183 8250 (by decide +kernel)
theorem j3307 (r : Rules) (d : Data r) : r.good 8183 8250 127 314 851 :=
  r.join (j3280 r d) (j3306 r d) 8183 8250 (by decide +kernel)
theorem j3308 (r : Rules) (d : Data r) : r.good 8088 8274 317 338 100 :=
  r.join (g64_65_25_26 r d) (g65_67_24_24 r d) 8088 8274 (by decide +kernel)
theorem j3309 (r : Rules) (d : Data r) : r.good 8119 8256 347 368 169 :=
  r.join (g67_70_23_23 r d) (g70_72_22_22 r d) 8119 8256 (by decide +kernel)
theorem j3310 (r : Rules) (d : Data r) : r.good 8119 8256 317 368 269 :=
  r.join (j3308 r d) (j3309 r d) 8119 8256 (by decide +kernel)
theorem j3311 (r : Rules) (d : Data r) : r.good 8169 8337 373 390 137 :=
  r.join (g72_73_21_22 r d) (g73_76_21_21 r d) 8169 8337 (by decide +kernel)
theorem j3312 (r : Rules) (d : Data r) : r.good 8180 8336 373 410 240 :=
  r.join (j3311 r d) (g76_79_20_20 r d) 8180 8336 (by decide +kernel)
theorem j3313 (r : Rules) (d : Data r) : r.good 8180 8256 317 410 509 :=
  r.join (j3310 r d) (j3312 r d) 8180 8256 (by decide +kernel)
theorem j3314 (r : Rules) (d : Data r) : r.good 8189 8379 419 434 139 :=
  r.join (g79_82_19_19 r d) (g82_83_18_19 r d) 8189 8379 (by decide +kernel)
theorem j3315 (r : Rules) (d : Data r) : r.good 8082 8340 439 458 140 :=
  r.join (g83_86_18_18 r d) (g86_87_17_18 r d) 8082 8340 (by decide +kernel)
theorem j3316 (r : Rules) (d : Data r) : r.good 8189 8340 419 458 279 :=
  r.join (j3314 r d) (j3315 r d) 8189 8340 (by decide +kernel)
theorem j3317 (r : Rules) (d : Data r) : r.good 8143 8297 461 480 141 :=
  r.join (g87_90_17_17 r d) (g90_91_17_17 r d) 8143 8297 (by decide +kernel)
theorem j3318 (r : Rules) (d : Data r) : r.good 8144 8278 487 510 178 :=
  r.join (g91_94_16_16 r d) (g94_96_16_16 r d) 8144 8278 (by decide +kernel)
theorem j3319 (r : Rules) (d : Data r) : r.good 8144 8278 461 510 319 :=
  r.join (j3317 r d) (j3318 r d) 8144 8278 (by decide +kernel)
theorem j3320 (r : Rules) (d : Data r) : r.good 8189 8278 419 510 598 :=
  r.join (j3316 r d) (j3319 r d) 8189 8278 (by decide +kernel)
theorem j3321 (r : Rules) (d : Data r) : r.good 8189 8256 317 510 1107 :=
  r.join (j3313 r d) (j3320 r d) 8189 8256 (by decide +kernel)
theorem j3322 (r : Rules) (d : Data r) : r.good 8115 8335 521 548 144 :=
  r.join (g96_99_15_15 r d) (g99_100_14_15 r d) 8115 8335 (by decide +kernel)
theorem j3323 (r : Rules) (d : Data r) : r.good 7969 8301 587 614 220 :=
  r.join (g105_106_13_14 r d) (g106_111_13_13 r d) 7969 8301 (by decide +kernel)
theorem j3324 (r : Rules) (d : Data r) : r.good 8078 8301 557 614 402 :=
  r.join (g100_105_14_14 r d) (j3323 r d) 8078 8301 (by decide +kernel)
theorem j3325 (r : Rules) (d : Data r) : r.good 8115 8301 521 614 546 :=
  r.join (j3322 r d) (j3324 r d) 8115 8301 (by decide +kernel)
theorem j3326 (r : Rules) (d : Data r) : r.good 7908 8332 631 660 223 :=
  r.join (g113_114_12_13 r d) (g114_119_12_12 r d) 7908 8332 (by decide +kernel)
theorem j3327 (r : Rules) (d : Data r) : r.good 8047 8332 617 660 297 :=
  r.join (g111_113_13_13 r d) (j3326 r d) 8047 8332 (by decide +kernel)
theorem j3328 (r : Rules) (d : Data r) : r.good 7997 8291 683 728 226 :=
  r.join (g122_123_11_12 r d) (g123_128_11_11 r d) 7997 8291 (by decide +kernel)
theorem j3329 (r : Rules) (d : Data r) : r.good 8124 8291 661 728 338 :=
  r.join (g119_122_12_12 r d) (j3328 r d) 8124 8291 (by decide +kernel)
theorem j3330 (r : Rules) (d : Data r) : r.good 8124 8291 617 728 635 :=
  r.join (j3327 r d) (j3329 r d) 8124 8291 (by decide +kernel)
theorem j3331 (r : Rules) (d : Data r) : r.good 8124 8291 521 728 1181 :=
  r.join (j3325 r d) (j3330 r d) 8124 8291 (by decide +kernel)
theorem j3332 (r : Rules) (d : Data r) : r.good 8189 8256 317 728 2288 :=
  r.join (j3321 r d) (j3331 r d) 8189 8256 (by decide +kernel)
theorem j3333 (r : Rules) (d : Data r) : r.good 8189 8250 127 728 3139 :=
  r.join (j3307 r d) (j3332 r d) 8189 8250 (by decide +kernel)
theorem j3334 (r : Rules) (d : Data r) : r.good 8173 8795 733 744 114 :=
  r.join (g128_130_11_11 r d) (g130_131_11_11 r d) 8173 8795 (by decide +kernel)
theorem j3335 (r : Rules) (d : Data r) : r.good 8110 8260 751 812 345 :=
  r.join (g131_139_10_10 r d) (g139_140_10_10 r d) 8110 8260 (by decide +kernel)
theorem j3336 (r : Rules) (d : Data r) : r.good 7407 9030 821 824 76 :=
  r.join (g140_141_9_10 r d) (g141_142_9_10 r d) 7407 9030 (by decide +kernel)
theorem j3337 (r : Rules) (d : Data r) : r.good 8110 8260 751 824 421 :=
  r.join (j3335 r d) (j3336 r d) 8110 8260 (by decide +kernel)
theorem j3338 (r : Rules) (d : Data r) : r.good 8173 8260 733 824 535 :=
  r.join (j3334 r d) (j3337 r d) 8173 8260 (by decide +kernel)
theorem j3339 (r : Rules) (d : Data r) : r.good 8163 8809 881 912 195 :=
  r.join (g150_154_9_9 r d) (g154_155_8_9 r d) 8163 8809 (by decide +kernel)
theorem j3340 (r : Rules) (d : Data r) : r.good 8163 8269 827 912 506 :=
  r.join (g142_150_9_9 r d) (j3339 r d) 8163 8269 (by decide +kernel)
theorem j3341 (r : Rules) (d : Data r) : r.good 8173 8260 733 912 1041 :=
  r.join (j3338 r d) (j3340 r d) 8173 8260 (by decide +kernel)
theorem j3342 (r : Rules) (d : Data r) : r.good 8168 9116 1013 1032 159 :=
  r.join (g168_171_8_8 r d) (g171_172_7_8 r d) 8168 9116 (by decide +kernel)
theorem j3343 (r : Rules) (d : Data r) : r.good 8168 8270 919 1032 674 :=
  r.join (g155_168_8_8 r d) (j3342 r d) 8168 8270 (by decide +kernel)
theorem j3344 (r : Rules) (d : Data r) : r.good 7903 8263 1033 1130 644 :=
  r.join (g172_183_7_7 r d) (g183_188_7_7 r d) 7903 8263 (by decide +kernel)
theorem j3345 (r : Rules) (d : Data r) : r.good 8141 9207 1151 1172 162 :=
  r.join (g188_191_7_7 r d) (g191_192_6_7 r d) 8141 9207 (by decide +kernel)
theorem j3346 (r : Rules) (d : Data r) : r.good 8141 8263 1033 1172 806 :=
  r.join (j3344 r d) (j3345 r d) 8141 8263 (by decide +kernel)
theorem j3347 (r : Rules) (d : Data r) : r.good 8168 8263 919 1172 1480 :=
  r.join (j3343 r d) (j3346 r d) 8168 8263 (by decide +kernel)
theorem j3348 (r : Rules) (d : Data r) : r.good 8173 8260 733 1172 2521 :=
  r.join (j3341 r d) (j3347 r d) 8173 8260 (by decide +kernel)
theorem j3349 (r : Rules) (d : Data r) : r.good 6865 9568 1367 1374 82 :=
  r.join (g217_218_5_6 r d) (g218_219_5_6 r d) 6865 9568 (by decide +kernel)
theorem j3350 (r : Rules) (d : Data r) : r.good 8166 9246 1321 1374 206 :=
  r.join (g214_217_6_6 r d) (j3349 r d) 8166 9246 (by decide +kernel)
theorem j3351 (r : Rules) (d : Data r) : r.good 8166 9036 1291 1374 454 :=
  r.join (g208_214_6_6 r d) (j3350 r d) 8166 9036 (by decide +kernel)
theorem j3352 (r : Rules) (d : Data r) : r.good 8166 8266 1181 1374 1111 :=
  r.join (g192_208_6_6 r d) (j3351 r d) 8166 8266 (by decide +kernel)
theorem j3353 (r : Rules) (d : Data r) : r.good 8166 8266 1181 1622 2673 :=
  r.join (j3352 r d) (g219_256_5_5 r d) 8166 8266 (by decide +kernel)
theorem j3354 (r : Rules) (d : Data r) : r.good 8173 8260 733 1622 5194 :=
  r.join (j3348 r d) (j3353 r d) 8173 8260 (by decide +kernel)
theorem j3355 (r : Rules) (d : Data r) : r.good 8189 8250 127 1622 8333 :=
  r.join (j3333 r d) (j3354 r d) 8189 8250 (by decide +kernel)
theorem j3356 (r : Rules) (d : Data r) : r.good 8044 8284 1657 2012 1993 :=
  r.join (g258_290_4_4 r d) (g290_304_4_4 r d) 8044 8284 (by decide +kernel)
theorem j3357 (r : Rules) (d : Data r) : r.good 8156 10084 2017 2054 219 :=
  r.join (g304_308_4_4 r d) (g308_309_3_4 r d) 8156 10084 (by decide +kernel)
theorem j3358 (r : Rules) (d : Data r) : r.good 8156 8284 1657 2054 2212 :=
  r.join (j3356 r d) (j3357 r d) 8156 8284 (by decide +kernel)
theorem j3359 (r : Rules) (d : Data r) : r.good 8185 8284 1627 2054 2297 :=
  r.join (g256_258_5_5 r d) (j3358 r d) 8185 8284 (by decide +kernel)
theorem j3360 (r : Rules) (d : Data r) : r.good 7851 8251 2063 2618 3130 :=
  r.join (g309_360_3_3 r d) (g360_379_3_3 r d) 7851 8251 (by decide +kernel)
theorem j3361 (r : Rules) (d : Data r) : r.good 8185 8251 1627 2618 5427 :=
  r.join (j3359 r d) (j3360 r d) 8185 8251 (by decide +kernel)
theorem j3362 (r : Rules) (d : Data r) : r.good 8187 10915 2729 2732 90 :=
  r.join (g396_397_3_3 r d) (g397_398_2_3 r d) 8187 10915 (by decide +kernel)
theorem j3363 (r : Rules) (d : Data r) : r.good 8187 10483 2621 2732 864 :=
  r.join (g379_396_3_3 r d) (j3362 r d) 8187 10483 (by decide +kernel)
theorem j3364 (r : Rules) (d : Data r) : r.good 5498 10963 2741 2750 90 :=
  r.join (g398_399_2_3 r d) (g399_400_2_3 r d) 5498 10963 (by decide +kernel)
theorem j3365 (r : Rules) (d : Data r) : r.good 7346 8258 2741 3674 5309 :=
  r.join (j3364 r d) (g400_512_2_2 r d) 7346 8258 (by decide +kernel)
theorem j3366 (r : Rules) (d : Data r) : r.good 8187 8258 2621 3674 6173 :=
  r.join (j3363 r d) (j3365 r d) 8187 8258 (by decide +kernel)
theorem j3367 (r : Rules) (d : Data r) : r.good 8187 8251 1627 3674 11600 :=
  r.join (j3361 r d) (j3366 r d) 8187 8251 (by decide +kernel)
theorem j3368 (r : Rules) (d : Data r) : r.good 8189 8250 127 3674 19933 :=
  r.join (j3355 r d) (j3367 r d) 8189 8250 (by decide +kernel)
theorem j3369 (r : Rules) (d : Data r) : r.good 8186 12170 4057 4094 238 :=
  r.join (g558_562_2_2 r d) (g562_563_2_2 r d) 8186 12170 (by decide +kernel)
theorem j3370 (r : Rules) (d : Data r) : r.good 4111 12296 4099 4112 96 :=
  r.join (g563_564_1_2 r d) (g564_565_1_2 r d) 4111 12296 (by decide +kernel)
theorem j3371 (r : Rules) (d : Data r) : r.good 8186 12170 4057 4112 334 :=
  r.join (j3369 r d) (j3370 r d) 8186 12170 (by decide +kernel)
theorem j3372 (r : Rules) (d : Data r) : r.good 8186 11792 3931 4112 1004 :=
  r.join (g544_558_2_2 r d) (j3371 r d) 8186 11792 (by decide +kernel)
theorem j3373 (r : Rules) (d : Data r) : r.good 8186 11030 3677 4112 2526 :=
  r.join (g512_544_2_2 r d) (j3372 r d) 8186 11030 (by decide +kernel)
theorem j3374 (r : Rules) (d : Data r) : r.good 8186 8253 3677 5852 12496 :=
  r.join (j3373 r d) (g565_768_1_1 r d) 8186 8253 (by decide +kernel)
theorem j3375 (r : Rules) (d : Data r) : r.good 8186 8253 3677 8168 25569 :=
  r.join (j3374 r d) (g768_1024_1_1 r d) 8186 8253 (by decide +kernel)
theorem j3376 (r : Rules) (d : Data r) : r.good 8189 8250 127 8168 45502 :=
  r.join (j3368 r d) (j3375 r d) 8189 8250 (by decide +kernel)
theorem j3377 (r : Rules) (d : Data r) : r.good 8191 8250 127 8192 45657 :=
  r.join (j3376 r d) (g1024_1027_1_1 r d) 8191 8250 (by decide +kernel)
theorem block78 (r : Rules) (d : Data r) : r.cover 8191 8250 :=
  r.finish (j3377 r d) 8191 8250 44 (by decide +kernel)
theorem j3378 (r : Rules) (d : Data r) : r.good 8220 8356 131 138 56 :=
  r.join (g30_31_62_63 r d) (g31_32_60_60 r d) 8220 8356 (by decide +kernel)
theorem j3379 (r : Rules) (d : Data r) : r.good 8201 8339 139 150 56 :=
  r.join (g32_33_59_59 r d) (g33_34_55_55 r d) 8201 8339 (by decide +kernel)
theorem j3380 (r : Rules) (d : Data r) : r.good 8164 8320 151 158 57 :=
  r.join (g34_35_54_55 r d) (g35_36_52_52 r d) 8164 8320 (by decide +kernel)
theorem j3381 (r : Rules) (d : Data r) : r.good 8201 8320 139 158 113 :=
  r.join (j3379 r d) (j3380 r d) 8201 8320 (by decide +kernel)
theorem j3382 (r : Rules) (d : Data r) : r.good 8234 8412 173 180 29 :=
  r.join (g38_39_47_48 r d) (g39_40_46_46 r d) 8234 8412 (by decide +kernel)
theorem j3383 (r : Rules) (d : Data r) : r.good 8234 8312 163 180 87 :=
  r.join (j3284 r d) (j3382 r d) 8234 8312 (by decide +kernel)
theorem j3384 (r : Rules) (d : Data r) : r.good 8234 8312 139 180 200 :=
  r.join (j3381 r d) (j3383 r d) 8234 8312 (by decide +kernel)
theorem j3385 (r : Rules) (d : Data r) : r.good 8213 8325 181 192 59 :=
  r.join (g40_41_45_45 r d) (g41_42_43_43 r d) 8213 8325 (by decide +kernel)
theorem j3386 (r : Rules) (d : Data r) : r.good 8106 8470 193 198 60 :=
  r.join (g42_43_42_43 r d) (g43_44_41_42 r d) 8106 8470 (by decide +kernel)
theorem j3387 (r : Rules) (d : Data r) : r.good 8213 8325 181 198 119 :=
  r.join (j3385 r d) (j3386 r d) 8213 8325 (by decide +kernel)
theorem j3388 (r : Rules) (d : Data r) : r.good 8229 8357 199 212 60 :=
  r.join (g44_45_41_41 r d) (g45_46_39_39 r d) 8229 8357 (by decide +kernel)
theorem j3389 (r : Rules) (d : Data r) : r.good 8251 8357 199 224 60 :=
  r.join (j3388 r d) (g46_47_37_37 r d) 8251 8357 (by decide +kernel)
theorem j3390 (r : Rules) (d : Data r) : r.good 8251 8325 181 224 179 :=
  r.join (j3387 r d) (j3389 r d) 8251 8325 (by decide +kernel)
theorem j3391 (r : Rules) (d : Data r) : r.good 8251 8312 139 224 379 :=
  r.join (j3384 r d) (j3390 r d) 8251 8312 (by decide +kernel)
theorem j3392 (r : Rules) (d : Data r) : r.good 8194 8364 233 242 63 :=
  r.join (g49_50_35_35 r d) (g50_52_34_34 r d) 8194 8364 (by decide +kernel)
theorem j3393 (r : Rules) (d : Data r) : r.good 8244 8364 227 242 63 :=
  r.join (g47_49_36_36 r d) (j3392 r d) 8244 8364 (by decide +kernel)
theorem j3394 (r : Rules) (d : Data r) : r.good 8224 8480 251 258 63 :=
  r.join (g52_53_32_33 r d) (g53_54_32_32 r d) 8224 8480 (by decide +kernel)
theorem j3395 (r : Rules) (d : Data r) : r.good 8224 8415 251 264 95 :=
  r.join (j3394 r d) (g54_55_31_31 r d) 8224 8415 (by decide +kernel)
theorem j3396 (r : Rules) (d : Data r) : r.good 8244 8364 227 264 158 :=
  r.join (j3393 r d) (j3395 r d) 8244 8364 (by decide +kernel)
theorem j3397 (r : Rules) (d : Data r) : r.good 8207 8429 277 284 97 :=
  r.join (g57_58_29_30 r d) (g58_60_29_29 r d) 8207 8429 (by decide +kernel)
theorem j3398 (r : Rules) (d : Data r) : r.good 8207 8338 269 284 161 :=
  r.join (g55_57_30_30 r d) (j3397 r d) 8207 8338 (by decide +kernel)
theorem j3399 (r : Rules) (d : Data r) : r.good 8204 8496 293 308 32 :=
  r.join (g60_61_28_28 r d) (g61_62_26_27 r d) 8204 8496 (by decide +kernel)
theorem j3400 (r : Rules) (d : Data r) : r.good 8204 8396 293 314 98 :=
  r.join (j3399 r d) (g62_64_26_26 r d) 8204 8396 (by decide +kernel)
theorem j3401 (r : Rules) (d : Data r) : r.good 8207 8338 269 314 259 :=
  r.join (j3398 r d) (j3400 r d) 8207 8338 (by decide +kernel)
theorem j3402 (r : Rules) (d : Data r) : r.good 8244 8338 227 314 417 :=
  r.join (j3396 r d) (j3401 r d) 8244 8338 (by decide +kernel)
theorem j3403 (r : Rules) (d : Data r) : r.good 8251 8312 139 314 796 :=
  r.join (j3391 r d) (j3402 r d) 8251 8312 (by decide +kernel)
theorem j3404 (r : Rules) (d : Data r) : r.good 8251 8312 131 314 852 :=
  r.join (j3378 r d) (j3403 r d) 8251 8312 (by decide +kernel)
theorem j3405 (r : Rules) (d : Data r) : r.good 8242 8558 317 332 66 :=
  r.join (g64_65_26_26 r d) (g65_66_24_25 r d) 8242 8558 (by decide +kernel)
theorem j3406 (r : Rules) (d : Data r) : r.good 8242 8424 317 338 99 :=
  r.join (j3405 r d) (g66_67_24_24 r d) 8242 8424 (by decide +kernel)
theorem j3407 (r : Rules) (d : Data r) : r.good 8119 8327 347 360 134 :=
  r.join (g67_70_23_23 r d) (g70_71_22_23 r d) 8119 8327 (by decide +kernel)
theorem j3408 (r : Rules) (d : Data r) : r.good 8242 8327 317 360 233 :=
  r.join (j3406 r d) (j3407 r d) 8242 8327 (by decide +kernel)
theorem j3409 (r : Rules) (d : Data r) : r.good 8180 8336 379 410 206 :=
  r.join (g73_76_21_21 r d) (g76_79_20_20 r d) 8180 8336 (by decide +kernel)
theorem j3410 (r : Rules) (d : Data r) : r.good 8206 8336 367 410 274 :=
  r.join (g71_73_22_22 r d) (j3409 r d) 8206 8336 (by decide +kernel)
theorem j3411 (r : Rules) (d : Data r) : r.good 8242 8327 317 410 507 :=
  r.join (j3408 r d) (j3410 r d) 8242 8327 (by decide +kernel)
theorem j3412 (r : Rules) (d : Data r) : r.good 8227 8379 419 434 139 :=
  r.join (g79_82_19_19 r d) (g82_83_19_19 r d) 8227 8379 (by decide +kernel)
theorem j3413 (r : Rules) (d : Data r) : r.good 8226 8340 439 458 140 :=
  r.join (g83_86_18_18 r d) (g86_87_18_18 r d) 8226 8340 (by decide +kernel)
theorem j3414 (r : Rules) (d : Data r) : r.good 8227 8340 419 458 279 :=
  r.join (j3412 r d) (j3413 r d) 8227 8340 (by decide +kernel)
theorem j3415 (r : Rules) (d : Data r) : r.good 8143 8333 463 488 141 :=
  r.join (g88_91_17_17 r d) (g91_92_16_17 r d) 8143 8333 (by decide +kernel)
theorem j3416 (r : Rules) (d : Data r) : r.good 8144 8346 491 510 142 :=
  r.join (g92_95_16_16 r d) (g95_96_16_16 r d) 8144 8346 (by decide +kernel)
theorem j3417 (r : Rules) (d : Data r) : r.good 8144 8333 463 510 283 :=
  r.join (j3415 r d) (j3416 r d) 8144 8333 (by decide +kernel)
theorem j3418 (r : Rules) (d : Data r) : r.good 8144 8333 461 510 318 :=
  r.join (g87_88_17_18 r d) (j3417 r d) 8144 8333 (by decide +kernel)
theorem j3419 (r : Rules) (d : Data r) : r.good 8227 8333 419 510 597 :=
  r.join (j3414 r d) (j3418 r d) 8227 8333 (by decide +kernel)
theorem j3420 (r : Rules) (d : Data r) : r.good 8242 8327 317 510 1104 :=
  r.join (j3411 r d) (j3419 r d) 8242 8327 (by decide +kernel)
theorem j3421 (r : Rules) (d : Data r) : r.good 8205 8335 521 548 144 :=
  r.join (g96_99_15_15 r d) (g99_100_15_15 r d) 8205 8335 (by decide +kernel)
theorem j3422 (r : Rules) (d : Data r) : r.good 8218 8354 557 588 218 :=
  r.join (g100_105_14_14 r d) (g105_106_14_14 r d) 8218 8354 (by decide +kernel)
theorem j3423 (r : Rules) (d : Data r) : r.good 8021 8385 593 618 220 :=
  r.join (g106_107_13_14 r d) (g107_112_13_13 r d) 8021 8385 (by decide +kernel)
theorem j3424 (r : Rules) (d : Data r) : r.good 8218 8354 557 618 438 :=
  r.join (j3422 r d) (j3423 r d) 8218 8354 (by decide +kernel)
theorem j3425 (r : Rules) (d : Data r) : r.good 8218 8335 521 618 582 :=
  r.join (j3421 r d) (j3424 r d) 8218 8335 (by decide +kernel)
theorem j3426 (r : Rules) (d : Data r) : r.good 8196 8332 641 692 374 :=
  r.join (g114_123_12_12 r d) (g123_124_11_12 r d) 8196 8332 (by decide +kernel)
theorem j3427 (r : Rules) (d : Data r) : r.good 8203 8332 619 692 448 :=
  r.join (g112_114_13_13 r d) (j3426 r d) 8203 8332 (by decide +kernel)
theorem j3428 (r : Rules) (d : Data r) : r.good 8218 8332 521 692 1030 :=
  r.join (j3425 r d) (j3427 r d) 8218 8332 (by decide +kernel)
theorem j3429 (r : Rules) (d : Data r) : r.good 8242 8327 317 692 2134 :=
  r.join (j3420 r d) (j3428 r d) 8242 8327 (by decide +kernel)
theorem j3430 (r : Rules) (d : Data r) : r.good 8251 8312 131 692 2986 :=
  r.join (j3404 r d) (j3429 r d) 8251 8312 (by decide +kernel)
theorem j3431 (r : Rules) (d : Data r) : r.good 8173 8411 701 744 265 :=
  r.join (g124_129_11_11 r d) (g129_131_11_11 r d) 8173 8411 (by decide +kernel)
theorem j3432 (r : Rules) (d : Data r) : r.good 8230 8326 757 824 384 :=
  r.join (g132_140_10_10 r d) (g140_142_10_10 r d) 8230 8326 (by decide +kernel)
theorem j3433 (r : Rules) (d : Data r) : r.good 8230 8326 751 824 422 :=
  r.join (g131_132_10_11 r d) (j3432 r d) 8230 8326 (by decide +kernel)
theorem j3434 (r : Rules) (d : Data r) : r.good 8230 8326 701 824 687 :=
  r.join (j3431 r d) (j3433 r d) 8230 8326 (by decide +kernel)
theorem j3435 (r : Rules) (d : Data r) : r.good 7461 9096 827 830 76 :=
  r.join (g142_143_9_10 r d) (g143_144_9_10 r d) 7461 9096 (by decide +kernel)
theorem j3436 (r : Rules) (d : Data r) : r.good 8199 8829 883 920 195 :=
  r.join (g151_155_9_9 r d) (g155_156_8_9 r d) 8199 8829 (by decide +kernel)
theorem j3437 (r : Rules) (d : Data r) : r.good 8199 8389 839 920 468 :=
  r.join (g144_151_9_9 r d) (j3436 r d) 8199 8389 (by decide +kernel)
theorem j3438 (r : Rules) (d : Data r) : r.good 8199 8389 827 920 544 :=
  r.join (j3435 r d) (j3437 r d) 8199 8389 (by decide +kernel)
theorem j3439 (r : Rules) (d : Data r) : r.good 8199 8360 827 1014 1059 :=
  r.join (j3438 r d) (g156_169_8_8 r d) 8199 8360 (by decide +kernel)
theorem j3440 (r : Rules) (d : Data r) : r.good 8230 8326 701 1014 1746 :=
  r.join (j3434 r d) (j3439 r d) 8230 8326 (by decide +kernel)
theorem j3441 (r : Rules) (d : Data r) : r.good 8248 9170 1019 1034 159 :=
  r.join (g169_172_8_8 r d) (g172_173_7_8 r d) 8248 9170 (by decide +kernel)
theorem j3442 (r : Rules) (d : Data r) : r.good 8197 8871 1109 1172 324 :=
  r.join (g184_189_7_7 r d) (g189_192_7_7 r d) 8197 8871 (by decide +kernel)
theorem j3443 (r : Rules) (d : Data r) : r.good 8197 8311 1039 1172 766 :=
  r.join (g173_184_7_7 r d) (j3442 r d) 8197 8311 (by decide +kernel)
theorem j3444 (r : Rules) (d : Data r) : r.good 8248 8311 1019 1172 925 :=
  r.join (j3441 r d) (j3443 r d) 8248 8311 (by decide +kernel)
theorem j3445 (r : Rules) (d : Data r) : r.good 7122 9447 1181 1188 80 :=
  r.join (g192_193_6_7 r d) (g193_194_6_7 r d) 7122 9447 (by decide +kernel)
theorem j3446 (r : Rules) (d : Data r) : r.good 7962 8350 1193 1328 906 :=
  r.join (g194_210_6_6 r d) (g210_216_6_6 r d) 7962 8350 (by decide +kernel)
theorem j3447 (r : Rules) (d : Data r) : r.good 8238 9526 1361 1382 166 :=
  r.join (g216_219_6_6 r d) (g219_220_5_6 r d) 8238 9526 (by decide +kernel)
theorem j3448 (r : Rules) (d : Data r) : r.good 8238 8350 1193 1382 1072 :=
  r.join (j3446 r d) (j3447 r d) 8238 8350 (by decide +kernel)
theorem j3449 (r : Rules) (d : Data r) : r.good 8238 8350 1181 1382 1152 :=
  r.join (j3445 r d) (j3448 r d) 8238 8350 (by decide +kernel)
theorem j3450 (r : Rules) (d : Data r) : r.good 8238 8350 1181 1622 2673 :=
  r.join (j3449 r d) (g220_256_5_5 r d) 8238 8350 (by decide +kernel)
theorem j3451 (r : Rules) (d : Data r) : r.good 8248 8311 1019 1622 3598 :=
  r.join (j3444 r d) (j3450 r d) 8248 8311 (by decide +kernel)
theorem j3452 (r : Rules) (d : Data r) : r.good 8248 8311 701 1622 5344 :=
  r.join (j3440 r d) (j3451 r d) 8248 8311 (by decide +kernel)
theorem j3453 (r : Rules) (d : Data r) : r.good 8251 8311 131 1622 8330 :=
  r.join (j3430 r d) (j3452 r d) 8251 8311 (by decide +kernel)
theorem j3454 (r : Rules) (d : Data r) : r.good 8185 9761 1627 1658 127 :=
  r.join (g256_258_5_5 r d) (g258_259_4_5 r d) 8185 9761 (by decide +kernel)
theorem j3455 (r : Rules) (d : Data r) : r.good 8068 8314 1663 2018 1995 :=
  r.join (g259_291_4_4 r d) (g291_305_4_4 r d) 8068 8314 (by decide +kernel)
theorem j3456 (r : Rules) (d : Data r) : r.good 6207 10314 2063 2070 88 :=
  r.join (g309_310_3_4 r d) (g310_311_3_4 r d) 6207 10314 (by decide +kernel)
theorem j3457 (r : Rules) (d : Data r) : r.good 8212 10134 2027 2070 263 :=
  r.join (g305_309_4_4 r d) (j3456 r d) 8212 10134 (by decide +kernel)
theorem j3458 (r : Rules) (d : Data r) : r.good 8212 8314 1663 2070 2258 :=
  r.join (j3455 r d) (j3457 r d) 8212 8314 (by decide +kernel)
theorem j3459 (r : Rules) (d : Data r) : r.good 8212 8314 1627 2070 2385 :=
  r.join (j3454 r d) (j3458 r d) 8212 8314 (by decide +kernel)
theorem j3460 (r : Rules) (d : Data r) : r.good 8212 8314 1627 2448 4658 :=
  r.join (j3459 r d) (g311_362_3_3 r d) 8212 8314 (by decide +kernel)
theorem j3461 (r : Rules) (d : Data r) : r.good 8247 9835 2459 2754 1771 :=
  r.join (g362_400_3_3 r d) (g400_401_2_3 r d) 8247 9835 (by decide +kernel)
theorem j3462 (r : Rules) (d : Data r) : r.good 7346 8330 2767 3674 5172 :=
  r.join (g401_402_2_3 r d) (g402_512_2_2 r d) 7346 8330 (by decide +kernel)
theorem j3463 (r : Rules) (d : Data r) : r.good 8247 8330 2459 3674 6943 :=
  r.join (j3461 r d) (j3462 r d) 8247 8330 (by decide +kernel)
theorem j3464 (r : Rules) (d : Data r) : r.good 8247 8314 1627 3674 11601 :=
  r.join (j3460 r d) (j3463 r d) 8247 8314 (by decide +kernel)
theorem j3465 (r : Rules) (d : Data r) : r.good 8251 8311 131 3674 19931 :=
  r.join (j3453 r d) (j3464 r d) 8251 8311 (by decide +kernel)
theorem j3466 (r : Rules) (d : Data r) : r.good 4129 12380 4127 4130 96 :=
  r.join (g565_566_1_2 r d) (g566_567_1_2 r d) 4129 12380 (by decide +kernel)
theorem j3467 (r : Rules) (d : Data r) : r.good 8222 12170 4057 4130 431 :=
  r.join (g558_565_2_2 r d) (j3466 r d) 8222 12170 (by decide +kernel)
theorem j3468 (r : Rules) (d : Data r) : r.good 4153 12416 4139 4154 96 :=
  r.join (g568_569_1_2 r d) (g569_570_1_2 r d) 4153 12416 (by decide +kernel)
theorem j3469 (r : Rules) (d : Data r) : r.good 4153 12398 4133 4154 144 :=
  r.join (g567_568_1_2 r d) (j3468 r d) 4153 12398 (by decide +kernel)
theorem j3470 (r : Rules) (d : Data r) : r.good 8222 12170 4057 4154 575 :=
  r.join (j3467 r d) (j3469 r d) 8222 12170 (by decide +kernel)
theorem j3471 (r : Rules) (d : Data r) : r.good 8222 11792 3931 4154 1245 :=
  r.join (g544_558_2_2 r d) (j3470 r d) 8222 11792 (by decide +kernel)
theorem j3472 (r : Rules) (d : Data r) : r.good 8222 11030 3677 4154 2767 :=
  r.join (g512_544_2_2 r d) (j3471 r d) 8222 11030 (by decide +kernel)
theorem j3473 (r : Rules) (d : Data r) : r.good 8222 8313 3677 5852 12496 :=
  r.join (j3472 r d) (g570_768_1_1 r d) 8222 8313 (by decide +kernel)
theorem j3474 (r : Rules) (d : Data r) : r.good 8222 8313 3677 8168 25569 :=
  r.join (j3473 r d) (g768_1024_1_1 r d) 8222 8313 (by decide +kernel)
theorem j3475 (r : Rules) (d : Data r) : r.good 8251 8311 131 8168 45500 :=
  r.join (j3465 r d) (j3474 r d) 8251 8311 (by decide +kernel)
theorem j3476 (r : Rules) (d : Data r) : r.good 8251 8311 131 8244 46020 :=
  r.join (j3475 r d) (g1024_1034_1_1 r d) 8251 8311 (by decide +kernel)
theorem block79 (r : Rules) (d : Data r) : r.cover 8251 8311 :=
  r.finish (j3476 r d) 8251 8311 44 (by decide +kernel)
theorem j3477 (r : Rules) (d : Data r) : r.good 8253 8383 131 138 56 :=
  r.join (g30_31_63_63 r d) (g31_32_60_61 r d) 8253 8383 (by decide +kernel)
theorem j3478 (r : Rules) (d : Data r) : r.good 8305 8477 149 158 86 :=
  r.join (g33_35_55_56 r d) (g35_36_52_53 r d) 8305 8477 (by decide +kernel)
theorem j3479 (r : Rules) (d : Data r) : r.good 8305 8477 139 158 86 :=
  r.join (g32_33_59_60 r d) (j3478 r d) 8305 8477 (by decide +kernel)
theorem j3480 (r : Rules) (d : Data r) : r.good 8183 8475 163 168 29 :=
  r.join (g36_37_50_51 r d) (g37_38_49_50 r d) 8183 8475 (by decide +kernel)
theorem j3481 (r : Rules) (d : Data r) : r.good 8304 8475 163 174 58 :=
  r.join (j3480 r d) (g38_39_48_48 r d) 8304 8475 (by decide +kernel)
theorem j3482 (r : Rules) (d : Data r) : r.good 8305 8475 139 174 144 :=
  r.join (j3479 r d) (j3481 r d) 8305 8475 (by decide +kernel)
theorem j3483 (r : Rules) (d : Data r) : r.good 8299 8403 179 194 119 :=
  r.join (g39_41_45_46 r d) (g41_43_43_43 r d) 8299 8403 (by decide +kernel)
theorem j3484 (r : Rules) (d : Data r) : r.good 8229 8439 211 228 30 :=
  r.join (g45_46_39_39 r d) (g46_48_36_37 r d) 8229 8439 (by decide +kernel)
theorem j3485 (r : Rules) (d : Data r) : r.good 8229 8439 197 228 91 :=
  r.join (g43_45_41_42 r d) (j3484 r d) 8229 8439 (by decide +kernel)
theorem j3486 (r : Rules) (d : Data r) : r.good 8299 8403 179 228 210 :=
  r.join (j3483 r d) (j3485 r d) 8299 8403 (by decide +kernel)
theorem j3487 (r : Rules) (d : Data r) : r.good 8305 8403 139 228 354 :=
  r.join (j3482 r d) (j3486 r d) 8305 8403 (by decide +kernel)
theorem j3488 (r : Rules) (d : Data r) : r.good 8194 8472 229 242 63 :=
  r.join (g48_50_35_36 r d) (g50_52_34_35 r d) 8194 8472 (by decide +kernel)
theorem j3489 (r : Rules) (d : Data r) : r.good 8224 8472 229 258 126 :=
  r.join (j3488 r d) (g52_54_32_33 r d) 8224 8472 (by decide +kernel)
theorem j3490 (r : Rules) (d : Data r) : r.good 8289 8429 281 308 130 :=
  r.join (g58_60_29_29 r d) (g60_62_27_28 r d) 8289 8429 (by decide +kernel)
theorem j3491 (r : Rules) (d : Data r) : r.good 8310 8415 263 308 259 :=
  r.join (g54_58_30_31 r d) (j3490 r d) 8310 8415 (by decide +kernel)
theorem j3492 (r : Rules) (d : Data r) : r.good 8310 8415 229 308 385 :=
  r.join (j3489 r d) (j3491 r d) 8310 8415 (by decide +kernel)
theorem j3493 (r : Rules) (d : Data r) : r.good 8310 8403 139 308 739 :=
  r.join (j3487 r d) (j3492 r d) 8310 8403 (by decide +kernel)
theorem j3494 (r : Rules) (d : Data r) : r.good 8310 8383 131 308 795 :=
  r.join (j3477 r d) (j3493 r d) 8310 8383 (by decide +kernel)
theorem j3495 (r : Rules) (d : Data r) : r.good 8074 8424 337 368 168 :=
  r.join (g66_69_23_24 r d) (g69_72_22_23 r d) 8074 8424 (by decide +kernel)
theorem j3496 (r : Rules) (d : Data r) : r.good 8275 8396 311 368 300 :=
  r.join (g62_66_25_26 r d) (j3495 r d) 8275 8396 (by decide +kernel)
theorem j3497 (r : Rules) (d : Data r) : r.good 8043 8557 373 402 205 :=
  r.join (g72_75_21_22 r d) (g75_78_20_21 r d) 8043 8557 (by decide +kernel)
theorem j3498 (r : Rules) (d : Data r) : r.good 8043 8557 373 422 309 :=
  r.join (j3497 r d) (g78_81_19_20 r d) 8043 8557 (by decide +kernel)
theorem j3499 (r : Rules) (d : Data r) : r.good 8275 8396 311 422 609 :=
  r.join (j3496 r d) (j3498 r d) 8275 8396 (by decide +kernel)
theorem j3500 (r : Rules) (d : Data r) : r.good 8144 8621 461 510 320 :=
  r.join (g87_90_17_18 r d) (g90_96_16_17 r d) 8144 8621 (by decide +kernel)
theorem j3501 (r : Rules) (d : Data r) : r.good 8226 8619 431 510 530 :=
  r.join (g81_87_18_19 r d) (j3500 r d) 8226 8619 (by decide +kernel)
theorem j3502 (r : Rules) (d : Data r) : r.good 8115 8751 521 572 290 :=
  r.join (g96_99_15_16 r d) (g99_104_14_15 r d) 8115 8751 (by decide +kernel)
theorem j3503 (r : Rules) (d : Data r) : r.good 8203 8654 577 684 706 :=
  r.join (g104_114_13_14 r d) (g114_123_12_13 r d) 8203 8654 (by decide +kernel)
theorem j3504 (r : Rules) (d : Data r) : r.good 8203 8654 521 684 996 :=
  r.join (j3502 r d) (j3503 r d) 8203 8654 (by decide +kernel)
theorem j3505 (r : Rules) (d : Data r) : r.good 8226 8619 431 684 1526 :=
  r.join (j3501 r d) (j3504 r d) 8226 8619 (by decide +kernel)
theorem j3506 (r : Rules) (d : Data r) : r.good 8275 8396 311 684 2135 :=
  r.join (j3499 r d) (j3505 r d) 8275 8396 (by decide +kernel)
theorem j3507 (r : Rules) (d : Data r) : r.good 8310 8383 131 684 2930 :=
  r.join (j3494 r d) (j3506 r d) 8310 8383 (by decide +kernel)
theorem j3508 (r : Rules) (d : Data r) : r.good 8199 9030 757 912 891 :=
  r.join (g132_140_10_11 r d) (g140_155_9_10 r d) 8199 9030 (by decide +kernel)
theorem j3509 (r : Rules) (d : Data r) : r.good 8261 8982 691 912 1194 :=
  r.join (g123_132_11_12 r d) (j3508 r d) 8261 8982 (by decide +kernel)
theorem j3510 (r : Rules) (d : Data r) : r.good 8072 9116 919 1154 1401 :=
  r.join (g155_168_8_9 r d) (g168_190_7_8 r d) 8072 9116 (by decide +kernel)
theorem j3511 (r : Rules) (d : Data r) : r.good 8105 9022 1163 1622 2757 :=
  r.join (g190_207_6_7 r d) (g207_256_5_6 r d) 8105 9022 (by decide +kernel)
theorem j3512 (r : Rules) (d : Data r) : r.good 8105 9022 919 1622 4158 :=
  r.join (j3510 r d) (j3511 r d) 8105 9022 (by decide +kernel)
theorem j3513 (r : Rules) (d : Data r) : r.good 8261 8982 691 1622 5352 :=
  r.join (j3509 r d) (j3512 r d) 8261 8982 (by decide +kernel)
theorem j3514 (r : Rules) (d : Data r) : r.good 8310 8383 131 1622 8282 :=
  r.join (j3507 r d) (j3513 r d) 8310 8383 (by decide +kernel)
theorem j3515 (r : Rules) (d : Data r) : r.good 8247 9444 1889 3674 10226 :=
  r.join (g288_400_3_4 r d) (g400_512_2_3 r d) 8247 9444 (by decide +kernel)
theorem j3516 (r : Rules) (d : Data r) : r.good 8247 9444 1627 3674 11606 :=
  r.join (g256_288_4_5 r d) (j3515 r d) 8247 9444 (by decide +kernel)
theorem j3517 (r : Rules) (d : Data r) : r.good 8310 8383 131 3674 19888 :=
  r.join (j3514 r d) (j3516 r d) 8310 8383 (by decide +kernel)
theorem j3518 (r : Rules) (d : Data r) : r.good 8167 11030 3677 8168 25571 :=
  r.join (g512_768_1_2 r d) (g768_1024_1_1 r d) 8167 11030 (by decide +kernel)
theorem j3519 (r : Rules) (d : Data r) : r.good 8310 8383 131 8168 45459 :=
  r.join (j3517 r d) (j3518 r d) 8310 8383 (by decide +kernel)
theorem j3520 (r : Rules) (d : Data r) : r.good 8311 8383 131 8312 46395 :=
  r.join (j3519 r d) (g1024_1042_1_1 r d) 8311 8383 (by decide +kernel)
end PiIntegral.Bulk

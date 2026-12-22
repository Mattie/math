module

public import classify.finite.GeneratedJoin25

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j15207 (r : Rules) (d : Data r) : r.good 661517 4205088 600727 661518 349339 :=
  r.join (j15205 r d) (j15206 r d) 661517 4205088 (by decide +kernel)
theorem j15208 (r : Rules) (d : Data r) : r.good 661517 4009166 386119 661518 1587886 :=
  r.join (j15190 r d) (j15207 r d) 661517 4009166 (by decide +kernel)
theorem j15209 (r : Rules) (d : Data r) : r.good 661517 677754 10427 661518 3739257 :=
  r.join (j15180 r d) (j15208 r d) 661517 677754 (by decide +kernel)
theorem block394 (r : Rules) (d : Data r) : r.cover 661517 677117 :=
  r.finish (j15209 r d) 661517 677117 63 (by decide +kernel)
theorem j15210 (r : Rules) (d : Data r) : r.good 17881 693094 10663 17882 38425 :=
  r.join (g1299_1536_1_64 r d) (j13420 r d) 17881 693094 (by decide +kernel)
theorem j15211 (r : Rules) (d : Data r) : r.good 38891 693094 10663 38892 154745 :=
  r.join (j15210 r d) (j13429 r d) 38891 693094 (by decide +kernel)
theorem j15212 (r : Rules) (d : Data r) : r.good 84047 693094 10663 84048 410978 :=
  r.join (j15211 r d) (j13445 r d) 84047 693094 (by decide +kernel)
theorem j15213 (r : Rules) (d : Data r) : r.good 180511 693094 10663 180512 965775 :=
  r.join (j15212 r d) (j13477 r d) 180511 693094 (by decide +kernel)
theorem j15214 (r : Rules) (d : Data r) : r.good 386117 693094 10663 386118 2150142 :=
  r.join (j15213 r d) (j14370 r d) 386117 693094 (by decide +kernel)
theorem j15215 (r : Rules) (d : Data r) : r.good 662591 4589500 655643 662592 39588 :=
  r.join (g53248_53504_1_6 r d) (g53504_53760_1_6 r d) 662591 4589500 (by decide +kernel)
theorem j15216 (r : Rules) (d : Data r) : r.good 669527 4638318 662617 669528 39618 :=
  r.join (g53760_54016_1_6 r d) (g54016_54272_1_6 r d) 669527 4638318 (by decide +kernel)
theorem j15217 (r : Rules) (d : Data r) : r.good 669527 4589500 655643 669528 79206 :=
  r.join (j15215 r d) (j15216 r d) 669527 4589500 (by decide +kernel)
theorem j15218 (r : Rules) (d : Data r) : r.good 676297 4017305 669551 676298 39648 :=
  r.join (g54272_54528_1_5 r d) (g54528_54784_1_5 r d) 676297 4017305 (by decide +kernel)
theorem j15219 (r : Rules) (d : Data r) : r.good 677113 4017305 669551 677114 44296 :=
  r.join (j15218 r d) (g54784_54844_1_5 r d) 677113 4017305 (by decide +kernel)
theorem j15220 (r : Rules) (d : Data r) : r.good 677113 4017305 655643 677114 123502 :=
  r.join (j15217 r d) (j15219 r d) 677113 4017305 (by decide +kernel)
theorem j15221 (r : Rules) (d : Data r) : r.good 677113 4017305 600727 677114 439054 :=
  r.join (j15205 r d) (j15220 r d) 677113 4017305 (by decide +kernel)
theorem j15222 (r : Rules) (d : Data r) : r.good 677113 4009166 386119 677114 1677601 :=
  r.join (j15190 r d) (j15221 r d) 677113 4009166 (by decide +kernel)
theorem j15223 (r : Rules) (d : Data r) : r.good 677113 693094 10663 677114 3827743 :=
  r.join (j15214 r d) (j15222 r d) 677113 693094 (by decide +kernel)
theorem block395 (r : Rules) (d : Data r) : r.cover 677118 692717 :=
  r.finish (j15223 r d) 677118 692717 63 (by decide +kernel)
theorem j15224 (r : Rules) (d : Data r) : r.good 17881 708694 10903 17882 37246 :=
  r.join (g1324_1536_1_64 r d) (j13420 r d) 17881 708694 (by decide +kernel)
theorem j15225 (r : Rules) (d : Data r) : r.good 38891 708694 10903 38892 153566 :=
  r.join (j15224 r d) (j13429 r d) 38891 708694 (by decide +kernel)
theorem j15226 (r : Rules) (d : Data r) : r.good 84047 708694 10903 84048 409799 :=
  r.join (j15225 r d) (j13445 r d) 84047 708694 (by decide +kernel)
theorem j15227 (r : Rules) (d : Data r) : r.good 180511 708694 10903 180512 964596 :=
  r.join (j15226 r d) (j13477 r d) 180511 708694 (by decide +kernel)
theorem j15228 (r : Rules) (d : Data r) : r.good 386117 708694 10903 386118 2148963 :=
  r.join (j15227 r d) (j14370 r d) 386117 708694 (by decide +kernel)
theorem j15229 (r : Rules) (d : Data r) : r.good 683251 4058021 676337 683252 39679 :=
  r.join (g54784_55040_1_5 r d) (g55040_55296_1_5 r d) 683251 4058021 (by decide +kernel)
theorem j15230 (r : Rules) (d : Data r) : r.good 683251 4017305 669551 683252 79327 :=
  r.join (j15218 r d) (j15229 r d) 683251 4017305 (by decide +kernel)
theorem j15231 (r : Rules) (d : Data r) : r.good 683251 4017305 655643 683252 158533 :=
  r.join (j15217 r d) (j15230 r d) 683251 4017305 (by decide +kernel)
theorem j15232 (r : Rules) (d : Data r) : r.good 689929 4099541 683257 689930 39708 :=
  r.join (g55296_55552_1_5 r d) (g55552_55808_1_5 r d) 689929 4099541 (by decide +kernel)
theorem j15233 (r : Rules) (d : Data r) : r.good 692717 4099541 683257 692718 55460 :=
  r.join (j15232 r d) (g55808_56011_1_5 r d) 692717 4099541 (by decide +kernel)
theorem j15234 (r : Rules) (d : Data r) : r.good 692717 4017305 655643 692718 213993 :=
  r.join (j15231 r d) (j15233 r d) 692717 4017305 (by decide +kernel)
theorem j15235 (r : Rules) (d : Data r) : r.good 692717 4017305 600727 692718 529545 :=
  r.join (j15205 r d) (j15234 r d) 692717 4017305 (by decide +kernel)
theorem j15236 (r : Rules) (d : Data r) : r.good 692717 4009166 386119 692718 1768092 :=
  r.join (j15190 r d) (j15235 r d) 692717 4009166 (by decide +kernel)
theorem j15237 (r : Rules) (d : Data r) : r.good 692717 708694 10903 692718 3917055 :=
  r.join (j15228 r d) (j15236 r d) 692717 708694 (by decide +kernel)
theorem block396 (r : Rules) (d : Data r) : r.cover 692718 708318 :=
  r.finish (j15237 r d) 692718 708318 63 (by decide +kernel)
theorem j15238 (r : Rules) (d : Data r) : r.good 17881 724684 11149 17882 36011 :=
  r.join (g1348_1536_1_64 r d) (j13420 r d) 17881 724684 (by decide +kernel)
theorem j15239 (r : Rules) (d : Data r) : r.good 38891 724684 11149 38892 152331 :=
  r.join (j15238 r d) (j13429 r d) 38891 724684 (by decide +kernel)
theorem j15240 (r : Rules) (d : Data r) : r.good 84047 724684 11149 84048 408564 :=
  r.join (j15239 r d) (j13445 r d) 84047 724684 (by decide +kernel)
theorem j15241 (r : Rules) (d : Data r) : r.good 180511 724684 11149 180512 963361 :=
  r.join (j15240 r d) (j13477 r d) 180511 724684 (by decide +kernel)
theorem j15242 (r : Rules) (d : Data r) : r.good 386117 724684 11149 386118 2147728 :=
  r.join (j15241 r d) (j14370 r d) 386117 724684 (by decide +kernel)
theorem j15243 (r : Rules) (d : Data r) : r.good 696853 4139705 689951 696854 39737 :=
  r.join (g55808_56064_1_5 r d) (g56064_56320_1_5 r d) 696853 4139705 (by decide +kernel)
theorem j15244 (r : Rules) (d : Data r) : r.good 696853 4099541 683257 696854 79445 :=
  r.join (j15232 r d) (j15243 r d) 696853 4099541 (by decide +kernel)
theorem j15245 (r : Rules) (d : Data r) : r.good 703883 4181321 696887 703884 39767 :=
  r.join (g56320_56576_1_5 r d) (g56576_56832_1_5 r d) 703883 4181321 (by decide +kernel)
theorem j15246 (r : Rules) (d : Data r) : r.good 708311 4223381 703897 708312 27045 :=
  r.join (g56832_57088_1_5 r d) (g57088_57180_1_5 r d) 708311 4223381 (by decide +kernel)
theorem j15247 (r : Rules) (d : Data r) : r.good 708311 4181321 696887 708312 66812 :=
  r.join (j15245 r d) (j15246 r d) 708311 4181321 (by decide +kernel)
theorem j15248 (r : Rules) (d : Data r) : r.good 708311 4099541 683257 708312 146257 :=
  r.join (j15244 r d) (j15247 r d) 708311 4099541 (by decide +kernel)
theorem j15249 (r : Rules) (d : Data r) : r.good 708311 4017305 655643 708312 304790 :=
  r.join (j15231 r d) (j15248 r d) 708311 4017305 (by decide +kernel)
theorem j15250 (r : Rules) (d : Data r) : r.good 708311 4017305 600727 708312 620342 :=
  r.join (j15205 r d) (j15249 r d) 708311 4017305 (by decide +kernel)
theorem j15251 (r : Rules) (d : Data r) : r.good 708311 4009166 386119 708312 1858889 :=
  r.join (j15190 r d) (j15250 r d) 708311 4009166 (by decide +kernel)
theorem j15252 (r : Rules) (d : Data r) : r.good 708311 724684 11149 708312 4006617 :=
  r.join (j15242 r d) (j15251 r d) 708311 724684 (by decide +kernel)
theorem block397 (r : Rules) (d : Data r) : r.cover 708319 723918 :=
  r.finish (j15252 r d) 708319 723918 63 (by decide +kernel)
theorem j15253 (r : Rules) (d : Data r) : r.good 17881 739894 11383 17882 34881 :=
  r.join (g1372_1536_1_64 r d) (j13420 r d) 17881 739894 (by decide +kernel)
theorem j15254 (r : Rules) (d : Data r) : r.good 38891 739894 11383 38892 151201 :=
  r.join (j15253 r d) (j13429 r d) 38891 739894 (by decide +kernel)
theorem j15255 (r : Rules) (d : Data r) : r.good 84047 739894 11383 84048 407434 :=
  r.join (j15254 r d) (j13445 r d) 84047 739894 (by decide +kernel)
theorem j15256 (r : Rules) (d : Data r) : r.good 180511 739894 11383 180512 962231 :=
  r.join (j15255 r d) (j13477 r d) 180511 739894 (by decide +kernel)
theorem j15257 (r : Rules) (d : Data r) : r.good 386117 739894 11383 386118 2146598 :=
  r.join (j15256 r d) (j14370 r d) 386117 739894 (by decide +kernel)
theorem j15258 (r : Rules) (d : Data r) : r.good 710531 4223381 703897 710532 39795 :=
  r.join (g56832_57088_1_5 r d) (g57088_57344_1_5 r d) 710531 4223381 (by decide +kernel)
theorem j15259 (r : Rules) (d : Data r) : r.good 710531 4181321 696887 710532 79562 :=
  r.join (j15245 r d) (j15258 r d) 710531 4181321 (by decide +kernel)
theorem j15260 (r : Rules) (d : Data r) : r.good 710531 4099541 683257 710532 159007 :=
  r.join (j15244 r d) (j15259 r d) 710531 4099541 (by decide +kernel)
theorem j15261 (r : Rules) (d : Data r) : r.good 710531 4017305 655643 710532 317540 :=
  r.join (j15231 r d) (j15260 r d) 710531 4017305 (by decide +kernel)
theorem j15262 (r : Rules) (d : Data r) : r.good 710531 4017305 600727 710532 633092 :=
  r.join (j15205 r d) (j15261 r d) 710531 4017305 (by decide +kernel)
theorem j15263 (r : Rules) (d : Data r) : r.good 717527 4263341 710557 717528 39823 :=
  r.join (g57344_57600_1_5 r d) (g57600_57856_1_5 r d) 717527 4263341 (by decide +kernel)
theorem j15264 (r : Rules) (d : Data r) : r.good 723917 4305173 717529 723918 37283 :=
  r.join (g57856_58112_1_5 r d) (g58112_58335_1_5 r d) 723917 4305173 (by decide +kernel)
theorem j15265 (r : Rules) (d : Data r) : r.good 723917 4263341 710557 723918 77106 :=
  r.join (j15263 r d) (j15264 r d) 723917 4263341 (by decide +kernel)
theorem j15266 (r : Rules) (d : Data r) : r.good 723917 4017305 600727 723918 710198 :=
  r.join (j15262 r d) (j15265 r d) 723917 4017305 (by decide +kernel)
theorem j15267 (r : Rules) (d : Data r) : r.good 723917 4009166 386119 723918 1948745 :=
  r.join (j15190 r d) (j15266 r d) 723917 4009166 (by decide +kernel)
theorem j15268 (r : Rules) (d : Data r) : r.good 723917 739894 11383 723918 4095343 :=
  r.join (j15257 r d) (j15267 r d) 723917 739894 (by decide +kernel)
theorem block398 (r : Rules) (d : Data r) : r.cover 723919 739518 :=
  r.finish (j15268 r d) 723919 739518 63 (by decide +kernel)
theorem j15269 (r : Rules) (d : Data r) : r.good 17881 755364 11621 17882 33693 :=
  r.join (g1396_1536_1_64 r d) (j13420 r d) 17881 755364 (by decide +kernel)
theorem j15270 (r : Rules) (d : Data r) : r.good 38891 755364 11621 38892 150013 :=
  r.join (j15269 r d) (j13429 r d) 38891 755364 (by decide +kernel)
theorem j15271 (r : Rules) (d : Data r) : r.good 84047 755364 11621 84048 406246 :=
  r.join (j15270 r d) (j13445 r d) 84047 755364 (by decide +kernel)
theorem j15272 (r : Rules) (d : Data r) : r.good 180511 755364 11621 180512 961043 :=
  r.join (j15271 r d) (j13477 r d) 180511 755364 (by decide +kernel)
theorem j15273 (r : Rules) (d : Data r) : r.good 386117 755364 11621 386118 2145410 :=
  r.join (j15272 r d) (j14370 r d) 386117 755364 (by decide +kernel)
theorem j15274 (r : Rules) (d : Data r) : r.good 724441 4305173 717529 724442 39853 :=
  r.join (g57856_58112_1_5 r d) (g58112_58368_1_5 r d) 724441 4305173 (by decide +kernel)
theorem j15275 (r : Rules) (d : Data r) : r.good 724441 4263341 710557 724442 79676 :=
  r.join (j15263 r d) (j15274 r d) 724441 4263341 (by decide +kernel)
theorem j15276 (r : Rules) (d : Data r) : r.good 731287 4346681 724447 731288 39881 :=
  r.join (g58368_58624_1_5 r d) (g58624_58880_1_5 r d) 731287 4346681 (by decide +kernel)
theorem j15277 (r : Rules) (d : Data r) : r.good 738197 4387793 731299 738198 39909 :=
  r.join (g58880_59136_1_5 r d) (g59136_59392_1_5 r d) 738197 4387793 (by decide +kernel)
theorem j15278 (r : Rules) (d : Data r) : r.good 738197 4346681 724447 738198 79790 :=
  r.join (j15276 r d) (j15277 r d) 738197 4346681 (by decide +kernel)
theorem j15279 (r : Rules) (d : Data r) : r.good 738197 4263341 710557 738198 159466 :=
  r.join (j15275 r d) (j15278 r d) 738197 4263341 (by decide +kernel)
theorem j15280 (r : Rules) (d : Data r) : r.good 739513 4263341 710557 739514 167653 :=
  r.join (j15279 r d) (g59392_59497_1_5 r d) 739513 4263341 (by decide +kernel)
theorem j15281 (r : Rules) (d : Data r) : r.good 739513 4017305 600727 739514 800745 :=
  r.join (j15262 r d) (j15280 r d) 739513 4017305 (by decide +kernel)
theorem j15282 (r : Rules) (d : Data r) : r.good 739513 4009166 386119 739514 2039292 :=
  r.join (j15190 r d) (j15281 r d) 739513 4009166 (by decide +kernel)
theorem j15283 (r : Rules) (d : Data r) : r.good 739513 755364 11621 739514 4184702 :=
  r.join (j15273 r d) (j15282 r d) 739513 755364 (by decide +kernel)
theorem block399 (r : Rules) (d : Data r) : r.cover 739519 755118 :=
  r.finish (j15283 r d) 739519 755118 63 (by decide +kernel)
theorem j15284 (r : Rules) (d : Data r) : r.good 17881 771094 11863 17882 32450 :=
  r.join (g1420_1536_1_64 r d) (j13420 r d) 17881 771094 (by decide +kernel)
theorem j15285 (r : Rules) (d : Data r) : r.good 38891 771094 11863 38892 148770 :=
  r.join (j15284 r d) (j13429 r d) 38891 771094 (by decide +kernel)
theorem j15286 (r : Rules) (d : Data r) : r.good 84047 771094 11863 84048 405003 :=
  r.join (j15285 r d) (j13445 r d) 84047 771094 (by decide +kernel)
theorem j15287 (r : Rules) (d : Data r) : r.good 180511 771094 11863 180512 959800 :=
  r.join (j15286 r d) (j13477 r d) 180511 771094 (by decide +kernel)
theorem j15288 (r : Rules) (d : Data r) : r.good 386117 771094 11863 386118 2144167 :=
  r.join (j15287 r d) (j14370 r d) 386117 771094 (by decide +kernel)
theorem j15289 (r : Rules) (d : Data r) : r.good 745397 4429265 738211 745398 39936 :=
  r.join (g59392_59648_1_5 r d) (g59648_59904_1_5 r d) 745397 4429265 (by decide +kernel)
theorem j15290 (r : Rules) (d : Data r) : r.good 752299 4472825 745471 752300 39965 :=
  r.join (g59904_60160_1_5 r d) (g60160_60416_1_5 r d) 752299 4472825 (by decide +kernel)
theorem j15291 (r : Rules) (d : Data r) : r.good 752299 4429265 738211 752300 79901 :=
  r.join (j15289 r d) (j15290 r d) 752299 4429265 (by decide +kernel)
theorem j15292 (r : Rules) (d : Data r) : r.good 755107 4429265 738211 755108 96222 :=
  r.join (j15291 r d) (g60416_60625_1_5 r d) 755107 4429265 (by decide +kernel)
theorem j15293 (r : Rules) (d : Data r) : r.good 755107 4263341 710557 755108 255688 :=
  r.join (j15279 r d) (j15292 r d) 755107 4263341 (by decide +kernel)
theorem j15294 (r : Rules) (d : Data r) : r.good 755107 4017305 600727 755108 888780 :=
  r.join (j15262 r d) (j15293 r d) 755107 4017305 (by decide +kernel)
theorem j15295 (r : Rules) (d : Data r) : r.good 755107 4009166 386119 755108 2127327 :=
  r.join (j15190 r d) (j15294 r d) 755107 4009166 (by decide +kernel)
theorem j15296 (r : Rules) (d : Data r) : r.good 755107 771094 11863 755108 4271494 :=
  r.join (j15288 r d) (j15295 r d) 755107 771094 (by decide +kernel)
theorem block400 (r : Rules) (d : Data r) : r.cover 755119 770719 :=
  r.finish (j15296 r d) 755119 770719 63 (by decide +kernel)
theorem j15297 (r : Rules) (d : Data r) : r.good 17881 786564 12101 17882 31149 :=
  r.join (g1446_1536_1_64 r d) (j13420 r d) 17881 786564 (by decide +kernel)
theorem j15298 (r : Rules) (d : Data r) : r.good 38891 786564 12101 38892 147469 :=
  r.join (j15297 r d) (j13429 r d) 38891 786564 (by decide +kernel)
theorem j15299 (r : Rules) (d : Data r) : r.good 84047 786564 12101 84048 403702 :=
  r.join (j15298 r d) (j13445 r d) 84047 786564 (by decide +kernel)
theorem j15300 (r : Rules) (d : Data r) : r.good 180511 786564 12101 180512 958499 :=
  r.join (j15299 r d) (j13477 r d) 180511 786564 (by decide +kernel)
theorem j15301 (r : Rules) (d : Data r) : r.good 386117 786564 12101 386118 2142866 :=
  r.join (j15300 r d) (j14370 r d) 386117 786564 (by decide +kernel)
theorem j15302 (r : Rules) (d : Data r) : r.good 759397 4513817 752303 759398 39991 :=
  r.join (g60416_60672_1_5 r d) (g60672_60928_1_5 r d) 759397 4513817 (by decide +kernel)
theorem j15303 (r : Rules) (d : Data r) : r.good 766079 4556405 759401 766080 40019 :=
  r.join (g60928_61184_1_5 r d) (g61184_61440_1_5 r d) 766079 4556405 (by decide +kernel)
theorem j15304 (r : Rules) (d : Data r) : r.good 766079 4513817 752303 766080 80010 :=
  r.join (j15302 r d) (j15303 r d) 766079 4513817 (by decide +kernel)
theorem j15305 (r : Rules) (d : Data r) : r.good 766079 4429265 738211 766080 159911 :=
  r.join (j15291 r d) (j15304 r d) 766079 4429265 (by decide +kernel)
theorem j15306 (r : Rules) (d : Data r) : r.good 766079 4263341 710557 766080 319377 :=
  r.join (j15279 r d) (j15305 r d) 766079 4263341 (by decide +kernel)
theorem j15307 (r : Rules) (d : Data r) : r.good 770669 4596545 766091 770670 27136 :=
  r.join (g61440_61696_1_5 r d) (g61696_61787_1_5 r d) 770669 4596545 (by decide +kernel)
theorem j15308 (r : Rules) (d : Data r) : r.good 770669 4263341 710557 770670 346513 :=
  r.join (j15306 r d) (j15307 r d) 770669 4263341 (by decide +kernel)
theorem j15309 (r : Rules) (d : Data r) : r.good 770669 4017305 600727 770670 979605 :=
  r.join (j15262 r d) (j15308 r d) 770669 4017305 (by decide +kernel)
theorem j15310 (r : Rules) (d : Data r) : r.good 770669 4009166 386119 770670 2218152 :=
  r.join (j15190 r d) (j15309 r d) 770669 4009166 (by decide +kernel)
theorem j15311 (r : Rules) (d : Data r) : r.good 770669 786564 12101 770670 4361018 :=
  r.join (j15301 r d) (j15310 r d) 770669 786564 (by decide +kernel)
theorem block401 (r : Rules) (d : Data r) : r.cover 770720 786319 :=
  r.finish (j15311 r d) 770720 786319 63 (by decide +kernel)
theorem j15312 (r : Rules) (d : Data r) : r.good 17881 802294 12343 17882 29846 :=
  r.join (g1472_1536_1_64 r d) (j13420 r d) 17881 802294 (by decide +kernel)
theorem j15313 (r : Rules) (d : Data r) : r.good 38891 802294 12343 38892 146166 :=
  r.join (j15312 r d) (j13429 r d) 38891 802294 (by decide +kernel)
theorem j15314 (r : Rules) (d : Data r) : r.good 84047 802294 12343 84048 402399 :=
  r.join (j15313 r d) (j13445 r d) 84047 802294 (by decide +kernel)
theorem j15315 (r : Rules) (d : Data r) : r.good 180511 802294 12343 180512 957196 :=
  r.join (j15314 r d) (j13477 r d) 180511 802294 (by decide +kernel)
theorem j15316 (r : Rules) (d : Data r) : r.good 386117 802294 12343 386118 2141563 :=
  r.join (j15315 r d) (j14370 r d) 386117 802294 (by decide +kernel)
theorem j15317 (r : Rules) (d : Data r) : r.good 772963 4596545 766091 772964 40045 :=
  r.join (g61440_61696_1_5 r d) (g61696_61952_1_5 r d) 772963 4596545 (by decide +kernel)
theorem j15318 (r : Rules) (d : Data r) : r.good 779971 4637921 772987 779972 40071 :=
  r.join (g61952_62208_1_5 r d) (g62208_62464_1_5 r d) 779971 4637921 (by decide +kernel)
theorem j15319 (r : Rules) (d : Data r) : r.good 779971 4596545 766091 779972 80116 :=
  r.join (j15317 r d) (j15318 r d) 779971 4596545 (by decide +kernel)
theorem j15320 (r : Rules) (d : Data r) : r.good 786319 4679885 779981 786320 37121 :=
  r.join (g62464_62720_1_5 r d) (g62720_62938_1_5 r d) 786319 4679885 (by decide +kernel)
theorem j15321 (r : Rules) (d : Data r) : r.good 786319 4596545 766091 786320 117237 :=
  r.join (j15319 r d) (j15320 r d) 786319 4596545 (by decide +kernel)
theorem j15322 (r : Rules) (d : Data r) : r.good 786319 4263341 710557 786320 436614 :=
  r.join (j15306 r d) (j15321 r d) 786319 4263341 (by decide +kernel)
theorem j15323 (r : Rules) (d : Data r) : r.good 786319 4017305 600727 786320 1069706 :=
  r.join (j15262 r d) (j15322 r d) 786319 4017305 (by decide +kernel)
theorem j15324 (r : Rules) (d : Data r) : r.good 786319 4009166 386119 786320 2308253 :=
  r.join (j15190 r d) (j15323 r d) 786319 4009166 (by decide +kernel)
theorem j15325 (r : Rules) (d : Data r) : r.good 786319 802294 12343 786320 4449816 :=
  r.join (j15316 r d) (j15324 r d) 786319 802294 (by decide +kernel)
theorem block402 (r : Rules) (d : Data r) : r.cover 786320 801920 :=
  r.finish (j15325 r d) 786320 801920 63 (by decide +kernel)
theorem j15326 (r : Rules) (d : Data r) : r.good 17881 817894 12583 17882 28322 :=
  r.join (g1501_1536_1_64 r d) (j13420 r d) 17881 817894 (by decide +kernel)
theorem j15327 (r : Rules) (d : Data r) : r.good 38891 817894 12583 38892 144642 :=
  r.join (j15326 r d) (j13429 r d) 38891 817894 (by decide +kernel)
theorem j15328 (r : Rules) (d : Data r) : r.good 84047 817894 12583 84048 400875 :=
  r.join (j15327 r d) (j13445 r d) 84047 817894 (by decide +kernel)
theorem j15329 (r : Rules) (d : Data r) : r.good 180511 817894 12583 180512 955672 :=
  r.join (j15328 r d) (j13477 r d) 180511 817894 (by decide +kernel)
theorem j15330 (r : Rules) (d : Data r) : r.good 386117 817894 12583 386118 2140039 :=
  r.join (j15329 r d) (j14370 r d) 386117 817894 (by decide +kernel)
theorem j15331 (r : Rules) (d : Data r) : r.good 786901 4679885 779981 786902 40098 :=
  r.join (g62464_62720_1_5 r d) (g62720_62976_1_5 r d) 786901 4679885 (by decide +kernel)
theorem j15332 (r : Rules) (d : Data r) : r.good 793757 4721585 786931 793758 40124 :=
  r.join (g62976_63232_1_5 r d) (g63232_63488_1_5 r d) 793757 4721585 (by decide +kernel)
theorem j15333 (r : Rules) (d : Data r) : r.good 793757 4679885 779981 793758 80222 :=
  r.join (j15331 r d) (j15332 r d) 793757 4679885 (by decide +kernel)
theorem j15334 (r : Rules) (d : Data r) : r.good 793757 4596545 766091 793758 160338 :=
  r.join (j15319 r d) (j15333 r d) 793757 4596545 (by decide +kernel)
theorem j15335 (r : Rules) (d : Data r) : r.good 800587 4762613 793769 800588 40149 :=
  r.join (g63488_63744_1_5 r d) (g63744_64000_1_5 r d) 800587 4762613 (by decide +kernel)
theorem j15336 (r : Rules) (d : Data r) : r.good 801883 4002964 793769 801884 47679 :=
  r.join (j15335 r d) (g64000_64096_1_4 r d) 801883 4002964 (by decide +kernel)
theorem j15337 (r : Rules) (d : Data r) : r.good 801883 4002964 766091 801884 208017 :=
  r.join (j15334 r d) (j15336 r d) 801883 4002964 (by decide +kernel)
theorem j15338 (r : Rules) (d : Data r) : r.good 801883 4002964 710557 801884 527394 :=
  r.join (j15306 r d) (j15337 r d) 801883 4002964 (by decide +kernel)
theorem j15339 (r : Rules) (d : Data r) : r.good 801883 4002964 600727 801884 1160486 :=
  r.join (j15262 r d) (j15338 r d) 801883 4002964 (by decide +kernel)
theorem j15340 (r : Rules) (d : Data r) : r.good 801883 4002964 386119 801884 2399033 :=
  r.join (j15190 r d) (j15339 r d) 801883 4002964 (by decide +kernel)
theorem j15341 (r : Rules) (d : Data r) : r.good 801883 817894 12583 801884 4539072 :=
  r.join (j15330 r d) (j15340 r d) 801883 817894 (by decide +kernel)
theorem block403 (r : Rules) (d : Data r) : r.cover 801921 817520 :=
  r.finish (j15341 r d) 801921 817520 63 (by decide +kernel)
theorem j15342 (r : Rules) (d : Data r) : r.good 17881 833364 12821 17882 27014 :=
  r.join (g1526_1536_1_64 r d) (j13420 r d) 17881 833364 (by decide +kernel)
theorem j15343 (r : Rules) (d : Data r) : r.good 38891 833364 12821 38892 143334 :=
  r.join (j15342 r d) (j13429 r d) 38891 833364 (by decide +kernel)
theorem j15344 (r : Rules) (d : Data r) : r.good 84047 833364 12821 84048 399567 :=
  r.join (j15343 r d) (j13445 r d) 84047 833364 (by decide +kernel)
theorem j15345 (r : Rules) (d : Data r) : r.good 180511 833364 12821 180512 954364 :=
  r.join (j15344 r d) (j13477 r d) 180511 833364 (by decide +kernel)
theorem j15346 (r : Rules) (d : Data r) : r.good 386117 833364 12821 386118 2138731 :=
  r.join (j15345 r d) (j14370 r d) 386117 833364 (by decide +kernel)
theorem j15347 (r : Rules) (d : Data r) : r.good 807629 4002964 800593 807630 40175 :=
  r.join (g64000_64256_1_4 r d) (g64256_64512_1_4 r d) 807629 4002964 (by decide +kernel)
theorem j15348 (r : Rules) (d : Data r) : r.good 807629 4002964 793769 807630 80324 :=
  r.join (j15335 r d) (j15347 r d) 807629 4002964 (by decide +kernel)
theorem j15349 (r : Rules) (d : Data r) : r.good 814631 4038184 807637 814632 40200 :=
  r.join (g64512_64768_1_4 r d) (g64768_65024_1_4 r d) 814631 4038184 (by decide +kernel)
theorem j15350 (r : Rules) (d : Data r) : r.good 817519 4038184 807637 817520 56617 :=
  r.join (j15349 r d) (g65024_65233_1_4 r d) 817519 4038184 (by decide +kernel)
theorem j15351 (r : Rules) (d : Data r) : r.good 817519 4002964 793769 817520 136941 :=
  r.join (j15348 r d) (j15350 r d) 817519 4002964 (by decide +kernel)
theorem j15352 (r : Rules) (d : Data r) : r.good 817519 4002964 766091 817520 297279 :=
  r.join (j15334 r d) (j15351 r d) 817519 4002964 (by decide +kernel)
theorem j15353 (r : Rules) (d : Data r) : r.good 817519 4002964 710557 817520 616656 :=
  r.join (j15306 r d) (j15352 r d) 817519 4002964 (by decide +kernel)
theorem j15354 (r : Rules) (d : Data r) : r.good 817519 4002964 600727 817520 1249748 :=
  r.join (j15262 r d) (j15353 r d) 817519 4002964 (by decide +kernel)
theorem j15355 (r : Rules) (d : Data r) : r.good 817519 4002964 386119 817520 2488295 :=
  r.join (j15190 r d) (j15354 r d) 817519 4002964 (by decide +kernel)
theorem j15356 (r : Rules) (d : Data r) : r.good 817519 833364 12821 817520 4627026 :=
  r.join (j15346 r d) (j15355 r d) 817519 833364 (by decide +kernel)
theorem block404 (r : Rules) (d : Data r) : r.cover 817521 833121 :=
  r.finish (j15356 r d) 817521 833121 64 (by decide +kernel)
theorem j15357 (r : Rules) (d : Data r) : r.good 17881 849094 13063 17882 25593 :=
  r.join (g1554_1792_1_64 r d) (g1792_2048_1_64 r d) 17881 849094 (by decide +kernel)
theorem j15358 (r : Rules) (d : Data r) : r.good 38891 849094 13063 38892 141913 :=
  r.join (j15357 r d) (j13429 r d) 38891 849094 (by decide +kernel)
theorem j15359 (r : Rules) (d : Data r) : r.good 84047 849094 13063 84048 398146 :=
  r.join (j15358 r d) (j13445 r d) 84047 849094 (by decide +kernel)
theorem j15360 (r : Rules) (d : Data r) : r.good 180511 849094 13063 180512 952943 :=
  r.join (j15359 r d) (j13477 r d) 180511 849094 (by decide +kernel)
theorem j15361 (r : Rules) (d : Data r) : r.good 386117 849094 13063 386118 2137310 :=
  r.join (j15360 r d) (j14370 r d) 386117 849094 (by decide +kernel)
theorem j15362 (r : Rules) (d : Data r) : r.good 821647 4073164 814633 821648 40226 :=
  r.join (g65024_65280_1_4 r d) (g65280_65536_1_4 r d) 821647 4073164 (by decide +kernel)
theorem j15363 (r : Rules) (d : Data r) : r.good 821647 4038184 807637 821648 80426 :=
  r.join (j15349 r d) (j15362 r d) 821647 4038184 (by decide +kernel)
theorem j15364 (r : Rules) (d : Data r) : r.good 821647 4002964 793769 821648 160750 :=
  r.join (j15348 r d) (j15363 r d) 821647 4002964 (by decide +kernel)
theorem j15365 (r : Rules) (d : Data r) : r.good 821647 4002964 766091 821648 321088 :=
  r.join (j15334 r d) (j15364 r d) 821647 4002964 (by decide +kernel)
theorem j15366 (r : Rules) (d : Data r) : r.good 821647 4002964 710557 821648 640465 :=
  r.join (j15306 r d) (j15365 r d) 821647 4002964 (by decide +kernel)
theorem j15367 (r : Rules) (d : Data r) : r.good 821647 4002964 600727 821648 1273557 :=
  r.join (j15262 r d) (j15366 r d) 821647 4002964 (by decide +kernel)
theorem j15368 (r : Rules) (d : Data r) : r.good 821647 4002964 386119 821648 2512104 :=
  r.join (j15190 r d) (j15367 r d) 821647 4002964 (by decide +kernel)
theorem j15369 (r : Rules) (d : Data r) : r.good 821647 849094 13063 821648 4649414 :=
  r.join (j15361 r d) (j15368 r d) 821647 849094 (by decide +kernel)
theorem j15370 (r : Rules) (d : Data r) : r.good 828383 4108254 821651 828384 40250 :=
  r.join (g65536_65792_1_4 r d) (g65792_66048_1_4 r d) 828383 4108254 (by decide +kernel)
theorem j15371 (r : Rules) (d : Data r) : r.good 833117 4141984 828397 833118 28079 :=
  r.join (g66048_66304_1_4 r d) (g66304_66405_1_4 r d) 833117 4141984 (by decide +kernel)
theorem j15372 (r : Rules) (d : Data r) : r.good 833117 4108254 821651 833118 68329 :=
  r.join (j15370 r d) (j15371 r d) 833117 4108254 (by decide +kernel)
theorem j15373 (r : Rules) (d : Data r) : r.good 833117 849094 13063 833118 4717743 :=
  r.join (j15369 r d) (j15372 r d) 833117 849094 (by decide +kernel)
theorem block405 (r : Rules) (d : Data r) : r.cover 833122 848721 :=
  r.finish (j15373 r d) 833122 848721 64 (by decide +kernel)
theorem j15374 (r : Rules) (d : Data r) : r.good 17881 865084 13309 17882 24334 :=
  r.join (g1578_1792_1_64 r d) (g1792_2048_1_64 r d) 17881 865084 (by decide +kernel)
theorem j15375 (r : Rules) (d : Data r) : r.good 38891 865084 13309 38892 140654 :=
  r.join (j15374 r d) (j13429 r d) 38891 865084 (by decide +kernel)
theorem j15376 (r : Rules) (d : Data r) : r.good 84047 865084 13309 84048 396887 :=
  r.join (j15375 r d) (j13445 r d) 84047 865084 (by decide +kernel)
theorem j15377 (r : Rules) (d : Data r) : r.good 180511 865084 13309 180512 951684 :=
  r.join (j15376 r d) (j13477 r d) 180511 865084 (by decide +kernel)
theorem j15378 (r : Rules) (d : Data r) : r.good 386117 865084 13309 386118 2136051 :=
  r.join (j15377 r d) (j14370 r d) 386117 865084 (by decide +kernel)
theorem j15379 (r : Rules) (d : Data r) : r.good 821647 865084 13309 821648 4648155 :=
  r.join (j15378 r d) (j15368 r d) 821647 865084 (by decide +kernel)
theorem j15380 (r : Rules) (d : Data r) : r.good 835441 4141984 828397 835442 40275 :=
  r.join (g66048_66304_1_4 r d) (g66304_66560_1_4 r d) 835441 4141984 (by decide +kernel)
theorem j15381 (r : Rules) (d : Data r) : r.good 835441 4108254 821651 835442 80525 :=
  r.join (j15370 r d) (j15380 r d) 835441 4108254 (by decide +kernel)
theorem j15382 (r : Rules) (d : Data r) : r.good 842473 4177254 835451 842474 40300 :=
  r.join (g66560_66816_1_4 r d) (g66816_67072_1_4 r d) 842473 4177254 (by decide +kernel)
theorem j15383 (r : Rules) (d : Data r) : r.good 848713 4212384 842477 848714 35519 :=
  r.join (g67072_67328_1_4 r d) (g67328_67523_1_4 r d) 848713 4212384 (by decide +kernel)
theorem j15384 (r : Rules) (d : Data r) : r.good 848713 4177254 835451 848714 75819 :=
  r.join (j15382 r d) (j15383 r d) 848713 4177254 (by decide +kernel)
theorem j15385 (r : Rules) (d : Data r) : r.good 848713 4108254 821651 848714 156344 :=
  r.join (j15381 r d) (j15384 r d) 848713 4108254 (by decide +kernel)
theorem j15386 (r : Rules) (d : Data r) : r.good 848713 865084 13309 848714 4804499 :=
  r.join (j15379 r d) (j15385 r d) 848713 865084 (by decide +kernel)
theorem block406 (r : Rules) (d : Data r) : r.cover 848722 864321 :=
  r.finish (j15386 r d) 848722 864321 64 (by decide +kernel)
theorem j15387 (r : Rules) (d : Data r) : r.good 17881 880944 13553 17882 23127 :=
  r.join (g1602_1792_1_64 r d) (g1792_2048_1_64 r d) 17881 880944 (by decide +kernel)
theorem j15388 (r : Rules) (d : Data r) : r.good 38891 880944 13553 38892 139447 :=
  r.join (j15387 r d) (j13429 r d) 38891 880944 (by decide +kernel)
theorem j15389 (r : Rules) (d : Data r) : r.good 84047 880944 13553 84048 395680 :=
  r.join (j15388 r d) (j13445 r d) 84047 880944 (by decide +kernel)
theorem j15390 (r : Rules) (d : Data r) : r.good 180511 880944 13553 180512 950477 :=
  r.join (j15389 r d) (j13477 r d) 180511 880944 (by decide +kernel)
theorem j15391 (r : Rules) (d : Data r) : r.good 386117 880944 13553 386118 2134844 :=
  r.join (j15390 r d) (j14370 r d) 386117 880944 (by decide +kernel)
theorem j15392 (r : Rules) (d : Data r) : r.good 821647 880944 13553 821648 4646948 :=
  r.join (j15391 r d) (j15368 r d) 821647 880944 (by decide +kernel)
theorem j15393 (r : Rules) (d : Data r) : r.good 849539 4212384 842477 849540 40325 :=
  r.join (g67072_67328_1_4 r d) (g67328_67584_1_4 r d) 849539 4212384 (by decide +kernel)
theorem j15394 (r : Rules) (d : Data r) : r.good 849539 4177254 835451 849540 80625 :=
  r.join (j15382 r d) (j15393 r d) 849539 4177254 (by decide +kernel)
theorem j15395 (r : Rules) (d : Data r) : r.good 849539 4108254 821651 849540 161150 :=
  r.join (j15381 r d) (j15394 r d) 849539 4108254 (by decide +kernel)
theorem j15396 (r : Rules) (d : Data r) : r.good 856637 4247854 849571 856638 40350 :=
  r.join (g67584_67840_1_4 r d) (g67840_68096_1_4 r d) 856637 4247854 (by decide +kernel)
theorem j15397 (r : Rules) (d : Data r) : r.good 863633 4283244 856649 863634 40374 :=
  r.join (g68096_68352_1_4 r d) (g68352_68608_1_4 r d) 863633 4283244 (by decide +kernel)
theorem j15398 (r : Rules) (d : Data r) : r.good 863633 4247854 849571 863634 80724 :=
  r.join (j15396 r d) (j15397 r d) 863633 4247854 (by decide +kernel)
theorem j15399 (r : Rules) (d : Data r) : r.good 864319 4247854 849571 864320 85378 :=
  r.join (j15398 r d) (g68608_68667_1_4 r d) 864319 4247854 (by decide +kernel)
theorem j15400 (r : Rules) (d : Data r) : r.good 864319 4108254 821651 864320 246528 :=
  r.join (j15395 r d) (j15399 r d) 864319 4108254 (by decide +kernel)
theorem j15401 (r : Rules) (d : Data r) : r.good 864319 880944 13553 864320 4893476 :=
  r.join (j15392 r d) (j15400 r d) 864319 880944 (by decide +kernel)
theorem block407 (r : Rules) (d : Data r) : r.cover 864322 879921 :=
  r.finish (j15401 r d) 864322 879921 64 (by decide +kernel)
theorem j15402 (r : Rules) (d : Data r) : r.good 17881 895764 13781 17882 21699 :=
  r.join (g1628_1792_1_64 r d) (g1792_2048_1_64 r d) 17881 895764 (by decide +kernel)
theorem j15403 (r : Rules) (d : Data r) : r.good 38891 895764 13781 38892 138019 :=
  r.join (j15402 r d) (j13429 r d) 38891 895764 (by decide +kernel)
theorem j15404 (r : Rules) (d : Data r) : r.good 84047 895764 13781 84048 394252 :=
  r.join (j15403 r d) (j13445 r d) 84047 895764 (by decide +kernel)
theorem j15405 (r : Rules) (d : Data r) : r.good 180511 895764 13781 180512 949049 :=
  r.join (j15404 r d) (j13477 r d) 180511 895764 (by decide +kernel)
theorem j15406 (r : Rules) (d : Data r) : r.good 386117 895764 13781 386118 2133416 :=
  r.join (j15405 r d) (j14370 r d) 386117 895764 (by decide +kernel)
theorem j15407 (r : Rules) (d : Data r) : r.good 821647 895764 13781 821648 4645520 :=
  r.join (j15406 r d) (j15368 r d) 821647 895764 (by decide +kernel)
theorem j15408 (r : Rules) (d : Data r) : r.good 870301 4318204 863641 870302 40397 :=
  r.join (g68608_68864_1_4 r d) (g68864_69120_1_4 r d) 870301 4318204 (by decide +kernel)
theorem j15409 (r : Rules) (d : Data r) : r.good 877397 4351614 870323 877398 40420 :=
  r.join (g69120_69376_1_4 r d) (g69376_69632_1_4 r d) 877397 4351614 (by decide +kernel)
theorem j15410 (r : Rules) (d : Data r) : r.good 877397 4318204 863641 877398 80817 :=
  r.join (j15408 r d) (j15409 r d) 877397 4318204 (by decide +kernel)
theorem j15411 (r : Rules) (d : Data r) : r.good 877397 4247854 849571 877398 161541 :=
  r.join (j15398 r d) (j15410 r d) 877397 4247854 (by decide +kernel)
theorem j15412 (r : Rules) (d : Data r) : r.good 877397 4108254 821651 877398 322691 :=
  r.join (j15395 r d) (j15411 r d) 877397 4108254 (by decide +kernel)
theorem j15413 (r : Rules) (d : Data r) : r.good 879919 4108254 821651 879920 337302 :=
  r.join (j15412 r d) (g69632_69817_1_4 r d) 879919 4108254 (by decide +kernel)
theorem j15414 (r : Rules) (d : Data r) : r.good 879919 895764 13781 879920 4982822 :=
  r.join (j15407 r d) (j15413 r d) 879919 895764 (by decide +kernel)
theorem block408 (r : Rules) (d : Data r) : r.cover 879922 895522 :=
  r.finish (j15414 r d) 879922 895522 64 (by decide +kernel)
theorem j15415 (r : Rules) (d : Data r) : r.good 17881 911884 14029 17882 20543 :=
  r.join (g1653_1792_1_64 r d) (g1792_2048_1_64 r d) 17881 911884 (by decide +kernel)
theorem j15416 (r : Rules) (d : Data r) : r.good 38891 911884 14029 38892 136863 :=
  r.join (j15415 r d) (j13429 r d) 38891 911884 (by decide +kernel)
theorem j15417 (r : Rules) (d : Data r) : r.good 84047 911884 14029 84048 393096 :=
  r.join (j15416 r d) (j13445 r d) 84047 911884 (by decide +kernel)
theorem j15418 (r : Rules) (d : Data r) : r.good 180511 911884 14029 180512 947893 :=
  r.join (j15417 r d) (j13477 r d) 180511 911884 (by decide +kernel)
theorem j15419 (r : Rules) (d : Data r) : r.good 386117 911884 14029 386118 2132260 :=
  r.join (j15418 r d) (j14370 r d) 386117 911884 (by decide +kernel)
theorem j15420 (r : Rules) (d : Data r) : r.good 821647 911884 14029 821648 4644364 :=
  r.join (j15419 r d) (j15368 r d) 821647 911884 (by decide +kernel)
theorem j15421 (r : Rules) (d : Data r) : r.good 884353 4386994 877399 884354 40444 :=
  r.join (g69632_69888_1_4 r d) (g69888_70144_1_4 r d) 884353 4386994 (by decide +kernel)
theorem j15422 (r : Rules) (d : Data r) : r.good 891491 4421814 884363 891492 40468 :=
  r.join (g70144_70400_1_4 r d) (g70400_70656_1_4 r d) 891491 4421814 (by decide +kernel)
theorem j15423 (r : Rules) (d : Data r) : r.good 891491 4386994 877399 891492 80912 :=
  r.join (j15421 r d) (j15422 r d) 891491 4386994 (by decide +kernel)
theorem j15424 (r : Rules) (d : Data r) : r.good 895507 4457464 891493 895508 23880 :=
  r.join (g70656_70912_1_4 r d) (g70912_70958_1_4 r d) 895507 4457464 (by decide +kernel)
theorem j15425 (r : Rules) (d : Data r) : r.good 895507 4386994 877399 895508 104792 :=
  r.join (j15423 r d) (j15424 r d) 895507 4386994 (by decide +kernel)
theorem j15426 (r : Rules) (d : Data r) : r.good 895507 4108254 821651 895508 427483 :=
  r.join (j15412 r d) (j15425 r d) 895507 4108254 (by decide +kernel)
theorem j15427 (r : Rules) (d : Data r) : r.good 895507 911884 14029 895508 5071847 :=
  r.join (j15420 r d) (j15426 r d) 895507 911884 (by decide +kernel)
theorem block409 (r : Rules) (d : Data r) : r.cover 895523 911122 :=
  r.finish (j15427 r d) 895523 911122 64 (by decide +kernel)
theorem j15428 (r : Rules) (d : Data r) : r.good 17881 928264 14281 17882 19440 :=
  r.join (g1674_1792_1_64 r d) (g1792_2048_1_64 r d) 17881 928264 (by decide +kernel)
theorem j15429 (r : Rules) (d : Data r) : r.good 38891 928264 14281 38892 135760 :=
  r.join (j15428 r d) (j13429 r d) 38891 928264 (by decide +kernel)
theorem j15430 (r : Rules) (d : Data r) : r.good 84047 928264 14281 84048 391993 :=
  r.join (j15429 r d) (j13445 r d) 84047 928264 (by decide +kernel)
theorem j15431 (r : Rules) (d : Data r) : r.good 180511 928264 14281 180512 946790 :=
  r.join (j15430 r d) (j13477 r d) 180511 928264 (by decide +kernel)
theorem j15432 (r : Rules) (d : Data r) : r.good 386117 928264 14281 386118 2131157 :=
  r.join (j15431 r d) (j14370 r d) 386117 928264 (by decide +kernel)
theorem j15433 (r : Rules) (d : Data r) : r.good 821647 928264 14281 821648 4643261 :=
  r.join (j15432 r d) (j15368 r d) 821647 928264 (by decide +kernel)
theorem j15434 (r : Rules) (d : Data r) : r.good 898361 4457464 891493 898362 40490 :=
  r.join (g70656_70912_1_4 r d) (g70912_71168_1_4 r d) 898361 4457464 (by decide +kernel)
theorem j15435 (r : Rules) (d : Data r) : r.good 905651 4491844 898369 905652 40514 :=
  r.join (g71168_71424_1_4 r d) (g71424_71680_1_4 r d) 905651 4491844 (by decide +kernel)
theorem j15436 (r : Rules) (d : Data r) : r.good 905651 4457464 891493 905652 81004 :=
  r.join (j15434 r d) (j15435 r d) 905651 4457464 (by decide +kernel)
theorem j15437 (r : Rules) (d : Data r) : r.good 905651 4386994 877399 905652 161916 :=
  r.join (j15423 r d) (j15436 r d) 905651 4386994 (by decide +kernel)
theorem j15438 (r : Rules) (d : Data r) : r.good 911111 4528294 905659 911112 33093 :=
  r.join (g71680_71936_1_4 r d) (g71936_72098_1_4 r d) 911111 4528294 (by decide +kernel)
theorem j15439 (r : Rules) (d : Data r) : r.good 911111 4386994 877399 911112 195009 :=
  r.join (j15437 r d) (j15438 r d) 911111 4386994 (by decide +kernel)
theorem j15440 (r : Rules) (d : Data r) : r.good 911111 4108254 821651 911112 517700 :=
  r.join (j15412 r d) (j15439 r d) 911111 4108254 (by decide +kernel)
theorem j15441 (r : Rules) (d : Data r) : r.good 911111 928264 14281 911112 5160961 :=
  r.join (j15433 r d) (j15440 r d) 911111 928264 (by decide +kernel)
theorem block410 (r : Rules) (d : Data r) : r.cover 911123 926723 :=
  r.finish (j15441 r d) 911123 926723 64 (by decide +kernel)
theorem j15442 (r : Rules) (d : Data r) : r.good 17881 942694 14503 17882 18224 :=
  r.join (g1697_1792_1_64 r d) (g1792_2048_1_64 r d) 17881 942694 (by decide +kernel)
theorem j15443 (r : Rules) (d : Data r) : r.good 38891 942694 14503 38892 134544 :=
  r.join (j15442 r d) (j13429 r d) 38891 942694 (by decide +kernel)
theorem j15444 (r : Rules) (d : Data r) : r.good 84047 942694 14503 84048 390777 :=
  r.join (j15443 r d) (j13445 r d) 84047 942694 (by decide +kernel)
theorem j15445 (r : Rules) (d : Data r) : r.good 180511 942694 14503 180512 945574 :=
  r.join (j15444 r d) (j13477 r d) 180511 942694 (by decide +kernel)
theorem j15446 (r : Rules) (d : Data r) : r.good 386117 942694 14503 386118 2129941 :=
  r.join (j15445 r d) (j14370 r d) 386117 942694 (by decide +kernel)
theorem j15447 (r : Rules) (d : Data r) : r.good 821647 942694 14503 821648 4642045 :=
  r.join (j15446 r d) (j15368 r d) 821647 942694 (by decide +kernel)
theorem j15448 (r : Rules) (d : Data r) : r.good 912367 4528294 905659 912368 40537 :=
  r.join (g71680_71936_1_4 r d) (g71936_72192_1_4 r d) 912367 4528294 (by decide +kernel)
theorem j15449 (r : Rules) (d : Data r) : r.good 919591 4561954 912391 919592 40560 :=
  r.join (g72192_72448_1_4 r d) (g72448_72704_1_4 r d) 919591 4561954 (by decide +kernel)
theorem j15450 (r : Rules) (d : Data r) : r.good 919591 4528294 905659 919592 81097 :=
  r.join (j15448 r d) (j15449 r d) 919591 4528294 (by decide +kernel)
theorem j15451 (r : Rules) (d : Data r) : r.good 926399 4598064 919613 926400 40582 :=
  r.join (g72704_72960_1_4 r d) (g72960_73216_1_4 r d) 926399 4598064 (by decide +kernel)
theorem j15452 (r : Rules) (d : Data r) : r.good 926707 4598064 919613 926708 42564 :=
  r.join (j15451 r d) (g73216_73241_1_4 r d) 926707 4598064 (by decide +kernel)
theorem j15453 (r : Rules) (d : Data r) : r.good 926707 4528294 905659 926708 123661 :=
  r.join (j15450 r d) (j15452 r d) 926707 4528294 (by decide +kernel)
theorem j15454 (r : Rules) (d : Data r) : r.good 926707 4386994 877399 926708 285577 :=
  r.join (j15437 r d) (j15453 r d) 926707 4386994 (by decide +kernel)
theorem j15455 (r : Rules) (d : Data r) : r.good 926707 4108254 821651 926708 608268 :=
  r.join (j15412 r d) (j15454 r d) 926707 4108254 (by decide +kernel)
theorem j15456 (r : Rules) (d : Data r) : r.good 926707 942694 14503 926708 5250313 :=
  r.join (j15447 r d) (j15455 r d) 926707 942694 (by decide +kernel)
theorem block411 (r : Rules) (d : Data r) : r.cover 926724 942323 :=
  r.finish (j15456 r d) 926724 942323 64 (by decide +kernel)
theorem j15457 (r : Rules) (d : Data r) : r.good 17881 958164 14741 17882 16841 :=
  r.join (g1724_1792_1_64 r d) (g1792_2048_1_64 r d) 17881 958164 (by decide +kernel)
theorem j15458 (r : Rules) (d : Data r) : r.good 38891 958164 14741 38892 133161 :=
  r.join (j15457 r d) (j13429 r d) 38891 958164 (by decide +kernel)
theorem j15459 (r : Rules) (d : Data r) : r.good 84047 958164 14741 84048 389394 :=
  r.join (j15458 r d) (j13445 r d) 84047 958164 (by decide +kernel)
theorem j15460 (r : Rules) (d : Data r) : r.good 180511 958164 14741 180512 944191 :=
  r.join (j15459 r d) (j13477 r d) 180511 958164 (by decide +kernel)
theorem j15461 (r : Rules) (d : Data r) : r.good 386117 958164 14741 386118 2128558 :=
  r.join (j15460 r d) (j14370 r d) 386117 958164 (by decide +kernel)
theorem j15462 (r : Rules) (d : Data r) : r.good 821647 958164 14741 821648 4640662 :=
  r.join (j15461 r d) (j15368 r d) 821647 958164 (by decide +kernel)
theorem j15463 (r : Rules) (d : Data r) : r.good 933643 4632054 926411 933644 40604 :=
  r.join (g73216_73472_1_4 r d) (g73472_73728_1_4 r d) 933643 4632054 (by decide +kernel)
theorem j15464 (r : Rules) (d : Data r) : r.good 933643 4598064 919613 933644 81186 :=
  r.join (j15451 r d) (j15463 r d) 933643 4598064 (by decide +kernel)
theorem j15465 (r : Rules) (d : Data r) : r.good 933643 4528294 905659 933644 162283 :=
  r.join (j15450 r d) (j15464 r d) 933643 4528294 (by decide +kernel)
theorem j15466 (r : Rules) (d : Data r) : r.good 933643 4386994 877399 933644 324199 :=
  r.join (j15437 r d) (j15465 r d) 933643 4386994 (by decide +kernel)
theorem j15467 (r : Rules) (d : Data r) : r.good 933643 4108254 821651 933644 646890 :=
  r.join (j15412 r d) (j15466 r d) 933643 4108254 (by decide +kernel)
theorem j15468 (r : Rules) (d : Data r) : r.good 940739 4668244 933649 940740 40627 :=
  r.join (g73728_73984_1_4 r d) (g73984_74240_1_4 r d) 940739 4668244 (by decide +kernel)
theorem j15469 (r : Rules) (d : Data r) : r.good 942317 4668244 933649 942318 50628 :=
  r.join (j15468 r d) (g74240_74366_1_4 r d) 942317 4668244 (by decide +kernel)
theorem j15470 (r : Rules) (d : Data r) : r.good 942317 4108254 821651 942318 697518 :=
  r.join (j15467 r d) (j15469 r d) 942317 4108254 (by decide +kernel)
theorem j15471 (r : Rules) (d : Data r) : r.good 942317 958164 14741 942318 5338180 :=
  r.join (j15462 r d) (j15470 r d) 942317 958164 (by decide +kernel)
theorem block412 (r : Rules) (d : Data r) : r.cover 942324 957924 :=
  r.finish (j15471 r d) 942324 957924 64 (by decide +kernel)
theorem j15472 (r : Rules) (d : Data r) : r.good 17881 973894 14983 17882 15344 :=
  r.join (g1752_1792_1_64 r d) (g1792_2048_1_64 r d) 17881 973894 (by decide +kernel)
theorem j15473 (r : Rules) (d : Data r) : r.good 38891 973894 14983 38892 131664 :=
  r.join (j15472 r d) (j13429 r d) 38891 973894 (by decide +kernel)
theorem j15474 (r : Rules) (d : Data r) : r.good 84047 973894 14983 84048 387897 :=
  r.join (j15473 r d) (j13445 r d) 84047 973894 (by decide +kernel)
theorem j15475 (r : Rules) (d : Data r) : r.good 180511 973894 14983 180512 942694 :=
  r.join (j15474 r d) (j13477 r d) 180511 973894 (by decide +kernel)
theorem j15476 (r : Rules) (d : Data r) : r.good 386117 973894 14983 386118 2127061 :=
  r.join (j15475 r d) (j14370 r d) 386117 973894 (by decide +kernel)
theorem j15477 (r : Rules) (d : Data r) : r.good 821647 973894 14983 821648 4639165 :=
  r.join (j15476 r d) (j15368 r d) 821647 973894 (by decide +kernel)
theorem j15478 (r : Rules) (d : Data r) : r.good 947819 4703794 940759 947820 40649 :=
  r.join (g74240_74496_1_4 r d) (g74496_74752_1_4 r d) 947819 4703794 (by decide +kernel)
theorem j15479 (r : Rules) (d : Data r) : r.good 947819 4668244 933649 947820 81276 :=
  r.join (j15468 r d) (j15478 r d) 947819 4668244 (by decide +kernel)
theorem j15480 (r : Rules) (d : Data r) : r.good 954971 4739164 947833 954972 40672 :=
  r.join (g74752_75008_1_4 r d) (g75008_75264_1_4 r d) 954971 4739164 (by decide +kernel)
theorem j15481 (r : Rules) (d : Data r) : r.good 957917 4739164 947833 957918 56645 :=
  r.join (j15480 r d) (g75264_75465_1_4 r d) 957917 4739164 (by decide +kernel)
theorem j15482 (r : Rules) (d : Data r) : r.good 957917 4668244 933649 957918 137921 :=
  r.join (j15479 r d) (j15481 r d) 957917 4668244 (by decide +kernel)
theorem j15483 (r : Rules) (d : Data r) : r.good 957917 4108254 821651 957918 784811 :=
  r.join (j15467 r d) (j15482 r d) 957917 4108254 (by decide +kernel)
theorem j15484 (r : Rules) (d : Data r) : r.good 957917 973894 14983 957918 5423976 :=
  r.join (j15477 r d) (j15483 r d) 957917 973894 (by decide +kernel)
theorem block413 (r : Rules) (d : Data r) : r.cover 957925 973524 :=
  r.finish (j15484 r d) 957925 973524 64 (by decide +kernel)
theorem j15485 (r : Rules) (d : Data r) : r.good 17881 989754 15227 17882 14178 :=
  r.join (g1775_1792_1_64 r d) (g1792_2048_1_64 r d) 17881 989754 (by decide +kernel)
theorem j15486 (r : Rules) (d : Data r) : r.good 38891 989754 15227 38892 130498 :=
  r.join (j15485 r d) (j13429 r d) 38891 989754 (by decide +kernel)
theorem j15487 (r : Rules) (d : Data r) : r.good 84047 989754 15227 84048 386731 :=
  r.join (j15486 r d) (j13445 r d) 84047 989754 (by decide +kernel)
theorem j15488 (r : Rules) (d : Data r) : r.good 180511 989754 15227 180512 941528 :=
  r.join (j15487 r d) (j13477 r d) 180511 989754 (by decide +kernel)
theorem j15489 (r : Rules) (d : Data r) : r.good 386117 989754 15227 386118 2125895 :=
  r.join (j15488 r d) (j14370 r d) 386117 989754 (by decide +kernel)
theorem j15490 (r : Rules) (d : Data r) : r.good 821647 989754 15227 821648 4637999 :=
  r.join (j15489 r d) (j15368 r d) 821647 989754 (by decide +kernel)
theorem j15491 (r : Rules) (d : Data r) : r.good 962033 4774864 954973 962034 40694 :=
  r.join (g75264_75520_1_4 r d) (g75520_75776_1_4 r d) 962033 4774864 (by decide +kernel)
theorem j15492 (r : Rules) (d : Data r) : r.good 962033 4739164 947833 962034 81366 :=
  r.join (j15480 r d) (j15491 r d) 962033 4739164 (by decide +kernel)
theorem j15493 (r : Rules) (d : Data r) : r.good 962033 4668244 933649 962034 162642 :=
  r.join (j15479 r d) (j15492 r d) 962033 4668244 (by decide +kernel)
theorem j15494 (r : Rules) (d : Data r) : r.good 969167 4810204 962041 969168 40715 :=
  r.join (g75776_76032_1_4 r d) (g76032_76288_1_4 r d) 969167 4810204 (by decide +kernel)
theorem j15495 (r : Rules) (d : Data r) : r.good 973523 4845894 969179 973524 25856 :=
  r.join (g76288_76544_1_4 r d) (g76544_76613_1_4 r d) 973523 4845894 (by decide +kernel)
theorem j15496 (r : Rules) (d : Data r) : r.good 973523 4810204 962041 973524 66571 :=
  r.join (j15494 r d) (j15495 r d) 973523 4810204 (by decide +kernel)
theorem j15497 (r : Rules) (d : Data r) : r.good 973523 4668244 933649 973524 229213 :=
  r.join (j15493 r d) (j15496 r d) 973523 4668244 (by decide +kernel)
theorem j15498 (r : Rules) (d : Data r) : r.good 973523 4108254 821651 973524 876103 :=
  r.join (j15467 r d) (j15497 r d) 973523 4108254 (by decide +kernel)
theorem j15499 (r : Rules) (d : Data r) : r.good 973523 989754 15227 973524 5514102 :=
  r.join (j15490 r d) (j15498 r d) 973523 989754 (by decide +kernel)
theorem block414 (r : Rules) (d : Data r) : r.cover 973525 989124 :=
  r.finish (j15499 r d) 973525 989124 64 (by decide +kernel)
theorem j15500 (r : Rules) (d : Data r) : r.good 38891 1004964 15461 38892 128996 :=
  r.join (g1804_2048_1_64 r d) (j13429 r d) 38891 1004964 (by decide +kernel)
theorem j15501 (r : Rules) (d : Data r) : r.good 84047 1004964 15461 84048 385229 :=
  r.join (j15500 r d) (j13445 r d) 84047 1004964 (by decide +kernel)
theorem j15502 (r : Rules) (d : Data r) : r.good 180511 1004964 15461 180512 940026 :=
  r.join (j15501 r d) (j13477 r d) 180511 1004964 (by decide +kernel)
theorem j15503 (r : Rules) (d : Data r) : r.good 386117 1004964 15461 386118 2124393 :=
  r.join (j15502 r d) (j14370 r d) 386117 1004964 (by decide +kernel)
theorem j15504 (r : Rules) (d : Data r) : r.good 821647 1004964 15461 821648 4636497 :=
  r.join (j15503 r d) (j15368 r d) 821647 1004964 (by decide +kernel)
theorem j15505 (r : Rules) (d : Data r) : r.good 976091 4845894 969179 976092 40737 :=
  r.join (g76288_76544_1_4 r d) (g76544_76800_1_4 r d) 976091 4845894 (by decide +kernel)
theorem j15506 (r : Rules) (d : Data r) : r.good 976091 4810204 962041 976092 81452 :=
  r.join (j15494 r d) (j15505 r d) 976091 4810204 (by decide +kernel)
theorem j15507 (r : Rules) (d : Data r) : r.good 983447 4880464 976093 983448 40758 :=
  r.join (g76800_77056_1_4 r d) (g77056_77312_1_4 r d) 983447 4880464 (by decide +kernel)
theorem j15508 (r : Rules) (d : Data r) : r.good 989123 4917244 983449 989124 31858 :=
  r.join (g77312_77568_1_4 r d) (g77568_77712_1_4 r d) 989123 4917244 (by decide +kernel)
theorem j15509 (r : Rules) (d : Data r) : r.good 989123 4880464 976093 989124 72616 :=
  r.join (j15507 r d) (j15508 r d) 989123 4880464 (by decide +kernel)
theorem j15510 (r : Rules) (d : Data r) : r.good 989123 4810204 962041 989124 154068 :=
  r.join (j15506 r d) (j15509 r d) 989123 4810204 (by decide +kernel)
theorem j15511 (r : Rules) (d : Data r) : r.good 989123 4668244 933649 989124 316710 :=
  r.join (j15493 r d) (j15510 r d) 989123 4668244 (by decide +kernel)
theorem j15512 (r : Rules) (d : Data r) : r.good 989123 4108254 821651 989124 963600 :=
  r.join (j15467 r d) (j15511 r d) 989123 4108254 (by decide +kernel)
theorem j15513 (r : Rules) (d : Data r) : r.good 989123 1004964 15461 989124 5600097 :=
  r.join (j15504 r d) (j15512 r d) 989123 1004964 (by decide +kernel)
theorem block415 (r : Rules) (d : Data r) : r.cover 989125 1004724 :=
  r.finish (j15513 r d) 989125 1004724 64 (by decide +kernel)
theorem j15514 (r : Rules) (d : Data r) : r.good 38891 1022254 15727 38892 127604 :=
  r.join (g1830_2048_1_64 r d) (j13429 r d) 38891 1022254 (by decide +kernel)
theorem j15515 (r : Rules) (d : Data r) : r.good 84047 1022254 15727 84048 383837 :=
  r.join (j15514 r d) (j13445 r d) 84047 1022254 (by decide +kernel)
theorem j15516 (r : Rules) (d : Data r) : r.good 180511 1022254 15727 180512 938634 :=
  r.join (j15515 r d) (j13477 r d) 180511 1022254 (by decide +kernel)
theorem j15517 (r : Rules) (d : Data r) : r.good 386117 1022254 15727 386118 2123001 :=
  r.join (j15516 r d) (j14370 r d) 386117 1022254 (by decide +kernel)
theorem j15518 (r : Rules) (d : Data r) : r.good 821647 1022254 15727 821648 4635105 :=
  r.join (j15517 r d) (j15368 r d) 821647 1022254 (by decide +kernel)
theorem j15519 (r : Rules) (d : Data r) : r.good 990637 4917244 983449 990638 40781 :=
  r.join (g77312_77568_1_4 r d) (g77568_77824_1_4 r d) 990637 4917244 (by decide +kernel)
theorem j15520 (r : Rules) (d : Data r) : r.good 990637 4880464 976093 990638 81539 :=
  r.join (j15507 r d) (j15519 r d) 990637 4880464 (by decide +kernel)
theorem j15521 (r : Rules) (d : Data r) : r.good 990637 4810204 962041 990638 162991 :=
  r.join (j15506 r d) (j15520 r d) 990637 4810204 (by decide +kernel)
theorem j15522 (r : Rules) (d : Data r) : r.good 990637 4668244 933649 990638 325633 :=
  r.join (j15493 r d) (j15521 r d) 990637 4668244 (by decide +kernel)
theorem j15523 (r : Rules) (d : Data r) : r.good 997693 4953214 990643 997694 40802 :=
  r.join (g77824_78080_1_4 r d) (g78080_78336_1_4 r d) 997693 4953214 (by decide +kernel)
theorem j15524 (r : Rules) (d : Data r) : r.good 1004677 4005067 997699 1004678 40823 :=
  r.join (g78336_78592_1_4 r d) (g78592_78848_1_3 r d) 1004677 4005067 (by decide +kernel)
theorem j15525 (r : Rules) (d : Data r) : r.good 1004677 4005067 990643 1004678 81625 :=
  r.join (j15523 r d) (j15524 r d) 1004677 4005067 (by decide +kernel)
theorem j15526 (r : Rules) (d : Data r) : r.good 1004723 4005067 990643 1004724 81784 :=
  r.join (j15525 r d) (g78848_78850_1_3 r d) 1004723 4005067 (by decide +kernel)
theorem j15527 (r : Rules) (d : Data r) : r.good 1004723 4005067 933649 1004724 407417 :=
  r.join (j15522 r d) (j15526 r d) 1004723 4005067 (by decide +kernel)
theorem j15528 (r : Rules) (d : Data r) : r.good 1004723 4005067 821651 1004724 1054307 :=
  r.join (j15467 r d) (j15527 r d) 1004723 4005067 (by decide +kernel)
theorem j15529 (r : Rules) (d : Data r) : r.good 1004723 1022254 15727 1004724 5689412 :=
  r.join (j15518 r d) (j15528 r d) 1004723 1022254 (by decide +kernel)
theorem block416 (r : Rules) (d : Data r) : r.cover 1004725 1020325 :=
  r.finish (j15529 r d) 1004725 1020325 64 (by decide +kernel)
theorem j15530 (r : Rules) (d : Data r) : r.good 38891 1037334 15959 38892 126376 :=
  r.join (g1857_2048_1_64 r d) (j13429 r d) 38891 1037334 (by decide +kernel)
theorem j15531 (r : Rules) (d : Data r) : r.good 84047 1037334 15959 84048 382609 :=
  r.join (j15530 r d) (j13445 r d) 84047 1037334 (by decide +kernel)
theorem j15532 (r : Rules) (d : Data r) : r.good 180511 1037334 15959 180512 937406 :=
  r.join (j15531 r d) (j13477 r d) 180511 1037334 (by decide +kernel)
theorem j15533 (r : Rules) (d : Data r) : r.good 386117 1037334 15959 386118 2121773 :=
  r.join (j15532 r d) (j14370 r d) 386117 1037334 (by decide +kernel)
theorem j15534 (r : Rules) (d : Data r) : r.good 821647 1037334 15959 821648 4633877 :=
  r.join (j15533 r d) (j15368 r d) 821647 1037334 (by decide +kernel)
theorem j15535 (r : Rules) (d : Data r) : r.good 1011601 4018747 1004687 1011602 40843 :=
  r.join (g78848_79104_1_3 r d) (g79104_79360_1_3 r d) 1011601 4018747 (by decide +kernel)
theorem j15536 (r : Rules) (d : Data r) : r.good 1018733 4046523 1011631 1018734 40863 :=
  r.join (g79360_79616_1_3 r d) (g79616_79872_1_3 r d) 1018733 4046523 (by decide +kernel)
theorem j15537 (r : Rules) (d : Data r) : r.good 1018733 4018747 1004687 1018734 81706 :=
  r.join (j15535 r d) (j15536 r d) 1018733 4018747 (by decide +kernel)
theorem j15538 (r : Rules) (d : Data r) : r.good 1018733 4005067 990643 1018734 163331 :=
  r.join (j15525 r d) (j15537 r d) 1018733 4005067 (by decide +kernel)
theorem j15539 (r : Rules) (d : Data r) : r.good 1020301 4005067 990643 1020302 173071 :=
  r.join (j15538 r d) (g79872_79994_1_3 r d) 1020301 4005067 (by decide +kernel)
theorem j15540 (r : Rules) (d : Data r) : r.good 1020301 4005067 933649 1020302 498704 :=
  r.join (j15522 r d) (j15539 r d) 1020301 4005067 (by decide +kernel)
theorem j15541 (r : Rules) (d : Data r) : r.good 1020301 4005067 821651 1020302 1145594 :=
  r.join (j15467 r d) (j15540 r d) 1020301 4005067 (by decide +kernel)
theorem j15542 (r : Rules) (d : Data r) : r.good 1020301 1037334 15959 1020302 5779471 :=
  r.join (j15534 r d) (j15541 r d) 1020301 1037334 (by decide +kernel)
theorem block417 (r : Rules) (d : Data r) : r.cover 1020326 1035925 :=
  r.finish (j15542 r d) 1020326 1035925 64 (by decide +kernel)
theorem j15543 (r : Rules) (d : Data r) : r.good 38891 1051894 16183 38892 125258 :=
  r.join (g1878_2048_1_64 r d) (j13429 r d) 38891 1051894 (by decide +kernel)
theorem j15544 (r : Rules) (d : Data r) : r.good 84047 1051894 16183 84048 381491 :=
  r.join (j15543 r d) (j13445 r d) 84047 1051894 (by decide +kernel)
theorem j15545 (r : Rules) (d : Data r) : r.good 180511 1051894 16183 180512 936288 :=
  r.join (j15544 r d) (j13477 r d) 180511 1051894 (by decide +kernel)
theorem j15546 (r : Rules) (d : Data r) : r.good 386117 1051894 16183 386118 2120655 :=
  r.join (j15545 r d) (j14370 r d) 386117 1051894 (by decide +kernel)
theorem j15547 (r : Rules) (d : Data r) : r.good 821647 1051894 16183 821648 4632759 :=
  r.join (j15546 r d) (j15368 r d) 821647 1051894 (by decide +kernel)
theorem j15548 (r : Rules) (d : Data r) : r.good 1025579 4075051 1018763 1025580 40883 :=
  r.join (g79872_80128_1_3 r d) (g80128_80384_1_3 r d) 1025579 4075051 (by decide +kernel)
theorem j15549 (r : Rules) (d : Data r) : r.good 1032841 4102443 1025611 1032842 40904 :=
  r.join (g80384_80640_1_3 r d) (g80640_80896_1_3 r d) 1032841 4102443 (by decide +kernel)
theorem j15550 (r : Rules) (d : Data r) : r.good 1032841 4075051 1018763 1032842 81787 :=
  r.join (j15548 r d) (j15549 r d) 1032841 4075051 (by decide +kernel)
theorem j15551 (r : Rules) (d : Data r) : r.good 1035917 4075051 1018763 1035918 99689 :=
  r.join (j15550 r d) (g80896_81120_1_3 r d) 1035917 4075051 (by decide +kernel)
theorem j15552 (r : Rules) (d : Data r) : r.good 1035917 4005067 990643 1035918 263020 :=
  r.join (j15538 r d) (j15551 r d) 1035917 4005067 (by decide +kernel)
theorem j15553 (r : Rules) (d : Data r) : r.good 1035917 4005067 933649 1035918 588653 :=
  r.join (j15522 r d) (j15552 r d) 1035917 4005067 (by decide +kernel)
theorem j15554 (r : Rules) (d : Data r) : r.good 1035917 4005067 821651 1035918 1235543 :=
  r.join (j15467 r d) (j15553 r d) 1035917 4005067 (by decide +kernel)
theorem j15555 (r : Rules) (d : Data r) : r.good 1035917 1051894 16183 1035918 5868302 :=
  r.join (j15547 r d) (j15554 r d) 1035917 1051894 (by decide +kernel)
theorem block418 (r : Rules) (d : Data r) : r.cover 1035926 1051526 :=
  r.finish (j15555 r d) 1035926 1051526 65 (by decide +kernel)
theorem j15556 (r : Rules) (d : Data r) : r.good 38891 1067364 16421 38892 124027 :=
  r.join (g1901_2048_1_64 r d) (j13429 r d) 38891 1067364 (by decide +kernel)
theorem j15557 (r : Rules) (d : Data r) : r.good 84047 1067364 16421 84048 380260 :=
  r.join (j15556 r d) (j13445 r d) 84047 1067364 (by decide +kernel)
theorem j15558 (r : Rules) (d : Data r) : r.good 180511 1067364 16421 180512 935057 :=
  r.join (j15557 r d) (j13477 r d) 180511 1067364 (by decide +kernel)
theorem j15559 (r : Rules) (d : Data r) : r.good 386117 1067364 16421 386118 2119424 :=
  r.join (j15558 r d) (j14370 r d) 386117 1067364 (by decide +kernel)
theorem j15560 (r : Rules) (d : Data r) : r.good 821647 1067364 16421 821648 4631528 :=
  r.join (j15559 r d) (j15368 r d) 821647 1067364 (by decide +kernel)
theorem j15561 (r : Rules) (d : Data r) : r.good 1040069 4131387 1032847 1040070 40925 :=
  r.join (g80896_81152_1_3 r d) (g81152_81408_1_3 r d) 1040069 4131387 (by decide +kernel)
theorem j15562 (r : Rules) (d : Data r) : r.good 1047127 4160283 1040071 1047128 40945 :=
  r.join (g81408_81664_1_3 r d) (g81664_81920_1_3 r d) 1047127 4160283 (by decide +kernel)
theorem j15563 (r : Rules) (d : Data r) : r.good 1047127 4131387 1032847 1047128 81870 :=
  r.join (j15561 r d) (j15562 r d) 1047127 4131387 (by decide +kernel)
theorem j15564 (r : Rules) (d : Data r) : r.good 1047127 4075051 1018763 1047128 163657 :=
  r.join (j15550 r d) (j15563 r d) 1047127 4075051 (by decide +kernel)
theorem j15565 (r : Rules) (d : Data r) : r.good 1047127 4005067 990643 1047128 326988 :=
  r.join (j15538 r d) (j15564 r d) 1047127 4005067 (by decide +kernel)
theorem j15566 (r : Rules) (d : Data r) : r.good 1047127 4005067 933649 1047128 652621 :=
  r.join (j15522 r d) (j15565 r d) 1047127 4005067 (by decide +kernel)
theorem j15567 (r : Rules) (d : Data r) : r.good 1047127 4005067 821651 1047128 1299511 :=
  r.join (j15467 r d) (j15566 r d) 1047127 4005067 (by decide +kernel)
theorem j15568 (r : Rules) (d : Data r) : r.good 1051507 4188523 1047131 1051508 24800 :=
  r.join (g81920_82176_1_3 r d) (g82176_82230_1_3 r d) 1051507 4188523 (by decide +kernel)
theorem j15569 (r : Rules) (d : Data r) : r.good 1051507 4005067 821651 1051508 1324311 :=
  r.join (j15567 r d) (j15568 r d) 1051507 4005067 (by decide +kernel)
theorem j15570 (r : Rules) (d : Data r) : r.good 1051507 1067364 16421 1051508 5955839 :=
  r.join (j15560 r d) (j15569 r d) 1051507 1067364 (by decide +kernel)
theorem block419 (r : Rules) (d : Data r) : r.cover 1051527 1067126 :=
  r.finish (j15570 r d) 1051527 1067126 65 (by decide +kernel)
theorem j15571 (r : Rules) (d : Data r) : r.good 38891 1082964 16661 38892 122682 :=
  r.join (g1926_2048_1_64 r d) (j13429 r d) 38891 1082964 (by decide +kernel)
theorem j15572 (r : Rules) (d : Data r) : r.good 84047 1082964 16661 84048 378915 :=
  r.join (j15571 r d) (j13445 r d) 84047 1082964 (by decide +kernel)
theorem j15573 (r : Rules) (d : Data r) : r.good 180511 1082964 16661 180512 933712 :=
  r.join (j15572 r d) (j13477 r d) 180511 1082964 (by decide +kernel)
theorem j15574 (r : Rules) (d : Data r) : r.good 386117 1082964 16661 386118 2118079 :=
  r.join (j15573 r d) (j14370 r d) 386117 1082964 (by decide +kernel)
theorem j15575 (r : Rules) (d : Data r) : r.good 821647 1082964 16661 821648 4630183 :=
  r.join (j15574 r d) (j15368 r d) 821647 1082964 (by decide +kernel)
theorem j15576 (r : Rules) (d : Data r) : r.good 1054363 4188523 1047131 1054364 40965 :=
  r.join (g81920_82176_1_3 r d) (g82176_82432_1_3 r d) 1054363 4188523 (by decide +kernel)
theorem j15577 (r : Rules) (d : Data r) : r.good 1061623 4217475 1054369 1061624 40985 :=
  r.join (g82432_82688_1_3 r d) (g82688_82944_1_3 r d) 1061623 4217475 (by decide +kernel)
theorem j15578 (r : Rules) (d : Data r) : r.good 1061623 4188523 1047131 1061624 81950 :=
  r.join (j15576 r d) (j15577 r d) 1061623 4188523 (by decide +kernel)
theorem j15579 (r : Rules) (d : Data r) : r.good 1067083 4246515 1061629 1067084 31152 :=
  r.join (g82944_83200_1_3 r d) (g83200_83333_1_3 r d) 1067083 4246515 (by decide +kernel)
theorem j15580 (r : Rules) (d : Data r) : r.good 1067083 4188523 1047131 1067084 113102 :=
  r.join (j15578 r d) (j15579 r d) 1067083 4188523 (by decide +kernel)
theorem j15581 (r : Rules) (d : Data r) : r.good 1067083 4005067 821651 1067084 1412613 :=
  r.join (j15567 r d) (j15580 r d) 1067083 4005067 (by decide +kernel)
theorem j15582 (r : Rules) (d : Data r) : r.good 1067083 1082964 16661 1067084 6042796 :=
  r.join (j15575 r d) (j15581 r d) 1067083 1082964 (by decide +kernel)
theorem block420 (r : Rules) (d : Data r) : r.cover 1067127 1082727 :=
  r.finish (j15582 r d) 1067127 1082727 65 (by decide +kernel)
theorem j15583 (r : Rules) (d : Data r) : r.good 38891 1098564 16901 38892 121615 :=
  r.join (g1947_2048_1_64 r d) (j13429 r d) 38891 1098564 (by decide +kernel)
theorem j15584 (r : Rules) (d : Data r) : r.good 84047 1098564 16901 84048 377848 :=
  r.join (j15583 r d) (j13445 r d) 84047 1098564 (by decide +kernel)
theorem j15585 (r : Rules) (d : Data r) : r.good 180511 1098564 16901 180512 932645 :=
  r.join (j15584 r d) (j13477 r d) 180511 1098564 (by decide +kernel)
theorem j15586 (r : Rules) (d : Data r) : r.good 386117 1098564 16901 386118 2117012 :=
  r.join (j15585 r d) (j14370 r d) 386117 1098564 (by decide +kernel)
theorem j15587 (r : Rules) (d : Data r) : r.good 821647 1098564 16901 821648 4629116 :=
  r.join (j15586 r d) (j15368 r d) 821647 1098564 (by decide +kernel)
theorem j15588 (r : Rules) (d : Data r) : r.good 1068757 4246515 1061629 1068758 41005 :=
  r.join (g82944_83200_1_3 r d) (g83200_83456_1_3 r d) 1068757 4246515 (by decide +kernel)
theorem j15589 (r : Rules) (d : Data r) : r.good 1075727 4275043 1068761 1075728 41025 :=
  r.join (g83456_83712_1_3 r d) (g83712_83968_1_3 r d) 1075727 4275043 (by decide +kernel)
theorem j15590 (r : Rules) (d : Data r) : r.good 1075727 4246515 1061629 1075728 82030 :=
  r.join (j15588 r d) (j15589 r d) 1075727 4246515 (by decide +kernel)
theorem j15591 (r : Rules) (d : Data r) : r.good 1075727 4188523 1047131 1075728 163980 :=
  r.join (j15578 r d) (j15590 r d) 1075727 4188523 (by decide +kernel)
theorem j15592 (r : Rules) (d : Data r) : r.good 1082723 4302915 1075729 1082724 40804 :=
  r.join (g83968_84224_1_3 r d) (g84224_84477_1_3 r d) 1082723 4302915 (by decide +kernel)
theorem j15593 (r : Rules) (d : Data r) : r.good 1082723 4188523 1047131 1082724 204784 :=
  r.join (j15591 r d) (j15592 r d) 1082723 4188523 (by decide +kernel)
theorem j15594 (r : Rules) (d : Data r) : r.good 1082723 4005067 821651 1082724 1504295 :=
  r.join (j15567 r d) (j15593 r d) 1082723 4005067 (by decide +kernel)
theorem j15595 (r : Rules) (d : Data r) : r.good 1082723 1098564 16901 1082724 6133411 :=
  r.join (j15587 r d) (j15594 r d) 1082723 1098564 (by decide +kernel)
theorem block421 (r : Rules) (d : Data r) : r.cover 1082728 1098327 :=
  r.finish (j15595 r d) 1082728 1098327 65 (by decide +kernel)
theorem j15596 (r : Rules) (d : Data r) : r.good 38891 1115334 17159 38892 120153 :=
  r.join (g1974_2048_1_64 r d) (j13429 r d) 38891 1115334 (by decide +kernel)
theorem j15597 (r : Rules) (d : Data r) : r.good 84047 1115334 17159 84048 376386 :=
  r.join (j15596 r d) (j13445 r d) 84047 1115334 (by decide +kernel)
theorem j15598 (r : Rules) (d : Data r) : r.good 180511 1115334 17159 180512 931183 :=
  r.join (j15597 r d) (j13477 r d) 180511 1115334 (by decide +kernel)
theorem j15599 (r : Rules) (d : Data r) : r.good 386117 1115334 17159 386118 2115550 :=
  r.join (j15598 r d) (j14370 r d) 386117 1115334 (by decide +kernel)
theorem j15600 (r : Rules) (d : Data r) : r.good 821647 1115334 17159 821648 4627654 :=
  r.join (j15599 r d) (j15368 r d) 821647 1115334 (by decide +kernel)
theorem j15601 (r : Rules) (d : Data r) : r.good 1082761 4302915 1075729 1082762 41045 :=
  r.join (g83968_84224_1_3 r d) (g84224_84480_1_3 r d) 1082761 4302915 (by decide +kernel)
theorem j15602 (r : Rules) (d : Data r) : r.good 1090217 4331107 1082777 1090218 41063 :=
  r.join (g84480_84736_1_3 r d) (g84736_84992_1_3 r d) 1090217 4331107 (by decide +kernel)
theorem j15603 (r : Rules) (d : Data r) : r.good 1090217 4302915 1075729 1090218 82108 :=
  r.join (j15601 r d) (j15602 r d) 1090217 4302915 (by decide +kernel)
theorem j15604 (r : Rules) (d : Data r) : r.good 1096999 4360963 1090241 1097000 41083 :=
  r.join (g84992_85248_1_3 r d) (g85248_85504_1_3 r d) 1096999 4360963 (by decide +kernel)
theorem j15605 (r : Rules) (d : Data r) : r.good 1098313 4360963 1090241 1098314 48627 :=
  r.join (j15604 r d) (g85504_85598_1_3 r d) 1098313 4360963 (by decide +kernel)
theorem j15606 (r : Rules) (d : Data r) : r.good 1098313 4302915 1075729 1098314 130735 :=
  r.join (j15603 r d) (j15605 r d) 1098313 4302915 (by decide +kernel)
theorem j15607 (r : Rules) (d : Data r) : r.good 1098313 4188523 1047131 1098314 294715 :=
  r.join (j15591 r d) (j15606 r d) 1098313 4188523 (by decide +kernel)
theorem j15608 (r : Rules) (d : Data r) : r.good 1098313 4005067 821651 1098314 1594226 :=
  r.join (j15567 r d) (j15607 r d) 1098313 4005067 (by decide +kernel)
theorem j15609 (r : Rules) (d : Data r) : r.good 1098313 1115334 17159 1098314 6221880 :=
  r.join (j15600 r d) (j15608 r d) 1098313 1115334 (by decide +kernel)
theorem block422 (r : Rules) (d : Data r) : r.cover 1098328 1113928 :=
  r.finish (j15609 r d) 1098328 1113928 65 (by decide +kernel)
theorem j15610 (r : Rules) (d : Data r) : r.good 38891 1129894 17383 38892 118971 :=
  r.join (g1996_2048_1_64 r d) (j13429 r d) 38891 1129894 (by decide +kernel)
theorem j15611 (r : Rules) (d : Data r) : r.good 84047 1129894 17383 84048 375204 :=
  r.join (j15610 r d) (j13445 r d) 84047 1129894 (by decide +kernel)
theorem j15612 (r : Rules) (d : Data r) : r.good 180511 1129894 17383 180512 930001 :=
  r.join (j15611 r d) (j13477 r d) 180511 1129894 (by decide +kernel)
theorem j15613 (r : Rules) (d : Data r) : r.good 386117 1129894 17383 386118 2114368 :=
  r.join (j15612 r d) (j14370 r d) 386117 1129894 (by decide +kernel)
theorem j15614 (r : Rules) (d : Data r) : r.good 821647 1129894 17383 821648 4626472 :=
  r.join (j15613 r d) (j15368 r d) 821647 1129894 (by decide +kernel)
theorem j15615 (r : Rules) (d : Data r) : r.good 1104193 4388035 1097009 1104194 41102 :=
  r.join (g85504_85760_1_3 r d) (g85760_86016_1_3 r d) 1104193 4388035 (by decide +kernel)
theorem j15616 (r : Rules) (d : Data r) : r.good 1104193 4360963 1090241 1104194 82185 :=
  r.join (j15604 r d) (j15615 r d) 1104193 4360963 (by decide +kernel)
theorem j15617 (r : Rules) (d : Data r) : r.good 1104193 4302915 1075729 1104194 164293 :=
  r.join (j15603 r d) (j15616 r d) 1104193 4302915 (by decide +kernel)
theorem j15618 (r : Rules) (d : Data r) : r.good 1104193 4188523 1047131 1104194 328273 :=
  r.join (j15591 r d) (j15617 r d) 1104193 4188523 (by decide +kernel)
theorem j15619 (r : Rules) (d : Data r) : r.good 1111021 4416811 1104203 1111022 41121 :=
  r.join (g86016_86272_1_3 r d) (g86272_86528_1_3 r d) 1111021 4416811 (by decide +kernel)
theorem j15620 (r : Rules) (d : Data r) : r.good 1113899 4416811 1104203 1113900 58233 :=
  r.join (j15619 r d) (g86528_86741_1_3 r d) 1113899 4416811 (by decide +kernel)
theorem j15621 (r : Rules) (d : Data r) : r.good 1113899 4188523 1047131 1113900 386506 :=
  r.join (j15618 r d) (j15620 r d) 1113899 4188523 (by decide +kernel)
theorem j15622 (r : Rules) (d : Data r) : r.good 1113899 4005067 821651 1113900 1686017 :=
  r.join (j15567 r d) (j15621 r d) 1113899 4005067 (by decide +kernel)
theorem j15623 (r : Rules) (d : Data r) : r.good 1113899 1129894 17383 1113900 6312489 :=
  r.join (j15614 r d) (j15622 r d) 1113899 1129894 (by decide +kernel)
theorem block423 (r : Rules) (d : Data r) : r.cover 1113929 1129528 :=
  r.finish (j15623 r d) 1113929 1129528 65 (by decide +kernel)
theorem j15624 (r : Rules) (d : Data r) : r.good 1125023 1162412 17891 19014 6289 :=
  r.join (g2048_2112_61_64 r d) (g2112_2160_59_62 r d) 1125023 1162412 (by decide +kernel)
theorem j15625 (r : Rules) (d : Data r) : r.good 1124439 1160890 19031 20400 8103 :=
  r.join (g2160_2232_57_60 r d) (g2232_2304_55_58 r d) 1124439 1160890 (by decide +kernel)
theorem j15626 (r : Rules) (d : Data r) : r.good 1125023 1160890 17891 20400 14392 :=
  r.join (j15624 r d) (j15625 r d) 1125023 1160890 (by decide +kernel)
theorem j15627 (r : Rules) (d : Data r) : r.good 1119508 1163198 20407 21530 6374 :=
  r.join (g2304_2368_53_56 r d) (g2368_2416_52_55 r d) 1119508 1163198 (by decide +kernel)
theorem j15628 (r : Rules) (d : Data r) : r.good 1125089 1164077 21557 22962 8317 :=
  r.join (g2416_2488_50_53 r d) (g2488_2560_49_52 r d) 1125089 1164077 (by decide +kernel)
theorem j15629 (r : Rules) (d : Data r) : r.good 1125089 1163198 20407 22962 14691 :=
  r.join (j15627 r d) (j15628 r d) 1125089 1163198 (by decide +kernel)
theorem j15630 (r : Rules) (d : Data r) : r.good 1125089 1160890 17891 22962 29083 :=
  r.join (j15626 r d) (j15629 r d) 1125089 1160890 (by decide +kernel)
theorem j15631 (r : Rules) (d : Data r) : r.good 1128242 1177583 23603 25584 11083 :=
  r.join (g2624_2720_46_49 r d) (g2720_2816_44_47 r d) 1128242 1177583 (by decide +kernel)
theorem j15632 (r : Rules) (d : Data r) : r.good 1128242 1171112 22963 25584 14796 :=
  r.join (g2560_2624_47_50 r d) (j15631 r d) 1128242 1171112 (by decide +kernel)
theorem j15633 (r : Rules) (d : Data r) : r.good 1127658 1177093 25589 28184 15007 :=
  r.join (g2816_2944_42_45 r d) (g2944_3072_40_43 r d) 1127658 1177093 (by decide +kernel)
theorem j15634 (r : Rules) (d : Data r) : r.good 1128242 1171112 22963 28184 29803 :=
  r.join (j15632 r d) (j15633 r d) 1128242 1171112 (by decide +kernel)
theorem j15635 (r : Rules) (d : Data r) : r.good 1128242 1160890 17891 28184 58886 :=
  r.join (j15630 r d) (j15634 r d) 1128242 1160890 (by decide +kernel)
theorem j15636 (r : Rules) (d : Data r) : r.good 1119214 1178919 28201 30870 15204 :=
  r.join (g3072_3200_38_41 r d) (g3200_3328_36_39 r d) 1119214 1178919 (by decide +kernel)
theorem j15637 (r : Rules) (d : Data r) : r.good 1128155 1173097 30871 33488 15332 :=
  r.join (g3328_3456_35_37 r d) (g3456_3584_33_36 r d) 1128155 1173097 (by decide +kernel)
theorem j15638 (r : Rules) (d : Data r) : r.good 1128155 1173097 28201 33488 30536 :=
  r.join (j15636 r d) (j15637 r d) 1128155 1173097 (by decide +kernel)
theorem j15639 (r : Rules) (d : Data r) : r.good 1127839 1172254 33493 38892 30947 :=
  r.join (g3584_3840_31_34 r d) (g3840_4096_29_32 r d) 1127839 1172254 (by decide +kernel)
theorem j15640 (r : Rules) (d : Data r) : r.good 1128155 1172254 28201 38892 61483 :=
  r.join (j15638 r d) (j15639 r d) 1128155 1172254 (by decide +kernel)
theorem j15641 (r : Rules) (d : Data r) : r.good 1128242 1160890 17891 38892 120369 :=
  r.join (j15635 r d) (j15640 r d) 1128242 1160890 (by decide +kernel)
theorem j15642 (r : Rules) (d : Data r) : r.good 1128242 1160890 17863 38892 120482 :=
  r.join (g2046_2048_63_64 r d) (j15641 r d) 1128242 1160890 (by decide +kernel)
theorem j15643 (r : Rules) (d : Data r) : r.good 1123659 1165387 38903 44274 31421 :=
  r.join (g4096_4352_27_29 r d) (g4352_4608_25_27 r d) 1123659 1165387 (by decide +kernel)
theorem j15644 (r : Rules) (d : Data r) : r.good 1097162 1178724 44279 49872 31790 :=
  r.join (g4608_4864_23_26 r d) (g4864_5120_22_24 r d) 1097162 1178724 (by decide +kernel)
theorem j15645 (r : Rules) (d : Data r) : r.good 1123659 1165387 38903 49872 63211 :=
  r.join (j15643 r d) (j15644 r d) 1123659 1165387 (by decide +kernel)
theorem j15646 (r : Rules) (d : Data r) : r.good 1110020 1197047 49877 55502 32057 :=
  r.join (g5120_5376_21_23 r d) (g5376_5632_20_22 r d) 1110020 1197047 (by decide +kernel)
theorem j15647 (r : Rules) (d : Data r) : r.good 1104907 1163379 55511 60962 32415 :=
  r.join (g5632_5888_19_20 r d) (g5888_6144_18_19 r d) 1104907 1163379 (by decide +kernel)
theorem j15648 (r : Rules) (d : Data r) : r.good 1110020 1163379 49877 60962 64472 :=
  r.join (j15646 r d) (j15647 r d) 1110020 1163379 (by decide +kernel)
theorem j15649 (r : Rules) (d : Data r) : r.good 1123659 1163379 38903 60962 127683 :=
  r.join (j15645 r d) (j15648 r d) 1123659 1163379 (by decide +kernel)
theorem j15650 (r : Rules) (d : Data r) : r.good 1084991 1212940 61001 66798 32628 :=
  r.join (g6144_6400_17_19 r d) (g6400_6656_16_18 r d) 1084991 1212940 (by decide +kernel)
theorem j15651 (r : Rules) (d : Data r) : r.good 1115792 1185562 66809 72470 32946 :=
  r.join (g6656_6912_16_17 r d) (g6912_7168_15_16 r d) 1115792 1185562 (by decide +kernel)
theorem j15652 (r : Rules) (d : Data r) : r.good 1115792 1185562 61001 72470 65574 :=
  r.join (j15650 r d) (j15651 r d) 1115792 1185562 (by decide +kernel)
theorem j15653 (r : Rules) (d : Data r) : r.good 1094842 1205871 72481 78204 33179 :=
  r.join (g7168_7424_14_16 r d) (g7424_7680_14_15 r d) 1094842 1205871 (by decide +kernel)
theorem j15654 (r : Rules) (d : Data r) : r.good 1092611 1173434 78229 84048 33397 :=
  r.join (g7680_7936_13_14 r d) (g7936_8192_13_14 r d) 1092611 1173434 (by decide +kernel)
theorem j15655 (r : Rules) (d : Data r) : r.good 1094842 1173434 72481 84048 66576 :=
  r.join (j15653 r d) (j15654 r d) 1094842 1173434 (by decide +kernel)
theorem j15656 (r : Rules) (d : Data r) : r.good 1115792 1173434 61001 84048 132150 :=
  r.join (j15652 r d) (j15655 r d) 1115792 1173434 (by decide +kernel)
theorem j15657 (r : Rules) (d : Data r) : r.good 1123659 1163379 38903 84048 259833 :=
  r.join (j15649 r d) (j15656 r d) 1123659 1163379 (by decide +kernel)
theorem j15658 (r : Rules) (d : Data r) : r.good 1128242 1160890 17863 84048 380315 :=
  r.join (j15642 r d) (j15657 r d) 1128242 1160890 (by decide +kernel)
theorem j15659 (r : Rules) (d : Data r) : r.good 1078908 1176741 84053 89910 33603 :=
  r.join (g8192_8448_12_13 r d) (g8448_8704_12_13 r d) 1078908 1176741 (by decide +kernel)
theorem j15660 (r : Rules) (d : Data r) : r.good 1113132 1168920 89917 95618 33794 :=
  r.join (g8704_8960_12_12 r d) (g8960_9216_11_12 r d) 1113132 1168920 (by decide +kernel)
theorem j15661 (r : Rules) (d : Data r) : r.good 1113132 1168920 84053 95618 67397 :=
  r.join (j15659 r d) (j15660 r d) 1113132 1168920 (by decide +kernel)
theorem j15662 (r : Rules) (d : Data r) : r.good 1117391 1184267 95621 101582 33975 :=
  r.join (g9216_9472_11_12 r d) (g9472_9728_11_11 r d) 1117391 1184267 (by decide +kernel)
theorem j15663 (r : Rules) (d : Data r) : r.good 1076090 1219187 101599 107610 34147 :=
  r.join (g9728_9984_10_11 r d) (g9984_10240_10_11 r d) 1076090 1219187 (by decide +kernel)
theorem j15664 (r : Rules) (d : Data r) : r.good 1117391 1184267 95621 107610 68122 :=
  r.join (j15662 r d) (j15663 r d) 1117391 1184267 (by decide +kernel)
theorem j15665 (r : Rules) (d : Data r) : r.good 1117391 1168920 84053 107610 135519 :=
  r.join (j15661 r d) (j15664 r d) 1117391 1168920 (by decide +kernel)
theorem j15666 (r : Rules) (d : Data r) : r.good 1105730 1183830 107621 113538 34312 :=
  r.join (g10240_10496_10_10 r d) (g10496_10752_9_10 r d) 1105730 1183830 (by decide +kernel)
theorem j15667 (r : Rules) (d : Data r) : r.good 1076697 1165489 113539 119634 34468 :=
  r.join (g10752_11008_9_10 r d) (g11008_11264_9_9 r d) 1076697 1165489 (by decide +kernel)
theorem j15668 (r : Rules) (d : Data r) : r.good 1105730 1165489 107621 119634 68780 :=
  r.join (j15666 r d) (j15667 r d) 1105730 1165489 (by decide +kernel)
theorem j15669 (r : Rules) (d : Data r) : r.good 1102401 1196529 119653 125508 34616 :=
  r.join (g11264_11520_9_9 r d) (g11520_11776_8_9 r d) 1102401 1196529 (by decide +kernel)
theorem j15670 (r : Rules) (d : Data r) : r.good 1052344 1255089 125509 131544 34756 :=
  r.join (g11776_12032_8_9 r d) (g12032_12288_8_9 r d) 1052344 1255089 (by decide +kernel)
theorem j15671 (r : Rules) (d : Data r) : r.good 1102401 1196529 119653 131544 69372 :=
  r.join (j15669 r d) (j15670 r d) 1102401 1196529 (by decide +kernel)
theorem j15672 (r : Rules) (d : Data r) : r.good 1105730 1165489 107621 131544 138152 :=
  r.join (j15668 r d) (j15671 r d) 1105730 1165489 (by decide +kernel)
theorem j15673 (r : Rules) (d : Data r) : r.good 1117391 1165489 84053 131544 273671 :=
  r.join (j15665 r d) (j15672 r d) 1117391 1165489 (by decide +kernel)
theorem j15674 (r : Rules) (d : Data r) : r.good 1099864 1184048 131561 137484 34893 :=
  r.join (g12288_12544_8_8 r d) (g12544_12800_8_8 r d) 1099864 1184048 (by decide +kernel)
theorem j15675 (r : Rules) (d : Data r) : r.good 1124456 1237418 137491 143618 35021 :=
  r.join (g12800_13056_8_8 r d) (g13056_13312_7_8 r d) 1124456 1237418 (by decide +kernel)
theorem j15676 (r : Rules) (d : Data r) : r.good 1124456 1184048 131561 143618 69914 :=
  r.join (j15674 r d) (j15675 r d) 1124456 1184048 (by decide +kernel)
theorem j15677 (r : Rules) (d : Data r) : r.good 1048103 1173991 143629 149730 35149 :=
  r.join (g13312_13568_7_8 r d) (g13568_13824_7_7 r d) 1048103 1173991 (by decide +kernel)
theorem j15678 (r : Rules) (d : Data r) : r.good 1090033 1197847 149731 155720 35267 :=
  r.join (g13824_14080_7_7 r d) (g14080_14336_7_7 r d) 1090033 1197847 (by decide +kernel)
theorem j15679 (r : Rules) (d : Data r) : r.good 1090033 1173991 143629 155720 70416 :=
  r.join (j15677 r d) (j15678 r d) 1090033 1173991 (by decide +kernel)
theorem j15680 (r : Rules) (d : Data r) : r.good 1124456 1173991 131561 155720 140330 :=
  r.join (j15676 r d) (j15679 r d) 1124456 1173991 (by decide +kernel)
theorem j15681 (r : Rules) (d : Data r) : r.good 1112461 1245783 155723 161972 35383 :=
  r.join (g14336_14592_7_7 r d) (g14592_14848_6_7 r d) 1112461 1245783 (by decide +kernel)
theorem j15682 (r : Rules) (d : Data r) : r.good 1009758 1295815 161977 168294 35498 :=
  r.join (g14848_15104_6_7 r d) (g15104_15360_6_7 r d) 1009758 1295815 (by decide +kernel)
theorem j15683 (r : Rules) (d : Data r) : r.good 1112461 1245783 155723 168294 70881 :=
  r.join (j15681 r d) (j15682 r d) 1112461 1245783 (by decide +kernel)
theorem j15684 (r : Rules) (d : Data r) : r.good 1046802 1178260 168323 174468 35608 :=
  r.join (g15360_15616_6_6 r d) (g15616_15872_6_6 r d) 1046802 1178260 (by decide +kernel)
theorem j15685 (r : Rules) (d : Data r) : r.good 1083066 1221282 174469 180512 35712 :=
  r.join (g15872_16128_6_6 r d) (g16128_16384_6_6 r d) 1083066 1221282 (by decide +kernel)
theorem j15686 (r : Rules) (d : Data r) : r.good 1083066 1178260 168323 180512 71320 :=
  r.join (j15684 r d) (j15685 r d) 1083066 1178260 (by decide +kernel)
theorem j15687 (r : Rules) (d : Data r) : r.good 1112461 1178260 155723 180512 142201 :=
  r.join (j15683 r d) (j15686 r d) 1112461 1178260 (by decide +kernel)
theorem j15688 (r : Rules) (d : Data r) : r.good 1124456 1173991 131561 180512 282531 :=
  r.join (j15680 r d) (j15687 r d) 1124456 1173991 (by decide +kernel)
theorem j15689 (r : Rules) (d : Data r) : r.good 1124456 1165489 84053 180512 556202 :=
  r.join (j15673 r d) (j15688 r d) 1124456 1165489 (by decide +kernel)
theorem j15690 (r : Rules) (d : Data r) : r.good 1128242 1160890 17863 180512 936517 :=
  r.join (j15658 r d) (j15689 r d) 1128242 1160890 (by decide +kernel)
theorem j15691 (r : Rules) (d : Data r) : r.good 1120362 1263730 180533 186728 35813 :=
  r.join (g16384_16640_6_6 r d) (g16640_16896_6_6 r d) 1120362 1263730 (by decide +kernel)
theorem j15692 (r : Rules) (d : Data r) : r.good 964655 1307130 186733 192932 35910 :=
  r.join (g16896_17152_5_6 r d) (g17152_17408_5_6 r d) 964655 1307130 (by decide +kernel)
theorem j15693 (r : Rules) (d : Data r) : r.good 1120362 1263730 180533 192932 71723 :=
  r.join (j15691 r d) (j15692 r d) 1120362 1263730 (by decide +kernel)
theorem j15694 (r : Rules) (d : Data r) : r.good 996055 1176521 192949 199212 36005 :=
  r.join (g17408_17664_5_6 r d) (g17664_17920_5_5 r d) 996055 1176521 (by decide +kernel)
theorem j15695 (r : Rules) (d : Data r) : r.good 1027795 1195481 199247 205560 36099 :=
  r.join (g17920_18176_5_5 r d) (g18176_18432_5_5 r d) 1027795 1195481 (by decide +kernel)
theorem j15696 (r : Rules) (d : Data r) : r.good 1027795 1176521 192949 205560 72104 :=
  r.join (j15694 r d) (j15695 r d) 1027795 1176521 (by decide +kernel)
theorem j15697 (r : Rules) (d : Data r) : r.good 1120362 1176521 180533 205560 143827 :=
  r.join (j15693 r d) (j15696 r d) 1120362 1176521 (by decide +kernel)
theorem j15698 (r : Rules) (d : Data r) : r.good 1058215 1233533 205589 211644 36189 :=
  r.join (g18432_18688_5_5 r d) (g18688_18944_5_5 r d) 1058215 1233533 (by decide +kernel)
theorem j15699 (r : Rules) (d : Data r) : r.good 1090715 1269941 211657 218144 36276 :=
  r.join (g18944_19200_5_5 r d) (g19200_19456_5_5 r d) 1090715 1269941 (by decide +kernel)
theorem j15700 (r : Rules) (d : Data r) : r.good 1090715 1233533 205589 218144 72465 :=
  r.join (j15698 r d) (j15699 r d) 1090715 1233533 (by decide +kernel)
theorem j15701 (r : Rules) (d : Data r) : r.good 1121755 1308893 218149 224352 36361 :=
  r.join (g19456_19712_5_5 r d) (g19712_19968_5_5 r d) 1121755 1308893 (by decide +kernel)
theorem j15702 (r : Rules) (d : Data r) : r.good 921884 1346153 224359 230472 36444 :=
  r.join (g19968_20224_4_5 r d) (g20224_20480_4_5 r d) 921884 1346153 (by decide +kernel)
theorem j15703 (r : Rules) (d : Data r) : r.good 1121755 1308893 218149 230472 72805 :=
  r.join (j15701 r d) (j15702 r d) 1121755 1308893 (by decide +kernel)
theorem j15704 (r : Rules) (d : Data r) : r.good 1121755 1233533 205589 230472 145270 :=
  r.join (j15700 r d) (j15703 r d) 1121755 1233533 (by decide +kernel)
theorem j15705 (r : Rules) (d : Data r) : r.good 1121755 1176521 180533 230472 289097 :=
  r.join (j15697 r d) (j15704 r d) 1121755 1176521 (by decide +kernel)
theorem j15706 (r : Rules) (d : Data r) : r.good 948572 1169554 230479 237144 36525 :=
  r.join (g20480_20736_4_5 r d) (g20736_20992_4_4 r d) 948572 1169554 (by decide +kernel)
theorem j15707 (r : Rules) (d : Data r) : r.good 973916 1185754 237151 243480 36606 :=
  r.join (g20992_21248_4_4 r d) (g21248_21504_4_4 r d) 973916 1185754 (by decide +kernel)
theorem j15708 (r : Rules) (d : Data r) : r.good 973916 1169554 230479 243480 73131 :=
  r.join (j15706 r d) (j15707 r d) 973916 1169554 (by decide +kernel)
theorem j15709 (r : Rules) (d : Data r) : r.good 998636 1217434 243487 249660 36682 :=
  r.join (g21504_21760_4_4 r d) (g21760_22016_4_4 r d) 998636 1217434 (by decide +kernel)
theorem j15710 (r : Rules) (d : Data r) : r.good 1024132 1248354 249671 256034 36757 :=
  r.join (g22016_22272_4_4 r d) (g22272_22528_4_4 r d) 1024132 1248354 (by decide +kernel)
theorem j15711 (r : Rules) (d : Data r) : r.good 1024132 1217434 243487 256034 73439 :=
  r.join (j15709 r d) (j15710 r d) 1024132 1217434 (by decide +kernel)
theorem j15712 (r : Rules) (d : Data r) : r.good 1024132 1169554 230479 256034 146570 :=
  r.join (j15708 r d) (j15711 r d) 1024132 1169554 (by decide +kernel)
theorem j15713 (r : Rules) (d : Data r) : r.good 1050596 1280244 256049 262650 36831 :=
  r.join (g22528_22784_4_4 r d) (g22784_23040_4_4 r d) 1050596 1280244 (by decide +kernel)
theorem j15714 (r : Rules) (d : Data r) : r.good 1075588 1313254 262651 268898 36904 :=
  r.join (g23040_23296_4_4 r d) (g23296_23552_4_4 r d) 1075588 1313254 (by decide +kernel)
theorem j15715 (r : Rules) (d : Data r) : r.good 1075588 1280244 256049 268898 73735 :=
  r.join (j15713 r d) (j15714 r d) 1075588 1280244 (by decide +kernel)
theorem j15716 (r : Rules) (d : Data r) : r.good 1101356 1344544 268909 275340 36973 :=
  r.join (g23552_23808_4_4 r d) (g23808_24064_4_4 r d) 1101356 1344544 (by decide +kernel)
theorem j15717 (r : Rules) (d : Data r) : r.good 1126876 1376784 275357 281720 37042 :=
  r.join (g24064_24320_4_4 r d) (g24320_24576_4_4 r d) 1126876 1376784 (by decide +kernel)
theorem j15718 (r : Rules) (d : Data r) : r.good 1126876 1344544 268909 281720 74015 :=
  r.join (j15716 r d) (j15717 r d) 1126876 1344544 (by decide +kernel)
theorem j15719 (r : Rules) (d : Data r) : r.good 1126876 1280244 256049 281720 147750 :=
  r.join (j15715 r d) (j15718 r d) 1126876 1280244 (by decide +kernel)
theorem j15720 (r : Rules) (d : Data r) : r.good 1126876 1169554 230479 281720 294320 :=
  r.join (j15712 r d) (j15719 r d) 1126876 1169554 (by decide +kernel)
theorem j15721 (r : Rules) (d : Data r) : r.good 1126876 1169554 180533 281720 583417 :=
  r.join (j15705 r d) (j15720 r d) 1126876 1169554 (by decide +kernel)
theorem j15722 (r : Rules) (d : Data r) : r.good 865083 1408684 281737 288362 37109 :=
  r.join (g24576_24832_3_4 r d) (g24832_25088_3_4 r d) 865083 1408684 (by decide +kernel)
theorem j15723 (r : Rules) (d : Data r) : r.good 884463 1165827 288383 294822 37177 :=
  r.join (g25088_25344_3_4 r d) (g25344_25600_3_3 r d) 884463 1165827 (by decide +kernel)
theorem j15724 (r : Rules) (d : Data r) : r.good 884463 1165827 281737 294822 74286 :=
  r.join (j15722 r d) (j15723 r d) 884463 1165827 (by decide +kernel)
theorem j15725 (r : Rules) (d : Data r) : r.good 904209 1179315 294829 301404 37243 :=
  r.join (g25600_25856_3_3 r d) (g25856_26112_3_3 r d) 904209 1179315 (by decide +kernel)
theorem j15726 (r : Rules) (d : Data r) : r.good 922953 1205635 301409 307652 37306 :=
  r.join (g26112_26368_3_3 r d) (g26368_26624_3_3 r d) 922953 1205635 (by decide +kernel)
theorem j15727 (r : Rules) (d : Data r) : r.good 922953 1179315 294829 307652 74549 :=
  r.join (j15725 r d) (j15726 r d) 922953 1179315 (by decide +kernel)
theorem j15728 (r : Rules) (d : Data r) : r.good 922953 1165827 281737 307652 148835 :=
  r.join (j15724 r d) (j15727 r d) 922953 1165827 (by decide +kernel)
theorem j15729 (r : Rules) (d : Data r) : r.good 942681 1230675 307669 314228 37368 :=
  r.join (g26624_26880_3_3 r d) (g26880_27136_3_3 r d) 942681 1230675 (by decide +kernel)
theorem j15730 (r : Rules) (d : Data r) : r.good 961413 1256931 314233 320472 37428 :=
  r.join (g27136_27392_3_3 r d) (g27392_27648_3_3 r d) 961413 1256931 (by decide +kernel)
theorem j15731 (r : Rules) (d : Data r) : r.good 961413 1230675 307669 320472 74796 :=
  r.join (j15729 r d) (j15730 r d) 961413 1230675 (by decide +kernel)
theorem j15732 (r : Rules) (d : Data r) : r.good 980853 1281907 320477 326952 37487 :=
  r.join (g27648_27904_3_3 r d) (g27904_28160_3_3 r d) 980853 1281907 (by decide +kernel)
theorem j15733 (r : Rules) (d : Data r) : r.good 1000281 1307931 326983 333428 37544 :=
  r.join (g28160_28416_3_3 r d) (g28416_28672_3_3 r d) 1000281 1307931 (by decide +kernel)
theorem j15734 (r : Rules) (d : Data r) : r.good 1000281 1281907 320477 333428 75031 :=
  r.join (j15732 r d) (j15733 r d) 1000281 1281907 (by decide +kernel)
theorem j15735 (r : Rules) (d : Data r) : r.good 1000281 1230675 307669 333428 149827 :=
  r.join (j15731 r d) (j15734 r d) 1000281 1230675 (by decide +kernel)
theorem j15736 (r : Rules) (d : Data r) : r.good 1000281 1165827 281737 333428 298662 :=
  r.join (j15728 r d) (j15735 r d) 1000281 1165827 (by decide +kernel)
theorem j15737 (r : Rules) (d : Data r) : r.good 1020093 1333731 333433 340032 37602 :=
  r.join (g28672_28928_3_3 r d) (g28928_29184_3_3 r d) 1020093 1333731 (by decide +kernel)
theorem j15738 (r : Rules) (d : Data r) : r.good 1039323 1360147 340037 346442 37660 :=
  r.join (g29184_29440_3_3 r d) (g29440_29696_3_3 r d) 1039323 1360147 (by decide +kernel)
theorem j15739 (r : Rules) (d : Data r) : r.good 1039323 1333731 333433 346442 75262 :=
  r.join (j15737 r d) (j15738 r d) 1039323 1333731 (by decide +kernel)
theorem j15740 (r : Rules) (d : Data r) : r.good 1058793 1385787 346447 352932 37714 :=
  r.join (g29696_29952_3_3 r d) (g29952_30208_3_3 r d) 1058793 1385787 (by decide +kernel)
theorem j15741 (r : Rules) (d : Data r) : r.good 1078257 1411755 352939 359420 37768 :=
  r.join (g30208_30464_3_3 r d) (g30464_30720_3_3 r d) 1078257 1411755 (by decide +kernel)
theorem j15742 (r : Rules) (d : Data r) : r.good 1078257 1385787 346447 359420 75482 :=
  r.join (j15740 r d) (j15741 r d) 1078257 1385787 (by decide +kernel)
theorem j15743 (r : Rules) (d : Data r) : r.good 1078257 1333731 333433 359420 150744 :=
  r.join (j15739 r d) (j15742 r d) 1078257 1333731 (by decide +kernel)
theorem j15744 (r : Rules) (d : Data r) : r.good 1098507 1437763 359441 366170 37824 :=
  r.join (g30720_30976_3_3 r d) (g30976_31232_3_3 r d) 1098507 1437763 (by decide +kernel)
theorem j15745 (r : Rules) (d : Data r) : r.good 1118823 1464691 366173 372942 37878 :=
  r.join (g31232_31488_3_3 r d) (g31488_31744_3_3 r d) 1118823 1464691 (by decide +kernel)
theorem j15746 (r : Rules) (d : Data r) : r.good 1118823 1437763 359441 372942 75702 :=
  r.join (j15744 r d) (j15745 r d) 1118823 1437763 (by decide +kernel)
theorem j15747 (r : Rules) (d : Data r) : r.good 1128399 1491771 372943 379500 37931 :=
  r.join (g31744_32000_3_3 r d) (g32000_32256_2_3 r d) 1128399 1491771 (by decide +kernel)
theorem j15748 (r : Rules) (d : Data r) : r.good 772234 1518003 379501 386118 37982 :=
  r.join (g32256_32512_2_3 r d) (g32512_32768_2_3 r d) 772234 1518003 (by decide +kernel)
theorem j15749 (r : Rules) (d : Data r) : r.good 1128399 1491771 372943 386118 75913 :=
  r.join (j15747 r d) (j15748 r d) 1128399 1491771 (by decide +kernel)
theorem j15750 (r : Rules) (d : Data r) : r.good 1128399 1437763 359441 386118 151615 :=
  r.join (j15746 r d) (j15749 r d) 1128399 1437763 (by decide +kernel)
theorem j15751 (r : Rules) (d : Data r) : r.good 1128399 1333731 333433 386118 302359 :=
  r.join (j15743 r d) (j15750 r d) 1128399 1333731 (by decide +kernel)
theorem j15752 (r : Rules) (d : Data r) : r.good 1128399 1165827 281737 386118 601021 :=
  r.join (j15736 r d) (j15751 r d) 1128399 1165827 (by decide +kernel)
theorem j15753 (r : Rules) (d : Data r) : r.good 1128399 1165827 180533 386118 1184438 :=
  r.join (j15721 r d) (j15752 r d) 1128399 1165827 (by decide +kernel)
theorem j15754 (r : Rules) (d : Data r) : r.good 1128399 1160890 17863 386118 2120955 :=
  r.join (j15690 r d) (j15753 r d) 1128399 1160890 (by decide +kernel)
theorem j15755 (r : Rules) (d : Data r) : r.good 785198 1168598 386119 392600 38032 :=
  r.join (g32768_33024_2_3 r d) (g33024_33280_2_2 r d) 785198 1168598 (by decide +kernel)
theorem j15756 (r : Rules) (d : Data r) : r.good 798302 1177832 392611 399152 38081 :=
  r.join (g33280_33536_2_2 r d) (g33536_33792_2_2 r d) 798302 1177832 (by decide +kernel)
theorem j15757 (r : Rules) (d : Data r) : r.good 798302 1168598 386119 399152 76113 :=
  r.join (j15755 r d) (j15756 r d) 798302 1168598 (by decide +kernel)
theorem j15758 (r : Rules) (d : Data r) : r.good 811994 1197488 399163 405998 38131 :=
  r.join (g33792_34048_2_2 r d) (g34048_34304_2_2 r d) 811994 1197488 (by decide +kernel)
theorem j15759 (r : Rules) (d : Data r) : r.good 825182 1218038 406013 412592 38180 :=
  r.join (g34304_34560_2_2 r d) (g34560_34816_2_2 r d) 825182 1218038 (by decide +kernel)
theorem j15760 (r : Rules) (d : Data r) : r.good 825182 1197488 399163 412592 76311 :=
  r.join (j15758 r d) (j15759 r d) 825182 1197488 (by decide +kernel)
theorem j15761 (r : Rules) (d : Data r) : r.good 825182 1168598 386119 412592 152424 :=
  r.join (j15757 r d) (j15760 r d) 825182 1168598 (by decide +kernel)
theorem j15762 (r : Rules) (d : Data r) : r.good 838402 1237808 412603 419202 38227 :=
  r.join (g34816_35072_2_2 r d) (g35072_35328_2_2 r d) 838402 1237808 (by decide +kernel)
theorem j15763 (r : Rules) (d : Data r) : r.good 851702 1257692 419231 425852 38273 :=
  r.join (g35328_35584_2_2 r d) (g35584_35840_2_2 r d) 851702 1257692 (by decide +kernel)
theorem j15764 (r : Rules) (d : Data r) : r.good 851702 1237808 412603 425852 76500 :=
  r.join (j15762 r d) (j15763 r d) 851702 1237808 (by decide +kernel)
theorem j15765 (r : Rules) (d : Data r) : r.good 864778 1277570 425857 432390 38320 :=
  r.join (g35840_36096_2_2 r d) (g36096_36352_2_2 r d) 864778 1277570 (by decide +kernel)
theorem j15766 (r : Rules) (d : Data r) : r.good 877966 1297172 432391 438984 38363 :=
  r.join (g36352_36608_2_2 r d) (g36608_36864_2_2 r d) 877966 1297172 (by decide +kernel)
theorem j15767 (r : Rules) (d : Data r) : r.good 877966 1277570 425857 438984 76683 :=
  r.join (j15765 r d) (j15766 r d) 877966 1277570 (by decide +kernel)
theorem j15768 (r : Rules) (d : Data r) : r.good 877966 1237808 412603 438984 153183 :=
  r.join (j15764 r d) (j15767 r d) 877966 1237808 (by decide +kernel)
theorem j15769 (r : Rules) (d : Data r) : r.good 877966 1168598 386119 438984 305607 :=
  r.join (j15761 r d) (j15768 r d) 877966 1168598 (by decide +kernel)
theorem j15770 (r : Rules) (d : Data r) : r.good 890906 1316966 438989 445454 38408 :=
  r.join (g36864_37120_2_2 r d) (g37120_37376_2_2 r d) 890906 1316966 (by decide +kernel)
theorem j15771 (r : Rules) (d : Data r) : r.good 904426 1336388 445463 452214 38453 :=
  r.join (g37376_37632_2_2 r d) (g37632_37888_2_2 r d) 904426 1336388 (by decide +kernel)
theorem j15772 (r : Rules) (d : Data r) : r.good 904426 1316966 438989 452214 76861 :=
  r.join (j15770 r d) (j15771 r d) 904426 1316966 (by decide +kernel)
theorem j15773 (r : Rules) (d : Data r) : r.good 918254 1356680 452227 459128 38497 :=
  r.join (g37888_38144_2_2 r d) (g38144_38400_2_2 r d) 918254 1356680 (by decide +kernel)
theorem j15774 (r : Rules) (d : Data r) : r.good 931954 1377500 459167 465978 38541 :=
  r.join (g38400_38656_2_2 r d) (g38656_38912_2_2 r d) 931954 1377500 (by decide +kernel)
theorem j15775 (r : Rules) (d : Data r) : r.good 931954 1356680 452227 465978 77038 :=
  r.join (j15773 r d) (j15774 r d) 931954 1356680 (by decide +kernel)
theorem j15776 (r : Rules) (d : Data r) : r.good 931954 1316966 438989 465978 153899 :=
  r.join (j15772 r d) (j15775 r d) 931954 1316966 (by decide +kernel)
end PiIntegral.Bulk

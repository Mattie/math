module

public import classify.finite.GeneratedJoin31

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem closed6316_6360 (r : Rules) (d : Data r) : r.cover 6316 6360 :=
  r.merge (block1 r d) (block2 r d) (by decide +kernel)
theorem closed6300_6360 (r : Rules) (d : Data r) : r.cover 6300 6360 :=
  r.merge (block0 r d) (closed6316_6360 r d) (by decide +kernel)
theorem closed6361_6452 (r : Rules) (d : Data r) : r.cover 6361 6452 :=
  r.merge (block3 r d) (block4 r d) (by decide +kernel)
theorem closed6453_6513 (r : Rules) (d : Data r) : r.cover 6453 6513 :=
  r.merge (block5 r d) (block6 r d) (by decide +kernel)
theorem closed6361_6513 (r : Rules) (d : Data r) : r.cover 6361 6513 :=
  r.merge (closed6361_6452 r d) (closed6453_6513 r d) (by decide +kernel)
theorem closed6300_6513 (r : Rules) (d : Data r) : r.cover 6300 6513 :=
  r.merge (closed6300_6360 r d) (closed6361_6513 r d) (by decide +kernel)
theorem closed6514_6543 (r : Rules) (d : Data r) : r.cover 6514 6543 :=
  r.merge (block7 r d) (block8 r d) (by decide +kernel)
theorem closed6544_6559 (r : Rules) (d : Data r) : r.cover 6544 6559 :=
  r.merge (block9 r d) (block10 r d) (by decide +kernel)
theorem closed6514_6559 (r : Rules) (d : Data r) : r.cover 6514 6559 :=
  r.merge (closed6514_6543 r d) (closed6544_6559 r d) (by decide +kernel)
theorem closed6560_6589 (r : Rules) (d : Data r) : r.cover 6560 6589 :=
  r.merge (block11 r d) (block12 r d) (by decide +kernel)
theorem closed6590_6620 (r : Rules) (d : Data r) : r.cover 6590 6620 :=
  r.merge (block13 r d) (block14 r d) (by decide +kernel)
theorem closed6560_6620 (r : Rules) (d : Data r) : r.cover 6560 6620 :=
  r.merge (closed6560_6589 r d) (closed6590_6620 r d) (by decide +kernel)
theorem closed6514_6620 (r : Rules) (d : Data r) : r.cover 6514 6620 :=
  r.merge (closed6514_6559 r d) (closed6560_6620 r d) (by decide +kernel)
theorem closed6300_6620 (r : Rules) (d : Data r) : r.cover 6300 6620 :=
  r.merge (closed6300_6513 r d) (closed6514_6620 r d) (by decide +kernel)
theorem closed6636_6650 (r : Rules) (d : Data r) : r.cover 6636 6650 :=
  r.merge (block16 r d) (block17 r d) (by decide +kernel)
theorem closed6621_6650 (r : Rules) (d : Data r) : r.cover 6621 6650 :=
  r.merge (block15 r d) (closed6636_6650 r d) (by decide +kernel)
theorem closed6651_6654 (r : Rules) (d : Data r) : r.cover 6651 6654 :=
  r.merge (block18 r d) (block19 r d) (by decide +kernel)
theorem closed6655_6665 (r : Rules) (d : Data r) : r.cover 6655 6665 :=
  r.merge (block20 r d) (block21 r d) (by decide +kernel)
theorem closed6651_6665 (r : Rules) (d : Data r) : r.cover 6651 6665 :=
  r.merge (closed6651_6654 r d) (closed6655_6665 r d) (by decide +kernel)
theorem closed6621_6665 (r : Rules) (d : Data r) : r.cover 6621 6665 :=
  r.merge (closed6621_6650 r d) (closed6651_6665 r d) (by decide +kernel)
theorem closed6666_6681 (r : Rules) (d : Data r) : r.cover 6666 6681 :=
  r.merge (block22 r d) (block23 r d) (by decide +kernel)
theorem closed6682_6711 (r : Rules) (d : Data r) : r.cover 6682 6711 :=
  r.merge (block24 r d) (block25 r d) (by decide +kernel)
theorem closed6666_6711 (r : Rules) (d : Data r) : r.cover 6666 6711 :=
  r.merge (closed6666_6681 r d) (closed6682_6711 r d) (by decide +kernel)
theorem closed6712_6742 (r : Rules) (d : Data r) : r.cover 6712 6742 :=
  r.merge (block26 r d) (block27 r d) (by decide +kernel)
theorem closed6743_6772 (r : Rules) (d : Data r) : r.cover 6743 6772 :=
  r.merge (block28 r d) (block29 r d) (by decide +kernel)
theorem closed6712_6772 (r : Rules) (d : Data r) : r.cover 6712 6772 :=
  r.merge (closed6712_6742 r d) (closed6743_6772 r d) (by decide +kernel)
theorem closed6666_6772 (r : Rules) (d : Data r) : r.cover 6666 6772 :=
  r.merge (closed6666_6711 r d) (closed6712_6772 r d) (by decide +kernel)
theorem closed6621_6772 (r : Rules) (d : Data r) : r.cover 6621 6772 :=
  r.merge (closed6621_6665 r d) (closed6666_6772 r d) (by decide +kernel)
theorem closed6300_6772 (r : Rules) (d : Data r) : r.cover 6300 6772 :=
  r.merge (closed6300_6620 r d) (closed6621_6772 r d) (by decide +kernel)
theorem closed6788_6833 (r : Rules) (d : Data r) : r.cover 6788 6833 :=
  r.merge (block31 r d) (block32 r d) (by decide +kernel)
theorem closed6773_6833 (r : Rules) (d : Data r) : r.cover 6773 6833 :=
  r.merge (block30 r d) (closed6788_6833 r d) (by decide +kernel)
theorem closed6834_6879 (r : Rules) (d : Data r) : r.cover 6834 6879 :=
  r.merge (block33 r d) (block34 r d) (by decide +kernel)
theorem closed6880_6940 (r : Rules) (d : Data r) : r.cover 6880 6940 :=
  r.merge (block35 r d) (block36 r d) (by decide +kernel)
theorem closed6834_6940 (r : Rules) (d : Data r) : r.cover 6834 6940 :=
  r.merge (closed6834_6879 r d) (closed6880_6940 r d) (by decide +kernel)
theorem closed6773_6940 (r : Rules) (d : Data r) : r.cover 6773 6940 :=
  r.merge (closed6773_6833 r d) (closed6834_6940 r d) (by decide +kernel)
theorem closed6941_7001 (r : Rules) (d : Data r) : r.cover 6941 7001 :=
  r.merge (block37 r d) (block38 r d) (by decide +kernel)
theorem closed7002_7062 (r : Rules) (d : Data r) : r.cover 7002 7062 :=
  r.merge (block39 r d) (block40 r d) (by decide +kernel)
theorem closed6941_7062 (r : Rules) (d : Data r) : r.cover 6941 7062 :=
  r.merge (closed6941_7001 r d) (closed7002_7062 r d) (by decide +kernel)
theorem closed7063_7123 (r : Rules) (d : Data r) : r.cover 7063 7123 :=
  r.merge (block41 r d) (block42 r d) (by decide +kernel)
theorem closed7124_7184 (r : Rules) (d : Data r) : r.cover 7124 7184 :=
  r.merge (block43 r d) (block44 r d) (by decide +kernel)
theorem closed7063_7184 (r : Rules) (d : Data r) : r.cover 7063 7184 :=
  r.merge (closed7063_7123 r d) (closed7124_7184 r d) (by decide +kernel)
theorem closed6941_7184 (r : Rules) (d : Data r) : r.cover 6941 7184 :=
  r.merge (closed6941_7062 r d) (closed7063_7184 r d) (by decide +kernel)
theorem closed6773_7184 (r : Rules) (d : Data r) : r.cover 6773 7184 :=
  r.merge (closed6773_6940 r d) (closed6941_7184 r d) (by decide +kernel)
theorem closed7185_7214 (r : Rules) (d : Data r) : r.cover 7185 7214 :=
  r.merge (block45 r d) (block46 r d) (by decide +kernel)
theorem closed7215_7275 (r : Rules) (d : Data r) : r.cover 7215 7275 :=
  r.merge (block47 r d) (block48 r d) (by decide +kernel)
theorem closed7185_7275 (r : Rules) (d : Data r) : r.cover 7185 7275 :=
  r.merge (closed7185_7214 r d) (closed7215_7275 r d) (by decide +kernel)
theorem closed7276_7336 (r : Rules) (d : Data r) : r.cover 7276 7336 :=
  r.merge (block49 r d) (block50 r d) (by decide +kernel)
theorem closed7337_7397 (r : Rules) (d : Data r) : r.cover 7337 7397 :=
  r.merge (block51 r d) (block52 r d) (by decide +kernel)
theorem closed7276_7397 (r : Rules) (d : Data r) : r.cover 7276 7397 :=
  r.merge (closed7276_7336 r d) (closed7337_7397 r d) (by decide +kernel)
theorem closed7185_7397 (r : Rules) (d : Data r) : r.cover 7185 7397 :=
  r.merge (closed7185_7275 r d) (closed7276_7397 r d) (by decide +kernel)
theorem closed7398_7443 (r : Rules) (d : Data r) : r.cover 7398 7443 :=
  r.merge (block53 r d) (block54 r d) (by decide +kernel)
theorem closed7444_7474 (r : Rules) (d : Data r) : r.cover 7444 7474 :=
  r.merge (block55 r d) (block56 r d) (by decide +kernel)
theorem closed7398_7474 (r : Rules) (d : Data r) : r.cover 7398 7474 :=
  r.merge (closed7398_7443 r d) (closed7444_7474 r d) (by decide +kernel)
theorem closed7475_7489 (r : Rules) (d : Data r) : r.cover 7475 7489 :=
  r.merge (block57 r d) (block58 r d) (by decide +kernel)
theorem closed7490_7519 (r : Rules) (d : Data r) : r.cover 7490 7519 :=
  r.merge (block59 r d) (block60 r d) (by decide +kernel)
theorem closed7475_7519 (r : Rules) (d : Data r) : r.cover 7475 7519 :=
  r.merge (closed7475_7489 r d) (closed7490_7519 r d) (by decide +kernel)
theorem closed7398_7519 (r : Rules) (d : Data r) : r.cover 7398 7519 :=
  r.merge (closed7398_7474 r d) (closed7475_7519 r d) (by decide +kernel)
theorem closed7185_7519 (r : Rules) (d : Data r) : r.cover 7185 7519 :=
  r.merge (closed7185_7397 r d) (closed7398_7519 r d) (by decide +kernel)
theorem closed6773_7519 (r : Rules) (d : Data r) : r.cover 6773 7519 :=
  r.merge (closed6773_7184 r d) (closed7185_7519 r d) (by decide +kernel)
theorem closed6300_7519 (r : Rules) (d : Data r) : r.cover 6300 7519 :=
  r.merge (closed6300_6772 r d) (closed6773_7519 r d) (by decide +kernel)
theorem closed7536_7580 (r : Rules) (d : Data r) : r.cover 7536 7580 :=
  r.merge (block62 r d) (block63 r d) (by decide +kernel)
theorem closed7520_7580 (r : Rules) (d : Data r) : r.cover 7520 7580 :=
  r.merge (block61 r d) (closed7536_7580 r d) (by decide +kernel)
theorem closed7581_7641 (r : Rules) (d : Data r) : r.cover 7581 7641 :=
  r.merge (block64 r d) (block65 r d) (by decide +kernel)
theorem closed7642_7702 (r : Rules) (d : Data r) : r.cover 7642 7702 :=
  r.merge (block66 r d) (block67 r d) (by decide +kernel)
theorem closed7581_7702 (r : Rules) (d : Data r) : r.cover 7581 7702 :=
  r.merge (closed7581_7641 r d) (closed7642_7702 r d) (by decide +kernel)
theorem closed7520_7702 (r : Rules) (d : Data r) : r.cover 7520 7702 :=
  r.merge (closed7520_7580 r d) (closed7581_7702 r d) (by decide +kernel)
theorem closed7703_7824 (r : Rules) (d : Data r) : r.cover 7703 7824 :=
  r.merge (block68 r d) (block69 r d) (by decide +kernel)
theorem closed7825_7946 (r : Rules) (d : Data r) : r.cover 7825 7946 :=
  r.merge (block70 r d) (block71 r d) (by decide +kernel)
theorem closed7703_7946 (r : Rules) (d : Data r) : r.cover 7703 7946 :=
  r.merge (closed7703_7824 r d) (closed7825_7946 r d) (by decide +kernel)
theorem closed7947_8038 (r : Rules) (d : Data r) : r.cover 7947 8038 :=
  r.merge (block72 r d) (block73 r d) (by decide +kernel)
theorem closed8039_8099 (r : Rules) (d : Data r) : r.cover 8039 8099 :=
  r.merge (block74 r d) (block75 r d) (by decide +kernel)
theorem closed7947_8099 (r : Rules) (d : Data r) : r.cover 7947 8099 :=
  r.merge (closed7947_8038 r d) (closed8039_8099 r d) (by decide +kernel)
theorem closed7703_8099 (r : Rules) (d : Data r) : r.cover 7703 8099 :=
  r.merge (closed7703_7946 r d) (closed7947_8099 r d) (by decide +kernel)
theorem closed7520_8099 (r : Rules) (d : Data r) : r.cover 7520 8099 :=
  r.merge (closed7520_7702 r d) (closed7703_8099 r d) (by decide +kernel)
theorem closed8130_8250 (r : Rules) (d : Data r) : r.cover 8130 8250 :=
  r.merge (block77 r d) (block78 r d) (by decide +kernel)
theorem closed8100_8250 (r : Rules) (d : Data r) : r.cover 8100 8250 :=
  r.merge (block76 r d) (closed8130_8250 r d) (by decide +kernel)
theorem closed8251_8372 (r : Rules) (d : Data r) : r.cover 8251 8372 :=
  r.merge (block79 r d) (block80 r d) (by decide +kernel)
theorem closed8373_8494 (r : Rules) (d : Data r) : r.cover 8373 8494 :=
  r.merge (block81 r d) (block82 r d) (by decide +kernel)
theorem closed8251_8494 (r : Rules) (d : Data r) : r.cover 8251 8494 :=
  r.merge (closed8251_8372 r d) (closed8373_8494 r d) (by decide +kernel)
theorem closed8100_8494 (r : Rules) (d : Data r) : r.cover 8100 8494 :=
  r.merge (closed8100_8250 r d) (closed8251_8494 r d) (by decide +kernel)
theorem closed8495_8555 (r : Rules) (d : Data r) : r.cover 8495 8555 :=
  r.merge (block83 r d) (block84 r d) (by decide +kernel)
theorem closed8556_8616 (r : Rules) (d : Data r) : r.cover 8556 8616 :=
  r.merge (block85 r d) (block86 r d) (by decide +kernel)
theorem closed8495_8616 (r : Rules) (d : Data r) : r.cover 8495 8616 :=
  r.merge (closed8495_8555 r d) (closed8556_8616 r d) (by decide +kernel)
theorem closed8617_8677 (r : Rules) (d : Data r) : r.cover 8617 8677 :=
  r.merge (block87 r d) (block88 r d) (by decide +kernel)
theorem closed8678_8799 (r : Rules) (d : Data r) : r.cover 8678 8799 :=
  r.merge (block89 r d) (block90 r d) (by decide +kernel)
theorem closed8617_8799 (r : Rules) (d : Data r) : r.cover 8617 8799 :=
  r.merge (closed8617_8677 r d) (closed8678_8799 r d) (by decide +kernel)
theorem closed8495_8799 (r : Rules) (d : Data r) : r.cover 8495 8799 :=
  r.merge (closed8495_8616 r d) (closed8617_8799 r d) (by decide +kernel)
theorem closed8100_8799 (r : Rules) (d : Data r) : r.cover 8100 8799 :=
  r.merge (closed8100_8494 r d) (closed8495_8799 r d) (by decide +kernel)
theorem closed7520_8799 (r : Rules) (d : Data r) : r.cover 7520 8799 :=
  r.merge (closed7520_8099 r d) (closed8100_8799 r d) (by decide +kernel)
theorem closed8861_8982 (r : Rules) (d : Data r) : r.cover 8861 8982 :=
  r.merge (block92 r d) (block93 r d) (by decide +kernel)
theorem closed8800_8982 (r : Rules) (d : Data r) : r.cover 8800 8982 :=
  r.merge (block91 r d) (closed8861_8982 r d) (by decide +kernel)
theorem closed8983_9104 (r : Rules) (d : Data r) : r.cover 8983 9104 :=
  r.merge (block94 r d) (block95 r d) (by decide +kernel)
theorem closed9105_9225 (r : Rules) (d : Data r) : r.cover 9105 9225 :=
  r.merge (block96 r d) (block97 r d) (by decide +kernel)
theorem closed8983_9225 (r : Rules) (d : Data r) : r.cover 8983 9225 :=
  r.merge (closed8983_9104 r d) (closed9105_9225 r d) (by decide +kernel)
theorem closed8800_9225 (r : Rules) (d : Data r) : r.cover 8800 9225 :=
  r.merge (closed8800_8982 r d) (closed8983_9225 r d) (by decide +kernel)
theorem closed9226_9347 (r : Rules) (d : Data r) : r.cover 9226 9347 :=
  r.merge (block98 r d) (block99 r d) (by decide +kernel)
theorem closed9348_9591 (r : Rules) (d : Data r) : r.cover 9348 9591 :=
  r.merge (block100 r d) (block101 r d) (by decide +kernel)
theorem closed9226_9591 (r : Rules) (d : Data r) : r.cover 9226 9591 :=
  r.merge (closed9226_9347 r d) (closed9348_9591 r d) (by decide +kernel)
theorem closed9592_9774 (r : Rules) (d : Data r) : r.cover 9592 9774 :=
  r.merge (block102 r d) (block103 r d) (by decide +kernel)
theorem closed9775_9957 (r : Rules) (d : Data r) : r.cover 9775 9957 :=
  r.merge (block104 r d) (block105 r d) (by decide +kernel)
theorem closed9592_9957 (r : Rules) (d : Data r) : r.cover 9592 9957 :=
  r.merge (closed9592_9774 r d) (closed9775_9957 r d) (by decide +kernel)
theorem closed9226_9957 (r : Rules) (d : Data r) : r.cover 9226 9957 :=
  r.merge (closed9226_9591 r d) (closed9592_9957 r d) (by decide +kernel)
theorem closed8800_9957 (r : Rules) (d : Data r) : r.cover 8800 9957 :=
  r.merge (closed8800_9225 r d) (closed9226_9957 r d) (by decide +kernel)
theorem closed9958_10200 (r : Rules) (d : Data r) : r.cover 9958 10200 :=
  r.merge (block106 r d) (block107 r d) (by decide +kernel)
theorem closed10201_10444 (r : Rules) (d : Data r) : r.cover 10201 10444 :=
  r.merge (block108 r d) (block109 r d) (by decide +kernel)
theorem closed9958_10444 (r : Rules) (d : Data r) : r.cover 9958 10444 :=
  r.merge (closed9958_10200 r d) (closed10201_10444 r d) (by decide +kernel)
theorem closed10445_10688 (r : Rules) (d : Data r) : r.cover 10445 10688 :=
  r.merge (block110 r d) (block111 r d) (by decide +kernel)
theorem closed10689_10932 (r : Rules) (d : Data r) : r.cover 10689 10932 :=
  r.merge (block112 r d) (block113 r d) (by decide +kernel)
theorem closed10445_10932 (r : Rules) (d : Data r) : r.cover 10445 10932 :=
  r.merge (closed10445_10688 r d) (closed10689_10932 r d) (by decide +kernel)
theorem closed9958_10932 (r : Rules) (d : Data r) : r.cover 9958 10932 :=
  r.merge (closed9958_10444 r d) (closed10445_10932 r d) (by decide +kernel)
theorem closed10933_11175 (r : Rules) (d : Data r) : r.cover 10933 11175 :=
  r.merge (block114 r d) (block115 r d) (by decide +kernel)
theorem closed11176_11419 (r : Rules) (d : Data r) : r.cover 11176 11419 :=
  r.merge (block116 r d) (block117 r d) (by decide +kernel)
theorem closed10933_11419 (r : Rules) (d : Data r) : r.cover 10933 11419 :=
  r.merge (closed10933_11175 r d) (closed11176_11419 r d) (by decide +kernel)
theorem closed11420_11663 (r : Rules) (d : Data r) : r.cover 11420 11663 :=
  r.merge (block118 r d) (block119 r d) (by decide +kernel)
theorem closed11664_11785 (r : Rules) (d : Data r) : r.cover 11664 11785 :=
  r.merge (block120 r d) (block121 r d) (by decide +kernel)
theorem closed11420_11785 (r : Rules) (d : Data r) : r.cover 11420 11785 :=
  r.merge (closed11420_11663 r d) (closed11664_11785 r d) (by decide +kernel)
theorem closed10933_11785 (r : Rules) (d : Data r) : r.cover 10933 11785 :=
  r.merge (closed10933_11419 r d) (closed11420_11785 r d) (by decide +kernel)
theorem closed9958_11785 (r : Rules) (d : Data r) : r.cover 9958 11785 :=
  r.merge (closed9958_10932 r d) (closed10933_11785 r d) (by decide +kernel)
theorem closed8800_11785 (r : Rules) (d : Data r) : r.cover 8800 11785 :=
  r.merge (closed8800_9957 r d) (closed9958_11785 r d) (by decide +kernel)
theorem closed7520_11785 (r : Rules) (d : Data r) : r.cover 7520 11785 :=
  r.merge (closed7520_8799 r d) (closed8800_11785 r d) (by decide +kernel)
theorem closed6300_11785 (r : Rules) (d : Data r) : r.cover 6300 11785 :=
  r.merge (closed6300_7519 r d) (closed7520_11785 r d) (by decide +kernel)
theorem closed11847_11968 (r : Rules) (d : Data r) : r.cover 11847 11968 :=
  r.merge (block123 r d) (block124 r d) (by decide +kernel)
theorem closed11786_11968 (r : Rules) (d : Data r) : r.cover 11786 11968 :=
  r.merge (block122 r d) (closed11847_11968 r d) (by decide +kernel)
theorem closed11969_12090 (r : Rules) (d : Data r) : r.cover 11969 12090 :=
  r.merge (block125 r d) (block126 r d) (by decide +kernel)
theorem closed12091_12211 (r : Rules) (d : Data r) : r.cover 12091 12211 :=
  r.merge (block127 r d) (block128 r d) (by decide +kernel)
theorem closed11969_12211 (r : Rules) (d : Data r) : r.cover 11969 12211 :=
  r.merge (closed11969_12090 r d) (closed12091_12211 r d) (by decide +kernel)
theorem closed11786_12211 (r : Rules) (d : Data r) : r.cover 11786 12211 :=
  r.merge (closed11786_11968 r d) (closed11969_12211 r d) (by decide +kernel)
theorem closed12212_12394 (r : Rules) (d : Data r) : r.cover 12212 12394 :=
  r.merge (block129 r d) (block130 r d) (by decide +kernel)
theorem closed12395_12638 (r : Rules) (d : Data r) : r.cover 12395 12638 :=
  r.merge (block131 r d) (block132 r d) (by decide +kernel)
theorem closed12212_12638 (r : Rules) (d : Data r) : r.cover 12212 12638 :=
  r.merge (closed12212_12394 r d) (closed12395_12638 r d) (by decide +kernel)
theorem closed12639_12882 (r : Rules) (d : Data r) : r.cover 12639 12882 :=
  r.merge (block133 r d) (block134 r d) (by decide +kernel)
theorem closed12883_13125 (r : Rules) (d : Data r) : r.cover 12883 13125 :=
  r.merge (block135 r d) (block136 r d) (by decide +kernel)
theorem closed12639_13125 (r : Rules) (d : Data r) : r.cover 12639 13125 :=
  r.merge (closed12639_12882 r d) (closed12883_13125 r d) (by decide +kernel)
theorem closed12212_13125 (r : Rules) (d : Data r) : r.cover 12212 13125 :=
  r.merge (closed12212_12638 r d) (closed12639_13125 r d) (by decide +kernel)
theorem closed11786_13125 (r : Rules) (d : Data r) : r.cover 11786 13125 :=
  r.merge (closed11786_12211 r d) (closed12212_13125 r d) (by decide +kernel)
theorem closed13248_13491 (r : Rules) (d : Data r) : r.cover 13248 13491 :=
  r.merge (block138 r d) (block139 r d) (by decide +kernel)
theorem closed13126_13491 (r : Rules) (d : Data r) : r.cover 13126 13491 :=
  r.merge (block137 r d) (closed13248_13491 r d) (by decide +kernel)
theorem closed13492_13735 (r : Rules) (d : Data r) : r.cover 13492 13735 :=
  r.merge (block140 r d) (block141 r d) (by decide +kernel)
theorem closed13736_13979 (r : Rules) (d : Data r) : r.cover 13736 13979 :=
  r.merge (block142 r d) (block143 r d) (by decide +kernel)
theorem closed13492_13979 (r : Rules) (d : Data r) : r.cover 13492 13979 :=
  r.merge (closed13492_13735 r d) (closed13736_13979 r d) (by decide +kernel)
theorem closed13126_13979 (r : Rules) (d : Data r) : r.cover 13126 13979 :=
  r.merge (closed13126_13491 r d) (closed13492_13979 r d) (by decide +kernel)
theorem closed13980_14222 (r : Rules) (d : Data r) : r.cover 13980 14222 :=
  r.merge (block144 r d) (block145 r d) (by decide +kernel)
theorem closed14223_14466 (r : Rules) (d : Data r) : r.cover 14223 14466 :=
  r.merge (block146 r d) (block147 r d) (by decide +kernel)
theorem closed13980_14466 (r : Rules) (d : Data r) : r.cover 13980 14466 :=
  r.merge (closed13980_14222 r d) (closed14223_14466 r d) (by decide +kernel)
theorem closed14467_14710 (r : Rules) (d : Data r) : r.cover 14467 14710 :=
  r.merge (block148 r d) (block149 r d) (by decide +kernel)
theorem closed14711_14954 (r : Rules) (d : Data r) : r.cover 14711 14954 :=
  r.merge (block150 r d) (block151 r d) (by decide +kernel)
theorem closed14467_14954 (r : Rules) (d : Data r) : r.cover 14467 14954 :=
  r.merge (closed14467_14710 r d) (closed14711_14954 r d) (by decide +kernel)
theorem closed13980_14954 (r : Rules) (d : Data r) : r.cover 13980 14954 :=
  r.merge (closed13980_14466 r d) (closed14467_14954 r d) (by decide +kernel)
theorem closed13126_14954 (r : Rules) (d : Data r) : r.cover 13126 14954 :=
  r.merge (closed13126_13979 r d) (closed13980_14954 r d) (by decide +kernel)
theorem closed11786_14954 (r : Rules) (d : Data r) : r.cover 11786 14954 :=
  r.merge (closed11786_13125 r d) (closed13126_14954 r d) (by decide +kernel)
theorem closed15076_15319 (r : Rules) (d : Data r) : r.cover 15076 15319 :=
  r.merge (block153 r d) (block154 r d) (by decide +kernel)
theorem closed14955_15319 (r : Rules) (d : Data r) : r.cover 14955 15319 :=
  r.merge (block152 r d) (closed15076_15319 r d) (by decide +kernel)
theorem closed15320_15563 (r : Rules) (d : Data r) : r.cover 15320 15563 :=
  r.merge (block155 r d) (block156 r d) (by decide +kernel)
theorem closed15564_15807 (r : Rules) (d : Data r) : r.cover 15564 15807 :=
  r.merge (block157 r d) (block158 r d) (by decide +kernel)
theorem closed15320_15807 (r : Rules) (d : Data r) : r.cover 15320 15807 :=
  r.merge (closed15320_15563 r d) (closed15564_15807 r d) (by decide +kernel)
theorem closed14955_15807 (r : Rules) (d : Data r) : r.cover 14955 15807 :=
  r.merge (closed14955_15319 r d) (closed15320_15807 r d) (by decide +kernel)
theorem closed15808_16294 (r : Rules) (d : Data r) : r.cover 15808 16294 :=
  r.merge (block159 r d) (block160 r d) (by decide +kernel)
theorem closed16295_16782 (r : Rules) (d : Data r) : r.cover 16295 16782 :=
  r.merge (block161 r d) (block162 r d) (by decide +kernel)
theorem closed15808_16782 (r : Rules) (d : Data r) : r.cover 15808 16782 :=
  r.merge (closed15808_16294 r d) (closed16295_16782 r d) (by decide +kernel)
theorem closed16783_17269 (r : Rules) (d : Data r) : r.cover 16783 17269 :=
  r.merge (block163 r d) (block164 r d) (by decide +kernel)
theorem closed17270_17757 (r : Rules) (d : Data r) : r.cover 17270 17757 :=
  r.merge (block165 r d) (block166 r d) (by decide +kernel)
theorem closed16783_17757 (r : Rules) (d : Data r) : r.cover 16783 17757 :=
  r.merge (closed16783_17269 r d) (closed17270_17757 r d) (by decide +kernel)
theorem closed15808_17757 (r : Rules) (d : Data r) : r.cover 15808 17757 :=
  r.merge (closed15808_16782 r d) (closed16783_17757 r d) (by decide +kernel)
theorem closed14955_17757 (r : Rules) (d : Data r) : r.cover 14955 17757 :=
  r.merge (closed14955_15807 r d) (closed15808_17757 r d) (by decide +kernel)
theorem closed17758_18244 (r : Rules) (d : Data r) : r.cover 17758 18244 :=
  r.merge (block167 r d) (block168 r d) (by decide +kernel)
theorem closed18245_18732 (r : Rules) (d : Data r) : r.cover 18245 18732 :=
  r.merge (block169 r d) (block170 r d) (by decide +kernel)
theorem closed17758_18732 (r : Rules) (d : Data r) : r.cover 17758 18732 :=
  r.merge (closed17758_18244 r d) (closed18245_18732 r d) (by decide +kernel)
theorem closed18733_19219 (r : Rules) (d : Data r) : r.cover 18733 19219 :=
  r.merge (block171 r d) (block172 r d) (by decide +kernel)
theorem closed19220_19707 (r : Rules) (d : Data r) : r.cover 19220 19707 :=
  r.merge (block173 r d) (block174 r d) (by decide +kernel)
theorem closed18733_19707 (r : Rules) (d : Data r) : r.cover 18733 19707 :=
  r.merge (closed18733_19219 r d) (closed19220_19707 r d) (by decide +kernel)
theorem closed17758_19707 (r : Rules) (d : Data r) : r.cover 17758 19707 :=
  r.merge (closed17758_18732 r d) (closed18733_19707 r d) (by decide +kernel)
theorem closed19708_20194 (r : Rules) (d : Data r) : r.cover 19708 20194 :=
  r.merge (block175 r d) (block176 r d) (by decide +kernel)
theorem closed20195_20682 (r : Rules) (d : Data r) : r.cover 20195 20682 :=
  r.merge (block177 r d) (block178 r d) (by decide +kernel)
theorem closed19708_20682 (r : Rules) (d : Data r) : r.cover 19708 20682 :=
  r.merge (closed19708_20194 r d) (closed20195_20682 r d) (by decide +kernel)
theorem closed20683_21169 (r : Rules) (d : Data r) : r.cover 20683 21169 :=
  r.merge (block179 r d) (block180 r d) (by decide +kernel)
theorem closed21170_21657 (r : Rules) (d : Data r) : r.cover 21170 21657 :=
  r.merge (block181 r d) (block182 r d) (by decide +kernel)
theorem closed20683_21657 (r : Rules) (d : Data r) : r.cover 20683 21657 :=
  r.merge (closed20683_21169 r d) (closed21170_21657 r d) (by decide +kernel)
theorem closed19708_21657 (r : Rules) (d : Data r) : r.cover 19708 21657 :=
  r.merge (closed19708_20682 r d) (closed20683_21657 r d) (by decide +kernel)
theorem closed17758_21657 (r : Rules) (d : Data r) : r.cover 17758 21657 :=
  r.merge (closed17758_19707 r d) (closed19708_21657 r d) (by decide +kernel)
theorem closed14955_21657 (r : Rules) (d : Data r) : r.cover 14955 21657 :=
  r.merge (closed14955_17757 r d) (closed17758_21657 r d) (by decide +kernel)
theorem closed11786_21657 (r : Rules) (d : Data r) : r.cover 11786 21657 :=
  r.merge (closed11786_14954 r d) (closed14955_21657 r d) (by decide +kernel)
theorem closed21901_22388 (r : Rules) (d : Data r) : r.cover 21901 22388 :=
  r.merge (block184 r d) (block185 r d) (by decide +kernel)
theorem closed21658_22388 (r : Rules) (d : Data r) : r.cover 21658 22388 :=
  r.merge (block183 r d) (closed21901_22388 r d) (by decide +kernel)
theorem closed22389_22875 (r : Rules) (d : Data r) : r.cover 22389 22875 :=
  r.merge (block186 r d) (block187 r d) (by decide +kernel)
theorem closed22876_23363 (r : Rules) (d : Data r) : r.cover 22876 23363 :=
  r.merge (block188 r d) (block189 r d) (by decide +kernel)
theorem closed22389_23363 (r : Rules) (d : Data r) : r.cover 22389 23363 :=
  r.merge (closed22389_22875 r d) (closed22876_23363 r d) (by decide +kernel)
theorem closed21658_23363 (r : Rules) (d : Data r) : r.cover 21658 23363 :=
  r.merge (closed21658_22388 r d) (closed22389_23363 r d) (by decide +kernel)
theorem closed23364_23850 (r : Rules) (d : Data r) : r.cover 23364 23850 :=
  r.merge (block190 r d) (block191 r d) (by decide +kernel)
theorem closed23851_24338 (r : Rules) (d : Data r) : r.cover 23851 24338 :=
  r.merge (block192 r d) (block193 r d) (by decide +kernel)
theorem closed23364_24338 (r : Rules) (d : Data r) : r.cover 23364 24338 :=
  r.merge (closed23364_23850 r d) (closed23851_24338 r d) (by decide +kernel)
theorem closed24339_25069 (r : Rules) (d : Data r) : r.cover 24339 25069 :=
  r.merge (block194 r d) (block195 r d) (by decide +kernel)
theorem closed25070_25557 (r : Rules) (d : Data r) : r.cover 25070 25557 :=
  r.merge (block196 r d) (block197 r d) (by decide +kernel)
theorem closed24339_25557 (r : Rules) (d : Data r) : r.cover 24339 25557 :=
  r.merge (closed24339_25069 r d) (closed25070_25557 r d) (by decide +kernel)
theorem closed23364_25557 (r : Rules) (d : Data r) : r.cover 23364 25557 :=
  r.merge (closed23364_24338 r d) (closed24339_25557 r d) (by decide +kernel)
theorem closed21658_25557 (r : Rules) (d : Data r) : r.cover 21658 25557 :=
  r.merge (closed21658_23363 r d) (closed23364_25557 r d) (by decide +kernel)
theorem closed25801_26288 (r : Rules) (d : Data r) : r.cover 25801 26288 :=
  r.merge (block199 r d) (block200 r d) (by decide +kernel)
theorem closed25558_26288 (r : Rules) (d : Data r) : r.cover 25558 26288 :=
  r.merge (block198 r d) (closed25801_26288 r d) (by decide +kernel)
theorem closed26289_27263 (r : Rules) (d : Data r) : r.cover 26289 27263 :=
  r.merge (block201 r d) (block202 r d) (by decide +kernel)
theorem closed27264_28238 (r : Rules) (d : Data r) : r.cover 27264 28238 :=
  r.merge (block203 r d) (block204 r d) (by decide +kernel)
theorem closed26289_28238 (r : Rules) (d : Data r) : r.cover 26289 28238 :=
  r.merge (closed26289_27263 r d) (closed27264_28238 r d) (by decide +kernel)
theorem closed25558_28238 (r : Rules) (d : Data r) : r.cover 25558 28238 :=
  r.merge (closed25558_26288 r d) (closed26289_28238 r d) (by decide +kernel)
theorem closed28239_29213 (r : Rules) (d : Data r) : r.cover 28239 29213 :=
  r.merge (block205 r d) (block206 r d) (by decide +kernel)
theorem closed29214_30188 (r : Rules) (d : Data r) : r.cover 29214 30188 :=
  r.merge (block207 r d) (block208 r d) (by decide +kernel)
theorem closed28239_30188 (r : Rules) (d : Data r) : r.cover 28239 30188 :=
  r.merge (closed28239_29213 r d) (closed29214_30188 r d) (by decide +kernel)
theorem closed30189_31163 (r : Rules) (d : Data r) : r.cover 30189 31163 :=
  r.merge (block209 r d) (block210 r d) (by decide +kernel)
theorem closed31164_32138 (r : Rules) (d : Data r) : r.cover 31164 32138 :=
  r.merge (block211 r d) (block212 r d) (by decide +kernel)
theorem closed30189_32138 (r : Rules) (d : Data r) : r.cover 30189 32138 :=
  r.merge (closed30189_31163 r d) (closed31164_32138 r d) (by decide +kernel)
theorem closed28239_32138 (r : Rules) (d : Data r) : r.cover 28239 32138 :=
  r.merge (closed28239_30188 r d) (closed30189_32138 r d) (by decide +kernel)
theorem closed25558_32138 (r : Rules) (d : Data r) : r.cover 25558 32138 :=
  r.merge (closed25558_28238 r d) (closed28239_32138 r d) (by decide +kernel)
theorem closed21658_32138 (r : Rules) (d : Data r) : r.cover 21658 32138 :=
  r.merge (closed21658_25557 r d) (closed25558_32138 r d) (by decide +kernel)
theorem closed32626_33600 (r : Rules) (d : Data r) : r.cover 32626 33600 :=
  r.merge (block214 r d) (block215 r d) (by decide +kernel)
theorem closed32139_33600 (r : Rules) (d : Data r) : r.cover 32139 33600 :=
  r.merge (block213 r d) (closed32626_33600 r d) (by decide +kernel)
theorem closed33601_34575 (r : Rules) (d : Data r) : r.cover 33601 34575 :=
  r.merge (block216 r d) (block217 r d) (by decide +kernel)
theorem closed34576_35550 (r : Rules) (d : Data r) : r.cover 34576 35550 :=
  r.merge (block218 r d) (block219 r d) (by decide +kernel)
theorem closed33601_35550 (r : Rules) (d : Data r) : r.cover 33601 35550 :=
  r.merge (closed33601_34575 r d) (closed34576_35550 r d) (by decide +kernel)
theorem closed32139_35550 (r : Rules) (d : Data r) : r.cover 32139 35550 :=
  r.merge (closed32139_33600 r d) (closed33601_35550 r d) (by decide +kernel)
theorem closed35551_36525 (r : Rules) (d : Data r) : r.cover 35551 36525 :=
  r.merge (block220 r d) (block221 r d) (by decide +kernel)
theorem closed36526_37500 (r : Rules) (d : Data r) : r.cover 36526 37500 :=
  r.merge (block222 r d) (block223 r d) (by decide +kernel)
theorem closed35551_37500 (r : Rules) (d : Data r) : r.cover 35551 37500 :=
  r.merge (closed35551_36525 r d) (closed36526_37500 r d) (by decide +kernel)
theorem closed37501_38476 (r : Rules) (d : Data r) : r.cover 37501 38476 :=
  r.merge (block224 r d) (block225 r d) (by decide +kernel)
theorem closed38477_39451 (r : Rules) (d : Data r) : r.cover 38477 39451 :=
  r.merge (block226 r d) (block227 r d) (by decide +kernel)
theorem closed37501_39451 (r : Rules) (d : Data r) : r.cover 37501 39451 :=
  r.merge (closed37501_38476 r d) (closed38477_39451 r d) (by decide +kernel)
theorem closed35551_39451 (r : Rules) (d : Data r) : r.cover 35551 39451 :=
  r.merge (closed35551_37500 r d) (closed37501_39451 r d) (by decide +kernel)
theorem closed32139_39451 (r : Rules) (d : Data r) : r.cover 32139 39451 :=
  r.merge (closed32139_35550 r d) (closed35551_39451 r d) (by decide +kernel)
theorem closed39452_40426 (r : Rules) (d : Data r) : r.cover 39452 40426 :=
  r.merge (block228 r d) (block229 r d) (by decide +kernel)
theorem closed40427_41401 (r : Rules) (d : Data r) : r.cover 40427 41401 :=
  r.merge (block230 r d) (block231 r d) (by decide +kernel)
theorem closed39452_41401 (r : Rules) (d : Data r) : r.cover 39452 41401 :=
  r.merge (closed39452_40426 r d) (closed40427_41401 r d) (by decide +kernel)
theorem closed41402_42376 (r : Rules) (d : Data r) : r.cover 41402 42376 :=
  r.merge (block232 r d) (block233 r d) (by decide +kernel)
theorem closed42377_43351 (r : Rules) (d : Data r) : r.cover 42377 43351 :=
  r.merge (block234 r d) (block235 r d) (by decide +kernel)
theorem closed41402_43351 (r : Rules) (d : Data r) : r.cover 41402 43351 :=
  r.merge (closed41402_42376 r d) (closed42377_43351 r d) (by decide +kernel)
theorem closed39452_43351 (r : Rules) (d : Data r) : r.cover 39452 43351 :=
  r.merge (closed39452_41401 r d) (closed41402_43351 r d) (by decide +kernel)
theorem closed43352_44814 (r : Rules) (d : Data r) : r.cover 43352 44814 :=
  r.merge (block236 r d) (block237 r d) (by decide +kernel)
theorem closed44815_46276 (r : Rules) (d : Data r) : r.cover 44815 46276 :=
  r.merge (block238 r d) (block239 r d) (by decide +kernel)
theorem closed43352_46276 (r : Rules) (d : Data r) : r.cover 43352 46276 :=
  r.merge (closed43352_44814 r d) (closed44815_46276 r d) (by decide +kernel)
theorem closed46277_47739 (r : Rules) (d : Data r) : r.cover 46277 47739 :=
  r.merge (block240 r d) (block241 r d) (by decide +kernel)
theorem closed47740_49201 (r : Rules) (d : Data r) : r.cover 47740 49201 :=
  r.merge (block242 r d) (block243 r d) (by decide +kernel)
theorem closed46277_49201 (r : Rules) (d : Data r) : r.cover 46277 49201 :=
  r.merge (closed46277_47739 r d) (closed47740_49201 r d) (by decide +kernel)
theorem closed43352_49201 (r : Rules) (d : Data r) : r.cover 43352 49201 :=
  r.merge (closed43352_46276 r d) (closed46277_49201 r d) (by decide +kernel)
theorem closed39452_49201 (r : Rules) (d : Data r) : r.cover 39452 49201 :=
  r.merge (closed39452_43351 r d) (closed43352_49201 r d) (by decide +kernel)
theorem closed32139_49201 (r : Rules) (d : Data r) : r.cover 32139 49201 :=
  r.merge (closed32139_39451 r d) (closed39452_49201 r d) (by decide +kernel)
theorem closed21658_49201 (r : Rules) (d : Data r) : r.cover 21658 49201 :=
  r.merge (closed21658_32138 r d) (closed32139_49201 r d) (by decide +kernel)
theorem closed11786_49201 (r : Rules) (d : Data r) : r.cover 11786 49201 :=
  r.merge (closed11786_21657 r d) (closed21658_49201 r d) (by decide +kernel)
theorem closed6300_49201 (r : Rules) (d : Data r) : r.cover 6300 49201 :=
  r.merge (closed6300_11785 r d) (closed11786_49201 r d) (by decide +kernel)
theorem closed50177_52126 (r : Rules) (d : Data r) : r.cover 50177 52126 :=
  r.merge (block245 r d) (block246 r d) (by decide +kernel)
theorem closed49202_52126 (r : Rules) (d : Data r) : r.cover 49202 52126 :=
  r.merge (block244 r d) (closed50177_52126 r d) (by decide +kernel)
theorem closed52127_54076 (r : Rules) (d : Data r) : r.cover 52127 54076 :=
  r.merge (block247 r d) (block248 r d) (by decide +kernel)
theorem closed54077_56026 (r : Rules) (d : Data r) : r.cover 54077 56026 :=
  r.merge (block249 r d) (block250 r d) (by decide +kernel)
theorem closed52127_56026 (r : Rules) (d : Data r) : r.cover 52127 56026 :=
  r.merge (closed52127_54076 r d) (closed54077_56026 r d) (by decide +kernel)
theorem closed49202_56026 (r : Rules) (d : Data r) : r.cover 49202 56026 :=
  r.merge (closed49202_52126 r d) (closed52127_56026 r d) (by decide +kernel)
theorem closed56027_57976 (r : Rules) (d : Data r) : r.cover 56027 57976 :=
  r.merge (block251 r d) (block252 r d) (by decide +kernel)
theorem closed57977_59926 (r : Rules) (d : Data r) : r.cover 57977 59926 :=
  r.merge (block253 r d) (block254 r d) (by decide +kernel)
theorem closed56027_59926 (r : Rules) (d : Data r) : r.cover 56027 59926 :=
  r.merge (closed56027_57976 r d) (closed57977_59926 r d) (by decide +kernel)
theorem closed59927_61876 (r : Rules) (d : Data r) : r.cover 59927 61876 :=
  r.merge (block255 r d) (block256 r d) (by decide +kernel)
theorem closed61877_63826 (r : Rules) (d : Data r) : r.cover 61877 63826 :=
  r.merge (block257 r d) (block258 r d) (by decide +kernel)
theorem closed59927_63826 (r : Rules) (d : Data r) : r.cover 59927 63826 :=
  r.merge (closed59927_61876 r d) (closed61877_63826 r d) (by decide +kernel)
theorem closed56027_63826 (r : Rules) (d : Data r) : r.cover 56027 63826 :=
  r.merge (closed56027_59926 r d) (closed59927_63826 r d) (by decide +kernel)
theorem closed49202_63826 (r : Rules) (d : Data r) : r.cover 49202 63826 :=
  r.merge (closed49202_56026 r d) (closed56027_63826 r d) (by decide +kernel)
theorem closed64802_66751 (r : Rules) (d : Data r) : r.cover 64802 66751 :=
  r.merge (block260 r d) (block261 r d) (by decide +kernel)
theorem closed63827_66751 (r : Rules) (d : Data r) : r.cover 63827 66751 :=
  r.merge (block259 r d) (closed64802_66751 r d) (by decide +kernel)
theorem closed66752_68701 (r : Rules) (d : Data r) : r.cover 66752 68701 :=
  r.merge (block262 r d) (block263 r d) (by decide +kernel)
theorem closed68702_70652 (r : Rules) (d : Data r) : r.cover 68702 70652 :=
  r.merge (block264 r d) (block265 r d) (by decide +kernel)
theorem closed66752_70652 (r : Rules) (d : Data r) : r.cover 66752 70652 :=
  r.merge (closed66752_68701 r d) (closed68702_70652 r d) (by decide +kernel)
theorem closed63827_70652 (r : Rules) (d : Data r) : r.cover 63827 70652 :=
  r.merge (closed63827_66751 r d) (closed66752_70652 r d) (by decide +kernel)
theorem closed70653_72602 (r : Rules) (d : Data r) : r.cover 70653 72602 :=
  r.merge (block266 r d) (block267 r d) (by decide +kernel)
theorem closed72603_74552 (r : Rules) (d : Data r) : r.cover 72603 74552 :=
  r.merge (block268 r d) (block269 r d) (by decide +kernel)
theorem closed70653_74552 (r : Rules) (d : Data r) : r.cover 70653 74552 :=
  r.merge (closed70653_72602 r d) (closed72603_74552 r d) (by decide +kernel)
theorem closed74553_76502 (r : Rules) (d : Data r) : r.cover 74553 76502 :=
  r.merge (block270 r d) (block271 r d) (by decide +kernel)
theorem closed76503_78452 (r : Rules) (d : Data r) : r.cover 76503 78452 :=
  r.merge (block272 r d) (block273 r d) (by decide +kernel)
theorem closed74553_78452 (r : Rules) (d : Data r) : r.cover 74553 78452 :=
  r.merge (closed74553_76502 r d) (closed76503_78452 r d) (by decide +kernel)
theorem closed70653_78452 (r : Rules) (d : Data r) : r.cover 70653 78452 :=
  r.merge (closed70653_74552 r d) (closed74553_78452 r d) (by decide +kernel)
theorem closed63827_78452 (r : Rules) (d : Data r) : r.cover 63827 78452 :=
  r.merge (closed63827_70652 r d) (closed70653_78452 r d) (by decide +kernel)
theorem closed49202_78452 (r : Rules) (d : Data r) : r.cover 49202 78452 :=
  r.merge (closed49202_63826 r d) (closed63827_78452 r d) (by decide +kernel)
theorem closed79428_81377 (r : Rules) (d : Data r) : r.cover 79428 81377 :=
  r.merge (block275 r d) (block276 r d) (by decide +kernel)
theorem closed78453_81377 (r : Rules) (d : Data r) : r.cover 78453 81377 :=
  r.merge (block274 r d) (closed79428_81377 r d) (by decide +kernel)
theorem closed81378_84302 (r : Rules) (d : Data r) : r.cover 81378 84302 :=
  r.merge (block277 r d) (block278 r d) (by decide +kernel)
theorem closed84303_88202 (r : Rules) (d : Data r) : r.cover 84303 88202 :=
  r.merge (block279 r d) (block280 r d) (by decide +kernel)
theorem closed81378_88202 (r : Rules) (d : Data r) : r.cover 81378 88202 :=
  r.merge (closed81378_84302 r d) (closed84303_88202 r d) (by decide +kernel)
theorem closed78453_88202 (r : Rules) (d : Data r) : r.cover 78453 88202 :=
  r.merge (closed78453_81377 r d) (closed81378_88202 r d) (by decide +kernel)
theorem closed88203_92102 (r : Rules) (d : Data r) : r.cover 88203 92102 :=
  r.merge (block281 r d) (block282 r d) (by decide +kernel)
theorem closed92103_96002 (r : Rules) (d : Data r) : r.cover 92103 96002 :=
  r.merge (block283 r d) (block284 r d) (by decide +kernel)
theorem closed88203_96002 (r : Rules) (d : Data r) : r.cover 88203 96002 :=
  r.merge (closed88203_92102 r d) (closed92103_96002 r d) (by decide +kernel)
theorem closed96003_99902 (r : Rules) (d : Data r) : r.cover 96003 99902 :=
  r.merge (block285 r d) (block286 r d) (by decide +kernel)
theorem closed99903_103803 (r : Rules) (d : Data r) : r.cover 99903 103803 :=
  r.merge (block287 r d) (block288 r d) (by decide +kernel)
theorem closed96003_103803 (r : Rules) (d : Data r) : r.cover 96003 103803 :=
  r.merge (closed96003_99902 r d) (closed99903_103803 r d) (by decide +kernel)
theorem closed88203_103803 (r : Rules) (d : Data r) : r.cover 88203 103803 :=
  r.merge (closed88203_96002 r d) (closed96003_103803 r d) (by decide +kernel)
theorem closed78453_103803 (r : Rules) (d : Data r) : r.cover 78453 103803 :=
  r.merge (closed78453_88202 r d) (closed88203_103803 r d) (by decide +kernel)
theorem closed103804_107703 (r : Rules) (d : Data r) : r.cover 103804 107703 :=
  r.merge (block289 r d) (block290 r d) (by decide +kernel)
theorem closed107704_111603 (r : Rules) (d : Data r) : r.cover 107704 111603 :=
  r.merge (block291 r d) (block292 r d) (by decide +kernel)
theorem closed103804_111603 (r : Rules) (d : Data r) : r.cover 103804 111603 :=
  r.merge (closed103804_107703 r d) (closed107704_111603 r d) (by decide +kernel)
theorem closed111604_115503 (r : Rules) (d : Data r) : r.cover 111604 115503 :=
  r.merge (block293 r d) (block294 r d) (by decide +kernel)
theorem closed115504_119403 (r : Rules) (d : Data r) : r.cover 115504 119403 :=
  r.merge (block295 r d) (block296 r d) (by decide +kernel)
theorem closed111604_119403 (r : Rules) (d : Data r) : r.cover 111604 119403 :=
  r.merge (closed111604_115503 r d) (closed115504_119403 r d) (by decide +kernel)
theorem closed103804_119403 (r : Rules) (d : Data r) : r.cover 103804 119403 :=
  r.merge (closed103804_111603 r d) (closed111604_119403 r d) (by decide +kernel)
theorem closed119404_123303 (r : Rules) (d : Data r) : r.cover 119404 123303 :=
  r.merge (block297 r d) (block298 r d) (by decide +kernel)
theorem closed123304_127203 (r : Rules) (d : Data r) : r.cover 123304 127203 :=
  r.merge (block299 r d) (block300 r d) (by decide +kernel)
theorem closed119404_127203 (r : Rules) (d : Data r) : r.cover 119404 127203 :=
  r.merge (closed119404_123303 r d) (closed123304_127203 r d) (by decide +kernel)
theorem closed127204_131103 (r : Rules) (d : Data r) : r.cover 127204 131103 :=
  r.merge (block301 r d) (block302 r d) (by decide +kernel)
theorem closed131104_135004 (r : Rules) (d : Data r) : r.cover 131104 135004 :=
  r.merge (block303 r d) (block304 r d) (by decide +kernel)
theorem closed127204_135004 (r : Rules) (d : Data r) : r.cover 127204 135004 :=
  r.merge (closed127204_131103 r d) (closed131104_135004 r d) (by decide +kernel)
theorem closed119404_135004 (r : Rules) (d : Data r) : r.cover 119404 135004 :=
  r.merge (closed119404_127203 r d) (closed127204_135004 r d) (by decide +kernel)
theorem closed103804_135004 (r : Rules) (d : Data r) : r.cover 103804 135004 :=
  r.merge (closed103804_119403 r d) (closed119404_135004 r d) (by decide +kernel)
theorem closed78453_135004 (r : Rules) (d : Data r) : r.cover 78453 135004 :=
  r.merge (closed78453_103803 r d) (closed103804_135004 r d) (by decide +kernel)
theorem closed49202_135004 (r : Rules) (d : Data r) : r.cover 49202 135004 :=
  r.merge (closed49202_78452 r d) (closed78453_135004 r d) (by decide +kernel)
theorem closed136955_140854 (r : Rules) (d : Data r) : r.cover 136955 140854 :=
  r.merge (block306 r d) (block307 r d) (by decide +kernel)
theorem closed135005_140854 (r : Rules) (d : Data r) : r.cover 135005 140854 :=
  r.merge (block305 r d) (closed136955_140854 r d) (by decide +kernel)
theorem closed140855_144754 (r : Rules) (d : Data r) : r.cover 140855 144754 :=
  r.merge (block308 r d) (block309 r d) (by decide +kernel)
theorem closed144755_148654 (r : Rules) (d : Data r) : r.cover 144755 148654 :=
  r.merge (block310 r d) (block311 r d) (by decide +kernel)
theorem closed140855_148654 (r : Rules) (d : Data r) : r.cover 140855 148654 :=
  r.merge (closed140855_144754 r d) (closed144755_148654 r d) (by decide +kernel)
theorem closed135005_148654 (r : Rules) (d : Data r) : r.cover 135005 148654 :=
  r.merge (closed135005_140854 r d) (closed140855_148654 r d) (by decide +kernel)
theorem closed148655_154504 (r : Rules) (d : Data r) : r.cover 148655 154504 :=
  r.merge (block312 r d) (block313 r d) (by decide +kernel)
theorem closed154505_162304 (r : Rules) (d : Data r) : r.cover 154505 162304 :=
  r.merge (block314 r d) (block315 r d) (by decide +kernel)
theorem closed148655_162304 (r : Rules) (d : Data r) : r.cover 148655 162304 :=
  r.merge (closed148655_154504 r d) (closed154505_162304 r d) (by decide +kernel)
theorem closed162305_170105 (r : Rules) (d : Data r) : r.cover 162305 170105 :=
  r.merge (block316 r d) (block317 r d) (by decide +kernel)
theorem closed170106_177905 (r : Rules) (d : Data r) : r.cover 170106 177905 :=
  r.merge (block318 r d) (block319 r d) (by decide +kernel)
theorem closed162305_177905 (r : Rules) (d : Data r) : r.cover 162305 177905 :=
  r.merge (closed162305_170105 r d) (closed170106_177905 r d) (by decide +kernel)
theorem closed148655_177905 (r : Rules) (d : Data r) : r.cover 148655 177905 :=
  r.merge (closed148655_162304 r d) (closed162305_177905 r d) (by decide +kernel)
theorem closed135005_177905 (r : Rules) (d : Data r) : r.cover 135005 177905 :=
  r.merge (closed135005_148654 r d) (closed148655_177905 r d) (by decide +kernel)
theorem closed181806_189605 (r : Rules) (d : Data r) : r.cover 181806 189605 :=
  r.merge (block321 r d) (block322 r d) (by decide +kernel)
theorem closed177906_189605 (r : Rules) (d : Data r) : r.cover 177906 189605 :=
  r.merge (block320 r d) (closed181806_189605 r d) (by decide +kernel)
theorem closed189606_197406 (r : Rules) (d : Data r) : r.cover 189606 197406 :=
  r.merge (block323 r d) (block324 r d) (by decide +kernel)
theorem closed197407_205206 (r : Rules) (d : Data r) : r.cover 197407 205206 :=
  r.merge (block325 r d) (block326 r d) (by decide +kernel)
theorem closed189606_205206 (r : Rules) (d : Data r) : r.cover 189606 205206 :=
  r.merge (closed189606_197406 r d) (closed197407_205206 r d) (by decide +kernel)
theorem closed177906_205206 (r : Rules) (d : Data r) : r.cover 177906 205206 :=
  r.merge (closed177906_189605 r d) (closed189606_205206 r d) (by decide +kernel)
theorem closed205207_213006 (r : Rules) (d : Data r) : r.cover 205207 213006 :=
  r.merge (block327 r d) (block328 r d) (by decide +kernel)
theorem closed213007_220806 (r : Rules) (d : Data r) : r.cover 213007 220806 :=
  r.merge (block329 r d) (block330 r d) (by decide +kernel)
theorem closed205207_220806 (r : Rules) (d : Data r) : r.cover 205207 220806 :=
  r.merge (closed205207_213006 r d) (closed213007_220806 r d) (by decide +kernel)
theorem closed220807_228606 (r : Rules) (d : Data r) : r.cover 220807 228606 :=
  r.merge (block331 r d) (block332 r d) (by decide +kernel)
theorem closed228607_236406 (r : Rules) (d : Data r) : r.cover 228607 236406 :=
  r.merge (block333 r d) (block334 r d) (by decide +kernel)
theorem closed220807_236406 (r : Rules) (d : Data r) : r.cover 220807 236406 :=
  r.merge (closed220807_228606 r d) (closed228607_236406 r d) (by decide +kernel)
theorem closed205207_236406 (r : Rules) (d : Data r) : r.cover 205207 236406 :=
  r.merge (closed205207_220806 r d) (closed220807_236406 r d) (by decide +kernel)
theorem closed177906_236406 (r : Rules) (d : Data r) : r.cover 177906 236406 :=
  r.merge (closed177906_205206 r d) (closed205207_236406 r d) (by decide +kernel)
theorem closed135005_236406 (r : Rules) (d : Data r) : r.cover 135005 236406 :=
  r.merge (closed135005_177905 r d) (closed177906_236406 r d) (by decide +kernel)
theorem closed240307_248106 (r : Rules) (d : Data r) : r.cover 240307 248106 :=
  r.merge (block336 r d) (block337 r d) (by decide +kernel)
theorem closed236407_248106 (r : Rules) (d : Data r) : r.cover 236407 248106 :=
  r.merge (block335 r d) (closed240307_248106 r d) (by decide +kernel)
theorem closed248107_255906 (r : Rules) (d : Data r) : r.cover 248107 255906 :=
  r.merge (block338 r d) (block339 r d) (by decide +kernel)
theorem closed255907_263707 (r : Rules) (d : Data r) : r.cover 255907 263707 :=
  r.merge (block340 r d) (block341 r d) (by decide +kernel)
theorem closed248107_263707 (r : Rules) (d : Data r) : r.cover 248107 263707 :=
  r.merge (closed248107_255906 r d) (closed255907_263707 r d) (by decide +kernel)
theorem closed236407_263707 (r : Rules) (d : Data r) : r.cover 236407 263707 :=
  r.merge (closed236407_248106 r d) (closed248107_263707 r d) (by decide +kernel)
theorem closed263708_271507 (r : Rules) (d : Data r) : r.cover 263708 271507 :=
  r.merge (block342 r d) (block343 r d) (by decide +kernel)
theorem closed271508_279307 (r : Rules) (d : Data r) : r.cover 271508 279307 :=
  r.merge (block344 r d) (block345 r d) (by decide +kernel)
theorem closed263708_279307 (r : Rules) (d : Data r) : r.cover 263708 279307 :=
  r.merge (closed263708_271507 r d) (closed271508_279307 r d) (by decide +kernel)
theorem closed279308_287107 (r : Rules) (d : Data r) : r.cover 279308 287107 :=
  r.merge (block346 r d) (block347 r d) (by decide +kernel)
theorem closed287108_294908 (r : Rules) (d : Data r) : r.cover 287108 294908 :=
  r.merge (block348 r d) (block349 r d) (by decide +kernel)
theorem closed279308_294908 (r : Rules) (d : Data r) : r.cover 279308 294908 :=
  r.merge (closed279308_287107 r d) (closed287108_294908 r d) (by decide +kernel)
theorem closed263708_294908 (r : Rules) (d : Data r) : r.cover 263708 294908 :=
  r.merge (closed263708_279307 r d) (closed279308_294908 r d) (by decide +kernel)
theorem closed236407_294908 (r : Rules) (d : Data r) : r.cover 236407 294908 :=
  r.merge (closed236407_263707 r d) (closed263708_294908 r d) (by decide +kernel)
theorem closed294909_302708 (r : Rules) (d : Data r) : r.cover 294909 302708 :=
  r.merge (block350 r d) (block351 r d) (by decide +kernel)
theorem closed302709_310508 (r : Rules) (d : Data r) : r.cover 302709 310508 :=
  r.merge (block352 r d) (block353 r d) (by decide +kernel)
theorem closed294909_310508 (r : Rules) (d : Data r) : r.cover 294909 310508 :=
  r.merge (closed294909_302708 r d) (closed302709_310508 r d) (by decide +kernel)
theorem closed310509_326109 (r : Rules) (d : Data r) : r.cover 310509 326109 :=
  r.merge (block354 r d) (block355 r d) (by decide +kernel)
theorem closed326110_341709 (r : Rules) (d : Data r) : r.cover 326110 341709 :=
  r.merge (block356 r d) (block357 r d) (by decide +kernel)
theorem closed310509_341709 (r : Rules) (d : Data r) : r.cover 310509 341709 :=
  r.merge (closed310509_326109 r d) (closed326110_341709 r d) (by decide +kernel)
theorem closed294909_341709 (r : Rules) (d : Data r) : r.cover 294909 341709 :=
  r.merge (closed294909_310508 r d) (closed310509_341709 r d) (by decide +kernel)
theorem closed341710_357309 (r : Rules) (d : Data r) : r.cover 341710 357309 :=
  r.merge (block358 r d) (block359 r d) (by decide +kernel)
theorem closed357310_372909 (r : Rules) (d : Data r) : r.cover 357310 372909 :=
  r.merge (block360 r d) (block361 r d) (by decide +kernel)
theorem closed341710_372909 (r : Rules) (d : Data r) : r.cover 341710 372909 :=
  r.merge (closed341710_357309 r d) (closed357310_372909 r d) (by decide +kernel)
theorem closed372910_388510 (r : Rules) (d : Data r) : r.cover 372910 388510 :=
  r.merge (block362 r d) (block363 r d) (by decide +kernel)
theorem closed388511_404110 (r : Rules) (d : Data r) : r.cover 388511 404110 :=
  r.merge (block364 r d) (block365 r d) (by decide +kernel)
theorem closed372910_404110 (r : Rules) (d : Data r) : r.cover 372910 404110 :=
  r.merge (closed372910_388510 r d) (closed388511_404110 r d) (by decide +kernel)
theorem closed341710_404110 (r : Rules) (d : Data r) : r.cover 341710 404110 :=
  r.merge (closed341710_372909 r d) (closed372910_404110 r d) (by decide +kernel)
theorem closed294909_404110 (r : Rules) (d : Data r) : r.cover 294909 404110 :=
  r.merge (closed294909_341709 r d) (closed341710_404110 r d) (by decide +kernel)
theorem closed236407_404110 (r : Rules) (d : Data r) : r.cover 236407 404110 :=
  r.merge (closed236407_294908 r d) (closed294909_404110 r d) (by decide +kernel)
theorem closed135005_404110 (r : Rules) (d : Data r) : r.cover 135005 404110 :=
  r.merge (closed135005_236406 r d) (closed236407_404110 r d) (by decide +kernel)
theorem closed49202_404110 (r : Rules) (d : Data r) : r.cover 49202 404110 :=
  r.merge (closed49202_135004 r d) (closed135005_404110 r d) (by decide +kernel)
theorem closed411911_427511 (r : Rules) (d : Data r) : r.cover 411911 427511 :=
  r.merge (block367 r d) (block368 r d) (by decide +kernel)
theorem closed404111_427511 (r : Rules) (d : Data r) : r.cover 404111 427511 :=
  r.merge (block366 r d) (closed411911_427511 r d) (by decide +kernel)
theorem closed427512_443111 (r : Rules) (d : Data r) : r.cover 427512 443111 :=
  r.merge (block369 r d) (block370 r d) (by decide +kernel)
theorem closed443112_458712 (r : Rules) (d : Data r) : r.cover 443112 458712 :=
  r.merge (block371 r d) (block372 r d) (by decide +kernel)
theorem closed427512_458712 (r : Rules) (d : Data r) : r.cover 427512 458712 :=
  r.merge (closed427512_443111 r d) (closed443112_458712 r d) (by decide +kernel)
theorem closed404111_458712 (r : Rules) (d : Data r) : r.cover 404111 458712 :=
  r.merge (closed404111_427511 r d) (closed427512_458712 r d) (by decide +kernel)
theorem closed458713_474312 (r : Rules) (d : Data r) : r.cover 458713 474312 :=
  r.merge (block373 r d) (block374 r d) (by decide +kernel)
theorem closed474313_489912 (r : Rules) (d : Data r) : r.cover 474313 489912 :=
  r.merge (block375 r d) (block376 r d) (by decide +kernel)
theorem closed458713_489912 (r : Rules) (d : Data r) : r.cover 458713 489912 :=
  r.merge (closed458713_474312 r d) (closed474313_489912 r d) (by decide +kernel)
theorem closed489913_505512 (r : Rules) (d : Data r) : r.cover 489913 505512 :=
  r.merge (block377 r d) (block378 r d) (by decide +kernel)
theorem closed505513_521113 (r : Rules) (d : Data r) : r.cover 505513 521113 :=
  r.merge (block379 r d) (block380 r d) (by decide +kernel)
theorem closed489913_521113 (r : Rules) (d : Data r) : r.cover 489913 521113 :=
  r.merge (closed489913_505512 r d) (closed505513_521113 r d) (by decide +kernel)
theorem closed458713_521113 (r : Rules) (d : Data r) : r.cover 458713 521113 :=
  r.merge (closed458713_489912 r d) (closed489913_521113 r d) (by decide +kernel)
theorem closed404111_521113 (r : Rules) (d : Data r) : r.cover 404111 521113 :=
  r.merge (closed404111_458712 r d) (closed458713_521113 r d) (by decide +kernel)
theorem closed528914_544514 (r : Rules) (d : Data r) : r.cover 528914 544514 :=
  r.merge (block382 r d) (block383 r d) (by decide +kernel)
theorem closed521114_544514 (r : Rules) (d : Data r) : r.cover 521114 544514 :=
  r.merge (block381 r d) (closed528914_544514 r d) (by decide +kernel)
theorem closed544515_560114 (r : Rules) (d : Data r) : r.cover 544515 560114 :=
  r.merge (block384 r d) (block385 r d) (by decide +kernel)
theorem closed560115_575715 (r : Rules) (d : Data r) : r.cover 560115 575715 :=
  r.merge (block386 r d) (block387 r d) (by decide +kernel)
theorem closed544515_575715 (r : Rules) (d : Data r) : r.cover 544515 575715 :=
  r.merge (closed544515_560114 r d) (closed560115_575715 r d) (by decide +kernel)
theorem closed521114_575715 (r : Rules) (d : Data r) : r.cover 521114 575715 :=
  r.merge (closed521114_544514 r d) (closed544515_575715 r d) (by decide +kernel)
theorem closed575716_599115 (r : Rules) (d : Data r) : r.cover 575716 599115 :=
  r.merge (block388 r d) (block389 r d) (by decide +kernel)
theorem closed599116_630315 (r : Rules) (d : Data r) : r.cover 599116 630315 :=
  r.merge (block390 r d) (block391 r d) (by decide +kernel)
theorem closed575716_630315 (r : Rules) (d : Data r) : r.cover 575716 630315 :=
  r.merge (closed575716_599115 r d) (closed599116_630315 r d) (by decide +kernel)
theorem closed630316_661516 (r : Rules) (d : Data r) : r.cover 630316 661516 :=
  r.merge (block392 r d) (block393 r d) (by decide +kernel)
theorem closed661517_692717 (r : Rules) (d : Data r) : r.cover 661517 692717 :=
  r.merge (block394 r d) (block395 r d) (by decide +kernel)
theorem closed630316_692717 (r : Rules) (d : Data r) : r.cover 630316 692717 :=
  r.merge (closed630316_661516 r d) (closed661517_692717 r d) (by decide +kernel)
theorem closed575716_692717 (r : Rules) (d : Data r) : r.cover 575716 692717 :=
  r.merge (closed575716_630315 r d) (closed630316_692717 r d) (by decide +kernel)
theorem closed521114_692717 (r : Rules) (d : Data r) : r.cover 521114 692717 :=
  r.merge (closed521114_575715 r d) (closed575716_692717 r d) (by decide +kernel)
theorem closed404111_692717 (r : Rules) (d : Data r) : r.cover 404111 692717 :=
  r.merge (closed404111_521113 r d) (closed521114_692717 r d) (by decide +kernel)
theorem closed708319_739518 (r : Rules) (d : Data r) : r.cover 708319 739518 :=
  r.merge (block397 r d) (block398 r d) (by decide +kernel)
theorem closed692718_739518 (r : Rules) (d : Data r) : r.cover 692718 739518 :=
  r.merge (block396 r d) (closed708319_739518 r d) (by decide +kernel)
theorem closed739519_770719 (r : Rules) (d : Data r) : r.cover 739519 770719 :=
  r.merge (block399 r d) (block400 r d) (by decide +kernel)
theorem closed770720_801920 (r : Rules) (d : Data r) : r.cover 770720 801920 :=
  r.merge (block401 r d) (block402 r d) (by decide +kernel)
theorem closed739519_801920 (r : Rules) (d : Data r) : r.cover 739519 801920 :=
  r.merge (closed739519_770719 r d) (closed770720_801920 r d) (by decide +kernel)
theorem closed692718_801920 (r : Rules) (d : Data r) : r.cover 692718 801920 :=
  r.merge (closed692718_739518 r d) (closed739519_801920 r d) (by decide +kernel)
theorem closed801921_833121 (r : Rules) (d : Data r) : r.cover 801921 833121 :=
  r.merge (block403 r d) (block404 r d) (by decide +kernel)
theorem closed833122_864321 (r : Rules) (d : Data r) : r.cover 833122 864321 :=
  r.merge (block405 r d) (block406 r d) (by decide +kernel)
theorem closed801921_864321 (r : Rules) (d : Data r) : r.cover 801921 864321 :=
  r.merge (closed801921_833121 r d) (closed833122_864321 r d) (by decide +kernel)
theorem closed864322_895522 (r : Rules) (d : Data r) : r.cover 864322 895522 :=
  r.merge (block407 r d) (block408 r d) (by decide +kernel)
theorem closed895523_926723 (r : Rules) (d : Data r) : r.cover 895523 926723 :=
  r.merge (block409 r d) (block410 r d) (by decide +kernel)
theorem closed864322_926723 (r : Rules) (d : Data r) : r.cover 864322 926723 :=
  r.merge (closed864322_895522 r d) (closed895523_926723 r d) (by decide +kernel)
theorem closed801921_926723 (r : Rules) (d : Data r) : r.cover 801921 926723 :=
  r.merge (closed801921_864321 r d) (closed864322_926723 r d) (by decide +kernel)
theorem closed692718_926723 (r : Rules) (d : Data r) : r.cover 692718 926723 :=
  r.merge (closed692718_801920 r d) (closed801921_926723 r d) (by decide +kernel)
theorem closed926724_957924 (r : Rules) (d : Data r) : r.cover 926724 957924 :=
  r.merge (block411 r d) (block412 r d) (by decide +kernel)
theorem closed957925_989124 (r : Rules) (d : Data r) : r.cover 957925 989124 :=
  r.merge (block413 r d) (block414 r d) (by decide +kernel)
theorem closed926724_989124 (r : Rules) (d : Data r) : r.cover 926724 989124 :=
  r.merge (closed926724_957924 r d) (closed957925_989124 r d) (by decide +kernel)
theorem closed989125_1020325 (r : Rules) (d : Data r) : r.cover 989125 1020325 :=
  r.merge (block415 r d) (block416 r d) (by decide +kernel)
theorem closed1020326_1051526 (r : Rules) (d : Data r) : r.cover 1020326 1051526 :=
  r.merge (block417 r d) (block418 r d) (by decide +kernel)
theorem closed989125_1051526 (r : Rules) (d : Data r) : r.cover 989125 1051526 :=
  r.merge (closed989125_1020325 r d) (closed1020326_1051526 r d) (by decide +kernel)
theorem closed926724_1051526 (r : Rules) (d : Data r) : r.cover 926724 1051526 :=
  r.merge (closed926724_989124 r d) (closed989125_1051526 r d) (by decide +kernel)
theorem closed1051527_1082727 (r : Rules) (d : Data r) : r.cover 1051527 1082727 :=
  r.merge (block419 r d) (block420 r d) (by decide +kernel)
theorem closed1082728_1113928 (r : Rules) (d : Data r) : r.cover 1082728 1113928 :=
  r.merge (block421 r d) (block422 r d) (by decide +kernel)
theorem closed1051527_1113928 (r : Rules) (d : Data r) : r.cover 1051527 1113928 :=
  r.merge (closed1051527_1082727 r d) (closed1082728_1113928 r d) (by decide +kernel)
theorem closed1113929_1160729 (r : Rules) (d : Data r) : r.cover 1113929 1160729 :=
  r.merge (block423 r d) (block424 r d) (by decide +kernel)
theorem closed1160730_1223131 (r : Rules) (d : Data r) : r.cover 1160730 1223131 :=
  r.merge (block425 r d) (block426 r d) (by decide +kernel)
theorem closed1113929_1223131 (r : Rules) (d : Data r) : r.cover 1113929 1223131 :=
  r.merge (closed1113929_1160729 r d) (closed1160730_1223131 r d) (by decide +kernel)
theorem closed1051527_1223131 (r : Rules) (d : Data r) : r.cover 1051527 1223131 :=
  r.merge (closed1051527_1113928 r d) (closed1113929_1223131 r d) (by decide +kernel)
theorem closed926724_1223131 (r : Rules) (d : Data r) : r.cover 926724 1223131 :=
  r.merge (closed926724_1051526 r d) (closed1051527_1223131 r d) (by decide +kernel)
theorem closed692718_1223131 (r : Rules) (d : Data r) : r.cover 692718 1223131 :=
  r.merge (closed692718_926723 r d) (closed926724_1223131 r d) (by decide +kernel)
theorem closed404111_1223131 (r : Rules) (d : Data r) : r.cover 404111 1223131 :=
  r.merge (closed404111_692717 r d) (closed692718_1223131 r d) (by decide +kernel)
theorem closed1254332_1316733 (r : Rules) (d : Data r) : r.cover 1254332 1316733 :=
  r.merge (block428 r d) (block429 r d) (by decide +kernel)
theorem closed1223132_1316733 (r : Rules) (d : Data r) : r.cover 1223132 1316733 :=
  r.merge (block427 r d) (closed1254332_1316733 r d) (by decide +kernel)
theorem closed1316734_1379134 (r : Rules) (d : Data r) : r.cover 1316734 1379134 :=
  r.merge (block430 r d) (block431 r d) (by decide +kernel)
theorem closed1379135_1441536 (r : Rules) (d : Data r) : r.cover 1379135 1441536 :=
  r.merge (block432 r d) (block433 r d) (by decide +kernel)
theorem closed1316734_1441536 (r : Rules) (d : Data r) : r.cover 1316734 1441536 :=
  r.merge (closed1316734_1379134 r d) (closed1379135_1441536 r d) (by decide +kernel)
theorem closed1223132_1441536 (r : Rules) (d : Data r) : r.cover 1223132 1441536 :=
  r.merge (closed1223132_1316733 r d) (closed1316734_1441536 r d) (by decide +kernel)
theorem closed1441537_1503937 (r : Rules) (d : Data r) : r.cover 1441537 1503937 :=
  r.merge (block434 r d) (block435 r d) (by decide +kernel)
theorem closed1503938_1566339 (r : Rules) (d : Data r) : r.cover 1503938 1566339 :=
  r.merge (block436 r d) (block437 r d) (by decide +kernel)
theorem closed1441537_1566339 (r : Rules) (d : Data r) : r.cover 1441537 1566339 :=
  r.merge (closed1441537_1503937 r d) (closed1503938_1566339 r d) (by decide +kernel)
theorem closed1566340_1628740 (r : Rules) (d : Data r) : r.cover 1566340 1628740 :=
  r.merge (block438 r d) (block439 r d) (by decide +kernel)
theorem closed1628741_1691142 (r : Rules) (d : Data r) : r.cover 1628741 1691142 :=
  r.merge (block440 r d) (block441 r d) (by decide +kernel)
theorem closed1566340_1691142 (r : Rules) (d : Data r) : r.cover 1566340 1691142 :=
  r.merge (closed1566340_1628740 r d) (closed1628741_1691142 r d) (by decide +kernel)
theorem closed1441537_1691142 (r : Rules) (d : Data r) : r.cover 1441537 1691142 :=
  r.merge (closed1441537_1566339 r d) (closed1566340_1691142 r d) (by decide +kernel)
theorem closed1223132_1691142 (r : Rules) (d : Data r) : r.cover 1223132 1691142 :=
  r.merge (closed1223132_1441536 r d) (closed1441537_1691142 r d) (by decide +kernel)
theorem closed1722344_1784744 (r : Rules) (d : Data r) : r.cover 1722344 1784744 :=
  r.merge (block443 r d) (block444 r d) (by decide +kernel)
theorem closed1691143_1784744 (r : Rules) (d : Data r) : r.cover 1691143 1784744 :=
  r.merge (block442 r d) (closed1722344_1784744 r d) (by decide +kernel)
theorem closed1784745_1847146 (r : Rules) (d : Data r) : r.cover 1784745 1847146 :=
  r.merge (block445 r d) (block446 r d) (by decide +kernel)
theorem closed1847147_1909547 (r : Rules) (d : Data r) : r.cover 1847147 1909547 :=
  r.merge (block447 r d) (block448 r d) (by decide +kernel)
theorem closed1784745_1909547 (r : Rules) (d : Data r) : r.cover 1784745 1909547 :=
  r.merge (closed1784745_1847146 r d) (closed1847147_1909547 r d) (by decide +kernel)
theorem closed1691143_1909547 (r : Rules) (d : Data r) : r.cover 1691143 1909547 :=
  r.merge (closed1691143_1784744 r d) (closed1784745_1909547 r d) (by decide +kernel)
theorem closed1909548_1971949 (r : Rules) (d : Data r) : r.cover 1909548 1971949 :=
  r.merge (block449 r d) (block450 r d) (by decide +kernel)
theorem closed1971950_2034350 (r : Rules) (d : Data r) : r.cover 1971950 2034350 :=
  r.merge (block451 r d) (block452 r d) (by decide +kernel)
theorem closed1909548_2034350 (r : Rules) (d : Data r) : r.cover 1909548 2034350 :=
  r.merge (closed1909548_1971949 r d) (closed1971950_2034350 r d) (by decide +kernel)
theorem closed2034351_2096752 (r : Rules) (d : Data r) : r.cover 2034351 2096752 :=
  r.merge (block453 r d) (block454 r d) (by decide +kernel)
theorem closed2096753_2159154 (r : Rules) (d : Data r) : r.cover 2096753 2159154 :=
  r.merge (block455 r d) (block456 r d) (by decide +kernel)
theorem closed2034351_2159154 (r : Rules) (d : Data r) : r.cover 2034351 2159154 :=
  r.merge (closed2034351_2096752 r d) (closed2096753_2159154 r d) (by decide +kernel)
theorem closed1909548_2159154 (r : Rules) (d : Data r) : r.cover 1909548 2159154 :=
  r.merge (closed1909548_2034350 r d) (closed2034351_2159154 r d) (by decide +kernel)
theorem closed1691143_2159154 (r : Rules) (d : Data r) : r.cover 1691143 2159154 :=
  r.merge (closed1691143_1909547 r d) (closed1909548_2159154 r d) (by decide +kernel)
theorem closed1223132_2159154 (r : Rules) (d : Data r) : r.cover 1223132 2159154 :=
  r.merge (closed1223132_1691142 r d) (closed1691143_2159154 r d) (by decide +kernel)
theorem closed2190356_2252756 (r : Rules) (d : Data r) : r.cover 2190356 2252756 :=
  r.merge (block458 r d) (block459 r d) (by decide +kernel)
theorem closed2159155_2252756 (r : Rules) (d : Data r) : r.cover 2159155 2252756 :=
  r.merge (block457 r d) (closed2190356_2252756 r d) (by decide +kernel)
theorem closed2252757_2377559 (r : Rules) (d : Data r) : r.cover 2252757 2377559 :=
  r.merge (block460 r d) (block461 r d) (by decide +kernel)
theorem closed2377560_2502362 (r : Rules) (d : Data r) : r.cover 2377560 2502362 :=
  r.merge (block462 r d) (block463 r d) (by decide +kernel)
theorem closed2252757_2502362 (r : Rules) (d : Data r) : r.cover 2252757 2502362 :=
  r.merge (closed2252757_2377559 r d) (closed2377560_2502362 r d) (by decide +kernel)
theorem closed2159155_2502362 (r : Rules) (d : Data r) : r.cover 2159155 2502362 :=
  r.merge (closed2159155_2252756 r d) (closed2252757_2502362 r d) (by decide +kernel)
theorem closed2502363_2627165 (r : Rules) (d : Data r) : r.cover 2502363 2627165 :=
  r.merge (block464 r d) (block465 r d) (by decide +kernel)
theorem closed2627166_2751968 (r : Rules) (d : Data r) : r.cover 2627166 2751968 :=
  r.merge (block466 r d) (block467 r d) (by decide +kernel)
theorem closed2502363_2751968 (r : Rules) (d : Data r) : r.cover 2502363 2751968 :=
  r.merge (closed2502363_2627165 r d) (closed2627166_2751968 r d) (by decide +kernel)
theorem closed2751969_2876771 (r : Rules) (d : Data r) : r.cover 2751969 2876771 :=
  r.merge (block468 r d) (block469 r d) (by decide +kernel)
theorem closed2876772_3001574 (r : Rules) (d : Data r) : r.cover 2876772 3001574 :=
  r.merge (block470 r d) (block471 r d) (by decide +kernel)
theorem closed2751969_3001574 (r : Rules) (d : Data r) : r.cover 2751969 3001574 :=
  r.merge (closed2751969_2876771 r d) (closed2876772_3001574 r d) (by decide +kernel)
theorem closed2502363_3001574 (r : Rules) (d : Data r) : r.cover 2502363 3001574 :=
  r.merge (closed2502363_2751968 r d) (closed2751969_3001574 r d) (by decide +kernel)
theorem closed2159155_3001574 (r : Rules) (d : Data r) : r.cover 2159155 3001574 :=
  r.merge (closed2159155_2502362 r d) (closed2502363_3001574 r d) (by decide +kernel)
theorem closed3001575_3126378 (r : Rules) (d : Data r) : r.cover 3001575 3126378 :=
  r.merge (block472 r d) (block473 r d) (by decide +kernel)
theorem closed3126379_3251181 (r : Rules) (d : Data r) : r.cover 3126379 3251181 :=
  r.merge (block474 r d) (block475 r d) (by decide +kernel)
theorem closed3001575_3251181 (r : Rules) (d : Data r) : r.cover 3001575 3251181 :=
  r.merge (closed3001575_3126378 r d) (closed3126379_3251181 r d) (by decide +kernel)
theorem closed3251182_3375984 (r : Rules) (d : Data r) : r.cover 3251182 3375984 :=
  r.merge (block476 r d) (block477 r d) (by decide +kernel)
theorem closed3375985_3500787 (r : Rules) (d : Data r) : r.cover 3375985 3500787 :=
  r.merge (block478 r d) (block479 r d) (by decide +kernel)
theorem closed3251182_3500787 (r : Rules) (d : Data r) : r.cover 3251182 3500787 :=
  r.merge (closed3251182_3375984 r d) (closed3375985_3500787 r d) (by decide +kernel)
theorem closed3001575_3500787 (r : Rules) (d : Data r) : r.cover 3001575 3500787 :=
  r.merge (closed3001575_3251181 r d) (closed3251182_3500787 r d) (by decide +kernel)
theorem closed3500788_3625590 (r : Rules) (d : Data r) : r.cover 3500788 3625590 :=
  r.merge (block480 r d) (block481 r d) (by decide +kernel)
theorem closed3625591_3750393 (r : Rules) (d : Data r) : r.cover 3625591 3750393 :=
  r.merge (block482 r d) (block483 r d) (by decide +kernel)
theorem closed3500788_3750393 (r : Rules) (d : Data r) : r.cover 3500788 3750393 :=
  r.merge (closed3500788_3625590 r d) (closed3625591_3750393 r d) (by decide +kernel)
theorem closed3750394_3875196 (r : Rules) (d : Data r) : r.cover 3750394 3875196 :=
  r.merge (block484 r d) (block485 r d) (by decide +kernel)
theorem closed3875197_3999999 (r : Rules) (d : Data r) : r.cover 3875197 3999999 :=
  r.merge (block486 r d) (block487 r d) (by decide +kernel)
theorem closed3750394_3999999 (r : Rules) (d : Data r) : r.cover 3750394 3999999 :=
  r.merge (closed3750394_3875196 r d) (closed3875197_3999999 r d) (by decide +kernel)
theorem closed3500788_3999999 (r : Rules) (d : Data r) : r.cover 3500788 3999999 :=
  r.merge (closed3500788_3750393 r d) (closed3750394_3999999 r d) (by decide +kernel)
theorem closed3001575_3999999 (r : Rules) (d : Data r) : r.cover 3001575 3999999 :=
  r.merge (closed3001575_3500787 r d) (closed3500788_3999999 r d) (by decide +kernel)
theorem closed2159155_3999999 (r : Rules) (d : Data r) : r.cover 2159155 3999999 :=
  r.merge (closed2159155_3001574 r d) (closed3001575_3999999 r d) (by decide +kernel)
theorem closed1223132_3999999 (r : Rules) (d : Data r) : r.cover 1223132 3999999 :=
  r.merge (closed1223132_2159154 r d) (closed2159155_3999999 r d) (by decide +kernel)
theorem closed404111_3999999 (r : Rules) (d : Data r) : r.cover 404111 3999999 :=
  r.merge (closed404111_1223131 r d) (closed1223132_3999999 r d) (by decide +kernel)
theorem closed49202_3999999 (r : Rules) (d : Data r) : r.cover 49202 3999999 :=
  r.merge (closed49202_404110 r d) (closed404111_3999999 r d) (by decide +kernel)
theorem closed6300_3999999 (r : Rules) (d : Data r) : r.cover 6300 3999999 :=
  r.merge (closed6300_49201 r d) (closed49202_3999999 r d) (by decide +kernel)
theorem generated (r : Rules) (d : Data r) : r.cover 6300 3999999 := closed6300_3999999 r d
end PiIntegral.Bulk

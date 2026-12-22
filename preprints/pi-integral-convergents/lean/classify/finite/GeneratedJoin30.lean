module

public import classify.finite.GeneratedJoin29

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j17534 (r : Rules) (d : Data r) : r.good 84047 2752684 42349 84048 236330 :=
  r.join (j17533 r d) (j13444 r d) 84047 2752684 (by decide +kernel)
theorem j17535 (r : Rules) (d : Data r) : r.good 180511 2752684 42349 180512 791127 :=
  r.join (j17534 r d) (j13477 r d) 180511 2752684 (by decide +kernel)
theorem j17536 (r : Rules) (d : Data r) : r.good 386117 2752684 42349 386118 1975494 :=
  r.join (j17535 r d) (j14370 r d) 386117 2752684 (by decide +kernel)
theorem j17537 (r : Rules) (d : Data r) : r.good 821647 2752684 42349 821648 4487598 :=
  r.join (j17536 r d) (j15368 r d) 821647 2752684 (by decide +kernel)
theorem j17538 (r : Rules) (d : Data r) : r.good 1742539 2752684 42349 1742540 9796633 :=
  r.join (j17537 r d) (j16473 r d) 1742539 2752684 (by decide +kernel)
theorem j17539 (r : Rules) (d : Data r) : r.good 2631533 5248105 2624053 2631534 43674 :=
  r.join (g191488_191744_1_1 r d) (g191744_192000_1_1 r d) 2631533 5248105 (by decide +kernel)
theorem j17540 (r : Rules) (d : Data r) : r.good 2639239 5263077 2631539 2639240 43682 :=
  r.join (g192000_192256_1_1 r d) (g192256_192512_1_1 r d) 2639239 5263077 (by decide +kernel)
theorem j17541 (r : Rules) (d : Data r) : r.good 2639239 5248105 2624053 2639240 87356 :=
  r.join (j17539 r d) (j17540 r d) 2639239 5248105 (by decide +kernel)
theorem j17542 (r : Rules) (d : Data r) : r.good 2639239 5218041 2609021 2639240 174677 :=
  r.join (j17525 r d) (j17541 r d) 2639239 5218041 (by decide +kernel)
theorem j17543 (r : Rules) (d : Data r) : r.good 2639239 5157057 2578529 2639240 349216 :=
  r.join (j17522 r d) (j17542 r d) 2639239 5157057 (by decide +kernel)
theorem j17544 (r : Rules) (d : Data r) : r.good 2646619 5278501 2639251 2646620 43690 :=
  r.join (g192512_192768_1_1 r d) (g192768_193024_1_1 r d) 2646619 5278501 (by decide +kernel)
theorem j17545 (r : Rules) (d : Data r) : r.good 2654123 5293281 2646641 2654124 43698 :=
  r.join (g193024_193280_1_1 r d) (g193280_193536_1_1 r d) 2654123 5293281 (by decide +kernel)
theorem j17546 (r : Rules) (d : Data r) : r.good 2654123 5278501 2639251 2654124 87388 :=
  r.join (j17544 r d) (j17545 r d) 2654123 5278501 (by decide +kernel)
theorem j17547 (r : Rules) (d : Data r) : r.good 2661493 5308285 2654143 2661494 43706 :=
  r.join (g193536_193792_1_1 r d) (g193792_194048_1_1 r d) 2661493 5308285 (by decide +kernel)
theorem j17548 (r : Rules) (d : Data r) : r.good 2669209 5322993 2661497 2669210 43716 :=
  r.join (g194048_194304_1_1 r d) (g194304_194560_1_1 r d) 2669209 5322993 (by decide +kernel)
theorem j17549 (r : Rules) (d : Data r) : r.good 2669209 5308285 2654143 2669210 87422 :=
  r.join (j17547 r d) (j17548 r d) 2669209 5308285 (by decide +kernel)
theorem j17550 (r : Rules) (d : Data r) : r.good 2669209 5278501 2639251 2669210 174810 :=
  r.join (j17546 r d) (j17549 r d) 2669209 5278501 (by decide +kernel)
theorem j17551 (r : Rules) (d : Data r) : r.good 2676911 5338461 2669231 2676912 43724 :=
  r.join (g194560_194816_1_1 r d) (g194816_195072_1_1 r d) 2676911 5338461 (by decide +kernel)
theorem j17552 (r : Rules) (d : Data r) : r.good 2684599 5353833 2676917 2684600 43732 :=
  r.join (g195072_195328_1_1 r d) (g195328_195584_1_1 r d) 2684599 5353833 (by decide +kernel)
theorem j17553 (r : Rules) (d : Data r) : r.good 2684599 5338461 2669231 2684600 87456 :=
  r.join (j17551 r d) (j17552 r d) 2684599 5338461 (by decide +kernel)
theorem j17554 (r : Rules) (d : Data r) : r.good 2689549 5369221 2684611 2689550 29301 :=
  r.join (g195584_195840_1_1 r d) (g195840_195927_1_1 r d) 2689549 5369221 (by decide +kernel)
theorem j17555 (r : Rules) (d : Data r) : r.good 2689549 5338461 2669231 2689550 116757 :=
  r.join (j17553 r d) (j17554 r d) 2689549 5338461 (by decide +kernel)
theorem j17556 (r : Rules) (d : Data r) : r.good 2689549 5278501 2639251 2689550 291567 :=
  r.join (j17550 r d) (j17555 r d) 2689549 5278501 (by decide +kernel)
theorem j17557 (r : Rules) (d : Data r) : r.good 2689549 5157057 2578529 2689550 640783 :=
  r.join (j17543 r d) (j17556 r d) 2689549 5157057 (by decide +kernel)
theorem j17558 (r : Rules) (d : Data r) : r.good 2689549 4916077 2458039 2689550 1337544 :=
  r.join (j17515 r d) (j17557 r d) 2689549 4916077 (by decide +kernel)
theorem j17559 (r : Rules) (d : Data r) : r.good 2689549 4434361 2217181 2689550 2723980 :=
  r.join (j17456 r d) (j17558 r d) 2689549 4434361 (by decide +kernel)
theorem j17560 (r : Rules) (d : Data r) : r.good 2689549 4001805 1742563 2689550 5464998 :=
  r.join (j16767 r d) (j17559 r d) 2689549 4001805 (by decide +kernel)
theorem j17561 (r : Rules) (d : Data r) : r.good 2689549 2752684 42349 2689550 15261631 :=
  r.join (j17538 r d) (j17560 r d) 2689549 2752684 (by decide +kernel)
theorem block467 (r : Rules) (d : Data r) : r.cover 2689568 2751968 :=
  r.finish (j17561 r d) 2689568 2751968 69 (by decide +kernel)
theorem j17562 (r : Rules) (d : Data r) : r.good 49871 2815344 43313 49872 36597 :=
  r.join (g4517_4608_1_64 r d) (j13432 r d) 49871 2815344 (by decide +kernel)
theorem j17563 (r : Rules) (d : Data r) : r.good 60961 2815344 43313 60962 100059 :=
  r.join (j17562 r d) (j13436 r d) 60961 2815344 (by decide +kernel)
theorem j17564 (r : Rules) (d : Data r) : r.good 84047 2815344 43313 84048 230730 :=
  r.join (j17563 r d) (j13444 r d) 84047 2815344 (by decide +kernel)
theorem j17565 (r : Rules) (d : Data r) : r.good 180511 2815344 43313 180512 785527 :=
  r.join (j17564 r d) (j13477 r d) 180511 2815344 (by decide +kernel)
theorem j17566 (r : Rules) (d : Data r) : r.good 386117 2815344 43313 386118 1969894 :=
  r.join (j17565 r d) (j14370 r d) 386117 2815344 (by decide +kernel)
theorem j17567 (r : Rules) (d : Data r) : r.good 821647 2815344 43313 821648 4481998 :=
  r.join (j17566 r d) (j15368 r d) 821647 2815344 (by decide +kernel)
theorem j17568 (r : Rules) (d : Data r) : r.good 1742539 2815344 43313 1742540 9791033 :=
  r.join (j17567 r d) (j16473 r d) 1742539 2815344 (by decide +kernel)
theorem j17569 (r : Rules) (d : Data r) : r.good 2692043 5369221 2684611 2692044 43740 :=
  r.join (g195584_195840_1_1 r d) (g195840_196096_1_1 r d) 2692043 5369221 (by decide +kernel)
theorem j17570 (r : Rules) (d : Data r) : r.good 2699461 5384101 2692051 2699462 43748 :=
  r.join (g196096_196352_1_1 r d) (g196352_196608_1_1 r d) 2699461 5384101 (by decide +kernel)
theorem j17571 (r : Rules) (d : Data r) : r.good 2699461 5369221 2684611 2699462 87488 :=
  r.join (j17569 r d) (j17570 r d) 2699461 5369221 (by decide +kernel)
theorem j17572 (r : Rules) (d : Data r) : r.good 2699461 5338461 2669231 2699462 174944 :=
  r.join (j17553 r d) (j17571 r d) 2699461 5338461 (by decide +kernel)
theorem j17573 (r : Rules) (d : Data r) : r.good 2699461 5278501 2639251 2699462 349754 :=
  r.join (j17550 r d) (j17572 r d) 2699461 5278501 (by decide +kernel)
theorem j17574 (r : Rules) (d : Data r) : r.good 2699461 5157057 2578529 2699462 698970 :=
  r.join (j17543 r d) (j17573 r d) 2699461 5157057 (by decide +kernel)
theorem j17575 (r : Rules) (d : Data r) : r.good 2699461 4916077 2458039 2699462 1395731 :=
  r.join (j17515 r d) (j17574 r d) 2699461 4916077 (by decide +kernel)
theorem j17576 (r : Rules) (d : Data r) : r.good 2699461 4434361 2217181 2699462 2782167 :=
  r.join (j17456 r d) (j17575 r d) 2699461 4434361 (by decide +kernel)
theorem j17577 (r : Rules) (d : Data r) : r.good 2699461 4001805 1742563 2699462 5523185 :=
  r.join (j16767 r d) (j17576 r d) 2699461 4001805 (by decide +kernel)
theorem j17578 (r : Rules) (d : Data r) : r.good 2707049 5398941 2699471 2707050 43758 :=
  r.join (g196608_196864_1_1 r d) (g196864_197120_1_1 r d) 2707049 5398941 (by decide +kernel)
theorem j17579 (r : Rules) (d : Data r) : r.good 2714567 5414113 2707057 2714568 43766 :=
  r.join (g197120_197376_1_1 r d) (g197376_197632_1_1 r d) 2714567 5414113 (by decide +kernel)
theorem j17580 (r : Rules) (d : Data r) : r.good 2714567 5398941 2699471 2714568 87524 :=
  r.join (j17578 r d) (j17579 r d) 2714567 5398941 (by decide +kernel)
theorem j17581 (r : Rules) (d : Data r) : r.good 2722063 5429145 2714573 2722064 43774 :=
  r.join (g197632_197888_1_1 r d) (g197888_198144_1_1 r d) 2722063 5429145 (by decide +kernel)
theorem j17582 (r : Rules) (d : Data r) : r.good 2729861 5444133 2722067 2729862 43782 :=
  r.join (g198144_198400_1_1 r d) (g198400_198656_1_1 r d) 2729861 5444133 (by decide +kernel)
theorem j17583 (r : Rules) (d : Data r) : r.good 2729861 5429145 2714573 2729862 87556 :=
  r.join (j17581 r d) (j17582 r d) 2729861 5429145 (by decide +kernel)
theorem j17584 (r : Rules) (d : Data r) : r.good 2729861 5398941 2699471 2729862 175080 :=
  r.join (j17580 r d) (j17583 r d) 2729861 5398941 (by decide +kernel)
theorem j17585 (r : Rules) (d : Data r) : r.good 2737841 5459737 2729869 2737842 43790 :=
  r.join (g198656_198912_1_1 r d) (g198912_199168_1_1 r d) 2737841 5459737 (by decide +kernel)
theorem j17586 (r : Rules) (d : Data r) : r.good 2745209 5475697 2737849 2745210 43798 :=
  r.join (g199168_199424_1_1 r d) (g199424_199680_1_1 r d) 2745209 5475697 (by decide +kernel)
theorem j17587 (r : Rules) (d : Data r) : r.good 2745209 5459737 2729869 2745210 87588 :=
  r.join (j17585 r d) (j17586 r d) 2745209 5459737 (by decide +kernel)
theorem j17588 (r : Rules) (d : Data r) : r.good 2751967 5490457 2745229 2751968 38330 :=
  r.join (g199680_199936_1_1 r d) (g199936_200128_1_1 r d) 2751967 5490457 (by decide +kernel)
theorem j17589 (r : Rules) (d : Data r) : r.good 2751967 5459737 2729869 2751968 125918 :=
  r.join (j17587 r d) (j17588 r d) 2751967 5459737 (by decide +kernel)
theorem j17590 (r : Rules) (d : Data r) : r.good 2751967 5398941 2699471 2751968 300998 :=
  r.join (j17584 r d) (j17589 r d) 2751967 5398941 (by decide +kernel)
theorem j17591 (r : Rules) (d : Data r) : r.good 2751967 4001805 1742563 2751968 5824183 :=
  r.join (j17577 r d) (j17590 r d) 2751967 4001805 (by decide +kernel)
theorem j17592 (r : Rules) (d : Data r) : r.good 2751967 2815344 43313 2751968 15615216 :=
  r.join (j17568 r d) (j17591 r d) 2751967 2815344 (by decide +kernel)
theorem block468 (r : Rules) (d : Data r) : r.cover 2751969 2814370 :=
  r.finish (j17592 r d) 2751969 2814370 69 (by decide +kernel)
theorem j17593 (r : Rules) (d : Data r) : r.good 49871 2877094 44263 49872 31354 :=
  r.join (g4604_4608_1_64 r d) (j13432 r d) 49871 2877094 (by decide +kernel)
theorem j17594 (r : Rules) (d : Data r) : r.good 60961 2877094 44263 60962 94816 :=
  r.join (j17593 r d) (j13436 r d) 60961 2877094 (by decide +kernel)
theorem j17595 (r : Rules) (d : Data r) : r.good 84047 2877094 44263 84048 225487 :=
  r.join (j17594 r d) (j13444 r d) 84047 2877094 (by decide +kernel)
theorem j17596 (r : Rules) (d : Data r) : r.good 180511 2877094 44263 180512 780284 :=
  r.join (j17595 r d) (j13477 r d) 180511 2877094 (by decide +kernel)
theorem j17597 (r : Rules) (d : Data r) : r.good 386117 2877094 44263 386118 1964651 :=
  r.join (j17596 r d) (j14370 r d) 386117 2877094 (by decide +kernel)
theorem j17598 (r : Rules) (d : Data r) : r.good 821647 2877094 44263 821648 4476755 :=
  r.join (j17597 r d) (j15368 r d) 821647 2877094 (by decide +kernel)
theorem j17599 (r : Rules) (d : Data r) : r.good 1742539 2877094 44263 1742540 9785790 :=
  r.join (j17598 r d) (j16473 r d) 1742539 2877094 (by decide +kernel)
theorem j17600 (r : Rules) (d : Data r) : r.good 2752889 5490457 2745229 2752890 43806 :=
  r.join (g199680_199936_1_1 r d) (g199936_200192_1_1 r d) 2752889 5490457 (by decide +kernel)
theorem j17601 (r : Rules) (d : Data r) : r.good 2760629 5505801 2752901 2760630 43816 :=
  r.join (g200192_200448_1_1 r d) (g200448_200704_1_1 r d) 2760629 5505801 (by decide +kernel)
theorem j17602 (r : Rules) (d : Data r) : r.good 2760629 5490457 2745229 2760630 87622 :=
  r.join (j17600 r d) (j17601 r d) 2760629 5490457 (by decide +kernel)
theorem j17603 (r : Rules) (d : Data r) : r.good 2760629 5459737 2729869 2760630 175210 :=
  r.join (j17587 r d) (j17602 r d) 2760629 5459737 (by decide +kernel)
theorem j17604 (r : Rules) (d : Data r) : r.good 2760629 5398941 2699471 2760630 350290 :=
  r.join (j17584 r d) (j17603 r d) 2760629 5398941 (by decide +kernel)
theorem j17605 (r : Rules) (d : Data r) : r.good 2768057 5521261 2760631 2768058 43824 :=
  r.join (g200704_200960_1_1 r d) (g200960_201216_1_1 r d) 2768057 5521261 (by decide +kernel)
theorem j17606 (r : Rules) (d : Data r) : r.good 2775611 5536137 2768069 2775612 43832 :=
  r.join (g201216_201472_1_1 r d) (g201472_201728_1_1 r d) 2775611 5536137 (by decide +kernel)
theorem j17607 (r : Rules) (d : Data r) : r.good 2775611 5521261 2760631 2775612 87656 :=
  r.join (j17605 r d) (j17606 r d) 2775611 5521261 (by decide +kernel)
theorem j17608 (r : Rules) (d : Data r) : r.good 2783419 5551225 2775613 2783420 43840 :=
  r.join (g201728_201984_1_1 r d) (g201984_202240_1_1 r d) 2783419 5551225 (by decide +kernel)
theorem j17609 (r : Rules) (d : Data r) : r.good 2791181 5566845 2783423 2791182 43848 :=
  r.join (g202240_202496_1_1 r d) (g202496_202752_1_1 r d) 2791181 5566845 (by decide +kernel)
theorem j17610 (r : Rules) (d : Data r) : r.good 2791181 5551225 2775613 2791182 87688 :=
  r.join (j17608 r d) (j17609 r d) 2791181 5551225 (by decide +kernel)
theorem j17611 (r : Rules) (d : Data r) : r.good 2791181 5521261 2760631 2791182 175344 :=
  r.join (j17607 r d) (j17610 r d) 2791181 5521261 (by decide +kernel)
theorem j17612 (r : Rules) (d : Data r) : r.good 2798759 5582365 2791183 2798760 43856 :=
  r.join (g202752_203008_1_1 r d) (g203008_203264_1_1 r d) 2798759 5582365 (by decide +kernel)
theorem j17613 (r : Rules) (d : Data r) : r.good 2806031 5597533 2798767 2806032 43864 :=
  r.join (g203264_203520_1_1 r d) (g203520_203776_1_1 r d) 2806031 5597533 (by decide +kernel)
theorem j17614 (r : Rules) (d : Data r) : r.good 2806031 5582365 2791183 2806032 87720 :=
  r.join (j17612 r d) (j17613 r d) 2806031 5582365 (by decide +kernel)
theorem j17615 (r : Rules) (d : Data r) : r.good 2813299 5612097 2806049 2813300 43872 :=
  r.join (g203776_204032_1_1 r d) (g204032_204288_1_1 r d) 2813299 5612097 (by decide +kernel)
theorem j17616 (r : Rules) (d : Data r) : r.good 2814347 5612097 2806049 2814348 50384 :=
  r.join (j17615 r d) (g204288_204364_1_1 r d) 2814347 5612097 (by decide +kernel)
theorem j17617 (r : Rules) (d : Data r) : r.good 2814347 5582365 2791183 2814348 138104 :=
  r.join (j17614 r d) (j17616 r d) 2814347 5582365 (by decide +kernel)
theorem j17618 (r : Rules) (d : Data r) : r.good 2814347 5521261 2760631 2814348 313448 :=
  r.join (j17611 r d) (j17617 r d) 2814347 5521261 (by decide +kernel)
theorem j17619 (r : Rules) (d : Data r) : r.good 2814347 5398941 2699471 2814348 663738 :=
  r.join (j17604 r d) (j17618 r d) 2814347 5398941 (by decide +kernel)
theorem j17620 (r : Rules) (d : Data r) : r.good 2814347 4001805 1742563 2814348 6186923 :=
  r.join (j17577 r d) (j17619 r d) 2814347 4001805 (by decide +kernel)
theorem j17621 (r : Rules) (d : Data r) : r.good 2814347 2877094 44263 2814348 15972713 :=
  r.join (j17599 r d) (j17620 r d) 2814347 2877094 (by decide +kernel)
theorem block469 (r : Rules) (d : Data r) : r.cover 2814371 2876771 :=
  r.finish (j17621 r d) 2814371 2876771 69 (by decide +kernel)
theorem j17622 (r : Rules) (d : Data r) : r.good 49871 2940144 45233 49872 26226 :=
  r.join (g4691_4864_1_64 r d) (g4864_5120_1_64 r d) 49871 2940144 (by decide +kernel)
theorem j17623 (r : Rules) (d : Data r) : r.good 60961 2940144 45233 60962 89688 :=
  r.join (j17622 r d) (j13436 r d) 60961 2940144 (by decide +kernel)
theorem j17624 (r : Rules) (d : Data r) : r.good 84047 2940144 45233 84048 220359 :=
  r.join (j17623 r d) (j13444 r d) 84047 2940144 (by decide +kernel)
theorem j17625 (r : Rules) (d : Data r) : r.good 180511 2940144 45233 180512 775156 :=
  r.join (j17624 r d) (j13477 r d) 180511 2940144 (by decide +kernel)
theorem j17626 (r : Rules) (d : Data r) : r.good 386117 2940144 45233 386118 1959523 :=
  r.join (j17625 r d) (j14370 r d) 386117 2940144 (by decide +kernel)
theorem j17627 (r : Rules) (d : Data r) : r.good 821647 2940144 45233 821648 4471627 :=
  r.join (j17626 r d) (j15368 r d) 821647 2940144 (by decide +kernel)
theorem j17628 (r : Rules) (d : Data r) : r.good 1742539 2940144 45233 1742540 9780662 :=
  r.join (j17627 r d) (j16473 r d) 1742539 2940144 (by decide +kernel)
theorem j17629 (r : Rules) (d : Data r) : r.good 2820773 5626617 2813309 2820774 43878 :=
  r.join (g204288_204544_1_1 r d) (g204544_204800_1_1 r d) 2820773 5626617 (by decide +kernel)
theorem j17630 (r : Rules) (d : Data r) : r.good 2820773 5612097 2806049 2820774 87750 :=
  r.join (j17615 r d) (j17629 r d) 2820773 5612097 (by decide +kernel)
theorem j17631 (r : Rules) (d : Data r) : r.good 2820773 5582365 2791183 2820774 175470 :=
  r.join (j17614 r d) (j17630 r d) 2820773 5582365 (by decide +kernel)
theorem j17632 (r : Rules) (d : Data r) : r.good 2820773 5521261 2760631 2820774 350814 :=
  r.join (j17611 r d) (j17631 r d) 2820773 5521261 (by decide +kernel)
theorem j17633 (r : Rules) (d : Data r) : r.good 2820773 5398941 2699471 2820774 701104 :=
  r.join (j17604 r d) (j17632 r d) 2820773 5398941 (by decide +kernel)
theorem j17634 (r : Rules) (d : Data r) : r.good 2828599 5641561 2820781 2828600 43886 :=
  r.join (g204800_205056_1_1 r d) (g205056_205312_1_1 r d) 2828599 5641561 (by decide +kernel)
theorem j17635 (r : Rules) (d : Data r) : r.good 2835733 5657221 2828611 2835734 43894 :=
  r.join (g205312_205568_1_1 r d) (g205568_205824_1_1 r d) 2835733 5657221 (by decide +kernel)
theorem j17636 (r : Rules) (d : Data r) : r.good 2835733 5641561 2820781 2835734 87780 :=
  r.join (j17634 r d) (j17635 r d) 2835733 5641561 (by decide +kernel)
theorem j17637 (r : Rules) (d : Data r) : r.good 2843213 5671473 2835737 2843214 43902 :=
  r.join (g205824_206080_1_1 r d) (g206080_206336_1_1 r d) 2843213 5671473 (by decide +kernel)
theorem j17638 (r : Rules) (d : Data r) : r.good 2850929 5686437 2843219 2850930 43910 :=
  r.join (g206336_206592_1_1 r d) (g206592_206848_1_1 r d) 2850929 5686437 (by decide +kernel)
theorem j17639 (r : Rules) (d : Data r) : r.good 2850929 5671473 2835737 2850930 87812 :=
  r.join (j17637 r d) (j17638 r d) 2850929 5671473 (by decide +kernel)
theorem j17640 (r : Rules) (d : Data r) : r.good 2850929 5641561 2820781 2850930 175592 :=
  r.join (j17636 r d) (j17639 r d) 2850929 5641561 (by decide +kernel)
theorem j17641 (r : Rules) (d : Data r) : r.good 2858641 5701881 2850941 2858642 43918 :=
  r.join (g206848_207104_1_1 r d) (g207104_207360_1_1 r d) 2858641 5701881 (by decide +kernel)
theorem j17642 (r : Rules) (d : Data r) : r.good 2866261 5717301 2858651 2866262 43926 :=
  r.join (g207360_207616_1_1 r d) (g207616_207872_1_1 r d) 2866261 5717301 (by decide +kernel)
theorem j17643 (r : Rules) (d : Data r) : r.good 2866261 5701881 2850941 2866262 87844 :=
  r.join (j17641 r d) (j17642 r d) 2866261 5701881 (by decide +kernel)
theorem j17644 (r : Rules) (d : Data r) : r.good 2873891 5732533 2866267 2873892 43934 :=
  r.join (g207872_208128_1_1 r d) (g208128_208384_1_1 r d) 2873891 5732533 (by decide +kernel)
theorem j17645 (r : Rules) (d : Data r) : r.good 2876761 5732533 2866267 2876762 58952 :=
  r.join (j17644 r d) (g208384_208559_1_1 r d) 2876761 5732533 (by decide +kernel)
theorem j17646 (r : Rules) (d : Data r) : r.good 2876761 5701881 2850941 2876762 146796 :=
  r.join (j17643 r d) (j17645 r d) 2876761 5701881 (by decide +kernel)
theorem j17647 (r : Rules) (d : Data r) : r.good 2876761 5641561 2820781 2876762 322388 :=
  r.join (j17640 r d) (j17646 r d) 2876761 5641561 (by decide +kernel)
theorem j17648 (r : Rules) (d : Data r) : r.good 2876761 5398941 2699471 2876762 1023492 :=
  r.join (j17633 r d) (j17647 r d) 2876761 5398941 (by decide +kernel)
theorem j17649 (r : Rules) (d : Data r) : r.good 2876761 4001805 1742563 2876762 6546677 :=
  r.join (j17577 r d) (j17648 r d) 2876761 4001805 (by decide +kernel)
theorem j17650 (r : Rules) (d : Data r) : r.good 2876761 2940144 45233 2876762 16327339 :=
  r.join (j17628 r d) (j17649 r d) 2876761 2940144 (by decide +kernel)
theorem block470 (r : Rules) (d : Data r) : r.cover 2876772 2939173 :=
  r.finish (j17650 r d) 2876772 2939173 69 (by decide +kernel)
theorem j17651 (r : Rules) (d : Data r) : r.good 49871 3001764 46181 49872 21087 :=
  r.join (g4775_4864_1_64 r d) (g4864_5120_1_64 r d) 49871 3001764 (by decide +kernel)
theorem j17652 (r : Rules) (d : Data r) : r.good 60961 3001764 46181 60962 84549 :=
  r.join (j17651 r d) (j13436 r d) 60961 3001764 (by decide +kernel)
theorem j17653 (r : Rules) (d : Data r) : r.good 84047 3001764 46181 84048 215220 :=
  r.join (j17652 r d) (j13444 r d) 84047 3001764 (by decide +kernel)
theorem j17654 (r : Rules) (d : Data r) : r.good 180511 3001764 46181 180512 770017 :=
  r.join (j17653 r d) (j13477 r d) 180511 3001764 (by decide +kernel)
theorem j17655 (r : Rules) (d : Data r) : r.good 386117 3001764 46181 386118 1954384 :=
  r.join (j17654 r d) (j14370 r d) 386117 3001764 (by decide +kernel)
theorem j17656 (r : Rules) (d : Data r) : r.good 821647 3001764 46181 821648 4466488 :=
  r.join (j17655 r d) (j15368 r d) 821647 3001764 (by decide +kernel)
theorem j17657 (r : Rules) (d : Data r) : r.good 1742539 3001764 46181 1742540 9775523 :=
  r.join (j17656 r d) (j16473 r d) 1742539 3001764 (by decide +kernel)
theorem j17658 (r : Rules) (d : Data r) : r.good 2881867 5747821 2873911 2881868 43942 :=
  r.join (g208384_208640_1_1 r d) (g208640_208896_1_1 r d) 2881867 5747821 (by decide +kernel)
theorem j17659 (r : Rules) (d : Data r) : r.good 2881867 5732533 2866267 2881868 87876 :=
  r.join (j17644 r d) (j17658 r d) 2881867 5732533 (by decide +kernel)
theorem j17660 (r : Rules) (d : Data r) : r.good 2881867 5701881 2850941 2881868 175720 :=
  r.join (j17643 r d) (j17659 r d) 2881867 5701881 (by decide +kernel)
theorem j17661 (r : Rules) (d : Data r) : r.good 2881867 5641561 2820781 2881868 351312 :=
  r.join (j17640 r d) (j17660 r d) 2881867 5641561 (by decide +kernel)
theorem j17662 (r : Rules) (d : Data r) : r.good 2889437 5763745 2881873 2889438 43950 :=
  r.join (g208896_209152_1_1 r d) (g209152_209408_1_1 r d) 2889437 5763745 (by decide +kernel)
theorem j17663 (r : Rules) (d : Data r) : r.good 2897131 5778885 2889443 2897132 43958 :=
  r.join (g209408_209664_1_1 r d) (g209664_209920_1_1 r d) 2897131 5778885 (by decide +kernel)
theorem j17664 (r : Rules) (d : Data r) : r.good 2897131 5763745 2881873 2897132 87908 :=
  r.join (j17662 r d) (j17663 r d) 2897131 5763745 (by decide +kernel)
theorem j17665 (r : Rules) (d : Data r) : r.good 2904791 5794341 2897171 2904792 43966 :=
  r.join (g209920_210176_1_1 r d) (g210176_210432_1_1 r d) 2904791 5794341 (by decide +kernel)
theorem j17666 (r : Rules) (d : Data r) : r.good 2912431 5809641 2904821 2912432 43974 :=
  r.join (g210432_210688_1_1 r d) (g210688_210944_1_1 r d) 2912431 5809641 (by decide +kernel)
theorem j17667 (r : Rules) (d : Data r) : r.good 2912431 5794341 2897171 2912432 87940 :=
  r.join (j17665 r d) (j17666 r d) 2912431 5794341 (by decide +kernel)
theorem j17668 (r : Rules) (d : Data r) : r.good 2912431 5763745 2881873 2912432 175848 :=
  r.join (j17664 r d) (j17667 r d) 2912431 5763745 (by decide +kernel)
theorem j17669 (r : Rules) (d : Data r) : r.good 2920037 5824893 2912447 2920038 43982 :=
  r.join (g210944_211200_1_1 r d) (g211200_211456_1_1 r d) 2920037 5824893 (by decide +kernel)
theorem j17670 (r : Rules) (d : Data r) : r.good 2927707 5840101 2920051 2927708 43988 :=
  r.join (g211456_211712_1_1 r d) (g211712_211968_1_1 r d) 2927707 5840101 (by decide +kernel)
theorem j17671 (r : Rules) (d : Data r) : r.good 2927707 5824893 2912447 2927708 87970 :=
  r.join (j17669 r d) (j17670 r d) 2927707 5824893 (by decide +kernel)
theorem j17672 (r : Rules) (d : Data r) : r.good 2935433 5855421 2927711 2935434 43996 :=
  r.join (g211968_212224_1_1 r d) (g212224_212480_1_1 r d) 2935433 5855421 (by decide +kernel)
theorem j17673 (r : Rules) (d : Data r) : r.good 2939173 5870893 2935447 2939174 23118 :=
  r.join (g212480_212736_1_1 r d) (g212736_212749_1_1 r d) 2939173 5870893 (by decide +kernel)
theorem j17674 (r : Rules) (d : Data r) : r.good 2939173 5855421 2927711 2939174 67114 :=
  r.join (j17672 r d) (j17673 r d) 2939173 5855421 (by decide +kernel)
theorem j17675 (r : Rules) (d : Data r) : r.good 2939173 5824893 2912447 2939174 155084 :=
  r.join (j17671 r d) (j17674 r d) 2939173 5824893 (by decide +kernel)
theorem j17676 (r : Rules) (d : Data r) : r.good 2939173 5763745 2881873 2939174 330932 :=
  r.join (j17668 r d) (j17675 r d) 2939173 5763745 (by decide +kernel)
theorem j17677 (r : Rules) (d : Data r) : r.good 2939173 5641561 2820781 2939174 682244 :=
  r.join (j17661 r d) (j17676 r d) 2939173 5641561 (by decide +kernel)
theorem j17678 (r : Rules) (d : Data r) : r.good 2939173 5398941 2699471 2939174 1383348 :=
  r.join (j17633 r d) (j17677 r d) 2939173 5398941 (by decide +kernel)
theorem j17679 (r : Rules) (d : Data r) : r.good 2939173 4001805 1742563 2939174 6906533 :=
  r.join (j17577 r d) (j17678 r d) 2939173 4001805 (by decide +kernel)
theorem j17680 (r : Rules) (d : Data r) : r.good 2939173 3001764 46181 2939174 16682056 :=
  r.join (j17657 r d) (j17679 r d) 2939173 3001764 (by decide +kernel)
theorem block471 (r : Rules) (d : Data r) : r.cover 2939174 3001574 :=
  r.finish (j17680 r d) 2939174 3001574 69 (by decide +kernel)
theorem j17681 (r : Rules) (d : Data r) : r.good 49871 3064294 47143 49872 15690 :=
  r.join (g4862_4864_1_64 r d) (g4864_5120_1_64 r d) 49871 3064294 (by decide +kernel)
theorem j17682 (r : Rules) (d : Data r) : r.good 60961 3064294 47143 60962 79152 :=
  r.join (j17681 r d) (j13436 r d) 60961 3064294 (by decide +kernel)
theorem j17683 (r : Rules) (d : Data r) : r.good 84047 3064294 47143 84048 209823 :=
  r.join (j17682 r d) (j13444 r d) 84047 3064294 (by decide +kernel)
theorem j17684 (r : Rules) (d : Data r) : r.good 180511 3064294 47143 180512 764620 :=
  r.join (j17683 r d) (j13477 r d) 180511 3064294 (by decide +kernel)
theorem j17685 (r : Rules) (d : Data r) : r.good 386117 3064294 47143 386118 1948987 :=
  r.join (j17684 r d) (j14370 r d) 386117 3064294 (by decide +kernel)
theorem j17686 (r : Rules) (d : Data r) : r.good 821647 3064294 47143 821648 4461091 :=
  r.join (j17685 r d) (j15368 r d) 821647 3064294 (by decide +kernel)
theorem j17687 (r : Rules) (d : Data r) : r.good 1742539 3064294 47143 1742540 9770126 :=
  r.join (j17686 r d) (j16473 r d) 1742539 3064294 (by decide +kernel)
theorem j17688 (r : Rules) (d : Data r) : r.good 2943173 5870893 2935447 2943174 44004 :=
  r.join (g212480_212736_1_1 r d) (g212736_212992_1_1 r d) 2943173 5870893 (by decide +kernel)
theorem j17689 (r : Rules) (d : Data r) : r.good 2943173 5855421 2927711 2943174 88000 :=
  r.join (j17672 r d) (j17688 r d) 2943173 5855421 (by decide +kernel)
theorem j17690 (r : Rules) (d : Data r) : r.good 2943173 5824893 2912447 2943174 175970 :=
  r.join (j17671 r d) (j17689 r d) 2943173 5824893 (by decide +kernel)
theorem j17691 (r : Rules) (d : Data r) : r.good 2943173 5763745 2881873 2943174 351818 :=
  r.join (j17668 r d) (j17690 r d) 2943173 5763745 (by decide +kernel)
theorem j17692 (r : Rules) (d : Data r) : r.good 2943173 5641561 2820781 2943174 703130 :=
  r.join (j17661 r d) (j17691 r d) 2943173 5641561 (by decide +kernel)
theorem j17693 (r : Rules) (d : Data r) : r.good 2943173 5398941 2699471 2943174 1404234 :=
  r.join (j17633 r d) (j17692 r d) 2943173 5398941 (by decide +kernel)
theorem j17694 (r : Rules) (d : Data r) : r.good 2950813 5886357 2943179 2950814 44012 :=
  r.join (g212992_213248_1_1 r d) (g213248_213504_1_1 r d) 2950813 5886357 (by decide +kernel)
theorem j17695 (r : Rules) (d : Data r) : r.good 2958677 5901633 2950817 2958678 44020 :=
  r.join (g213504_213760_1_1 r d) (g213760_214016_1_1 r d) 2958677 5901633 (by decide +kernel)
theorem j17696 (r : Rules) (d : Data r) : r.good 2958677 5886357 2943179 2958678 88032 :=
  r.join (j17694 r d) (j17695 r d) 2958677 5886357 (by decide +kernel)
theorem j17697 (r : Rules) (d : Data r) : r.good 2965993 5917413 2958707 2965994 44028 :=
  r.join (g214016_214272_1_1 r d) (g214272_214528_1_1 r d) 2965993 5917413 (by decide +kernel)
theorem j17698 (r : Rules) (d : Data r) : r.good 2973667 5932017 2966009 2973668 44035 :=
  r.join (g214528_214784_1_1 r d) (g214784_215040_1_1 r d) 2973667 5932017 (by decide +kernel)
theorem j17699 (r : Rules) (d : Data r) : r.good 2973667 5917413 2958707 2973668 88063 :=
  r.join (j17697 r d) (j17698 r d) 2973667 5917413 (by decide +kernel)
theorem j17700 (r : Rules) (d : Data r) : r.good 2973667 5886357 2943179 2973668 176095 :=
  r.join (j17696 r d) (j17699 r d) 2973667 5886357 (by decide +kernel)
theorem j17701 (r : Rules) (d : Data r) : r.good 2981323 5947345 2973673 2981324 44042 :=
  r.join (g215040_215296_1_1 r d) (g215296_215552_1_1 r d) 2981323 5947345 (by decide +kernel)
theorem j17702 (r : Rules) (d : Data r) : r.good 2988847 5962665 2981333 2988848 44050 :=
  r.join (g215552_215808_1_1 r d) (g215808_216064_1_1 r d) 2988847 5962665 (by decide +kernel)
theorem j17703 (r : Rules) (d : Data r) : r.good 2988847 5947345 2973673 2988848 88092 :=
  r.join (j17701 r d) (j17702 r d) 2988847 5947345 (by decide +kernel)
theorem j17704 (r : Rules) (d : Data r) : r.good 2996557 5977725 2988863 2996558 44058 :=
  r.join (g216064_216320_1_1 r d) (g216320_216576_1_1 r d) 2996557 5977725 (by decide +kernel)
theorem j17705 (r : Rules) (d : Data r) : r.good 3001553 5993121 2996561 3001554 29261 :=
  r.join (g216576_216832_1_1 r d) (g216832_216916_1_1 r d) 3001553 5993121 (by decide +kernel)
theorem j17706 (r : Rules) (d : Data r) : r.good 3001553 5977725 2988863 3001554 73319 :=
  r.join (j17704 r d) (j17705 r d) 3001553 5977725 (by decide +kernel)
theorem j17707 (r : Rules) (d : Data r) : r.good 3001553 5947345 2973673 3001554 161411 :=
  r.join (j17703 r d) (j17706 r d) 3001553 5947345 (by decide +kernel)
theorem j17708 (r : Rules) (d : Data r) : r.good 3001553 5886357 2943179 3001554 337506 :=
  r.join (j17700 r d) (j17707 r d) 3001553 5886357 (by decide +kernel)
theorem j17709 (r : Rules) (d : Data r) : r.good 3001553 5398941 2699471 3001554 1741740 :=
  r.join (j17693 r d) (j17708 r d) 3001553 5398941 (by decide +kernel)
theorem j17710 (r : Rules) (d : Data r) : r.good 3001553 4001805 1742563 3001554 7264925 :=
  r.join (j17577 r d) (j17709 r d) 3001553 4001805 (by decide +kernel)
theorem j17711 (r : Rules) (d : Data r) : r.good 3001553 3064294 47143 3001554 17035051 :=
  r.join (j17687 r d) (j17710 r d) 3001553 3064294 (by decide +kernel)
theorem block472 (r : Rules) (d : Data r) : r.cover 3001575 3063976 :=
  r.finish (j17711 r d) 3001575 3063976 69 (by decide +kernel)
theorem j17712 (r : Rules) (d : Data r) : r.good 60961 3127084 48109 60962 73620 :=
  r.join (g4952_5120_1_64 r d) (j13436 r d) 60961 3127084 (by decide +kernel)
theorem j17713 (r : Rules) (d : Data r) : r.good 84047 3127084 48109 84048 204291 :=
  r.join (j17712 r d) (j13444 r d) 84047 3127084 (by decide +kernel)
theorem j17714 (r : Rules) (d : Data r) : r.good 180511 3127084 48109 180512 759088 :=
  r.join (j17713 r d) (j13477 r d) 180511 3127084 (by decide +kernel)
theorem j17715 (r : Rules) (d : Data r) : r.good 386117 3127084 48109 386118 1943455 :=
  r.join (j17714 r d) (j14370 r d) 386117 3127084 (by decide +kernel)
theorem j17716 (r : Rules) (d : Data r) : r.good 821647 3127084 48109 821648 4455559 :=
  r.join (j17715 r d) (j15368 r d) 821647 3127084 (by decide +kernel)
theorem j17717 (r : Rules) (d : Data r) : r.good 1742539 3127084 48109 1742540 9764594 :=
  r.join (j17716 r d) (j16473 r d) 1742539 3127084 (by decide +kernel)
theorem j17718 (r : Rules) (d : Data r) : r.good 3003971 5993121 2996561 3003972 44066 :=
  r.join (g216576_216832_1_1 r d) (g216832_217088_1_1 r d) 3003971 5993121 (by decide +kernel)
theorem j17719 (r : Rules) (d : Data r) : r.good 3003971 5977725 2988863 3003972 88124 :=
  r.join (j17704 r d) (j17718 r d) 3003971 5977725 (by decide +kernel)
theorem j17720 (r : Rules) (d : Data r) : r.good 3003971 5947345 2973673 3003972 176216 :=
  r.join (j17703 r d) (j17719 r d) 3003971 5947345 (by decide +kernel)
theorem j17721 (r : Rules) (d : Data r) : r.good 3003971 5886357 2943179 3003972 352311 :=
  r.join (j17700 r d) (j17720 r d) 3003971 5886357 (by decide +kernel)
theorem j17722 (r : Rules) (d : Data r) : r.good 3011629 6007953 3003977 3011630 44072 :=
  r.join (g217088_217344_1_1 r d) (g217344_217600_1_1 r d) 3011629 6007953 (by decide +kernel)
theorem j17723 (r : Rules) (d : Data r) : r.good 3019501 6023281 3011641 3019502 44080 :=
  r.join (g217600_217856_1_1 r d) (g217856_218112_1_1 r d) 3019501 6023281 (by decide +kernel)
theorem j17724 (r : Rules) (d : Data r) : r.good 3019501 6007953 3003977 3019502 88152 :=
  r.join (j17722 r d) (j17723 r d) 3019501 6007953 (by decide +kernel)
theorem j17725 (r : Rules) (d : Data r) : r.good 3027131 6039013 3019507 3027132 44088 :=
  r.join (g218112_218368_1_1 r d) (g218368_218624_1_1 r d) 3027131 6039013 (by decide +kernel)
theorem j17726 (r : Rules) (d : Data r) : r.good 3034853 6054265 3027133 3034854 44096 :=
  r.join (g218624_218880_1_1 r d) (g218880_219136_1_1 r d) 3034853 6054265 (by decide +kernel)
theorem j17727 (r : Rules) (d : Data r) : r.good 3034853 6039013 3019507 3034854 88184 :=
  r.join (j17725 r d) (j17726 r d) 3034853 6039013 (by decide +kernel)
theorem j17728 (r : Rules) (d : Data r) : r.good 3034853 6007953 3003977 3034854 176336 :=
  r.join (j17724 r d) (j17727 r d) 3034853 6007953 (by decide +kernel)
theorem j17729 (r : Rules) (d : Data r) : r.good 3042703 6069717 3034859 3042704 44102 :=
  r.join (g219136_219392_1_1 r d) (g219392_219648_1_1 r d) 3042703 6069717 (by decide +kernel)
theorem j17730 (r : Rules) (d : Data r) : r.good 3050363 6085413 3042707 3050364 44110 :=
  r.join (g219648_219904_1_1 r d) (g219904_220160_1_1 r d) 3050363 6085413 (by decide +kernel)
theorem j17731 (r : Rules) (d : Data r) : r.good 3050363 6069717 3034859 3050364 88212 :=
  r.join (j17729 r d) (j17730 r d) 3050363 6069717 (by decide +kernel)
theorem j17732 (r : Rules) (d : Data r) : r.good 3058201 6100741 3050371 3058202 44118 :=
  r.join (g220160_220416_1_1 r d) (g220416_220672_1_1 r d) 3058201 6100741 (by decide +kernel)
theorem j17733 (r : Rules) (d : Data r) : r.good 3063967 6116437 3058219 3063968 33352 :=
  r.join (g220672_220928_1_1 r d) (g220928_221059_1_1 r d) 3063967 6116437 (by decide +kernel)
theorem j17734 (r : Rules) (d : Data r) : r.good 3063967 6100741 3050371 3063968 77470 :=
  r.join (j17732 r d) (j17733 r d) 3063967 6100741 (by decide +kernel)
theorem j17735 (r : Rules) (d : Data r) : r.good 3063967 6069717 3034859 3063968 165682 :=
  r.join (j17731 r d) (j17734 r d) 3063967 6069717 (by decide +kernel)
theorem j17736 (r : Rules) (d : Data r) : r.good 3063967 6007953 3003977 3063968 342018 :=
  r.join (j17728 r d) (j17735 r d) 3063967 6007953 (by decide +kernel)
theorem j17737 (r : Rules) (d : Data r) : r.good 3063967 5886357 2943179 3063968 694329 :=
  r.join (j17721 r d) (j17736 r d) 3063967 5886357 (by decide +kernel)
theorem j17738 (r : Rules) (d : Data r) : r.good 3063967 5398941 2699471 3063968 2098563 :=
  r.join (j17693 r d) (j17737 r d) 3063967 5398941 (by decide +kernel)
theorem j17739 (r : Rules) (d : Data r) : r.good 3063967 4001805 1742563 3063968 7621748 :=
  r.join (j17577 r d) (j17738 r d) 3063967 4001805 (by decide +kernel)
theorem j17740 (r : Rules) (d : Data r) : r.good 3063967 3127084 48109 3063968 17386342 :=
  r.join (j17717 r d) (j17739 r d) 3063967 3127084 (by decide +kernel)
theorem block473 (r : Rules) (d : Data r) : r.cover 3063977 3126378 :=
  r.finish (j17740 r d) 3063977 3126378 69 (by decide +kernel)
theorem j17741 (r : Rules) (d : Data r) : r.good 60961 3189484 49069 60962 68077 :=
  r.join (g5042_5120_1_64 r d) (j13436 r d) 60961 3189484 (by decide +kernel)
theorem j17742 (r : Rules) (d : Data r) : r.good 84047 3189484 49069 84048 198748 :=
  r.join (j17741 r d) (j13444 r d) 84047 3189484 (by decide +kernel)
theorem j17743 (r : Rules) (d : Data r) : r.good 180511 3189484 49069 180512 753545 :=
  r.join (j17742 r d) (j13477 r d) 180511 3189484 (by decide +kernel)
theorem j17744 (r : Rules) (d : Data r) : r.good 386117 3189484 49069 386118 1937912 :=
  r.join (j17743 r d) (j14370 r d) 386117 3189484 (by decide +kernel)
theorem j17745 (r : Rules) (d : Data r) : r.good 821647 3189484 49069 821648 4450016 :=
  r.join (j17744 r d) (j15368 r d) 821647 3189484 (by decide +kernel)
theorem j17746 (r : Rules) (d : Data r) : r.good 1742539 3189484 49069 1742540 9759051 :=
  r.join (j17745 r d) (j16473 r d) 1742539 3189484 (by decide +kernel)
theorem j17747 (r : Rules) (d : Data r) : r.good 3065989 6116437 3058219 3065990 44126 :=
  r.join (g220672_220928_1_1 r d) (g220928_221184_1_1 r d) 3065989 6116437 (by decide +kernel)
theorem j17748 (r : Rules) (d : Data r) : r.good 3065989 6100741 3050371 3065990 88244 :=
  r.join (j17732 r d) (j17747 r d) 3065989 6100741 (by decide +kernel)
theorem j17749 (r : Rules) (d : Data r) : r.good 3065989 6069717 3034859 3065990 176456 :=
  r.join (j17731 r d) (j17748 r d) 3065989 6069717 (by decide +kernel)
theorem j17750 (r : Rules) (d : Data r) : r.good 3065989 6007953 3003977 3065990 352792 :=
  r.join (j17728 r d) (j17749 r d) 3065989 6007953 (by decide +kernel)
theorem j17751 (r : Rules) (d : Data r) : r.good 3065989 5886357 2943179 3065990 705103 :=
  r.join (j17721 r d) (j17750 r d) 3065989 5886357 (by decide +kernel)
theorem j17752 (r : Rules) (d : Data r) : r.good 3073541 6131997 3065999 3073542 44133 :=
  r.join (g221184_221440_1_1 r d) (g221440_221696_1_1 r d) 3073541 6131997 (by decide +kernel)
theorem j17753 (r : Rules) (d : Data r) : r.good 3080839 6147093 3073547 3080840 44140 :=
  r.join (g221696_221952_1_1 r d) (g221952_222208_1_1 r d) 3080839 6147093 (by decide +kernel)
theorem j17754 (r : Rules) (d : Data r) : r.good 3080839 6131997 3065999 3080840 88273 :=
  r.join (j17752 r d) (j17753 r d) 3080839 6131997 (by decide +kernel)
theorem j17755 (r : Rules) (d : Data r) : r.good 3088367 6161685 3080843 3088368 44147 :=
  r.join (g222208_222464_1_1 r d) (g222464_222720_1_1 r d) 3088367 6161685 (by decide +kernel)
theorem j17756 (r : Rules) (d : Data r) : r.good 3095941 6176761 3088381 3095942 44154 :=
  r.join (g222720_222976_1_1 r d) (g222976_223232_1_1 r d) 3095941 6176761 (by decide +kernel)
theorem j17757 (r : Rules) (d : Data r) : r.good 3095941 6161685 3080843 3095942 88301 :=
  r.join (j17755 r d) (j17756 r d) 3095941 6161685 (by decide +kernel)
theorem j17758 (r : Rules) (d : Data r) : r.good 3095941 6131997 3065999 3095942 176574 :=
  r.join (j17754 r d) (j17757 r d) 3095941 6131997 (by decide +kernel)
theorem j17759 (r : Rules) (d : Data r) : r.good 3103799 6191917 3095959 3103800 44162 :=
  r.join (g223232_223488_1_1 r d) (g223488_223744_1_1 r d) 3103799 6191917 (by decide +kernel)
theorem j17760 (r : Rules) (d : Data r) : r.good 3111301 6207601 3103801 3111302 44169 :=
  r.join (g223744_224000_1_1 r d) (g224000_224256_1_1 r d) 3111301 6207601 (by decide +kernel)
theorem j17761 (r : Rules) (d : Data r) : r.good 3111301 6191917 3095959 3111302 88331 :=
  r.join (j17759 r d) (j17760 r d) 3111301 6191917 (by decide +kernel)
theorem j17762 (r : Rules) (d : Data r) : r.good 3118789 6222625 3111313 3118790 44176 :=
  r.join (g224256_224512_1_1 r d) (g224512_224768_1_1 r d) 3118789 6222625 (by decide +kernel)
theorem j17763 (r : Rules) (d : Data r) : r.good 3126379 6237613 3118807 3126380 42716 :=
  r.join (g224768_225024_1_1 r d) (g225024_225263_1_1 r d) 3126379 6237613 (by decide +kernel)
theorem j17764 (r : Rules) (d : Data r) : r.good 3126379 6222625 3111313 3126380 86892 :=
  r.join (j17762 r d) (j17763 r d) 3126379 6222625 (by decide +kernel)
theorem j17765 (r : Rules) (d : Data r) : r.good 3126379 6191917 3095959 3126380 175223 :=
  r.join (j17761 r d) (j17764 r d) 3126379 6191917 (by decide +kernel)
theorem j17766 (r : Rules) (d : Data r) : r.good 3126379 6131997 3065999 3126380 351797 :=
  r.join (j17758 r d) (j17765 r d) 3126379 6131997 (by decide +kernel)
theorem j17767 (r : Rules) (d : Data r) : r.good 3126379 5886357 2943179 3126380 1056900 :=
  r.join (j17751 r d) (j17766 r d) 3126379 5886357 (by decide +kernel)
theorem j17768 (r : Rules) (d : Data r) : r.good 3126379 5398941 2699471 3126380 2461134 :=
  r.join (j17693 r d) (j17767 r d) 3126379 5398941 (by decide +kernel)
theorem j17769 (r : Rules) (d : Data r) : r.good 3126379 4001805 1742563 3126380 7984319 :=
  r.join (j17577 r d) (j17768 r d) 3126379 4001805 (by decide +kernel)
theorem j17770 (r : Rules) (d : Data r) : r.good 3126379 3189484 49069 3126380 17743370 :=
  r.join (j17746 r d) (j17769 r d) 3126379 3189484 (by decide +kernel)
theorem block474 (r : Rules) (d : Data r) : r.cover 3126379 3188780 :=
  r.finish (j17770 r d) 3126379 3188780 69 (by decide +kernel)
theorem j17771 (r : Rules) (d : Data r) : r.good 55501 3251364 50021 55502 30868 :=
  r.join (g5132_5376_1_64 r d) (g5376_5632_1_64 r d) 55501 3251364 (by decide +kernel)
theorem j17772 (r : Rules) (d : Data r) : r.good 60961 3251364 50021 60962 62713 :=
  r.join (j17771 r d) (j13435 r d) 60961 3251364 (by decide +kernel)
theorem j17773 (r : Rules) (d : Data r) : r.good 84047 3251364 50021 84048 193384 :=
  r.join (j17772 r d) (j13444 r d) 84047 3251364 (by decide +kernel)
theorem j17774 (r : Rules) (d : Data r) : r.good 180511 3251364 50021 180512 748181 :=
  r.join (j17773 r d) (j13477 r d) 180511 3251364 (by decide +kernel)
theorem j17775 (r : Rules) (d : Data r) : r.good 386117 3251364 50021 386118 1932548 :=
  r.join (j17774 r d) (j14370 r d) 386117 3251364 (by decide +kernel)
theorem j17776 (r : Rules) (d : Data r) : r.good 821647 3251364 50021 821648 4444652 :=
  r.join (j17775 r d) (j15368 r d) 821647 3251364 (by decide +kernel)
theorem j17777 (r : Rules) (d : Data r) : r.good 1742539 3251364 50021 1742540 9753687 :=
  r.join (j17776 r d) (j16473 r d) 1742539 3251364 (by decide +kernel)
theorem j17778 (r : Rules) (d : Data r) : r.good 3126679 6237613 3118807 3126680 44184 :=
  r.join (g224768_225024_1_1 r d) (g225024_225280_1_1 r d) 3126679 6237613 (by decide +kernel)
theorem j17779 (r : Rules) (d : Data r) : r.good 3126679 6222625 3111313 3126680 88360 :=
  r.join (j17762 r d) (j17778 r d) 3126679 6222625 (by decide +kernel)
theorem j17780 (r : Rules) (d : Data r) : r.good 3126679 6191917 3095959 3126680 176691 :=
  r.join (j17761 r d) (j17779 r d) 3126679 6191917 (by decide +kernel)
theorem j17781 (r : Rules) (d : Data r) : r.good 3126679 6131997 3065999 3126680 353265 :=
  r.join (j17758 r d) (j17780 r d) 3126679 6131997 (by decide +kernel)
theorem j17782 (r : Rules) (d : Data r) : r.good 3134147 6253425 3126713 3134148 44190 :=
  r.join (g225280_225536_1_1 r d) (g225536_225792_1_1 r d) 3134147 6253425 (by decide +kernel)
theorem j17783 (r : Rules) (d : Data r) : r.good 3142157 6268405 3134203 3142158 44198 :=
  r.join (g225792_226048_1_1 r d) (g226048_226304_1_1 r d) 3142157 6268405 (by decide +kernel)
theorem j17784 (r : Rules) (d : Data r) : r.good 3142157 6253425 3126713 3142158 88388 :=
  r.join (j17782 r d) (j17783 r d) 3142157 6253425 (by decide +kernel)
theorem j17785 (r : Rules) (d : Data r) : r.good 3149803 6284353 3142177 3149804 44206 :=
  r.join (g226304_226560_1_1 r d) (g226560_226816_1_1 r d) 3149803 6284353 (by decide +kernel)
theorem j17786 (r : Rules) (d : Data r) : r.good 3157111 6299613 3149807 3157112 44212 :=
  r.join (g226816_227072_1_1 r d) (g227072_227328_1_1 r d) 3157111 6299613 (by decide +kernel)
theorem j17787 (r : Rules) (d : Data r) : r.good 3157111 6284353 3142177 3157112 88418 :=
  r.join (j17785 r d) (j17786 r d) 3157111 6284353 (by decide +kernel)
theorem j17788 (r : Rules) (d : Data r) : r.good 3157111 6253425 3126713 3157112 176806 :=
  r.join (j17784 r d) (j17787 r d) 3157111 6253425 (by decide +kernel)
theorem j17789 (r : Rules) (d : Data r) : r.good 3165011 6314233 3157117 3165012 44220 :=
  r.join (g227328_227584_1_1 r d) (g227584_227840_1_1 r d) 3165011 6314233 (by decide +kernel)
theorem j17790 (r : Rules) (d : Data r) : r.good 3172399 6330045 3165023 3172400 44226 :=
  r.join (g227840_228096_1_1 r d) (g228096_228352_1_1 r d) 3172399 6330045 (by decide +kernel)
theorem j17791 (r : Rules) (d : Data r) : r.good 3172399 6314233 3157117 3172400 88446 :=
  r.join (j17789 r d) (j17790 r d) 3172399 6314233 (by decide +kernel)
theorem j17792 (r : Rules) (d : Data r) : r.good 3180413 6344845 3172423 3180414 44234 :=
  r.join (g228352_228608_1_1 r d) (g228608_228864_1_1 r d) 3180413 6344845 (by decide +kernel)
theorem j17793 (r : Rules) (d : Data r) : r.good 3187813 6360853 3180427 3187814 44241 :=
  r.join (g228864_229120_1_1 r d) (g229120_229376_1_1 r d) 3187813 6360853 (by decide +kernel)
theorem j17794 (r : Rules) (d : Data r) : r.good 3187813 6344845 3172423 3187814 88475 :=
  r.join (j17792 r d) (j17793 r d) 3187813 6344845 (by decide +kernel)
theorem j17795 (r : Rules) (d : Data r) : r.good 3187813 6314233 3157117 3187814 176921 :=
  r.join (j17791 r d) (j17794 r d) 3187813 6314233 (by decide +kernel)
theorem j17796 (r : Rules) (d : Data r) : r.good 3187813 6253425 3126713 3187814 353727 :=
  r.join (j17788 r d) (j17795 r d) 3187813 6253425 (by decide +kernel)
theorem j17797 (r : Rules) (d : Data r) : r.good 3187813 6131997 3065999 3187814 706992 :=
  r.join (j17781 r d) (j17796 r d) 3187813 6131997 (by decide +kernel)
theorem j17798 (r : Rules) (d : Data r) : r.good 3187813 5886357 2943179 3187814 1412095 :=
  r.join (j17751 r d) (j17797 r d) 3187813 5886357 (by decide +kernel)
theorem j17799 (r : Rules) (d : Data r) : r.good 3187813 5398941 2699471 3187814 2816329 :=
  r.join (j17693 r d) (j17798 r d) 3187813 5398941 (by decide +kernel)
theorem j17800 (r : Rules) (d : Data r) : r.good 3188767 5398941 2699471 3188768 2821946 :=
  r.join (j17799 r d) (g229376_229441_1_1 r d) 3188767 5398941 (by decide +kernel)
theorem j17801 (r : Rules) (d : Data r) : r.good 3188767 4001805 1742563 3188768 8345131 :=
  r.join (j17577 r d) (j17800 r d) 3188767 4001805 (by decide +kernel)
theorem j17802 (r : Rules) (d : Data r) : r.good 3188767 3251364 50021 3188768 18098818 :=
  r.join (j17777 r d) (j17801 r d) 3188767 3251364 (by decide +kernel)
theorem block475 (r : Rules) (d : Data r) : r.cover 3188781 3251181 :=
  r.finish (j17802 r d) 3188781 3251181 69 (by decide +kernel)
theorem j17803 (r : Rules) (d : Data r) : r.good 55501 3314284 50989 55502 25431 :=
  r.join (g5219_5376_1_64 r d) (g5376_5632_1_64 r d) 55501 3314284 (by decide +kernel)
theorem j17804 (r : Rules) (d : Data r) : r.good 60961 3314284 50989 60962 57276 :=
  r.join (j17803 r d) (j13435 r d) 60961 3314284 (by decide +kernel)
theorem j17805 (r : Rules) (d : Data r) : r.good 84047 3314284 50989 84048 187947 :=
  r.join (j17804 r d) (j13444 r d) 84047 3314284 (by decide +kernel)
theorem j17806 (r : Rules) (d : Data r) : r.good 180511 3314284 50989 180512 742744 :=
  r.join (j17805 r d) (j13477 r d) 180511 3314284 (by decide +kernel)
theorem j17807 (r : Rules) (d : Data r) : r.good 386117 3314284 50989 386118 1927111 :=
  r.join (j17806 r d) (j14370 r d) 386117 3314284 (by decide +kernel)
theorem j17808 (r : Rules) (d : Data r) : r.good 821647 3314284 50989 821648 4439215 :=
  r.join (j17807 r d) (j15368 r d) 821647 3314284 (by decide +kernel)
theorem j17809 (r : Rules) (d : Data r) : r.good 1742539 3314284 50989 1742540 9748250 :=
  r.join (j17808 r d) (j16473 r d) 1742539 3314284 (by decide +kernel)
theorem j17810 (r : Rules) (d : Data r) : r.good 3195323 6375637 3187819 3195324 44248 :=
  r.join (g229376_229632_1_1 r d) (g229632_229888_1_1 r d) 3195323 6375637 (by decide +kernel)
theorem j17811 (r : Rules) (d : Data r) : r.good 3202523 6390661 3195331 3202524 44254 :=
  r.join (g229888_230144_1_1 r d) (g230144_230400_1_1 r d) 3202523 6390661 (by decide +kernel)
theorem j17812 (r : Rules) (d : Data r) : r.good 3202523 6375637 3187819 3202524 88502 :=
  r.join (j17810 r d) (j17811 r d) 3202523 6375637 (by decide +kernel)
theorem j17813 (r : Rules) (d : Data r) : r.good 3210223 6405061 3202531 3210224 44262 :=
  r.join (g230400_230656_1_1 r d) (g230656_230912_1_1 r d) 3210223 6405061 (by decide +kernel)
theorem j17814 (r : Rules) (d : Data r) : r.good 3217771 6420453 3210227 3217772 44268 :=
  r.join (g230912_231168_1_1 r d) (g231168_231424_1_1 r d) 3217771 6420453 (by decide +kernel)
theorem j17815 (r : Rules) (d : Data r) : r.good 3217771 6405061 3202531 3217772 88530 :=
  r.join (j17813 r d) (j17814 r d) 3217771 6405061 (by decide +kernel)
theorem j17816 (r : Rules) (d : Data r) : r.good 3217771 6375637 3187819 3217772 177032 :=
  r.join (j17812 r d) (j17815 r d) 3217771 6375637 (by decide +kernel)
theorem j17817 (r : Rules) (d : Data r) : r.good 3225407 6435573 3217787 3225408 44276 :=
  r.join (g231424_231680_1_1 r d) (g231680_231936_1_1 r d) 3225407 6435573 (by decide +kernel)
theorem j17818 (r : Rules) (d : Data r) : r.good 3233051 6450825 3225413 3233052 44282 :=
  r.join (g231936_232192_1_1 r d) (g232192_232448_1_1 r d) 3233051 6450825 (by decide +kernel)
theorem j17819 (r : Rules) (d : Data r) : r.good 3233051 6435573 3217787 3233052 88558 :=
  r.join (j17817 r d) (j17818 r d) 3233051 6435573 (by decide +kernel)
theorem j17820 (r : Rules) (d : Data r) : r.good 3240527 6466141 3233071 3240528 44289 :=
  r.join (g232448_232704_1_1 r d) (g232704_232960_1_1 r d) 3240527 6466141 (by decide +kernel)
theorem j17821 (r : Rules) (d : Data r) : r.good 3248327 6481057 3240529 3248328 44296 :=
  r.join (g232960_233216_1_1 r d) (g233216_233472_1_1 r d) 3248327 6481057 (by decide +kernel)
theorem j17822 (r : Rules) (d : Data r) : r.good 3248327 6466141 3233071 3248328 88585 :=
  r.join (j17820 r d) (j17821 r d) 3248327 6466141 (by decide +kernel)
theorem j17823 (r : Rules) (d : Data r) : r.good 3248327 6435573 3217787 3248328 177143 :=
  r.join (j17819 r d) (j17822 r d) 3248327 6435573 (by decide +kernel)
theorem j17824 (r : Rules) (d : Data r) : r.good 3248327 6375637 3187819 3248328 354175 :=
  r.join (j17816 r d) (j17823 r d) 3248327 6375637 (by decide +kernel)
theorem j17825 (r : Rules) (d : Data r) : r.good 3251173 6375637 3187819 3251174 370096 :=
  r.join (j17824 r d) (g233472_233656_1_1 r d) 3251173 6375637 (by decide +kernel)
theorem j17826 (r : Rules) (d : Data r) : r.good 3251173 5398941 2699471 3251174 3186425 :=
  r.join (j17799 r d) (j17825 r d) 3251173 5398941 (by decide +kernel)
theorem j17827 (r : Rules) (d : Data r) : r.good 3251173 4001805 1742563 3251174 8709610 :=
  r.join (j17577 r d) (j17826 r d) 3251173 4001805 (by decide +kernel)
theorem j17828 (r : Rules) (d : Data r) : r.good 3251173 3314284 50989 3251174 18457860 :=
  r.join (j17809 r d) (j17827 r d) 3251173 3314284 (by decide +kernel)
theorem block476 (r : Rules) (d : Data r) : r.cover 3251182 3313583 :=
  r.finish (j17828 r d) 3251182 3313583 69 (by decide +kernel)
theorem j17829 (r : Rules) (d : Data r) : r.good 55501 3376164 51941 55502 19672 :=
  r.join (g5312_5376_1_64 r d) (g5376_5632_1_64 r d) 55501 3376164 (by decide +kernel)
theorem j17830 (r : Rules) (d : Data r) : r.good 60961 3376164 51941 60962 51517 :=
  r.join (j17829 r d) (j13435 r d) 60961 3376164 (by decide +kernel)
theorem j17831 (r : Rules) (d : Data r) : r.good 84047 3376164 51941 84048 182188 :=
  r.join (j17830 r d) (j13444 r d) 84047 3376164 (by decide +kernel)
theorem j17832 (r : Rules) (d : Data r) : r.good 180511 3376164 51941 180512 736985 :=
  r.join (j17831 r d) (j13477 r d) 180511 3376164 (by decide +kernel)
theorem j17833 (r : Rules) (d : Data r) : r.good 386117 3376164 51941 386118 1921352 :=
  r.join (j17832 r d) (j14370 r d) 386117 3376164 (by decide +kernel)
theorem j17834 (r : Rules) (d : Data r) : r.good 821647 3376164 51941 821648 4433456 :=
  r.join (j17833 r d) (j15368 r d) 821647 3376164 (by decide +kernel)
theorem j17835 (r : Rules) (d : Data r) : r.good 1742539 3376164 51941 1742540 9742491 :=
  r.join (j17834 r d) (j16473 r d) 1742539 3376164 (by decide +kernel)
theorem j17836 (r : Rules) (d : Data r) : r.good 3256181 6496693 3248347 3256182 44304 :=
  r.join (g233472_233728_1_1 r d) (g233728_233984_1_1 r d) 3256181 6496693 (by decide +kernel)
theorem j17837 (r : Rules) (d : Data r) : r.good 3263803 6512433 3256217 3263804 44310 :=
  r.join (g233984_234240_1_1 r d) (g234240_234496_1_1 r d) 3263803 6512433 (by decide +kernel)
theorem j17838 (r : Rules) (d : Data r) : r.good 3263803 6496693 3248347 3263804 88614 :=
  r.join (j17836 r d) (j17837 r d) 3263803 6496693 (by decide +kernel)
theorem j17839 (r : Rules) (d : Data r) : r.good 3271487 6527661 3263831 3271488 44318 :=
  r.join (g234496_234752_1_1 r d) (g234752_235008_1_1 r d) 3271487 6527661 (by decide +kernel)
theorem j17840 (r : Rules) (d : Data r) : r.good 3278797 6542985 3271493 3278798 44324 :=
  r.join (g235008_235264_1_1 r d) (g235264_235520_1_1 r d) 3278797 6542985 (by decide +kernel)
theorem j17841 (r : Rules) (d : Data r) : r.good 3278797 6527661 3263831 3278798 88642 :=
  r.join (j17839 r d) (j17840 r d) 3278797 6527661 (by decide +kernel)
theorem j17842 (r : Rules) (d : Data r) : r.good 3278797 6496693 3248347 3278798 177256 :=
  r.join (j17838 r d) (j17841 r d) 3278797 6496693 (by decide +kernel)
theorem j17843 (r : Rules) (d : Data r) : r.good 3286781 6557617 3278809 3286782 44331 :=
  r.join (g235520_235776_1_1 r d) (g235776_236032_1_1 r d) 3286781 6557617 (by decide +kernel)
theorem j17844 (r : Rules) (d : Data r) : r.good 3294491 6573597 3286799 3294492 44338 :=
  r.join (g236032_236288_1_1 r d) (g236288_236544_1_1 r d) 3294491 6573597 (by decide +kernel)
theorem j17845 (r : Rules) (d : Data r) : r.good 3294491 6557617 3278809 3294492 88669 :=
  r.join (j17843 r d) (j17844 r d) 3294491 6557617 (by decide +kernel)
theorem j17846 (r : Rules) (d : Data r) : r.good 3302393 6588985 3294493 3302394 44345 :=
  r.join (g236544_236800_1_1 r d) (g236800_237056_1_1 r d) 3302393 6588985 (by decide +kernel)
theorem j17847 (r : Rules) (d : Data r) : r.good 3309923 6604825 3302413 3309924 44352 :=
  r.join (g237056_237312_1_1 r d) (g237312_237568_1_1 r d) 3309923 6604825 (by decide +kernel)
theorem j17848 (r : Rules) (d : Data r) : r.good 3309923 6588985 3294493 3309924 88697 :=
  r.join (j17846 r d) (j17847 r d) 3309923 6588985 (by decide +kernel)
theorem j17849 (r : Rules) (d : Data r) : r.good 3309923 6557617 3278809 3309924 177366 :=
  r.join (j17845 r d) (j17848 r d) 3309923 6557617 (by decide +kernel)
theorem j17850 (r : Rules) (d : Data r) : r.good 3309923 6496693 3248347 3309924 354622 :=
  r.join (j17842 r d) (j17849 r d) 3309923 6496693 (by decide +kernel)
theorem j17851 (r : Rules) (d : Data r) : r.good 3309923 6375637 3187819 3309924 708797 :=
  r.join (j17824 r d) (j17850 r d) 3309923 6375637 (by decide +kernel)
theorem j17852 (r : Rules) (d : Data r) : r.good 3313577 6375637 3187819 3313578 729763 :=
  r.join (j17851 r d) (g237568_237810_1_1 r d) 3313577 6375637 (by decide +kernel)
theorem j17853 (r : Rules) (d : Data r) : r.good 3313577 5398941 2699471 3313578 3546092 :=
  r.join (j17799 r d) (j17852 r d) 3313577 5398941 (by decide +kernel)
theorem j17854 (r : Rules) (d : Data r) : r.good 3313577 4001805 1742563 3313578 9069277 :=
  r.join (j17577 r d) (j17853 r d) 3313577 4001805 (by decide +kernel)
theorem j17855 (r : Rules) (d : Data r) : r.good 3313577 3376164 51941 3313578 18811768 :=
  r.join (j17835 r d) (j17854 r d) 3313577 3376164 (by decide +kernel)
theorem block477 (r : Rules) (d : Data r) : r.cover 3313584 3375984 :=
  r.finish (j17855 r d) 3313584 3375984 70 (by decide +kernel)
theorem j17856 (r : Rules) (d : Data r) : r.good 60961 3438564 52901 60962 46312 :=
  r.join (g5396_5632_1_64 r d) (j13435 r d) 60961 3438564 (by decide +kernel)
theorem j17857 (r : Rules) (d : Data r) : r.good 84047 3438564 52901 84048 176983 :=
  r.join (j17856 r d) (j13444 r d) 84047 3438564 (by decide +kernel)
theorem j17858 (r : Rules) (d : Data r) : r.good 180511 3438564 52901 180512 731780 :=
  r.join (j17857 r d) (j13477 r d) 180511 3438564 (by decide +kernel)
theorem j17859 (r : Rules) (d : Data r) : r.good 386117 3438564 52901 386118 1916147 :=
  r.join (j17858 r d) (j14370 r d) 386117 3438564 (by decide +kernel)
theorem j17860 (r : Rules) (d : Data r) : r.good 821647 3438564 52901 821648 4428251 :=
  r.join (j17859 r d) (j15368 r d) 821647 3438564 (by decide +kernel)
theorem j17861 (r : Rules) (d : Data r) : r.good 1742539 3438564 52901 1742540 9737286 :=
  r.join (j17860 r d) (j16473 r d) 1742539 3438564 (by decide +kernel)
theorem j17862 (r : Rules) (d : Data r) : r.good 3317591 6619921 3309961 3317592 44359 :=
  r.join (g237568_237824_1_1 r d) (g237824_238080_1_1 r d) 3317591 6619921 (by decide +kernel)
theorem j17863 (r : Rules) (d : Data r) : r.good 3325313 6635197 3317599 3325314 44366 :=
  r.join (g238080_238336_1_1 r d) (g238336_238592_1_1 r d) 3325313 6635197 (by decide +kernel)
theorem j17864 (r : Rules) (d : Data r) : r.good 3325313 6619921 3309961 3325314 88725 :=
  r.join (j17862 r d) (j17863 r d) 3325313 6619921 (by decide +kernel)
theorem j17865 (r : Rules) (d : Data r) : r.good 3333199 6650641 3325321 3333200 44372 :=
  r.join (g238592_238848_1_1 r d) (g238848_239104_1_1 r d) 3333199 6650641 (by decide +kernel)
theorem j17866 (r : Rules) (d : Data r) : r.good 3340873 6666405 3333203 3340874 44380 :=
  r.join (g239104_239360_1_1 r d) (g239360_239616_1_1 r d) 3340873 6666405 (by decide +kernel)
theorem j17867 (r : Rules) (d : Data r) : r.good 3340873 6650641 3325321 3340874 88752 :=
  r.join (j17865 r d) (j17866 r d) 3340873 6650641 (by decide +kernel)
theorem j17868 (r : Rules) (d : Data r) : r.good 3340873 6619921 3309961 3340874 177477 :=
  r.join (j17864 r d) (j17867 r d) 3340873 6619921 (by decide +kernel)
theorem j17869 (r : Rules) (d : Data r) : r.good 3348551 6681753 3340877 3348552 44386 :=
  r.join (g239616_239872_1_1 r d) (g239872_240128_1_1 r d) 3348551 6681753 (by decide +kernel)
theorem j17870 (r : Rules) (d : Data r) : r.good 3356417 6697113 3348557 3356418 44393 :=
  r.join (g240128_240384_1_1 r d) (g240384_240640_1_1 r d) 3356417 6697113 (by decide +kernel)
theorem j17871 (r : Rules) (d : Data r) : r.good 3356417 6681753 3340877 3356418 88779 :=
  r.join (j17869 r d) (j17870 r d) 3356417 6681753 (by decide +kernel)
theorem j17872 (r : Rules) (d : Data r) : r.good 3364573 6712893 3356447 3364574 44400 :=
  r.join (g240640_240896_1_1 r d) (g240896_241152_1_1 r d) 3364573 6712893 (by decide +kernel)
theorem j17873 (r : Rules) (d : Data r) : r.good 3371833 6729157 3364579 3371834 44407 :=
  r.join (g241152_241408_1_1 r d) (g241408_241664_1_1 r d) 3371833 6729157 (by decide +kernel)
theorem j17874 (r : Rules) (d : Data r) : r.good 3371833 6712893 3356447 3371834 88807 :=
  r.join (j17872 r d) (j17873 r d) 3371833 6712893 (by decide +kernel)
theorem j17875 (r : Rules) (d : Data r) : r.good 3371833 6681753 3340877 3371834 177586 :=
  r.join (j17871 r d) (j17874 r d) 3371833 6681753 (by decide +kernel)
theorem j17876 (r : Rules) (d : Data r) : r.good 3371833 6619921 3309961 3371834 355063 :=
  r.join (j17868 r d) (j17875 r d) 3371833 6619921 (by decide +kernel)
theorem j17877 (r : Rules) (d : Data r) : r.good 3375961 6743685 3371843 3375962 22986 :=
  r.join (g241664_241920_1_1 r d) (g241920_241929_1_1 r d) 3375961 6743685 (by decide +kernel)
theorem j17878 (r : Rules) (d : Data r) : r.good 3375961 6619921 3309961 3375962 378049 :=
  r.join (j17876 r d) (j17877 r d) 3375961 6619921 (by decide +kernel)
theorem j17879 (r : Rules) (d : Data r) : r.good 3375961 6375637 3187819 3375962 1086846 :=
  r.join (j17851 r d) (j17878 r d) 3375961 6375637 (by decide +kernel)
theorem j17880 (r : Rules) (d : Data r) : r.good 3375961 5398941 2699471 3375962 3903175 :=
  r.join (j17799 r d) (j17879 r d) 3375961 5398941 (by decide +kernel)
theorem j17881 (r : Rules) (d : Data r) : r.good 3375961 4001805 1742563 3375962 9426360 :=
  r.join (j17577 r d) (j17880 r d) 3375961 4001805 (by decide +kernel)
theorem j17882 (r : Rules) (d : Data r) : r.good 3375961 3438564 52901 3375962 19163646 :=
  r.join (j17861 r d) (j17881 r d) 3375961 3438564 (by decide +kernel)
theorem block478 (r : Rules) (d : Data r) : r.cover 3375985 3438386 :=
  r.finish (j17882 r d) 3375985 3438386 70 (by decide +kernel)
theorem j17883 (r : Rules) (d : Data r) : r.good 60961 3500964 53861 60962 40910 :=
  r.join (g5485_5632_1_64 r d) (j13435 r d) 60961 3500964 (by decide +kernel)
theorem j17884 (r : Rules) (d : Data r) : r.good 84047 3500964 53861 84048 171581 :=
  r.join (j17883 r d) (j13444 r d) 84047 3500964 (by decide +kernel)
theorem j17885 (r : Rules) (d : Data r) : r.good 180511 3500964 53861 180512 726378 :=
  r.join (j17884 r d) (j13477 r d) 180511 3500964 (by decide +kernel)
theorem j17886 (r : Rules) (d : Data r) : r.good 386117 3500964 53861 386118 1910745 :=
  r.join (j17885 r d) (j14370 r d) 386117 3500964 (by decide +kernel)
theorem j17887 (r : Rules) (d : Data r) : r.good 821647 3500964 53861 821648 4422849 :=
  r.join (j17886 r d) (j15368 r d) 821647 3500964 (by decide +kernel)
theorem j17888 (r : Rules) (d : Data r) : r.good 1742539 3500964 53861 1742540 9731884 :=
  r.join (j17887 r d) (j16473 r d) 1742539 3500964 (by decide +kernel)
theorem j17889 (r : Rules) (d : Data r) : r.good 3379463 6743685 3371843 3379464 44414 :=
  r.join (g241664_241920_1_1 r d) (g241920_242176_1_1 r d) 3379463 6743685 (by decide +kernel)
theorem j17890 (r : Rules) (d : Data r) : r.good 3387169 6758953 3379477 3387170 44420 :=
  r.join (g242176_242432_1_1 r d) (g242432_242688_1_1 r d) 3387169 6758953 (by decide +kernel)
theorem j17891 (r : Rules) (d : Data r) : r.good 3387169 6743685 3371843 3387170 88834 :=
  r.join (j17889 r d) (j17890 r d) 3387169 6743685 (by decide +kernel)
theorem j17892 (r : Rules) (d : Data r) : r.good 3394969 6774345 3387173 3394970 44427 :=
  r.join (g242688_242944_1_1 r d) (g242944_243200_1_1 r d) 3394969 6774345 (by decide +kernel)
theorem j17893 (r : Rules) (d : Data r) : r.good 3402523 6789945 3394973 3402524 44434 :=
  r.join (g243200_243456_1_1 r d) (g243456_243712_1_1 r d) 3402523 6789945 (by decide +kernel)
theorem j17894 (r : Rules) (d : Data r) : r.good 3402523 6774345 3387173 3402524 88861 :=
  r.join (j17892 r d) (j17893 r d) 3402523 6774345 (by decide +kernel)
theorem j17895 (r : Rules) (d : Data r) : r.good 3402523 6743685 3371843 3402524 177695 :=
  r.join (j17891 r d) (j17894 r d) 3402523 6743685 (by decide +kernel)
theorem j17896 (r : Rules) (d : Data r) : r.good 3410161 6805053 3402527 3410162 44440 :=
  r.join (g243712_243968_1_1 r d) (g243968_244224_1_1 r d) 3410161 6805053 (by decide +kernel)
theorem j17897 (r : Rules) (d : Data r) : r.good 3417749 6820333 3410167 3417750 44447 :=
  r.join (g244224_244480_1_1 r d) (g244480_244736_1_1 r d) 3417749 6820333 (by decide +kernel)
theorem j17898 (r : Rules) (d : Data r) : r.good 3417749 6805053 3402527 3417750 88887 :=
  r.join (j17896 r d) (j17897 r d) 3417749 6805053 (by decide +kernel)
theorem j17899 (r : Rules) (d : Data r) : r.good 3425431 6835501 3417751 3425432 44454 :=
  r.join (g244736_244992_1_1 r d) (g244992_245248_1_1 r d) 3425431 6835501 (by decide +kernel)
theorem j17900 (r : Rules) (d : Data r) : r.good 3433097 6850881 3425441 3433098 44460 :=
  r.join (g245248_245504_1_1 r d) (g245504_245760_1_1 r d) 3433097 6850881 (by decide +kernel)
theorem j17901 (r : Rules) (d : Data r) : r.good 3433097 6835501 3417751 3433098 88914 :=
  r.join (j17899 r d) (j17900 r d) 3433097 6835501 (by decide +kernel)
theorem j17902 (r : Rules) (d : Data r) : r.good 3433097 6805053 3402527 3433098 177801 :=
  r.join (j17898 r d) (j17901 r d) 3433097 6805053 (by decide +kernel)
theorem j17903 (r : Rules) (d : Data r) : r.good 3433097 6743685 3371843 3433098 355496 :=
  r.join (j17895 r d) (j17902 r d) 3433097 6743685 (by decide +kernel)
theorem j17904 (r : Rules) (d : Data r) : r.good 3433097 6619921 3309961 3433098 710559 :=
  r.join (j17876 r d) (j17903 r d) 3433097 6619921 (by decide +kernel)
theorem j17905 (r : Rules) (d : Data r) : r.good 3433097 6375637 3187819 3433098 1419356 :=
  r.join (j17851 r d) (j17904 r d) 3433097 6375637 (by decide +kernel)
theorem j17906 (r : Rules) (d : Data r) : r.good 3438377 6866245 3433123 3438378 32046 :=
  r.join (g245760_246016_1_1 r d) (g246016_246129_1_1 r d) 3438377 6866245 (by decide +kernel)
theorem j17907 (r : Rules) (d : Data r) : r.good 3438377 6375637 3187819 3438378 1451402 :=
  r.join (j17905 r d) (j17906 r d) 3438377 6375637 (by decide +kernel)
theorem j17908 (r : Rules) (d : Data r) : r.good 3438377 5398941 2699471 3438378 4267731 :=
  r.join (j17799 r d) (j17907 r d) 3438377 5398941 (by decide +kernel)
theorem j17909 (r : Rules) (d : Data r) : r.good 3438377 4001805 1742563 3438378 9790916 :=
  r.join (j17577 r d) (j17908 r d) 3438377 4001805 (by decide +kernel)
theorem j17910 (r : Rules) (d : Data r) : r.good 3438377 3500964 53861 3438378 19522800 :=
  r.join (j17888 r d) (j17909 r d) 3438377 3500964 (by decide +kernel)
theorem block479 (r : Rules) (d : Data r) : r.cover 3438387 3500787 :=
  r.finish (j17910 r d) 3438387 3500787 70 (by decide +kernel)
theorem j17911 (r : Rules) (d : Data r) : r.good 60961 3563884 54829 60962 35436 :=
  r.join (g5574_5632_1_64 r d) (j13435 r d) 60961 3563884 (by decide +kernel)
theorem j17912 (r : Rules) (d : Data r) : r.good 84047 3563884 54829 84048 166107 :=
  r.join (j17911 r d) (j13444 r d) 84047 3563884 (by decide +kernel)
theorem j17913 (r : Rules) (d : Data r) : r.good 180511 3563884 54829 180512 720904 :=
  r.join (j17912 r d) (j13477 r d) 180511 3563884 (by decide +kernel)
theorem j17914 (r : Rules) (d : Data r) : r.good 386117 3563884 54829 386118 1905271 :=
  r.join (j17913 r d) (j14370 r d) 386117 3563884 (by decide +kernel)
theorem j17915 (r : Rules) (d : Data r) : r.good 821647 3563884 54829 821648 4417375 :=
  r.join (j17914 r d) (j15368 r d) 821647 3563884 (by decide +kernel)
theorem j17916 (r : Rules) (d : Data r) : r.good 1742539 3563884 54829 1742540 9726410 :=
  r.join (j17915 r d) (j16473 r d) 1742539 3563884 (by decide +kernel)
theorem j17917 (r : Rules) (d : Data r) : r.good 3440537 6866245 3433123 3440538 44466 :=
  r.join (g245760_246016_1_1 r d) (g246016_246272_1_1 r d) 3440537 6866245 (by decide +kernel)
theorem j17918 (r : Rules) (d : Data r) : r.good 3448243 6881085 3440543 3448244 44473 :=
  r.join (g246272_246528_1_1 r d) (g246528_246784_1_1 r d) 3448243 6881085 (by decide +kernel)
theorem j17919 (r : Rules) (d : Data r) : r.good 3448243 6866245 3433123 3448244 88939 :=
  r.join (j17917 r d) (j17918 r d) 3448243 6866245 (by decide +kernel)
theorem j17920 (r : Rules) (d : Data r) : r.good 3455909 6896517 3448259 3455910 44480 :=
  r.join (g246784_247040_1_1 r d) (g247040_247296_1_1 r d) 3455909 6896517 (by decide +kernel)
theorem j17921 (r : Rules) (d : Data r) : r.good 3463939 6911845 3455923 3463940 44486 :=
  r.join (g247296_247552_1_1 r d) (g247552_247808_1_1 r d) 3463939 6911845 (by decide +kernel)
theorem j17922 (r : Rules) (d : Data r) : r.good 3463939 6896517 3448259 3463940 88966 :=
  r.join (j17920 r d) (j17921 r d) 3463939 6896517 (by decide +kernel)
theorem j17923 (r : Rules) (d : Data r) : r.good 3463939 6866245 3433123 3463940 177905 :=
  r.join (j17919 r d) (j17922 r d) 3463939 6866245 (by decide +kernel)
theorem j17924 (r : Rules) (d : Data r) : r.good 3471817 6927961 3463981 3471818 44493 :=
  r.join (g247808_248064_1_1 r d) (g248064_248320_1_1 r d) 3471817 6927961 (by decide +kernel)
theorem j17925 (r : Rules) (d : Data r) : r.good 3479789 6943665 3471833 3479790 44500 :=
  r.join (g248320_248576_1_1 r d) (g248576_248832_1_1 r d) 3479789 6943665 (by decide +kernel)
theorem j17926 (r : Rules) (d : Data r) : r.good 3479789 6927961 3463981 3479790 88993 :=
  r.join (j17924 r d) (j17925 r d) 3479789 6927961 (by decide +kernel)
theorem j17927 (r : Rules) (d : Data r) : r.good 3487817 6959613 3479807 3487818 44506 :=
  r.join (g248832_249088_1_1 r d) (g249088_249344_1_1 r d) 3487817 6959613 (by decide +kernel)
theorem j17928 (r : Rules) (d : Data r) : r.good 3495553 6975661 3487831 3495554 44513 :=
  r.join (g249344_249600_1_1 r d) (g249600_249856_1_1 r d) 3495553 6975661 (by decide +kernel)
theorem j17929 (r : Rules) (d : Data r) : r.good 3495553 6959613 3479807 3495554 89019 :=
  r.join (j17927 r d) (j17928 r d) 3495553 6959613 (by decide +kernel)
theorem j17930 (r : Rules) (d : Data r) : r.good 3495553 6927961 3463981 3495554 178012 :=
  r.join (j17926 r d) (j17929 r d) 3495553 6927961 (by decide +kernel)
theorem j17931 (r : Rules) (d : Data r) : r.good 3495553 6866245 3433123 3495554 355917 :=
  r.join (j17923 r d) (j17930 r d) 3495553 6866245 (by decide +kernel)
theorem j17932 (r : Rules) (d : Data r) : r.good 3500779 6991141 3495571 3500780 29215 :=
  r.join (g249856_250112_1_1 r d) (g250112_250192_1_1 r d) 3500779 6991141 (by decide +kernel)
theorem j17933 (r : Rules) (d : Data r) : r.good 3500779 6866245 3433123 3500780 385132 :=
  r.join (j17931 r d) (j17932 r d) 3500779 6866245 (by decide +kernel)
theorem j17934 (r : Rules) (d : Data r) : r.good 3500779 6375637 3187819 3500780 1804488 :=
  r.join (j17905 r d) (j17933 r d) 3500779 6375637 (by decide +kernel)
theorem j17935 (r : Rules) (d : Data r) : r.good 3500779 5398941 2699471 3500780 4620817 :=
  r.join (j17799 r d) (j17934 r d) 3500779 5398941 (by decide +kernel)
theorem j17936 (r : Rules) (d : Data r) : r.good 3500779 4001805 1742563 3500780 10144002 :=
  r.join (j17577 r d) (j17935 r d) 3500779 4001805 (by decide +kernel)
theorem j17937 (r : Rules) (d : Data r) : r.good 3500779 3563884 54829 3500780 19870412 :=
  r.join (j17916 r d) (j17936 r d) 3500779 3563884 (by decide +kernel)
theorem block480 (r : Rules) (d : Data r) : r.cover 3500788 3563189 :=
  r.finish (j17937 r d) 3500788 3563189 70 (by decide +kernel)
theorem j17938 (r : Rules) (d : Data r) : r.good 60961 3626154 55787 60962 30268 :=
  r.join (g5657_5888_1_64 r d) (g5888_6144_1_64 r d) 60961 3626154 (by decide +kernel)
theorem j17939 (r : Rules) (d : Data r) : r.good 84047 3626154 55787 84048 160939 :=
  r.join (j17938 r d) (j13444 r d) 84047 3626154 (by decide +kernel)
theorem j17940 (r : Rules) (d : Data r) : r.good 180511 3626154 55787 180512 715736 :=
  r.join (j17939 r d) (j13477 r d) 180511 3626154 (by decide +kernel)
theorem j17941 (r : Rules) (d : Data r) : r.good 386117 3626154 55787 386118 1900103 :=
  r.join (j17940 r d) (j14370 r d) 386117 3626154 (by decide +kernel)
theorem j17942 (r : Rules) (d : Data r) : r.good 821647 3626154 55787 821648 4412207 :=
  r.join (j17941 r d) (j15368 r d) 821647 3626154 (by decide +kernel)
theorem j17943 (r : Rules) (d : Data r) : r.good 1742539 3626154 55787 1742540 9721242 :=
  r.join (j17942 r d) (j16473 r d) 1742539 3626154 (by decide +kernel)
theorem j17944 (r : Rules) (d : Data r) : r.good 3503477 6991141 3495571 3503478 44520 :=
  r.join (g249856_250112_1_1 r d) (g250112_250368_1_1 r d) 3503477 6991141 (by decide +kernel)
theorem j17945 (r : Rules) (d : Data r) : r.good 3511241 7006965 3503483 3511242 44526 :=
  r.join (g250368_250624_1_1 r d) (g250624_250880_1_1 r d) 3511241 7006965 (by decide +kernel)
theorem j17946 (r : Rules) (d : Data r) : r.good 3511241 6991141 3495571 3511242 89046 :=
  r.join (j17944 r d) (j17945 r d) 3511241 6991141 (by decide +kernel)
theorem j17947 (r : Rules) (d : Data r) : r.good 3519049 7022485 3511243 3519050 44533 :=
  r.join (g250880_251136_1_1 r d) (g251136_251392_1_1 r d) 3519049 7022485 (by decide +kernel)
theorem j17948 (r : Rules) (d : Data r) : r.good 3527077 7038133 3519067 3527078 44540 :=
  r.join (g251392_251648_1_1 r d) (g251648_251904_1_1 r d) 3527077 7038133 (by decide +kernel)
theorem j17949 (r : Rules) (d : Data r) : r.good 3527077 7022485 3511243 3527078 89073 :=
  r.join (j17947 r d) (j17948 r d) 3527077 7022485 (by decide +kernel)
theorem j17950 (r : Rules) (d : Data r) : r.good 3527077 6991141 3495571 3527078 178119 :=
  r.join (j17946 r d) (j17949 r d) 3527077 6991141 (by decide +kernel)
theorem j17951 (r : Rules) (d : Data r) : r.good 3534757 7054177 3527089 3534758 44546 :=
  r.join (g251904_252160_1_1 r d) (g252160_252416_1_1 r d) 3534757 7054177 (by decide +kernel)
theorem j17952 (r : Rules) (d : Data r) : r.good 3542729 7069525 3534763 3542730 44553 :=
  r.join (g252416_252672_1_1 r d) (g252672_252928_1_1 r d) 3542729 7069525 (by decide +kernel)
theorem j17953 (r : Rules) (d : Data r) : r.good 3542729 7054177 3527089 3542730 89099 :=
  r.join (j17951 r d) (j17952 r d) 3542729 7054177 (by decide +kernel)
theorem j17954 (r : Rules) (d : Data r) : r.good 3550517 7085485 3542743 3550518 44559 :=
  r.join (g252928_253184_1_1 r d) (g253184_253440_1_1 r d) 3550517 7085485 (by decide +kernel)
theorem j17955 (r : Rules) (d : Data r) : r.good 3558133 7101073 3550537 3558134 44566 :=
  r.join (g253440_253696_1_1 r d) (g253696_253952_1_1 r d) 3558133 7101073 (by decide +kernel)
theorem j17956 (r : Rules) (d : Data r) : r.good 3558133 7085485 3542743 3558134 89125 :=
  r.join (j17954 r d) (j17955 r d) 3558133 7085485 (by decide +kernel)
theorem j17957 (r : Rules) (d : Data r) : r.good 3558133 7054177 3527089 3558134 178224 :=
  r.join (j17953 r d) (j17956 r d) 3558133 7054177 (by decide +kernel)
theorem j17958 (r : Rules) (d : Data r) : r.good 3558133 6991141 3495571 3558134 356343 :=
  r.join (j17950 r d) (j17957 r d) 3558133 6991141 (by decide +kernel)
theorem j17959 (r : Rules) (d : Data r) : r.good 3558133 6866245 3433123 3558134 712260 :=
  r.join (j17931 r d) (j17958 r d) 3558133 6866245 (by decide +kernel)
theorem j17960 (r : Rules) (d : Data r) : r.good 3563167 7116333 3558167 3563168 28814 :=
  r.join (g253952_254208_1_1 r d) (g254208_254283_1_1 r d) 3563167 7116333 (by decide +kernel)
theorem j17961 (r : Rules) (d : Data r) : r.good 3563167 6866245 3433123 3563168 741074 :=
  r.join (j17959 r d) (j17960 r d) 3563167 6866245 (by decide +kernel)
theorem j17962 (r : Rules) (d : Data r) : r.good 3563167 6375637 3187819 3563168 2160430 :=
  r.join (j17905 r d) (j17961 r d) 3563167 6375637 (by decide +kernel)
theorem j17963 (r : Rules) (d : Data r) : r.good 3563167 5398941 2699471 3563168 4976759 :=
  r.join (j17799 r d) (j17962 r d) 3563167 5398941 (by decide +kernel)
theorem j17964 (r : Rules) (d : Data r) : r.good 3563167 4001805 1742563 3563168 10499944 :=
  r.join (j17577 r d) (j17963 r d) 3563167 4001805 (by decide +kernel)
theorem j17965 (r : Rules) (d : Data r) : r.good 3563167 3626154 55787 3563168 20221186 :=
  r.join (j17943 r d) (j17964 r d) 3563167 3626154 (by decide +kernel)
theorem block481 (r : Rules) (d : Data r) : r.cover 3563190 3625590 :=
  r.finish (j17965 r d) 3563190 3625590 70 (by decide +kernel)
theorem j17966 (r : Rules) (d : Data r) : r.good 60961 3688554 56747 60962 24335 :=
  r.join (g5752_5888_1_64 r d) (g5888_6144_1_64 r d) 60961 3688554 (by decide +kernel)
theorem j17967 (r : Rules) (d : Data r) : r.good 84047 3688554 56747 84048 155006 :=
  r.join (j17966 r d) (j13444 r d) 84047 3688554 (by decide +kernel)
theorem j17968 (r : Rules) (d : Data r) : r.good 180511 3688554 56747 180512 709803 :=
  r.join (j17967 r d) (j13477 r d) 180511 3688554 (by decide +kernel)
theorem j17969 (r : Rules) (d : Data r) : r.good 386117 3688554 56747 386118 1894170 :=
  r.join (j17968 r d) (j14370 r d) 386117 3688554 (by decide +kernel)
theorem j17970 (r : Rules) (d : Data r) : r.good 821647 3688554 56747 821648 4406274 :=
  r.join (j17969 r d) (j15368 r d) 821647 3688554 (by decide +kernel)
theorem j17971 (r : Rules) (d : Data r) : r.good 1742539 3688554 56747 1742540 9715309 :=
  r.join (j17970 r d) (j16473 r d) 1742539 3688554 (by decide +kernel)
theorem j17972 (r : Rules) (d : Data r) : r.good 3565789 7116333 3558167 3565790 44572 :=
  r.join (g253952_254208_1_1 r d) (g254208_254464_1_1 r d) 3565789 7116333 (by decide +kernel)
theorem j17973 (r : Rules) (d : Data r) : r.good 3573527 7131597 3565799 3573528 44578 :=
  r.join (g254464_254720_1_1 r d) (g254720_254976_1_1 r d) 3573527 7131597 (by decide +kernel)
theorem j17974 (r : Rules) (d : Data r) : r.good 3573527 7116333 3558167 3573528 89150 :=
  r.join (j17972 r d) (j17973 r d) 3573527 7116333 (by decide +kernel)
theorem j17975 (r : Rules) (d : Data r) : r.good 3581507 7147057 3573529 3581508 44585 :=
  r.join (g254976_255232_1_1 r d) (g255232_255488_1_1 r d) 3581507 7147057 (by decide +kernel)
theorem j17976 (r : Rules) (d : Data r) : r.good 3588947 7163041 3581521 3588948 44591 :=
  r.join (g255488_255744_1_1 r d) (g255744_256000_1_1 r d) 3588947 7163041 (by decide +kernel)
theorem j17977 (r : Rules) (d : Data r) : r.good 3588947 7147057 3573529 3588948 89176 :=
  r.join (j17975 r d) (j17976 r d) 3588947 7147057 (by decide +kernel)
theorem j17978 (r : Rules) (d : Data r) : r.good 3588947 7116333 3558167 3588948 178326 :=
  r.join (j17974 r d) (j17977 r d) 3588947 7116333 (by decide +kernel)
theorem j17979 (r : Rules) (d : Data r) : r.good 3596893 7177921 3588961 3596894 44598 :=
  r.join (g256000_256256_1_1 r d) (g256256_256512_1_1 r d) 3596893 7177921 (by decide +kernel)
theorem j17980 (r : Rules) (d : Data r) : r.good 3604481 7193793 3596897 3604482 44604 :=
  r.join (g256512_256768_1_1 r d) (g256768_257024_1_1 r d) 3604481 7193793 (by decide +kernel)
theorem j17981 (r : Rules) (d : Data r) : r.good 3604481 7177921 3588961 3604482 89202 :=
  r.join (j17979 r d) (j17980 r d) 3604481 7177921 (by decide +kernel)
theorem j17982 (r : Rules) (d : Data r) : r.good 3611849 7209013 3604507 3611850 44610 :=
  r.join (g257024_257280_1_1 r d) (g257280_257536_1_1 r d) 3611849 7209013 (by decide +kernel)
theorem j17983 (r : Rules) (d : Data r) : r.good 3619397 7223737 3611869 3619398 44616 :=
  r.join (g257536_257792_1_1 r d) (g257792_258048_1_1 r d) 3619397 7223737 (by decide +kernel)
theorem j17984 (r : Rules) (d : Data r) : r.good 3619397 7209013 3604507 3619398 89226 :=
  r.join (j17982 r d) (j17983 r d) 3619397 7209013 (by decide +kernel)
theorem j17985 (r : Rules) (d : Data r) : r.good 3619397 7177921 3588961 3619398 178428 :=
  r.join (j17981 r d) (j17984 r d) 3619397 7177921 (by decide +kernel)
theorem j17986 (r : Rules) (d : Data r) : r.good 3619397 7116333 3558167 3619398 356754 :=
  r.join (j17978 r d) (j17985 r d) 3619397 7116333 (by decide +kernel)
theorem j17987 (r : Rules) (d : Data r) : r.good 3625591 7238821 3619411 3625592 37126 :=
  r.join (g258048_258304_1_1 r d) (g258304_258474_1_1 r d) 3625591 7238821 (by decide +kernel)
theorem j17988 (r : Rules) (d : Data r) : r.good 3625591 7116333 3558167 3625592 393880 :=
  r.join (j17986 r d) (j17987 r d) 3625591 7116333 (by decide +kernel)
theorem j17989 (r : Rules) (d : Data r) : r.good 3625591 6866245 3433123 3625592 1106140 :=
  r.join (j17959 r d) (j17988 r d) 3625591 6866245 (by decide +kernel)
theorem j17990 (r : Rules) (d : Data r) : r.good 3625591 6375637 3187819 3625592 2525496 :=
  r.join (j17905 r d) (j17989 r d) 3625591 6375637 (by decide +kernel)
theorem j17991 (r : Rules) (d : Data r) : r.good 3625591 5398941 2699471 3625592 5341825 :=
  r.join (j17799 r d) (j17990 r d) 3625591 5398941 (by decide +kernel)
theorem j17992 (r : Rules) (d : Data r) : r.good 3625591 4001805 1742563 3625592 10865010 :=
  r.join (j17577 r d) (j17991 r d) 3625591 4001805 (by decide +kernel)
theorem j17993 (r : Rules) (d : Data r) : r.good 3625591 3688554 56747 3625592 20580319 :=
  r.join (j17971 r d) (j17992 r d) 3625591 3688554 (by decide +kernel)
theorem block482 (r : Rules) (d : Data r) : r.cover 3625591 3687992 :=
  r.finish (j17993 r d) 3625591 3687992 70 (by decide +kernel)
theorem j17994 (r : Rules) (d : Data r) : r.good 60961 3751084 57709 60962 18709 :=
  r.join (g5843_5888_1_64 r d) (g5888_6144_1_64 r d) 60961 3751084 (by decide +kernel)
theorem j17995 (r : Rules) (d : Data r) : r.good 84047 3751084 57709 84048 149380 :=
  r.join (j17994 r d) (j13444 r d) 84047 3751084 (by decide +kernel)
theorem j17996 (r : Rules) (d : Data r) : r.good 180511 3751084 57709 180512 704177 :=
  r.join (j17995 r d) (j13477 r d) 180511 3751084 (by decide +kernel)
theorem j17997 (r : Rules) (d : Data r) : r.good 386117 3751084 57709 386118 1888544 :=
  r.join (j17996 r d) (j14370 r d) 386117 3751084 (by decide +kernel)
theorem j17998 (r : Rules) (d : Data r) : r.good 821647 3751084 57709 821648 4400648 :=
  r.join (j17997 r d) (j15368 r d) 821647 3751084 (by decide +kernel)
theorem j17999 (r : Rules) (d : Data r) : r.good 1742539 3751084 57709 1742540 9709683 :=
  r.join (j17998 r d) (j16473 r d) 1742539 3751084 (by decide +kernel)
theorem j18000 (r : Rules) (d : Data r) : r.good 3626803 7238821 3619411 3626804 44622 :=
  r.join (g258048_258304_1_1 r d) (g258304_258560_1_1 r d) 3626803 7238821 (by decide +kernel)
theorem j18001 (r : Rules) (d : Data r) : r.good 3634531 7253613 3626807 3634532 44629 :=
  r.join (g258560_258816_1_1 r d) (g258816_259072_1_1 r d) 3634531 7253613 (by decide +kernel)
theorem j18002 (r : Rules) (d : Data r) : r.good 3634531 7238821 3619411 3634532 89251 :=
  r.join (j18000 r d) (j18001 r d) 3634531 7238821 (by decide +kernel)
theorem j18003 (r : Rules) (d : Data r) : r.good 3642377 7269117 3634559 3642378 44635 :=
  r.join (g259072_259328_1_1 r d) (g259328_259584_1_1 r d) 3642377 7269117 (by decide +kernel)
theorem j18004 (r : Rules) (d : Data r) : r.good 3650501 7284853 3642427 3650502 44642 :=
  r.join (g259584_259840_1_1 r d) (g259840_260096_1_1 r d) 3650501 7284853 (by decide +kernel)
theorem j18005 (r : Rules) (d : Data r) : r.good 3650501 7269117 3634559 3650502 89277 :=
  r.join (j18003 r d) (j18004 r d) 3650501 7269117 (by decide +kernel)
theorem j18006 (r : Rules) (d : Data r) : r.good 3650501 7238821 3619411 3650502 178528 :=
  r.join (j18002 r d) (j18005 r d) 3650501 7238821 (by decide +kernel)
theorem j18007 (r : Rules) (d : Data r) : r.good 3658327 7301005 3650503 3658328 44648 :=
  r.join (g260096_260352_1_1 r d) (g260352_260608_1_1 r d) 3658327 7301005 (by decide +kernel)
theorem j18008 (r : Rules) (d : Data r) : r.good 3666119 7316661 3658331 3666120 44654 :=
  r.join (g260608_260864_1_1 r d) (g260864_261120_1_1 r d) 3666119 7316661 (by decide +kernel)
theorem j18009 (r : Rules) (d : Data r) : r.good 3666119 7301005 3650503 3666120 89302 :=
  r.join (j18007 r d) (j18008 r d) 3666119 7301005 (by decide +kernel)
theorem j18010 (r : Rules) (d : Data r) : r.good 3673727 7332241 3666121 3673728 44660 :=
  r.join (g261120_261376_1_1 r d) (g261376_261632_1_1 r d) 3673727 7332241 (by decide +kernel)
theorem j18011 (r : Rules) (d : Data r) : r.good 3681149 7347481 3673741 3681150 44667 :=
  r.join (g261632_261888_1_1 r d) (g261888_262144_1_1 r d) 3681149 7347481 (by decide +kernel)
theorem j18012 (r : Rules) (d : Data r) : r.good 3681149 7332241 3666121 3681150 89327 :=
  r.join (j18010 r d) (j18011 r d) 3681149 7332241 (by decide +kernel)
theorem j18013 (r : Rules) (d : Data r) : r.good 3681149 7301005 3650503 3681150 178629 :=
  r.join (j18009 r d) (j18012 r d) 3681149 7301005 (by decide +kernel)
theorem j18014 (r : Rules) (d : Data r) : r.good 3681149 7238821 3619411 3681150 357157 :=
  r.join (j18006 r d) (j18013 r d) 3681149 7238821 (by decide +kernel)
theorem j18015 (r : Rules) (d : Data r) : r.good 3681149 7116333 3558167 3681150 713911 :=
  r.join (j17986 r d) (j18014 r d) 3681149 7116333 (by decide +kernel)
theorem j18016 (r : Rules) (d : Data r) : r.good 3681149 6866245 3433123 3681150 1426171 :=
  r.join (j17959 r d) (j18015 r d) 3681149 6866245 (by decide +kernel)
theorem j18017 (r : Rules) (d : Data r) : r.good 3681149 6375637 3187819 3681150 2845527 :=
  r.join (j17905 r d) (j18016 r d) 3681149 6375637 (by decide +kernel)
theorem j18018 (r : Rules) (d : Data r) : r.good 3681149 5398941 2699471 3681150 5661856 :=
  r.join (j17799 r d) (j18017 r d) 3681149 5398941 (by decide +kernel)
theorem j18019 (r : Rules) (d : Data r) : r.good 3681149 4001805 1742563 3681150 11185041 :=
  r.join (j17577 r d) (j18018 r d) 3681149 4001805 (by decide +kernel)
theorem j18020 (r : Rules) (d : Data r) : r.good 3681149 3751084 57709 3681150 20894724 :=
  r.join (j17999 r d) (j18019 r d) 3681149 3751084 (by decide +kernel)
theorem j18021 (r : Rules) (d : Data r) : r.good 3687989 7362301 3681151 3687990 38303 :=
  r.join (g262144_262400_1_1 r d) (g262400_262583_1_1 r d) 3687989 7362301 (by decide +kernel)
theorem j18022 (r : Rules) (d : Data r) : r.good 3687989 3751084 57709 3687990 20933027 :=
  r.join (j18020 r d) (j18021 r d) 3687989 3751084 (by decide +kernel)
theorem block483 (r : Rules) (d : Data r) : r.cover 3687993 3750393 :=
  r.finish (j18022 r d) 3687993 3750393 70 (by decide +kernel)
theorem j18023 (r : Rules) (d : Data r) : r.good 84047 3812964 58661 84048 143746 :=
  r.join (g5933_6144_1_64 r d) (j13444 r d) 84047 3812964 (by decide +kernel)
theorem j18024 (r : Rules) (d : Data r) : r.good 180511 3812964 58661 180512 698543 :=
  r.join (j18023 r d) (j13477 r d) 180511 3812964 (by decide +kernel)
theorem j18025 (r : Rules) (d : Data r) : r.good 386117 3812964 58661 386118 1882910 :=
  r.join (j18024 r d) (j14370 r d) 386117 3812964 (by decide +kernel)
theorem j18026 (r : Rules) (d : Data r) : r.good 821647 3812964 58661 821648 4395014 :=
  r.join (j18025 r d) (j15368 r d) 821647 3812964 (by decide +kernel)
theorem j18027 (r : Rules) (d : Data r) : r.good 1742539 3812964 58661 1742540 9704049 :=
  r.join (j18026 r d) (j16473 r d) 1742539 3812964 (by decide +kernel)
theorem j18028 (r : Rules) (d : Data r) : r.good 3681149 3812964 58661 3681150 20889090 :=
  r.join (j18027 r d) (j18019 r d) 3681149 3812964 (by decide +kernel)
theorem j18029 (r : Rules) (d : Data r) : r.good 3688991 7362301 3681151 3688992 44673 :=
  r.join (g262144_262400_1_1 r d) (g262400_262656_1_1 r d) 3688991 7362301 (by decide +kernel)
theorem j18030 (r : Rules) (d : Data r) : r.good 3696557 7378017 3689009 3696558 44679 :=
  r.join (g262656_262912_1_1 r d) (g262912_263168_1_1 r d) 3696557 7378017 (by decide +kernel)
theorem j18031 (r : Rules) (d : Data r) : r.good 3696557 7362301 3681151 3696558 89352 :=
  r.join (j18029 r d) (j18030 r d) 3696557 7362301 (by decide +kernel)
theorem j18032 (r : Rules) (d : Data r) : r.good 3704203 7393153 3696577 3704204 44685 :=
  r.join (g263168_263424_1_1 r d) (g263424_263680_1_1 r d) 3704203 7393153 (by decide +kernel)
theorem j18033 (r : Rules) (d : Data r) : r.good 3712207 7408425 3704213 3712208 44691 :=
  r.join (g263680_263936_1_1 r d) (g263936_264192_1_1 r d) 3712207 7408425 (by decide +kernel)
theorem j18034 (r : Rules) (d : Data r) : r.good 3712207 7393153 3696577 3712208 89376 :=
  r.join (j18032 r d) (j18033 r d) 3712207 7393153 (by decide +kernel)
theorem j18035 (r : Rules) (d : Data r) : r.good 3712207 7362301 3681151 3712208 178728 :=
  r.join (j18031 r d) (j18034 r d) 3712207 7362301 (by decide +kernel)
theorem j18036 (r : Rules) (d : Data r) : r.good 3719791 7424461 3712231 3719792 44697 :=
  r.join (g264192_264448_1_1 r d) (g264448_264704_1_1 r d) 3719791 7424461 (by decide +kernel)
theorem j18037 (r : Rules) (d : Data r) : r.good 3727193 7439593 3719797 3727194 44703 :=
  r.join (g264704_264960_1_1 r d) (g264960_265216_1_1 r d) 3727193 7439593 (by decide +kernel)
theorem j18038 (r : Rules) (d : Data r) : r.good 3727193 7424461 3712231 3727194 89400 :=
  r.join (j18036 r d) (j18037 r d) 3727193 7424461 (by decide +kernel)
theorem j18039 (r : Rules) (d : Data r) : r.good 3734903 7454493 3727247 3734904 44709 :=
  r.join (g265216_265472_1_1 r d) (g265472_265728_1_1 r d) 3734903 7454493 (by decide +kernel)
theorem j18040 (r : Rules) (d : Data r) : r.good 3742709 7469817 3734909 3742710 44715 :=
  r.join (g265728_265984_1_1 r d) (g265984_266240_1_1 r d) 3742709 7469817 (by decide +kernel)
theorem j18041 (r : Rules) (d : Data r) : r.good 3742709 7454493 3727247 3742710 89424 :=
  r.join (j18039 r d) (j18040 r d) 3742709 7454493 (by decide +kernel)
theorem j18042 (r : Rules) (d : Data r) : r.good 3742709 7424461 3712231 3742710 178824 :=
  r.join (j18038 r d) (j18041 r d) 3742709 7424461 (by decide +kernel)
theorem j18043 (r : Rules) (d : Data r) : r.good 3742709 7362301 3681151 3742710 357552 :=
  r.join (j18035 r d) (j18042 r d) 3742709 7362301 (by decide +kernel)
theorem j18044 (r : Rules) (d : Data r) : r.good 3750389 7485453 3742727 3750390 44197 :=
  r.join (g266240_266496_1_1 r d) (g266496_266746_1_1 r d) 3750389 7485453 (by decide +kernel)
theorem j18045 (r : Rules) (d : Data r) : r.good 3750389 7362301 3681151 3750390 401749 :=
  r.join (j18043 r d) (j18044 r d) 3750389 7362301 (by decide +kernel)
theorem j18046 (r : Rules) (d : Data r) : r.good 3750389 3812964 58661 3750390 21290839 :=
  r.join (j18028 r d) (j18045 r d) 3750389 3812964 (by decide +kernel)
theorem block484 (r : Rules) (d : Data r) : r.cover 3750394 3812795 :=
  r.finish (j18046 r d) 3750394 3812795 70 (by decide +kernel)
theorem j18047 (r : Rules) (d : Data r) : r.good 84047 3875364 59621 84048 138166 :=
  r.join (g6024_6144_1_64 r d) (j13444 r d) 84047 3875364 (by decide +kernel)
theorem j18048 (r : Rules) (d : Data r) : r.good 180511 3875364 59621 180512 692963 :=
  r.join (j18047 r d) (j13477 r d) 180511 3875364 (by decide +kernel)
theorem j18049 (r : Rules) (d : Data r) : r.good 386117 3875364 59621 386118 1877330 :=
  r.join (j18048 r d) (j14370 r d) 386117 3875364 (by decide +kernel)
theorem j18050 (r : Rules) (d : Data r) : r.good 821647 3875364 59621 821648 4389434 :=
  r.join (j18049 r d) (j15368 r d) 821647 3875364 (by decide +kernel)
theorem j18051 (r : Rules) (d : Data r) : r.good 1742539 3875364 59621 1742540 9698469 :=
  r.join (j18050 r d) (j16473 r d) 1742539 3875364 (by decide +kernel)
theorem j18052 (r : Rules) (d : Data r) : r.good 3681149 3875364 59621 3681150 20883510 :=
  r.join (j18051 r d) (j18019 r d) 3681149 3875364 (by decide +kernel)
theorem j18053 (r : Rules) (d : Data r) : r.good 3750499 7485453 3742727 3750500 44722 :=
  r.join (g266240_266496_1_1 r d) (g266496_266752_1_1 r d) 3750499 7485453 (by decide +kernel)
theorem j18054 (r : Rules) (d : Data r) : r.good 3758107 7501021 3750511 3758108 44728 :=
  r.join (g266752_267008_1_1 r d) (g267008_267264_1_1 r d) 3758107 7501021 (by decide +kernel)
theorem j18055 (r : Rules) (d : Data r) : r.good 3758107 7485453 3742727 3758108 89450 :=
  r.join (j18053 r d) (j18054 r d) 3758107 7485453 (by decide +kernel)
theorem j18056 (r : Rules) (d : Data r) : r.good 3766409 7516273 3758137 3766410 44734 :=
  r.join (g267264_267520_1_1 r d) (g267520_267776_1_1 r d) 3766409 7516273 (by decide +kernel)
theorem j18057 (r : Rules) (d : Data r) : r.good 3774347 7532833 3766417 3774348 44740 :=
  r.join (g267776_268032_1_1 r d) (g268032_268288_1_1 r d) 3774347 7532833 (by decide +kernel)
theorem j18058 (r : Rules) (d : Data r) : r.good 3774347 7516273 3758137 3774348 89474 :=
  r.join (j18056 r d) (j18057 r d) 3774347 7516273 (by decide +kernel)
theorem j18059 (r : Rules) (d : Data r) : r.good 3774347 7485453 3742727 3774348 178924 :=
  r.join (j18055 r d) (j18058 r d) 3774347 7485453 (by decide +kernel)
theorem j18060 (r : Rules) (d : Data r) : r.good 3782021 7548717 3774359 3782022 44746 :=
  r.join (g268288_268544_1_1 r d) (g268544_268800_1_1 r d) 3782021 7548717 (by decide +kernel)
theorem j18061 (r : Rules) (d : Data r) : r.good 3789761 7564077 3782039 3789762 44752 :=
  r.join (g268800_269056_1_1 r d) (g269056_269312_1_1 r d) 3789761 7564077 (by decide +kernel)
theorem j18062 (r : Rules) (d : Data r) : r.good 3789761 7548717 3774359 3789762 89498 :=
  r.join (j18060 r d) (j18061 r d) 3789761 7548717 (by decide +kernel)
theorem j18063 (r : Rules) (d : Data r) : r.good 3797683 7579537 3789769 3797684 44758 :=
  r.join (g269312_269568_1_1 r d) (g269568_269824_1_1 r d) 3797683 7579537 (by decide +kernel)
theorem j18064 (r : Rules) (d : Data r) : r.good 3805171 7595373 3797687 3805172 44764 :=
  r.join (g269824_270080_1_1 r d) (g270080_270336_1_1 r d) 3805171 7595373 (by decide +kernel)
theorem j18065 (r : Rules) (d : Data r) : r.good 3805171 7579537 3789769 3805172 89522 :=
  r.join (j18063 r d) (j18064 r d) 3805171 7579537 (by decide +kernel)
theorem j18066 (r : Rules) (d : Data r) : r.good 3805171 7548717 3774359 3805172 179020 :=
  r.join (j18062 r d) (j18065 r d) 3805171 7548717 (by decide +kernel)
theorem j18067 (r : Rules) (d : Data r) : r.good 3805171 7485453 3742727 3805172 357944 :=
  r.join (j18059 r d) (j18066 r d) 3805171 7485453 (by decide +kernel)
theorem j18068 (r : Rules) (d : Data r) : r.good 3805171 7362301 3681151 3805172 715496 :=
  r.join (j18043 r d) (j18067 r d) 3805171 7362301 (by decide +kernel)
theorem j18069 (r : Rules) (d : Data r) : r.good 3812791 7610365 3805183 3812792 43721 :=
  r.join (g270336_270592_1_1 r d) (g270592_270836_1_1 r d) 3812791 7610365 (by decide +kernel)
theorem j18070 (r : Rules) (d : Data r) : r.good 3812791 7362301 3681151 3812792 759217 :=
  r.join (j18068 r d) (j18069 r d) 3812791 7362301 (by decide +kernel)
theorem j18071 (r : Rules) (d : Data r) : r.good 3812791 3875364 59621 3812792 21642727 :=
  r.join (j18052 r d) (j18070 r d) 3812791 3875364 (by decide +kernel)
theorem block485 (r : Rules) (d : Data r) : r.cover 3812796 3875196 :=
  r.finish (j18071 r d) 3812796 3875196 70 (by decide +kernel)
theorem j18072 (r : Rules) (d : Data r) : r.good 84047 3938284 60589 84048 133277 :=
  r.join (g6103_6144_1_64 r d) (j13444 r d) 84047 3938284 (by decide +kernel)
theorem j18073 (r : Rules) (d : Data r) : r.good 180511 3938284 60589 180512 688074 :=
  r.join (j18072 r d) (j13477 r d) 180511 3938284 (by decide +kernel)
theorem j18074 (r : Rules) (d : Data r) : r.good 386117 3938284 60589 386118 1872441 :=
  r.join (j18073 r d) (j14370 r d) 386117 3938284 (by decide +kernel)
theorem j18075 (r : Rules) (d : Data r) : r.good 821647 3938284 60589 821648 4384545 :=
  r.join (j18074 r d) (j15368 r d) 821647 3938284 (by decide +kernel)
theorem j18076 (r : Rules) (d : Data r) : r.good 1742539 3938284 60589 1742540 9693580 :=
  r.join (j18075 r d) (j16473 r d) 1742539 3938284 (by decide +kernel)
theorem j18077 (r : Rules) (d : Data r) : r.good 3681149 3938284 60589 3681150 20878621 :=
  r.join (j18076 r d) (j18019 r d) 3681149 3938284 (by decide +kernel)
theorem j18078 (r : Rules) (d : Data r) : r.good 3812987 7610365 3805183 3812988 44770 :=
  r.join (g270336_270592_1_1 r d) (g270592_270848_1_1 r d) 3812987 7610365 (by decide +kernel)
theorem j18079 (r : Rules) (d : Data r) : r.good 3820499 7625977 3812989 3820500 44776 :=
  r.join (g270848_271104_1_1 r d) (g271104_271360_1_1 r d) 3820499 7625977 (by decide +kernel)
theorem j18080 (r : Rules) (d : Data r) : r.good 3820499 7610365 3805183 3820500 89546 :=
  r.join (j18078 r d) (j18079 r d) 3820499 7610365 (by decide +kernel)
theorem j18081 (r : Rules) (d : Data r) : r.good 3828239 7641021 3820511 3828240 44782 :=
  r.join (g271360_271616_1_1 r d) (g271616_271872_1_1 r d) 3828239 7641021 (by decide +kernel)
theorem j18082 (r : Rules) (d : Data r) : r.good 3835991 7656517 3828259 3835992 44788 :=
  r.join (g271872_272128_1_1 r d) (g272128_272384_1_1 r d) 3835991 7656517 (by decide +kernel)
theorem j18083 (r : Rules) (d : Data r) : r.good 3835991 7641021 3820511 3835992 89570 :=
  r.join (j18081 r d) (j18082 r d) 3835991 7641021 (by decide +kernel)
theorem j18084 (r : Rules) (d : Data r) : r.good 3835991 7610365 3805183 3835992 179116 :=
  r.join (j18080 r d) (j18083 r d) 3835991 7610365 (by decide +kernel)
theorem j18085 (r : Rules) (d : Data r) : r.good 3843661 7672093 3836047 3843662 44794 :=
  r.join (g272384_272640_1_1 r d) (g272640_272896_1_1 r d) 3843661 7672093 (by decide +kernel)
theorem j18086 (r : Rules) (d : Data r) : r.good 3851423 7687353 3843677 3851424 44800 :=
  r.join (g272896_273152_1_1 r d) (g273152_273408_1_1 r d) 3851423 7687353 (by decide +kernel)
theorem j18087 (r : Rules) (d : Data r) : r.good 3851423 7672093 3836047 3851424 89594 :=
  r.join (j18085 r d) (j18086 r d) 3851423 7672093 (by decide +kernel)
theorem j18088 (r : Rules) (d : Data r) : r.good 3859181 7702857 3851429 3859182 44806 :=
  r.join (g273408_273664_1_1 r d) (g273664_273920_1_1 r d) 3859181 7702857 (by decide +kernel)
theorem j18089 (r : Rules) (d : Data r) : r.good 3867169 7718365 3859183 3867170 44812 :=
  r.join (g273920_274176_1_1 r d) (g274176_274432_1_1 r d) 3867169 7718365 (by decide +kernel)
theorem j18090 (r : Rules) (d : Data r) : r.good 3867169 7702857 3851429 3867170 89618 :=
  r.join (j18088 r d) (j18089 r d) 3867169 7702857 (by decide +kernel)
theorem j18091 (r : Rules) (d : Data r) : r.good 3867169 7672093 3836047 3867170 179212 :=
  r.join (j18087 r d) (j18090 r d) 3867169 7672093 (by decide +kernel)
theorem j18092 (r : Rules) (d : Data r) : r.good 3867169 7610365 3805183 3867170 358328 :=
  r.join (j18084 r d) (j18091 r d) 3867169 7610365 (by decide +kernel)
theorem j18093 (r : Rules) (d : Data r) : r.good 3874979 7734361 3867181 3874980 44818 :=
  r.join (g274432_274688_1_1 r d) (g274688_274944_1_1 r d) 3874979 7734361 (by decide +kernel)
theorem j18094 (r : Rules) (d : Data r) : r.good 3875177 7734361 3867181 3875178 45956 :=
  r.join (j18093 r d) (g274944_274957_1_1 r d) 3875177 7734361 (by decide +kernel)
theorem j18095 (r : Rules) (d : Data r) : r.good 3875177 7610365 3805183 3875178 404284 :=
  r.join (j18092 r d) (j18094 r d) 3875177 7610365 (by decide +kernel)
theorem j18096 (r : Rules) (d : Data r) : r.good 3875177 7362301 3681151 3875178 1119780 :=
  r.join (j18068 r d) (j18095 r d) 3875177 7362301 (by decide +kernel)
theorem j18097 (r : Rules) (d : Data r) : r.good 3875177 3938284 60589 3875178 21998401 :=
  r.join (j18077 r d) (j18096 r d) 3875177 3938284 (by decide +kernel)
theorem block486 (r : Rules) (d : Data r) : r.cover 3875197 3937598 :=
  r.finish (j18097 r d) 3875197 3937598 70 (by decide +kernel)
theorem j18098 (r : Rules) (d : Data r) : r.good 66797 4000294 61543 66798 29318 :=
  r.join (g6188_6400_1_64 r d) (g6400_6656_1_62 r d) 66797 4000294 (by decide +kernel)
theorem j18099 (r : Rules) (d : Data r) : r.good 72469 4000294 61543 72470 61942 :=
  r.join (j18098 r d) (j13439 r d) 72469 4000294 (by decide +kernel)
theorem j18100 (r : Rules) (d : Data r) : r.good 84047 4000294 61543 84048 128063 :=
  r.join (j18099 r d) (j13443 r d) 84047 4000294 (by decide +kernel)
theorem j18101 (r : Rules) (d : Data r) : r.good 180511 4000294 61543 180512 682860 :=
  r.join (j18100 r d) (j13477 r d) 180511 4000294 (by decide +kernel)
theorem j18102 (r : Rules) (d : Data r) : r.good 386117 4000294 61543 386118 1867227 :=
  r.join (j18101 r d) (j14370 r d) 386117 4000294 (by decide +kernel)
theorem j18103 (r : Rules) (d : Data r) : r.good 821647 4000294 61543 821648 4379331 :=
  r.join (j18102 r d) (j15368 r d) 821647 4000294 (by decide +kernel)
theorem j18104 (r : Rules) (d : Data r) : r.good 1742539 4000294 61543 1742540 9688366 :=
  r.join (j18103 r d) (j16473 r d) 1742539 4000294 (by decide +kernel)
theorem j18105 (r : Rules) (d : Data r) : r.good 3681149 4000294 61543 3681150 20873407 :=
  r.join (j18104 r d) (j18019 r d) 3681149 4000294 (by decide +kernel)
theorem j18106 (r : Rules) (d : Data r) : r.good 3882881 7749973 3874987 3882882 44824 :=
  r.join (g274944_275200_1_1 r d) (g275200_275456_1_1 r d) 3882881 7749973 (by decide +kernel)
theorem j18107 (r : Rules) (d : Data r) : r.good 3882881 7734361 3867181 3882882 89642 :=
  r.join (j18093 r d) (j18106 r d) 3882881 7734361 (by decide +kernel)
theorem j18108 (r : Rules) (d : Data r) : r.good 3890507 7765773 3882887 3890508 44830 :=
  r.join (g275456_275712_1_1 r d) (g275712_275968_1_1 r d) 3890507 7765773 (by decide +kernel)
theorem j18109 (r : Rules) (d : Data r) : r.good 3898019 7781041 3890521 3898020 44836 :=
  r.join (g275968_276224_1_1 r d) (g276224_276480_1_1 r d) 3898019 7781041 (by decide +kernel)
theorem j18110 (r : Rules) (d : Data r) : r.good 3898019 7765773 3882887 3898020 89666 :=
  r.join (j18108 r d) (j18109 r d) 3898019 7765773 (by decide +kernel)
theorem j18111 (r : Rules) (d : Data r) : r.good 3898019 7734361 3867181 3898020 179308 :=
  r.join (j18107 r d) (j18110 r d) 3898019 7734361 (by decide +kernel)
theorem j18112 (r : Rules) (d : Data r) : r.good 3906187 7796061 3898031 3906188 44842 :=
  r.join (g276480_276736_1_1 r d) (g276736_276992_1_1 r d) 3906187 7796061 (by decide +kernel)
theorem j18113 (r : Rules) (d : Data r) : r.good 3913717 7812493 3906247 3913718 44847 :=
  r.join (g276992_277248_1_1 r d) (g277248_277504_1_1 r d) 3913717 7812493 (by decide +kernel)
end PiIntegral.Bulk

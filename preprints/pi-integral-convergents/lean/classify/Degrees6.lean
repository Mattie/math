module

public import classify.Rows6Part0
public import classify.Rows6Part1
public import classify.Rows6Part2
public import classify.Rows6Part3
public import classify.Rows6Part4
public import classify.Rows6Part5
public import classify.Rows6Part6
public import classify.Rows6Part7

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
namespace PiSmall
theorem degrees6 : cover 2500 3000 := (join (join (join (join (join (join z2500 z2508) (join z2516 z2524)) (join (join z2532 z2540) (join z2548 z2556))) (join (join (join z2564 z2572) (join z2580 z2588)) (join (join z2596 z2604) (join z2612 z2620)))) (join (join (join (join z2628 z2636) (join z2644 z2652)) (join (join z2660 z2668) (join z2676 z2684))) (join (join (join z2692 z2700) (join z2708 z2716)) (join (join z2724 z2732) (join z2740 z2748))))) (join (join (join (join (join z2756 z2764) (join z2772 z2780)) (join (join z2788 z2796) (join z2804 z2812))) (join (join (join z2820 z2828) (join z2836 z2844)) (join (join z2852 z2860) (join z2868 z2876)))) (join (join (join (join z2884 z2892) (join z2900 z2908)) (join (join z2916 z2924) (join z2932 z2940))) (join (join (join z2948 z2956) (join z2964 z2972)) (join (join z2980 z2988) z2996)))))

end PiSmall

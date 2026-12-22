module

public import classify.Rows8Part0
public import classify.Rows8Part1
public import classify.Rows8Part2
public import classify.Rows8Part3
public import classify.Rows8Part4
public import classify.Rows8Part5
public import classify.Rows8Part6
public import classify.Rows8Part7

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
namespace PiSmall
theorem degrees8 : cover 3500 4000 := (join (join (join (join (join (join z3500 z3508) (join z3516 z3524)) (join (join z3532 z3540) (join z3548 z3556))) (join (join (join z3564 z3572) (join z3580 z3588)) (join (join z3596 z3604) (join z3612 z3620)))) (join (join (join (join z3628 z3636) (join z3644 z3652)) (join (join z3660 z3668) (join z3676 z3684))) (join (join (join z3692 z3700) (join z3708 z3716)) (join (join z3724 z3732) (join z3740 z3748))))) (join (join (join (join (join z3756 z3764) (join z3772 z3780)) (join (join z3788 z3796) (join z3804 z3812))) (join (join (join z3820 z3828) (join z3836 z3844)) (join (join z3852 z3860) (join z3868 z3876)))) (join (join (join (join z3884 z3892) (join z3900 z3908)) (join (join z3916 z3924) (join z3932 z3940))) (join (join (join z3948 z3956) (join z3964 z3972)) (join (join z3980 z3988) z3996)))))

end PiSmall

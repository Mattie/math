module

public import classify.Rows12Part0
public import classify.Rows12Part1
public import classify.Rows12Part2
public import classify.Rows12Part3
public import classify.Rows12Part4
public import classify.Rows12Part5
public import classify.Rows12Part6
public import classify.Rows12Part7

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
namespace PiSmall
theorem degrees12 : cover 5500 6000 := (join (join (join (join (join (join z5500 z5508) (join z5516 z5524)) (join (join z5532 z5540) (join z5548 z5556))) (join (join (join z5564 z5572) (join z5580 z5588)) (join (join z5596 z5604) (join z5612 z5620)))) (join (join (join (join z5628 z5636) (join z5644 z5652)) (join (join z5660 z5668) (join z5676 z5684))) (join (join (join z5692 z5700) (join z5708 z5716)) (join (join z5724 z5732) (join z5740 z5748))))) (join (join (join (join (join z5756 z5764) (join z5772 z5780)) (join (join z5788 z5796) (join z5804 z5812))) (join (join (join z5820 z5828) (join z5836 z5844)) (join (join z5852 z5860) (join z5868 z5876)))) (join (join (join (join z5884 z5892) (join z5900 z5908)) (join (join z5916 z5924) (join z5932 z5940))) (join (join (join z5948 z5956) (join z5964 z5972)) (join (join z5980 z5988) z5996)))))

end PiSmall

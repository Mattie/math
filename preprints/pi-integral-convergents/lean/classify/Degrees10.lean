module

public import classify.Rows10Part0
public import classify.Rows10Part1
public import classify.Rows10Part2
public import classify.Rows10Part3
public import classify.Rows10Part4
public import classify.Rows10Part5
public import classify.Rows10Part6
public import classify.Rows10Part7

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
namespace PiSmall
theorem degrees10 : cover 4500 5000 := (join (join (join (join (join (join z4500 z4508) (join z4516 z4524)) (join (join z4532 z4540) (join z4548 z4556))) (join (join (join z4564 z4572) (join z4580 z4588)) (join (join z4596 z4604) (join z4612 z4620)))) (join (join (join (join z4628 z4636) (join z4644 z4652)) (join (join z4660 z4668) (join z4676 z4684))) (join (join (join z4692 z4700) (join z4708 z4716)) (join (join z4724 z4732) (join z4740 z4748))))) (join (join (join (join (join z4756 z4764) (join z4772 z4780)) (join (join z4788 z4796) (join z4804 z4812))) (join (join (join z4820 z4828) (join z4836 z4844)) (join (join z4852 z4860) (join z4868 z4876)))) (join (join (join (join z4884 z4892) (join z4900 z4908)) (join (join z4916 z4924) (join z4932 z4940))) (join (join (join z4948 z4956) (join z4964 z4972)) (join (join z4980 z4988) z4996)))))

end PiSmall

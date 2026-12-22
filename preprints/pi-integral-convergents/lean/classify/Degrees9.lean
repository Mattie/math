module

public import classify.Rows9Part0
public import classify.Rows9Part1
public import classify.Rows9Part2
public import classify.Rows9Part3
public import classify.Rows9Part4
public import classify.Rows9Part5
public import classify.Rows9Part6
public import classify.Rows9Part7

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
namespace PiSmall
theorem degrees9 : cover 4000 4500 := (join (join (join (join (join (join z4000 z4008) (join z4016 z4024)) (join (join z4032 z4040) (join z4048 z4056))) (join (join (join z4064 z4072) (join z4080 z4088)) (join (join z4096 z4104) (join z4112 z4120)))) (join (join (join (join z4128 z4136) (join z4144 z4152)) (join (join z4160 z4168) (join z4176 z4184))) (join (join (join z4192 z4200) (join z4208 z4216)) (join (join z4224 z4232) (join z4240 z4248))))) (join (join (join (join (join z4256 z4264) (join z4272 z4280)) (join (join z4288 z4296) (join z4304 z4312))) (join (join (join z4320 z4328) (join z4336 z4344)) (join (join z4352 z4360) (join z4368 z4376)))) (join (join (join (join z4384 z4392) (join z4400 z4408)) (join (join z4416 z4424) (join z4432 z4440))) (join (join (join z4448 z4456) (join z4464 z4472)) (join (join z4480 z4488) z4496)))))

end PiSmall

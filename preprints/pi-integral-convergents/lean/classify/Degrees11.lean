module

public import classify.Rows11Part0
public import classify.Rows11Part1
public import classify.Rows11Part2
public import classify.Rows11Part3
public import classify.Rows11Part4
public import classify.Rows11Part5
public import classify.Rows11Part6
public import classify.Rows11Part7

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
namespace PiSmall
theorem degrees11 : cover 5000 5500 := (join (join (join (join (join (join z5000 z5008) (join z5016 z5024)) (join (join z5032 z5040) (join z5048 z5056))) (join (join (join z5064 z5072) (join z5080 z5088)) (join (join z5096 z5104) (join z5112 z5120)))) (join (join (join (join z5128 z5136) (join z5144 z5152)) (join (join z5160 z5168) (join z5176 z5184))) (join (join (join z5192 z5200) (join z5208 z5216)) (join (join z5224 z5232) (join z5240 z5248))))) (join (join (join (join (join z5256 z5264) (join z5272 z5280)) (join (join z5288 z5296) (join z5304 z5312))) (join (join (join z5320 z5328) (join z5336 z5344)) (join (join z5352 z5360) (join z5368 z5376)))) (join (join (join (join z5384 z5392) (join z5400 z5408)) (join (join z5416 z5424) (join z5432 z5440))) (join (join (join z5448 z5456) (join z5464 z5472)) (join (join z5480 z5488) z5496)))))

end PiSmall

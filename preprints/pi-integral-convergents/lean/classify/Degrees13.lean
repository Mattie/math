module

public import classify.Rows13Part0
public import classify.Rows13Part1
public import classify.Rows13Part2
public import classify.Rows13Part3
public import classify.Rows13Part4

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
namespace PiSmall
theorem degrees13 : cover 6000 6300 := (join (join (join (join (join (join z6000 z6008) (join z6016 z6024)) (join (join z6032 z6040) (join z6048 z6056))) (join (join (join z6064 z6072) (join z6080 z6088)) (join (join z6096 z6104) (join z6112 z6120)))) (join (join (join (join z6128 z6136) (join z6144 z6152)) (join (join z6160 z6168) (join z6176 z6184))) (join (join (join z6192 z6200) (join z6208 z6216)) (join (join z6224 z6232) (join z6240 z6248))))) (join (join (join z6256 z6264) (join z6272 z6280)) (join z6288 z6296)))

end PiSmall

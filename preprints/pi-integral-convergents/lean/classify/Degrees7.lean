module

public import classify.Rows7Part0
public import classify.Rows7Part1
public import classify.Rows7Part2
public import classify.Rows7Part3
public import classify.Rows7Part4
public import classify.Rows7Part5
public import classify.Rows7Part6
public import classify.Rows7Part7

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
namespace PiSmall
theorem degrees7 : cover 3000 3500 := (join (join (join (join (join (join z3000 z3008) (join z3016 z3024)) (join (join z3032 z3040) (join z3048 z3056))) (join (join (join z3064 z3072) (join z3080 z3088)) (join (join z3096 z3104) (join z3112 z3120)))) (join (join (join (join z3128 z3136) (join z3144 z3152)) (join (join z3160 z3168) (join z3176 z3184))) (join (join (join z3192 z3200) (join z3208 z3216)) (join (join z3224 z3232) (join z3240 z3248))))) (join (join (join (join (join z3256 z3264) (join z3272 z3280)) (join (join z3288 z3296) (join z3304 z3312))) (join (join (join z3320 z3328) (join z3336 z3344)) (join (join z3352 z3360) (join z3368 z3376)))) (join (join (join (join z3384 z3392) (join z3400 z3408)) (join (join z3416 z3424) (join z3432 z3440))) (join (join (join z3448 z3456) (join z3464 z3472)) (join (join z3480 z3488) z3496)))))

end PiSmall

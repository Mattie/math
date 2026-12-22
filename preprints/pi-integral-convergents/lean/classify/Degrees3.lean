module

public import classify.Rows3Part0
public import classify.Rows3Part1
public import classify.Rows3Part2
public import classify.Rows3Part3
public import classify.Rows3Part4
public import classify.Rows3Part5

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
namespace PiSmall
theorem degrees3 : cover 1000 1500 := (join (join (join (join (join (join z1000 z1008) (join z1016 z1024)) (join (join z1032 z1040) (join z1048 z1056))) (join (join (join z1064 z1072) (join z1080 z1088)) (join (join z1096 z1104) (join z1112 z1120)))) (join (join (join (join z1128 z1136) (join z1144 z1152)) (join (join z1160 z1168) (join z1176 z1184))) (join (join (join z1192 z1200) (join z1208 z1216)) (join (join z1224 z1232) (join z1240 z1248))))) (join (join (join (join (join z1256 z1264) (join z1272 z1280)) (join (join z1288 z1296) (join z1304 z1312))) (join (join (join z1320 z1328) (join z1336 z1344)) (join (join z1352 z1360) (join z1368 z1376)))) (join (join (join (join z1384 z1392) (join z1400 z1408)) (join (join z1416 z1424) (join z1432 z1440))) (join (join (join z1448 z1456) (join z1464 z1472)) (join (join z1480 z1488) z1496)))))

end PiSmall

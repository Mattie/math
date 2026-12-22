module

public import classify.Rows5Part0
public import classify.Rows5Part1
public import classify.Rows5Part2
public import classify.Rows5Part3
public import classify.Rows5Part4
public import classify.Rows5Part5

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
namespace PiSmall
theorem degrees5 : cover 2000 2500 := (join (join (join (join (join (join z2000 z2008) (join z2016 z2024)) (join (join z2032 z2040) (join z2048 z2056))) (join (join (join z2064 z2072) (join z2080 z2088)) (join (join z2096 z2104) (join z2112 z2120)))) (join (join (join (join z2128 z2136) (join z2144 z2152)) (join (join z2160 z2168) (join z2176 z2184))) (join (join (join z2192 z2200) (join z2208 z2216)) (join (join z2224 z2232) (join z2240 z2248))))) (join (join (join (join (join z2256 z2264) (join z2272 z2280)) (join (join z2288 z2296) (join z2304 z2312))) (join (join (join z2320 z2328) (join z2336 z2344)) (join (join z2352 z2360) (join z2368 z2376)))) (join (join (join (join z2384 z2392) (join z2400 z2408)) (join (join z2416 z2424) (join z2432 z2440))) (join (join (join z2448 z2456) (join z2464 z2472)) (join (join z2480 z2488) z2496)))))

end PiSmall

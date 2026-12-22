module

public import classify.Rows4Part0
public import classify.Rows4Part1
public import classify.Rows4Part2
public import classify.Rows4Part3
public import classify.Rows4Part4
public import classify.Rows4Part5

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
namespace PiSmall
theorem degrees4 : cover 1500 2000 := (join (join (join (join (join (join z1500 z1508) (join z1516 z1524)) (join (join z1532 z1540) (join z1548 z1556))) (join (join (join z1564 z1572) (join z1580 z1588)) (join (join z1596 z1604) (join z1612 z1620)))) (join (join (join (join z1628 z1636) (join z1644 z1652)) (join (join z1660 z1668) (join z1676 z1684))) (join (join (join z1692 z1700) (join z1708 z1716)) (join (join z1724 z1732) (join z1740 z1748))))) (join (join (join (join (join z1756 z1764) (join z1772 z1780)) (join (join z1788 z1796) (join z1804 z1812))) (join (join (join z1820 z1828) (join z1836 z1844)) (join (join z1852 z1860) (join z1868 z1876)))) (join (join (join (join z1884 z1892) (join z1900 z1908)) (join (join z1916 z1924) (join z1932 z1940))) (join (join (join z1948 z1956) (join z1964 z1972)) (join (join z1980 z1988) z1996)))))

end PiSmall

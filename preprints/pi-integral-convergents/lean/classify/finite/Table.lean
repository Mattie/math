module

public import classify.finite.Numbers

@[expose] public section

namespace PiIntegral.Bulk
structure Row where
  u : Int
  v : Int
  r : Int
  t : Int

def stepX (a : Nat) : Row → Row
  | ⟨u,v,r,t⟩ => ⟨-v, u, (a+1:Int)*t, (fact a) - (a+1:Int)*r⟩

def stepB (a b : Nat) : Row → Row
  | ⟨u,v,r,t⟩ => ⟨u+v, v-u, (a+b+1:Int)*(r-t),
      (a+b+1:Int)*(t+r) - ((fact a):Int)*(fact b)⟩

def axis : Nat → Row
  | 0 => ⟨1,0,0,0⟩
  | a+1 => stepX a (axis a)

def row (a : Nat) : Nat → Row
  | 0 => axis a
  | b+1 => stepB a b (row a b)

def fastNum (a b : Nat) : Nat :=
  let s := row a b
  (s.u * s.r - s.v * s.t).natAbs

def rowProd (k : Nat) : Nat → Nat
 | 0 => 1
 | c+1 => fastNum (k-c) c * rowProd k c
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
def table (k : Nat) : Nat := rowProd k (k+1)
theorem checked1 : table 1 = num1 := by decide +kernel
theorem checked2 : table 2 = num2 := by decide +kernel
theorem checked3 : table 3 = num3 := by decide +kernel
theorem checked4 : table 4 = num4 := by decide +kernel
theorem checked5 : table 5 = num5 := by decide +kernel
theorem checked6 : table 6 = num6 := by decide +kernel
theorem checked7 : table 7 = num7 := by decide +kernel
theorem checked8 : table 8 = num8 := by decide +kernel
theorem checked9 : table 9 = num9 := by decide +kernel
theorem checked10 : table 10 = num10 := by decide +kernel
theorem checked11 : table 11 = num11 := by decide +kernel
theorem checked12 : table 12 = num12 := by decide +kernel
theorem checked13 : table 13 = num13 := by decide +kernel
theorem checked14 : table 14 = num14 := by decide +kernel
theorem checked15 : table 15 = num15 := by decide +kernel
theorem checked16 : table 16 = num16 := by decide +kernel
theorem checked17 : table 17 = num17 := by decide +kernel
theorem checked18 : table 18 = num18 := by decide +kernel
theorem checked19 : table 19 = num19 := by decide +kernel
theorem checked20 : table 20 = num20 := by decide +kernel
theorem checked21 : table 21 = num21 := by decide +kernel
theorem checked22 : table 22 = num22 := by decide +kernel
theorem checked23 : table 23 = num23 := by decide +kernel
theorem checked24 : table 24 = num24 := by decide +kernel
theorem checked25 : table 25 = num25 := by decide +kernel
theorem checked26 : table 26 = num26 := by decide +kernel
theorem checked27 : table 27 = num27 := by decide +kernel
theorem checked28 : table 28 = num28 := by decide +kernel
theorem checked29 : table 29 = num29 := by decide +kernel
theorem checked30 : table 30 = num30 := by decide +kernel
theorem checked31 : table 31 = num31 := by decide +kernel
theorem checked32 : table 32 = num32 := by decide +kernel
theorem checked33 : table 33 = num33 := by decide +kernel
theorem checked34 : table 34 = num34 := by decide +kernel
theorem checked35 : table 35 = num35 := by decide +kernel
theorem checked36 : table 36 = num36 := by decide +kernel
theorem checked37 : table 37 = num37 := by decide +kernel
theorem checked38 : table 38 = num38 := by decide +kernel
theorem checked39 : table 39 = num39 := by decide +kernel
theorem checked40 : table 40 = num40 := by decide +kernel
theorem checked41 : table 41 = num41 := by decide +kernel
theorem checked42 : table 42 = num42 := by decide +kernel
theorem checked43 : table 43 = num43 := by decide +kernel
theorem checked44 : table 44 = num44 := by decide +kernel
theorem checked45 : table 45 = num45 := by decide +kernel
theorem checked46 : table 46 = num46 := by decide +kernel
theorem checked47 : table 47 = num47 := by decide +kernel
theorem checked48 : table 48 = num48 := by decide +kernel
theorem checked49 : table 49 = num49 := by decide +kernel
theorem checked50 : table 50 = num50 := by decide +kernel
theorem checked51 : table 51 = num51 := by decide +kernel
theorem checked52 : table 52 = num52 := by decide +kernel
theorem checked53 : table 53 = num53 := by decide +kernel
theorem checked54 : table 54 = num54 := by decide +kernel
theorem checked55 : table 55 = num55 := by decide +kernel
theorem checked56 : table 56 = num56 := by decide +kernel
theorem checked57 : table 57 = num57 := by decide +kernel
theorem checked58 : table 58 = num58 := by decide +kernel
theorem checked59 : table 59 = num59 := by decide +kernel
theorem checked60 : table 60 = num60 := by decide +kernel
theorem checked61 : table 61 = num61 := by decide +kernel
theorem checked62 : table 62 = num62 := by decide +kernel
theorem checked63 : table 63 = num63 := by decide +kernel
theorem checked64 : table 64 = num64 := by decide +kernel
theorem tableData (r : Rules) (h : ∀ k, r.rows k k (table k)) : Data r where
  row1 := checked1 ▸ h 1
  row2 := checked2 ▸ h 2
  row3 := checked3 ▸ h 3
  row4 := checked4 ▸ h 4
  row5 := checked5 ▸ h 5
  row6 := checked6 ▸ h 6
  row7 := checked7 ▸ h 7
  row8 := checked8 ▸ h 8
  row9 := checked9 ▸ h 9
  row10 := checked10 ▸ h 10
  row11 := checked11 ▸ h 11
  row12 := checked12 ▸ h 12
  row13 := checked13 ▸ h 13
  row14 := checked14 ▸ h 14
  row15 := checked15 ▸ h 15
  row16 := checked16 ▸ h 16
  row17 := checked17 ▸ h 17
  row18 := checked18 ▸ h 18
  row19 := checked19 ▸ h 19
  row20 := checked20 ▸ h 20
  row21 := checked21 ▸ h 21
  row22 := checked22 ▸ h 22
  row23 := checked23 ▸ h 23
  row24 := checked24 ▸ h 24
  row25 := checked25 ▸ h 25
  row26 := checked26 ▸ h 26
  row27 := checked27 ▸ h 27
  row28 := checked28 ▸ h 28
  row29 := checked29 ▸ h 29
  row30 := checked30 ▸ h 30
  row31 := checked31 ▸ h 31
  row32 := checked32 ▸ h 32
  row33 := checked33 ▸ h 33
  row34 := checked34 ▸ h 34
  row35 := checked35 ▸ h 35
  row36 := checked36 ▸ h 36
  row37 := checked37 ▸ h 37
  row38 := checked38 ▸ h 38
  row39 := checked39 ▸ h 39
  row40 := checked40 ▸ h 40
  row41 := checked41 ▸ h 41
  row42 := checked42 ▸ h 42
  row43 := checked43 ▸ h 43
  row44 := checked44 ▸ h 44
  row45 := checked45 ▸ h 45
  row46 := checked46 ▸ h 46
  row47 := checked47 ▸ h 47
  row48 := checked48 ▸ h 48
  row49 := checked49 ▸ h 49
  row50 := checked50 ▸ h 50
  row51 := checked51 ▸ h 51
  row52 := checked52 ▸ h 52
  row53 := checked53 ▸ h 53
  row54 := checked54 ▸ h 54
  row55 := checked55 ▸ h 55
  row56 := checked56 ▸ h 56
  row57 := checked57 ▸ h 57
  row58 := checked58 ▸ h 58
  row59 := checked59 ▸ h 59
  row60 := checked60 ▸ h 60
  row61 := checked61 ▸ h 61
  row62 := checked62 ▸ h 62
  row63 := checked63 ▸ h 63
  row64 := checked64 ▸ h 64

end PiIntegral.Bulk

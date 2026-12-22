module

public import classify.SmallCert

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
namespace PiSmall
def m12 : Nat := 0xde021f0
theorem z12 : cover 12 20 := checked 12 m12 8 (by decide +kernel) (by decide +kernel)
def m20 : Nat := 0x12b30dbc70
theorem z20 : cover 20 28 := checked 20 m20 8 (by decide +kernel) (by decide +kernel)
def m28 : Nat := 0x835592797aa0
theorem z28 : cover 28 36 := checked 28 m28 8 (by decide +kernel) (by decide +kernel)
def m36 : Nat := 0x82b91985f7e4e760
theorem z36 : cover 36 44 := checked 36 m36 8 (by decide +kernel) (by decide +kernel)
def m44 : Nat := 0xa7ffe1cd2b952d5a60
theorem z44 : cover 44 52 := checked 44 m44 8 (by decide +kernel) (by decide +kernel)
def m52 : Nat := 0x804168f211f5b2cfaeaa0
theorem z52 : cover 52 60 := checked 52 m52 8 (by decide +kernel) (by decide +kernel)
def m60 : Nat := 0xfff2884e1397313633af80c0
theorem z60 : cover 60 68 := checked 60 m60 8 (by decide +kernel) (by decide +kernel)
def m68 : Nat := 0x143def55a4bea20d58606e3faf40
theorem z68 : cover 68 76 := checked 68 m68 8 (by decide +kernel) (by decide +kernel)
def m76 : Nat := 0x61363116dd5f4360f71d9b77f832ec0
theorem z76 : cover 76 84 := checked 76 m76 8 (by decide +kernel) (by decide +kernel)
def m84 : Nat := 0x21cbd710f2f61e6cb5e94b0cb549b40c0
theorem z84 : cover 84 92 := checked 84 m84 8 (by decide +kernel) (by decide +kernel)
def m92 : Nat := 0xcce3c7d6c0f418730ed656fd0b0ed388c0
theorem z92 : cover 92 100 := checked 92 m92 8 (by decide +kernel) (by decide +kernel)
theorem degrees0 : cover 12 100 := (join (join (join (join z12 z20) (join z28 z36)) (join (join z44 z52) (join z60 z68))) (join (join z76 z84) z92))

end PiSmall

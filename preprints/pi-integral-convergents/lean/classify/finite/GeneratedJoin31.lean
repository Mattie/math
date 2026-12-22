module

public import classify.finite.GeneratedJoin30

@[expose] public section

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
namespace PiIntegral.Bulk
theorem j18114 (r : Rules) (d : Data r) : r.good 3913717 7796061 3898031 3913718 89689 :=
  r.join (j18112 r d) (j18113 r d) 3913717 7796061 (by decide +kernel)
theorem j18115 (r : Rules) (d : Data r) : r.good 3921551 7827453 3913727 3921552 44853 :=
  r.join (g277504_277760_1_1 r d) (g277760_278016_1_1 r d) 3921551 7827453 (by decide +kernel)
theorem j18116 (r : Rules) (d : Data r) : r.good 3929117 7843117 3921559 3929118 44859 :=
  r.join (g278016_278272_1_1 r d) (g278272_278528_1_1 r d) 3929117 7843117 (by decide +kernel)
theorem j18117 (r : Rules) (d : Data r) : r.good 3929117 7827453 3913727 3929118 89712 :=
  r.join (j18115 r d) (j18116 r d) 3929117 7827453 (by decide +kernel)
theorem j18118 (r : Rules) (d : Data r) : r.good 3929117 7796061 3898031 3929118 179401 :=
  r.join (j18114 r d) (j18117 r d) 3929117 7796061 (by decide +kernel)
theorem j18119 (r : Rules) (d : Data r) : r.good 3929117 7734361 3867181 3929118 358709 :=
  r.join (j18111 r d) (j18118 r d) 3929117 7734361 (by decide +kernel)
theorem j18120 (r : Rules) (d : Data r) : r.good 3929117 7610365 3805183 3929118 717037 :=
  r.join (j18092 r d) (j18119 r d) 3929117 7610365 (by decide +kernel)
theorem j18121 (r : Rules) (d : Data r) : r.good 3929117 7362301 3681151 3929118 1432533 :=
  r.join (j18068 r d) (j18120 r d) 3929117 7362301 (by decide +kernel)
theorem j18122 (r : Rules) (d : Data r) : r.good 3937039 7858257 3929129 3937040 44865 :=
  r.join (g278528_278784_1_1 r d) (g278784_279040_1_1 r d) 3937039 7858257 (by decide +kernel)
theorem j18123 (r : Rules) (d : Data r) : r.good 3937573 7858257 3929129 3937574 48896 :=
  r.join (j18122 r d) (g279040_279086_1_1 r d) 3937573 7858257 (by decide +kernel)
theorem j18124 (r : Rules) (d : Data r) : r.good 3937573 7362301 3681151 3937574 1481429 :=
  r.join (j18121 r d) (j18123 r d) 3937573 7362301 (by decide +kernel)
theorem j18125 (r : Rules) (d : Data r) : r.good 3937573 4000294 61543 3937574 22354836 :=
  r.join (j18105 r d) (j18124 r d) 3937573 4000294 (by decide +kernel)
theorem block487 (r : Rules) (d : Data r) : r.cover 3937599 3999999 :=
  r.finish (j18125 r d) 3937599 3999999 70 (by decide +kernel)
end PiIntegral.Bulk

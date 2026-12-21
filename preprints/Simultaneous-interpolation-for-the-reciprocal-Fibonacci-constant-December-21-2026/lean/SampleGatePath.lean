module

public import SamplePathGeometry
public import SampleFrame
public import SampleGate
public import GatePath
public import GateOrder

@[expose] public section

noncomputable section
namespace FibonacciSample
open Matrix Polynomial FibFrame FibonacciPrimary FibonacciMass
open FibFrame.Packed (O)

theorem pointO_shift (m j : ℕ) : pointO (m+2*j) = FibFrame.Gates.t^j*pointO m := by
  have ht : (↑((ratioU ℤ)⁻¹):Golden ℤ) = FibFrame.Gates.t := by
    simp [ratioU,div_eq_mul_inv,Units.val_mul,alphaU,betaU,pow_two,alpha,
      FibFrame.Gates.t,FibFrame.Packed.alpha]
  have h : (m+2*j)/2 = j+m/2 := by omega
  simp only [pointO,evenPoint,Units.val_pow_eq_pow_val,Units.val_mul,ht,h,pow_add]

theorem pathBlock_mod (p e m h : ℕ) :
    (pathBlock m h).map (reduce p e) =
      indexBlockProduct (fun j => FibFrame.Packed.primitiveMatrix.map
        (eval₂RingHom (reduce p e) (reduce p e FibFrame.Gates.t ^ j*reduce p e (pointO m)))) h := by
  induction h with
  | zero => rw [pathBlock,Block.map_eye,indexBlockProduct]
  | succ h ih =>
    rw [pathBlock,indexBlockProduct,Block.map_mul,ih,stepBlock,Block.map_map]
    congr 2
    apply Polynomial.ringHom_ext
    · intro z
      simp [evalAt]
    · simp [evalAt,pointO_shift,map_pow]

theorem evaluated_gate_path {r : Row} {m d : ℕ}
    (hgeo : PathGeometry r m d) (hrem : 0 < remainder r m d) (p e : ℕ) :
    (FibFrame.Gates.integralPath r.mode (rem r m d)).map
        (eval₂RingHom (reduce p e) (reduce p e (pointO m))) =
      if r.mode.positive then (pathBlock (pathStart r m d) (depth r m d)).map (reduce p e)
      else ((pathBlock (pathStart r m d) (depth r m d)).map (reduce p e)).adj := by
  have hh : FibFrame.Gates.height r.mode (rem r m d) = depth r m d := by
    rw [depth_eq_height hrem]
    rfl
  rw [FibFrame.Gates.integralPath,hh,pathBlock_mod]
  cases h : r.mode.positive
  · have hm : pathStart r m d = m := by simp [pathStart,h]
    simp only [Bool.false_eq_true,ite_false]
    rw [hm,FibFrame.Gates.U_reverse_path]
  · simp only [ite_true]
    have hm : pathStart r m d+2*depth r m d = m := by
      simpa only [pathFinish,h,ite_true] using hgeo.finish_eq
    have hx : reduce p e (pointO m) =
        reduce p e FibFrame.Gates.t ^ depth r m d * reduce p e (pointO (pathStart r m d)) := by
      calc
        reduce p e (pointO m) = reduce p e (pointO (pathStart r m d+2*depth r m d)) :=
          congrArg (fun n : ℕ => reduce p e (pointO n)) hm.symm
        _ = _ := by rw [pointO_shift,map_mul,map_pow]
    rw [hx]
    exact FibFrame.Gates.U_forward_path _ _ _

theorem mat_map_block {R S : Type*} [CommRing R] [CommRing S] (M : Block R) (f : R →+* S) :
    (M.map f).mat = M.mat.map f := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem mat_adj_block {R : Type*} [CommRing R] (M : Block R) :
    M.adj.mat = M.mat.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Block.mat,Block.adj,Matrix.adjugate_fin_two]

set_option maxHeartbeats 1000000 in
theorem gate_annihilates {r : Row} {m d p e : ℕ}
    (hr : r.Valid) (hm : Even m) (hgeo : PathGeometry r m d) (hd : accepted r d)
    (hrem : 0 < remainder r m d) (hp : p ∈ newPrimes d) (h2 : ¬p ∣ 2) (h5 : ¬p ∣ 5)
    (he0 : 0 < e) (he : e ≤ (Nat.fib d).factorization p)
    (A : O[X] × O[X])
    (hA : FibFrame.Gates.gateCondition A (r.mode,rem r m d)) :
    (reduce p e ∘ ![evalAt m A.1,evalAt m A.2]) ᵥ*
      (if r.mode.positive then (pathBlock (pathStart r m d) (depth r m d)).mat.map (reduce p e)
       else ((pathBlock (pathStart r m d) (depth r m d)).mat.map (reduce p e)).adjugate) = 0 := by
  let f : O[X] →+* ModGolden p e := eval₂RingHom (reduce p e) (reduce p e (pointO m))
  let M := FibFrame.Gates.integralPath r.mode (rem r m d)
  have hAllowed := (gate_index_of_modes hr hm hgeo.d_pos hd hrem).1
  have hRoot : f (FibFrame.Gates.poly r.mode (rem r m d)) = 0 := by
    change (FibFrame.Gates.poly r.mode (rem r m d)).eval₂ (reduce p e) (reduce p e (pointO m)) = 0
    rw [pointO_mod]
    exact sample_gate_zero (r:=r) (m:=m) (d:=d) (p:=p) (e:=e)
      hr hm hgeo.d_pos hd hrem hp h2 h5 he0 he
  have hEval (z : O[X] × O[X]) : f A.1 * ((M.map f).act (Prod.map f f z)).1 +
      f A.2 * ((M.map f).act (Prod.map f f z)).2 = 0 := by
    have hi := FibFrame.Gates.order_vanish (m:=r.mode) (r:=rem r m d) (A:=A) hAllowed hA z
    have hx := map_dvd f hi
    rw [hRoot,zero_dvd_iff] at hx
    have hmap := Block.map_act f M z
    have h1 := congrArg Prod.fst hmap
    have h2' := congrArg Prod.snd hmap
    change f (M.act z).1 = ((M.map f).act (Prod.map f f z)).1 at h1
    change f (M.act z).2 = ((M.map f).act (Prod.map f f z)).2 at h2'
    rw [← h1,← h2']
    simpa only [M,map_add,map_mul] using hx
  have hc (P : O[X]) : f P = reduce p e (evalAt m P) := by
    have h : f = (reduce p e).comp (evalAt m) := by
      apply Polynomial.ringHom_ext
      · intro x
        simp [f,evalAt]
      · simp [f,evalAt]
    exact DFunLike.congr_fun h P
  have hmat : (M.map f).mat =
      (if r.mode.positive then (pathBlock (pathStart r m d) (depth r m d)).mat.map (reduce p e)
       else ((pathBlock (pathStart r m d) (depth r m d)).mat.map (reduce p e)).adjugate) := by
    change ((FibFrame.Gates.integralPath r.mode (rem r m d)).map
      (eval₂RingHom (reduce p e) (reduce p e (pointO m)))).mat = _
    rw [evaluated_gate_path hgeo hrem]
    split <;> simp only [mat_adj_block,mat_map_block]
  rw [← hmat]
  funext j
  fin_cases j
  · have h := hEval (1,0)
    simpa [Block.act,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Function.comp_def,
      Block.mat,hc] using h
  · have h := hEval (0,1)
    simpa [Block.act,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Function.comp_def,
      Block.mat,hc] using h

end FibonacciSample

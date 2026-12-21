module

public import SampleSplitMass

@[expose] public section

namespace FibonacciSample
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem split_receipt_0 :
    (∑ j ∈ range 32, splitCreditAt (0+j)) = (0:ℤ) := by
  decide +kernel

private theorem split_receipt_32 :
    (∑ j ∈ range 32, splitCreditAt (32+j)) = (221901102087885636260464:ℤ) := by
  decide +kernel

private theorem split_receipt_64 :
    (∑ j ∈ range 32, splitCreditAt (64+j)) = (895653869128936026664944:ℤ) := by
  decide +kernel

private theorem split_receipt_96 :
    (∑ j ∈ range 32, splitCreditAt (96+j)) = (667056046677259518520537:ℤ) := by
  decide +kernel

private theorem split_receipt_128 :
    (∑ j ∈ range 32, splitCreditAt (128+j)) = (337778119254501646035379:ℤ) := by
  decide +kernel

private theorem split_receipt_160 :
    (∑ j ∈ range 32, splitCreditAt (160+j)) = (183488872876298430551087:ℤ) := by
  decide +kernel

private theorem split_receipt_192 :
    (∑ j ∈ range 32, splitCreditAt (192+j)) = (110639949447760215740882:ℤ) := by
  decide +kernel

private theorem split_receipt_224 :
    (∑ j ∈ range 32, splitCreditAt (224+j)) = (71810537346585906301316:ℤ) := by
  decide +kernel

private theorem split_receipt_256 :
    (∑ j ∈ range 32, splitCreditAt (256+j)) = (49233579798138311522202:ℤ) := by
  decide +kernel

private theorem split_receipt_288 :
    (∑ j ∈ range 32, splitCreditAt (288+j)) = (35216784018092043936618:ℤ) := by
  decide +kernel

private theorem split_receipt_320 :
    (∑ j ∈ range 32, splitCreditAt (320+j)) = (26056615911276015610455:ℤ) := by
  decide +kernel

private theorem split_receipt_352 :
    (∑ j ∈ range 32, splitCreditAt (352+j)) = (19818306716513713988708:ℤ) := by
  decide +kernel

private theorem split_receipt_384 :
    (∑ j ∈ range 32, splitCreditAt (384+j)) = (15423377571603271329158:ℤ) := by
  decide +kernel

private theorem split_receipt_416 :
    (∑ j ∈ range 32, splitCreditAt (416+j)) = (12238028921267096346395:ℤ) := by
  decide +kernel

private theorem split_receipt_448 :
    (∑ j ∈ range 32, splitCreditAt (448+j)) = (9873052920999662575158:ℤ) := by
  decide +kernel

private theorem split_receipt_480 :
    (∑ j ∈ range 32, splitCreditAt (480+j)) = (8080395939256630193407:ℤ) := by
  decide +kernel

theorem split_mass_lock :
    splitMass = (2664268638616374125576710:ℚ)/10^30 := by
  rw [splitMass_credit]
  have h (k : ℕ) : (∑ l ∈ range (k+32), splitCreditAt l) =
      (∑ l ∈ range k, splitCreditAt l)+(∑ l ∈ range 32, splitCreditAt (k+l)) := by
    exact sum_range_add _ _ _
  have hsum : (∑ l ∈ range 512, splitCreditAt l) = (2664268638616374125576710:ℤ) := by
    rw [h 480, h 448, h 416, h 384, h 352, h 320, h 288, h 256, h 224, h 192, h 160, h 128, h 96, h 64, h 32, h 0,sum_range_zero,split_receipt_0, split_receipt_32, split_receipt_64, split_receipt_96, split_receipt_128, split_receipt_160, split_receipt_192, split_receipt_224, split_receipt_256, split_receipt_288, split_receipt_320, split_receipt_352, split_receipt_384, split_receipt_416, split_receipt_448, split_receipt_480]
    norm_num
  rw [hsum]
  norm_num [splitScale]


end FibonacciSample

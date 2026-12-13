# Verification record

Both runs used Lean 4.34.1 to compile the proof and export the declarations, then Lean 4.36.0 Comparator to check the exported statements and replay the solution with the default kernel. Compilation used the 952-module import closure at OpenAI commit [2c4c41bc28c6](https://github.com/openai/math/tree/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean), with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The proof builds ran on Linux with networking disabled. Each printed axiom list contained only `propext`, `Classical.choice` and `Quot.sound`.

The extracts below retain the input and export SHA-256 hashes, axiom reports and Comparator verdicts. The exported files are reproducible from the [instructions](VERIFY.md). Their hashes identify the runs recorded here. Proof terms and byte order may vary across builds.

## Specialization

The upstream theorem and three corollaries were compared with the original OpenAI challenge extended by three explicit statements. Comparator exited successfully.

```text
2026-12-13T03:35:32Z
6c30d6f9b77fdbc50eb3372085a9dd8839feb96a0ad18a6610860e89d3d483f7  Specialization.lean
9fe315c0daffb0a4b9157e371bfd37d9d5aa4664c143370b0b1f3b1212022df8  SpecializationChallenge.lean
b96590295f0dcae33595610a257438ed2b817f4d669f96f47eddc17a18ac0ed7  comparator.json
'OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CurvePeriodReplay.pi_pow_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvePeriodReplay.pi_squared_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvePeriodReplay.zeta_two_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
68890a7ef29aaa037de2f5137adc1dc38f7a022a779910dd8d5ceb2cd91041a9  SpecializationChallenge.ndjson
a40f56069e07ff77039bcd057e9ec2f1dbd4c55bff888cb7b8b058c2682643c6  Specialization.ndjson
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
2026-12-13T03:53:06Z
```

## ElementaryPeriods

Four further corollaries were compared with statements importing only Mathlib. Comparator exited successfully.

```text
2026-12-13T03:53:15Z
65b8cf27fa6f08e386951b220525ef28f90f6083f4f8ee09c092e34420e62f8e  ElementaryPeriods.lean
b27bd95cad2b3e0e63961271d3aeb8b4018e18f9bc1590db66699f48acf54674  ElementaryPeriodsChallenge.lean
b7563f79e231a7fa1c06174ff4a5305e83fe53f4b3872b35e487d07bd02e0b2c  ElementaryPeriods.json
'CurvePeriodReplay.pi_zpow_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvePeriodReplay.affine_log_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvePeriodReplay.log_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvePeriodReplay.zeta_even_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
1c341316adb52cd8478a69c3b00e9a03b482ca27107427d0b60dcf5a331f8cef  ElementaryPeriodsChallenge.ndjson
e6426aa15c0f63f1b7a958170e64d4d13480fc0eefa9417cbd8146452e1adb11  ElementaryPeriods.ndjson
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
2026-12-13T04:10:23Z
```

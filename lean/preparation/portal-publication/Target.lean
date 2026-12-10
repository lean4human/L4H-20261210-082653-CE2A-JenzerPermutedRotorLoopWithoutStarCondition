import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Tactic.NoncommRing

/- Definitions adapted from TrureTuring (Apache-2.0),
   D5/S3/QuadraticForms/JenzerPermutedRotorLoopAlgebra.lean
   at 1161e97e2525bf5f234321685d4420c8c52f30a4.
   Homogeneous grade-two elements and the native scalar projection are used. -/

noncomputable def JenzerRotorLoopTarget.scalarProjection {V : Type} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) (x : CliffordAlgebra q) : ℝ :=
  ExteriorAlgebra.algebraMapInv (CliffordAlgebra.equivExterior q x)

def JenzerRotorLoopTarget.IsBivector {V : Type} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) (x : CliffordAlgebra q) : Prop :=
  CliffordAlgebra.equivExterior q x ∈ ExteriorAlgebra.exteriorPower ℝ 2 V

def JenzerRotorLoopTarget.AnticommutingUnitFamily {V : Type} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) (k : ℕ)
    (B : Fin k → CliffordAlgebra q) : Prop :=
  (∀ i : Fin k, JenzerRotorLoopTarget.IsBivector q (B i)) ∧
  (∀ i : Fin k, B i ^ 2 = -1) ∧
  (∀ i j : Fin k, i ≠ j → B i * B j = -(B j * B i))

noncomputable def JenzerRotorLoopTarget.c {k : ℕ} (θ : Fin k → ℝ) (i : Fin k) : ℝ := Real.cos (θ i / 2)
noncomputable def JenzerRotorLoopTarget.s {k : ℕ} (θ : Fin k → ℝ) (i : Fin k) : ℝ := Real.sin (θ i / 2)
noncomputable def JenzerRotorLoopTarget.w {k : ℕ} (θ : Fin k → ℝ) (i : Fin k) : ℝ := JenzerRotorLoopTarget.s θ i ^ 2

noncomputable def JenzerRotorLoopTarget.rotor {V : Type} [AddCommGroup V] [Module ℝ V]
    {q : QuadraticForm ℝ V} {k : ℕ}
    (B : Fin k → CliffordAlgebra q) (θ : Fin k → ℝ) (i : Fin k) : CliffordAlgebra q :=
  algebraMap ℝ (CliffordAlgebra q) (JenzerRotorLoopTarget.c θ i) + JenzerRotorLoopTarget.s θ i • B i

noncomputable def JenzerRotorLoopTarget.chain {V : Type} [AddCommGroup V] [Module ℝ V]
    {q : QuadraticForm ℝ V} {k : ℕ}
    (B : Fin k → CliffordAlgebra q) (θ : Fin k → ℝ) : CliffordAlgebra q :=
  ((List.finRange k).map (JenzerRotorLoopTarget.rotor B θ)).prod

noncomputable def JenzerRotorLoopTarget.returnProduct {V : Type} [AddCommGroup V] [Module ℝ V]
    {q : QuadraticForm ℝ V} {k : ℕ}
    (B : Fin k → CliffordAlgebra q) (θ : Fin k → ℝ)
    (τ : Equiv.Perm (Fin k)) : CliffordAlgebra q :=
  ((List.finRange k).map (fun j => CliffordAlgebra.reverse (JenzerRotorLoopTarget.rotor B θ (τ j)))).prod

noncomputable def JenzerRotorLoopTarget.loop {V : Type} [AddCommGroup V] [Module ℝ V]
    {q : QuadraticForm ℝ V} {k : ℕ}
    (B : Fin k → CliffordAlgebra q) (θ : Fin k → ℝ)
    (τ : Equiv.Perm (Fin k)) : CliffordAlgebra q :=
  JenzerRotorLoopTarget.chain B θ * JenzerRotorLoopTarget.returnProduct B θ τ

noncomputable def JenzerRotorLoopTarget.inversionCount {k : ℕ} (τ : Equiv.Perm (Fin k)) (S : Finset (Fin k)) : ℕ :=
  ((S ×ˢ S).filter (fun ij => ij.1 < ij.2 ∧ τ.symm ij.2 < τ.symm ij.1)).card

noncomputable def JenzerRotorLoopTarget.eta (m : ℕ) : ℝ := (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m * (m + 1) / 2)

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : QuadraticForm ℝ V),
    q.Nondegenerate →
    ∀ (k : ℕ), 1 ≤ k →
    ∀ (B : Fin k → CliffordAlgebra q),
      JenzerRotorLoopTarget.AnticommutingUnitFamily q k B →
    ∀ (θ : Fin k → ℝ) (τ : Equiv.Perm (Fin k)),
      JenzerRotorLoopTarget.scalarProjection q (JenzerRotorLoopTarget.loop B θ τ) =
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          JenzerRotorLoopTarget.eta S.card *
            (-1 : ℝ) ^ JenzerRotorLoopTarget.inversionCount τ S *
            (∏ i ∈ S, JenzerRotorLoopTarget.w θ i) *
              ∏ i ∈ Finset.univ \ S, (1 - JenzerRotorLoopTarget.w θ i)

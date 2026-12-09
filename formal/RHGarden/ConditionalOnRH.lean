import RHGarden.CriticalLine
import RHGarden.SuzukiScrew
import RHGarden.SuzukiPointwise
import RHGarden.XiNevanlinna
import RHGarden.SuzukiShifted
import RHGarden.SuzukiExplorer
import RHGarden.SuzukiOneSidedGrowth
import RHGarden.SuzukiRecoveryFloor

/-!
# Garden consequences of a supplied proof of `RiemannHypothesis`

Every theorem in this file takes Mathlib's `RiemannHypothesis` as an explicit
hypothesis. Nothing here proves RH, and this file adds no axiom.

Purpose: an external Lean development (for example the archive announced by
L. Alpöge on 20 November 2026, whose headline theorem is stated as
`riemannHypothesis : RiemannHypothesis` against Mathlib's own definition)
can be connected to the Garden by one application of `gardenOfRH`, once a
toolchain-compatible pinned dependency exists. Until then these remain
conditional implications, and no Garden obligation is marked discharged.

Li positivity is deliberately absent: the Li criterion is still
`LiteratureCertified` here, so `RiemannHypothesis → LiPositive` is not yet a
LeanChecked edge.
-/

namespace RHGarden

/-- The bundle of Garden propositions that follow from RH by already
LeanChecked equivalences and implications. -/
structure GardenConsequencesOfRH : Prop where
  xiTZerosReal : XiTZerosReal
  screwKernelPSD : KernelPSD riemannScrewKernel
  suzukiPsiNonnegative : SuzukiPsiNonnegative
  xiNevanlinna : XiNevanlinna
  shiftedZeroNonnegative : ∀ t : ℝ, 0 ≤ suzukiPsiShifted 0 t
  zeroMemShiftedPositivitySet : (0 : ℝ) ∈ SuzukiShiftedPositivitySet
  suzukiPsiEventuallyBoundedBelow :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → -C ≤ suzukiPsi t
  boundedRecoveryFloor :
    ∃ U : ℝ, Real.sqrt 2 ≤ U ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ b : ℝ, SuzukiRecoveryEndpoint U b → -B ≤ suzukiPsiRoot b
  activeBlockTailFloor :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ,
      ∀ q r : ℕ, N ≤ q → IsActiveMangoldtBlock q r →
        -B ≤ suzukiGlobalDualMargin q

/-- Single adapter point: a term of Mathlib's `RiemannHypothesis` yields every
Garden consequence above. -/
theorem gardenOfRH (hRH : RiemannHypothesis) : GardenConsequencesOfRH :=
  have hT : XiTZerosReal := riemannHypothesis_iff_XiTZerosReal.mp hRH
  have hK : KernelPSD riemannScrewKernel := riemannScrewKernel_psd_of_XiTZerosReal hT
  { xiTZerosReal := hT
    screwKernelPSD := hK
    suzukiPsiNonnegative := suzukiPsi_nonnegative_of_kernelPSD hK
    xiNevanlinna := xiNevanlinna_of_XiTZerosReal hT
    shiftedZeroNonnegative := riemannHypothesis_iff_shifted_zero_nonnegative.mp hRH
    zeroMemShiftedPositivitySet := riemannHypothesis_iff_zero_mem_shiftedPositivitySet.mp hRH
    suzukiPsiEventuallyBoundedBelow :=
      riemannHypothesis_iff_suzukiPsi_eventually_bounded_below.mp hRH
    boundedRecoveryFloor := riemannHypothesis_iff_bounded_recovery_floor.mp hRH
    activeBlockTailFloor := riemannHypothesis_iff_active_block_tail_floor.mp hRH }

/-- Conversely, any one of the Garden's RH-equivalent targets recovers RH.
Recorded for the screw kernel, the case Alpöge-style imports would most
naturally be compared against. -/
theorem riemannHypothesis_of_screwKernelPSD (hK : KernelPSD riemannScrewKernel) :
    RiemannHypothesis :=
  riemannHypothesis_iff_XiTZerosReal.mpr (riemannScrewKernel_psd_implies_XiTZerosReal hK)

end RHGarden

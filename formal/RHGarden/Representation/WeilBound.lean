import RHGarden.Representation.Positivity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
Copyright (c) 2026 Future Technologies Laboratory LLC.

# Weil's lemma: square-root bounds on power sums bound every eigenvalue

`weilBoundLemma` proves `WeilBoundLemma`, which `Positivity.lean` used as an
explicit hypothesis. For a finite multiset of eigenvalues `α` with weight `q`,
if every power sum obeys `‖Σ αⁿ‖ ≤ C √qⁿ` (`n ≥ 1`), then every `‖α‖ ≤ √q`.

For a curve over `𝔽_q` the power sums are the point-count errors
`qⁿ + 1 - #C(𝔽_{qⁿ})`, so this is the step from "point counts over every
extension are within `C √qⁿ` of `qⁿ + 1`" to "every Frobenius eigenvalue has
absolute value at most `√q`".

Proof (generating function). Let `α₀` be an eigenvalue of largest absolute
value `r` and suppose `r > √q`. For `0 < t < 1` put `z = t / α₀`. Then

  `G(t) = Σₙ p_{n+1} z^{n+1} = Σ_β βz / (1 - βz)`,

and the power-sum bound gives `‖G(t)‖ ≤ M` with `M` independent of `t`,
because `√q ‖z‖ ≤ √q / r < 1`. So `(1 - t) G(t) → 0` as `t → 1⁻`. But each
`β = α₀` contributes `(1 - t) · t / (1 - t) = t → 1`, and each other `β`
contributes a term tending to `0`, so `(1 - t) G(t) → #{β = α₀} ≥ 1`.

No axiom beyond Lean's standard three is used.
-/

noncomputable section

open Filter Topology

namespace RHGarden.Representation

/-- Termwise `HasSum` over a finite multiset of indices. -/
theorem hasSum_multiset_map_sum {s : Multiset ℂ} {f : ℂ → ℕ → ℂ} {g : ℂ → ℂ}
    (h : ∀ β ∈ s, HasSum (f β) (g β)) :
    HasSum (fun n => (s.map (fun β => f β n)).sum) (s.map g).sum := by
  revert h
  refine Multiset.induction_on s ?_ ?_
  · intro _
    simp only [Multiset.map_zero, Multiset.sum_zero]
    exact hasSum_zero
  · intro a s ih h
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (by simp)).add (ih fun β hβ => h β (by simp [hβ]))

/-- `Σₙ w^{n+1} = w / (1 - w)` for `‖w‖ < 1`. -/
theorem hasSum_pow_succ {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => w ^ (n + 1)) (w * (1 - w)⁻¹) := by
  have h := (hasSum_geometric_of_norm_lt_one hw).mul_left w
  convert h using 1
  funext n
  ring

/-- **Weil's lemma on power sums.** -/
theorem weilBoundLemma : WeilBoundLemma := by
  intro L C hP α hα
  by_contra hlt
  push_neg at hlt
  -- An eigenvalue of largest absolute value.
  obtain ⟨α₀, hα₀mem, hmax⟩ : ∃ α₀ ∈ L.roots, ∀ β ∈ L.roots, ‖β‖ ≤ ‖α₀‖ := by
    obtain ⟨α₀, h₀, hmax⟩ :=
      L.roots.toFinset.exists_max_image (fun β => ‖β‖) ⟨α, Multiset.mem_toFinset.2 hα⟩
    exact ⟨α₀, Multiset.mem_toFinset.1 h₀, fun β hβ => hmax β (Multiset.mem_toFinset.2 hβ)⟩
  have hsqrt_pos : 0 < Real.sqrt L.q := Real.sqrt_pos.2 L.q_pos
  have hρr : Real.sqrt L.q < ‖α₀‖ := lt_of_lt_of_le hlt (hmax α hα)
  have hr_pos : 0 < ‖α₀‖ := lt_trans hsqrt_pos hρr
  have hα₀ : α₀ ≠ 0 := norm_pos_iff.1 hr_pos
  have hr0 : ‖α₀‖ ≠ 0 := hr_pos.ne'
  have hx1 : Real.sqrt L.q / ‖α₀‖ < 1 := (div_lt_one hr_pos).2 hρr
  have hx0 : 0 ≤ Real.sqrt L.q / ‖α₀‖ := by positivity
  -- The uniform bound `M` for the generating function.
  have hgeom : HasSum (fun n : ℕ => |C| * (Real.sqrt L.q / ‖α₀‖) ^ (n + 1))
      (|C| * ((Real.sqrt L.q / ‖α₀‖) * (1 - Real.sqrt L.q / ‖α₀‖)⁻¹)) := by
    have h := ((hasSum_geometric_of_lt_one hx0 hx1).mul_left
      (Real.sqrt L.q / ‖α₀‖)).mul_left |C|
    convert h using 1
    funext n
    ring
  set M : ℝ := |C| * ((Real.sqrt L.q / ‖α₀‖) * (1 - Real.sqrt L.q / ‖α₀‖)⁻¹) with hM
  -- The terms of `(1 - t) G(t)`, one for each eigenvalue.
  let φ : ℂ → ℝ → ℂ := fun β t =>
    (1 - (t : ℂ)) * ((β * ((t : ℂ) / α₀)) * (1 - β * ((t : ℂ) / α₀))⁻¹)
  let H : ℝ → ℂ := fun t => (L.roots.map (fun β => φ β t)).sum
  have hF : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t ∧ t < 1 := by
    have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 :=
      eventually_nhdsWithin_of_forall (fun t ht => ht)
    have h0 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact h0.and h1
  -- Step 1: `‖H t‖ ≤ (1 - t) M`, so `H → 0`.
  have hbound : ∀ t : ℝ, 0 < t → t < 1 → ‖H t‖ ≤ (1 - t) * M := by
    intro t ht0 ht1
    have hz : ‖(t : ℂ) / α₀‖ = t / ‖α₀‖ := by
      rw [norm_div, Complex.norm_of_nonneg ht0.le]
    have htz : 0 ≤ t / ‖α₀‖ := div_nonneg ht0.le (norm_nonneg _)
    have hsmall : ∀ β ∈ L.roots, ‖β * ((t : ℂ) / α₀)‖ < 1 := by
      intro β hβ
      rw [norm_mul, hz]
      calc ‖β‖ * (t / ‖α₀‖) ≤ ‖α₀‖ * (t / ‖α₀‖) :=
            mul_le_mul_of_nonneg_right (hmax β hβ) htz
        _ = t := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hr0]
        _ < 1 := ht1
    have hsum := hasSum_multiset_map_sum (s := L.roots)
      (f := fun β n => (β * ((t : ℂ) / α₀)) ^ (n + 1))
      (g := fun β => (β * ((t : ℂ) / α₀)) * (1 - β * ((t : ℂ) / α₀))⁻¹)
      (fun β hβ => hasSum_pow_succ (hsmall β hβ))
    have hterm : ∀ n : ℕ,
        (L.roots.map (fun β => (β * ((t : ℂ) / α₀)) ^ (n + 1))).sum =
          (L.roots.map (fun β => β ^ (n + 1))).sum * ((t : ℂ) / α₀) ^ (n + 1) := by
      intro n
      rw [← Multiset.sum_map_mul_right]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun β _ => ?_)
      simp only [mul_pow]
    simp only [hterm] at hsum
    have hnorm : ‖(L.roots.map
        (fun β => (β * ((t : ℂ) / α₀)) * (1 - β * ((t : ℂ) / α₀))⁻¹)).sum‖ ≤ M := by
      refine hsum.norm_le_of_bounded hgeom ?_
      intro n
      rw [norm_mul, norm_pow, hz]
      have hpn := hP (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
      calc ‖(L.roots.map (fun β => β ^ (n + 1))).sum‖ * (t / ‖α₀‖) ^ (n + 1)
          ≤ (C * Real.sqrt L.q ^ (n + 1)) * (t / ‖α₀‖) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hpn (pow_nonneg htz _)
        _ ≤ (|C| * Real.sqrt L.q ^ (n + 1)) * (t / ‖α₀‖) ^ (n + 1) := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg htz _)
            exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ = |C| * (Real.sqrt L.q * (t / ‖α₀‖)) ^ (n + 1) := by
            rw [mul_pow]; ring
        _ ≤ |C| * (Real.sqrt L.q / ‖α₀‖) ^ (n + 1) := by
            have hle : Real.sqrt L.q * (t / ‖α₀‖) ≤ Real.sqrt L.q / ‖α₀‖ := by
              calc Real.sqrt L.q * (t / ‖α₀‖) = (Real.sqrt L.q / ‖α₀‖) * t := by ring
                _ ≤ (Real.sqrt L.q / ‖α₀‖) * 1 :=
                    mul_le_mul_of_nonneg_left ht1.le hx0
                _ = Real.sqrt L.q / ‖α₀‖ := mul_one _
            have h0 : 0 ≤ Real.sqrt L.q * (t / ‖α₀‖) := mul_nonneg (Real.sqrt_nonneg _) htz
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle (n + 1)) (abs_nonneg C)
    have hH : H t = (1 - (t : ℂ)) * (L.roots.map
        (fun β => (β * ((t : ℂ) / α₀)) * (1 - β * ((t : ℂ) / α₀))⁻¹)).sum := by
      simp only [H, φ]
      exact Multiset.sum_map_mul_left
    rw [hH, norm_mul]
    have h1t : ‖(1 : ℂ) - (t : ℂ)‖ = 1 - t := by
      have : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]
      rw [this, Complex.norm_of_nonneg (sub_pos.2 ht1).le]
    rw [h1t]
    exact mul_le_mul_of_nonneg_left hnorm (sub_pos.2 ht1).le
  have hlim0 : Tendsto H (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have ha : Tendsto (fun t : ℝ => (1 - t) * M) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => (1 - t) * M) (𝓝 (1 : ℝ)) (𝓝 ((1 - 1) * M)) :=
        (tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds
      simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    refine squeeze_zero_norm' ?_ ha
    filter_upwards [hF] with t ht
    exact hbound t ht.1 ht.2
  -- Step 2: `H → #{β = α₀}`.
  have hT : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa using h
  have hlimk : Tendsto H (𝓝[<] (1 : ℝ))
      (𝓝 (L.roots.map (fun β => (((if β = α₀ then 1 else 0 : ℕ)) : ℂ))).sum) := by
    show Tendsto (fun t => (L.roots.map (fun β => φ β t)).sum) _ _
    apply tendsto_multiset_sum
    intro β _
    show Tendsto (φ β) (𝓝[<] (1 : ℝ)) (𝓝 (((if β = α₀ then 1 else 0 : ℕ)) : ℂ))
    by_cases hβ : β = α₀
    · rw [if_pos hβ, Nat.cast_one]
      refine hT.congr' ?_
      filter_upwards [hF] with t ht
      have hne : (1 : ℂ) - (t : ℂ) ≠ 0 := by
        have : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by
          rw [Complex.ofReal_sub, Complex.ofReal_one]
        rw [this]
        exact Complex.ofReal_ne_zero.2 (sub_pos.2 ht.2).ne'
      have h1 : α₀ * ((t : ℂ) / α₀) = t := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hα₀]
      show (t : ℂ) = (1 - (t : ℂ)) * ((β * ((t : ℂ) / α₀)) * (1 - β * ((t : ℂ) / α₀))⁻¹)
      rw [hβ, h1, mul_left_comm, mul_inv_cancel₀ hne, mul_one]
    · rw [if_neg hβ, Nat.cast_zero]
      have hc1 : Tendsto (fun _ : ℝ => (1 : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 1) := tendsto_const_nhds
      have hcβ : Tendsto (fun _ : ℝ => β) (𝓝[<] (1 : ℝ)) (𝓝 β) := tendsto_const_nhds
      have hden : (1 : ℂ) - β * (1 / α₀) ≠ 0 := by
        rw [mul_one_div]
        exact sub_ne_zero.2 (fun h => hβ ((div_eq_one_iff_eq hα₀).1 h.symm))
      have hz : Tendsto (fun t : ℝ => β * ((t : ℂ) / α₀)) (𝓝[<] (1 : ℝ))
          (𝓝 (β * (1 / α₀))) :=
        hcβ.mul (hT.div_const α₀)
      have h := (hc1.sub hT).mul (hz.mul ((hc1.sub hz).inv₀ hden))
      rw [sub_self, zero_mul] at h
      exact h
  have hk := tendsto_nhds_unique hlimk hlim0
  -- The limit is a positive count, not `0`.
  have hpos : 1 ≤ (L.roots.map (fun β => (if β = α₀ then 1 else 0 : ℕ))).sum :=
    Multiset.le_sum_of_mem (Multiset.mem_map.2 ⟨α₀, hα₀mem, by simp⟩)
  have hcast : (L.roots.map (fun β => (((if β = α₀ then 1 else 0 : ℕ)) : ℂ))).sum =
      (((L.roots.map (fun β => (if β = α₀ then 1 else 0 : ℕ))).sum : ℕ) : ℂ) := by
    rw [Nat.cast_multiset_sum, Multiset.map_map] <;> rfl
  rw [hcast] at hk
  have : ((L.roots.map (fun β => (if β = α₀ then 1 else 0 : ℕ))).sum : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (by omega)
  exact this hk

/-- The finite-field pattern, now unconditional: functional equation plus
square-root point-count bounds over all extensions give the critical line. -/
theorem onCriticalLine_of_symmetric_of_powerSumBound' (L : LData) (C : ℝ)
    (hS : L.Symmetric) (hne : L.NonzeroRoots) (hP : L.PowerSumBound C) :
    L.OnCriticalLine :=
  onCriticalLine_of_symmetric_of_powerSumBound weilBoundLemma L C hS hne hP

end RHGarden.Representation

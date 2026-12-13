module

public import Mbl.Heisenberg.Locality.Moment
public import Mbl.Heisenberg.Polarization
public import Mbl.Heisenberg.Pairs

/-!
# Disorder-averaged polarization

The matrix 1 + Z₀ is a positive density relative to the normalized
trace. Its response equals the two-site correlation and has total
polarization one, even for an individual sample on the line.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime MeasureTheory Filter
open scoped Topology ENNReal Matrix.Norms.L2Operator

open scoped ComplexOrder

variable (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (r : ℤ) (t : ℝ)

lemma normalized_one (Λ : Finset ℤ) : normalizedTrace (1 : Op Λ) = 1 := by
  rw [normalizedTrace,trace_one,Complex.natCast_re,div_self]
  positivity

theorem polarized_density :
    (1 + Z Λ 0).PosSemidef ∧ normalizedTrace (1 + Z Λ 0) = 1 := by
  constructor
  · by_cases h : 0 ∈ Λ
    · rw [Z,dite_eq_left h,Ising.siteZ,realDiag,← Matrix.diagonal_one,Matrix.diagonal_add,
        Matrix.posSemidef_diagonal_iff]
      intro s
      unfold Ising.spin
      split <;> simp
      exact add_nonneg zero_le_one zero_le_one
    · rw [Z,dite_eq_right h,add_zero]
      exact Matrix.PosSemidef.one
  · have he (A B : Op Λ) : normalizedTrace (A + B) = normalizedTrace A + normalizedTrace B := by
      rw [normalizedTrace,trace_add,Complex.add_re,add_div]
      rfl
    rw [he,normalizedTrace_Z,normalized_one,add_zero]

theorem polarized_response :
    normalizedTrace ((1 + Z Λ 0) * orbit (H Λ W ω) (Z Λ r) t) = finiteCorr Λ W ω 0 r t := by
  have hU := propagator_unitary (H_selfAdjoint Λ W ω) t
  rw [add_mul,one_mul,normalizedTrace,trace_add,Complex.add_re,add_div]
  have he : normalizedTrace (orbit (H Λ W ω) (Z Λ r) t) = 0 := by
    rw [normalizedTrace,orbit,mixedOrbit,trace_mul_cycle,(Unitary.mem_iff.mp hU).1,one_mul]
    exact normalizedTrace_Z Λ r
  exact (congrArg (· + finiteCorr Λ W ω 0 r t) he).trans (zero_add _)

/-- The complex trace in the two-site formula is real. -/
theorem finiteCorr_trace (i : ℤ) :
    (finiteCorr Λ W ω i r t : ℂ) =
      trace (Z Λ i * orbit (H Λ W ω) (Z Λ r) t) / (Fintype.card (Config Λ) : ℂ) := by
  rw [finiteCorr,normalizedTrace,Complex.ofReal_div,Complex.ofReal_natCast]
  congr 1
  have ho : IsSelfAdjoint (orbit (H Λ W ω) (Z Λ r) t) :=
    (Z_selfAdjoint Λ r).conjugate _
  rw [← Complex.conj_eq_iff_re,starRingEnd_apply,← trace_conjTranspose,
    ← star_eq_conjTranspose,star_mul,(Z_selfAdjoint _ _).star_eq,ho.star_eq,trace_mul_comm]

theorem spinProfile_limit :
    Tendsto (fun Γ => ∫ η, normalizedTrace ((1 + Z Γ 0) * orbit (H Γ W η) (Z Γ r) t)
        ∂disorder) atTop (𝓝 (spinProfile W r t)) := by
  simp_rw [polarized_response]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun Γ => (integrable_finiteCorr Γ W 0 r t).aestronglyMeasurable)
    (Eventually.of_forall fun Γ => Eventually.of_forall fun η => by
      rw [Real.norm_eq_abs]; exact finiteCorr_le_one Γ W η _ _ _)
    (integrable_const _) (Eventually.of_forall fun η => finiteCorr_tendsto W η 0 r t)

private lemma total_response (n : ℕ) :
    ∑' j : ℤ, finiteCorr (box n) W ω 0 j t = 1 := by
  have h : (0:ℤ) ∈ box n := by simp [box]
  rw [tsum_eq_sum (s := box n)]
  · have he : ∑ j ∈ box n, orbit (H (box n) W ω) (Z (box n) j) t =
        ∑ j ∈ box n, Z (box n) j := by
      have hc : Commute (H (box n) W ω) (∑ j ∈ box n, Z (box n) j) :=
        total_Z_commute W ω (-(n:ℤ)) n
      have he := orbit_eq_of_commute (H_selfAdjoint _ _ _) hc t
      simp only [orbit,mixedOrbit,Finset.mul_sum,Finset.sum_mul] at he ⊢
      exact he
    have hd (F : ℤ → Op (box n)) :
        ∑ j ∈ box n, normalizedTrace (Z (box n) 0 * F j) =
          normalizedTrace (Z (box n) 0 * ∑ j ∈ box n, F j) := by
      simp only [normalizedTrace,Finset.mul_sum,trace_sum,Complex.re_sum,Finset.sum_div]
    rw [show (fun j => finiteCorr (box n) W ω 0 j t) =
      (fun j => normalizedTrace (Z (box n) 0 * orbit (H (box n) W ω) (Z (box n) j) t))
      from rfl,hd,he,← hd,sum_eq_single_of_mem 0 h]
    · rw [Z_sq h,normalized_one]
    · intro j _ hj
      exact normalizedTrace_Z_mul (Z_supported _ _) (by simpa using Ne.symm hj)
  · intro j hj
    simp [finiteCorr,Z,hj,normalizedTrace,orbit,mixedOrbit]

private lemma summable_envelope :
    Summable (fun j : ℤ => 4 * Real.exp (8*|t|) * (1/2:ℝ)^j.natAbs) := by
  have h := (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (4 * Real.exp (8*|t|))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.natAbs_natCast,Int.natAbs_neg] using h

theorem lineCorr_sum : HasSum (fun j => lineCorr W ω 0 j t) 1 := by
  have hd (j : ℤ) : ‖lineCorr W ω 0 j t‖ ≤ 4 * Real.exp (8*|t|) * (1/2:ℝ)^j.natAbs := by
    simpa only [Real.norm_eq_abs,zero_sub,Int.natAbs_neg] using lineCorr_decay W ω 0 j t
  have he : Tendsto (fun n => ∑' j : ℤ, finiteCorr (box n) W ω 0 j t) atTop
      (𝓝 (∑' j, lineCorr W ω 0 j t)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_envelope t)
      (fun j => (finiteCorr_tendsto W ω 0 j t).comp box_tendsto)
      (Eventually.of_forall fun n j => ?_)
    simpa only [Real.norm_eq_abs,zero_sub,Int.natAbs_neg] using finiteCorr_decay (box n) W ω 0 j t
  have hs := (summable_envelope t).of_norm_bounded hd
  rw [← tendsto_nhds_unique he
    (tendsto_const_nhds.congr (fun n => (total_response W ω t n).symm))]
  exact hs.hasSum

theorem spinProfile_sum : HasSum (fun j => spinProfile W j t) 1 := by
  have hs : Summable (fun j => spinProfile W j t) := by
    refine (summable_envelope t).of_norm_bounded fun j => ?_
    rw [Real.norm_eq_abs]
    exact spinProfile_decay W j t
  have hd : Summable (fun j => ∫ η, ‖lineCorr W η 0 j t‖ ∂disorder) := by
    refine (summable_envelope t).of_norm_bounded fun j => ?_
    rw [Real.norm_eq_abs]
    refine abs_integral_bound fun η => ?_
    simpa only [Real.norm_eq_abs,abs_abs,zero_sub,Int.natAbs_neg] using lineCorr_decay W η 0 j t
  have he : ∑' j, spinProfile W j t = 1 := by
    rw [show (fun j => spinProfile W j t) =
      (fun j => ∫ η, lineCorr W η 0 j t ∂disorder) from rfl,
      integral_tsum_of_summable_integral_norm (fun j => integrable_lineCorr W 0 j t) hd]
    simp_rw [fun η => (lineCorr_sum W η t).tsum_eq]
    simp
  exact he ▸ hs.hasSum

end Mbl.Heisenberg

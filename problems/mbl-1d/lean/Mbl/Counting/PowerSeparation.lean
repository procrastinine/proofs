module

public import Mbl.Counting.PowerComparison
public import Mbl.LateTime.Disjoint

/-!
# Separation of the central observable and the remote phase

A finite product trace factors across disjoint sets of sites. Even if
a current extends throughout the box, its contributions to the two cuts
still separate whenever each current density misses at least one cut.
Bounds on replacing the observables by local approximations use operator
norm and are independent of the dimension.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open Mbl.Memory.Ising Mbl.Memory.ProductSystem

section Product

variable {I : Type*} {σ : I → Type*} [DecidableEq I] [Fintype I]
    [∀ i, DecidableEq (σ i)] [∀ i, Fintype (σ i)] [Nonempty (Config σ)]
    {S T R : Finset I} {D J Z : Op σ}

/-- Factorization without a reality assumption on the trace. -/
theorem factor (hD : OnSites S D) (hZ : OnSites T Z) (hst : Disjoint S T) :
    tau (D*Z) = tau D * tau Z := by
  have e := hD.trace_mul hZ hst
  have hc : (Fintype.card (Config σ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr (by assumption)).ne'
  unfold tau
  field_simp
  linear_combination e

private lemma one_term (hD : OnSites S D) (hZ : OnSites T Z) (hJ : OnSites R J)
    (hst : Disjoint S T) (hm : Disjoint S R ∨ Disjoint R T) :
    tau (D*J*Z) - tau D * tau (J*Z) - tau (D*J) * tau Z =
      -(tau D * tau J * tau Z) := by
  rcases hm with h | h
  · have hjz : OnSites (R ∪ T) (J*Z) :=
      (hJ.mono subset_union_left).mul (hZ.mono subset_union_right)
    rw [mul_assoc,factor hD hjz (disjoint_union_right.mpr ⟨h,hst⟩),factor hD hJ h]
    ring
  · have hdj : OnSites (S ∪ R) (D*J) :=
      (hD.mono subset_union_left).mul (hJ.mono subset_union_right)
    rw [factor hdj hZ (disjoint_union_left.mpr ⟨hst,h⟩),factor hJ hZ h]
    ring

/-- Exact splitting for an extensive current. Only the full current is
required to have trace zero. Its individual terms need not be centered. -/
theorem split_exact {ι : Type*} (s : Finset ι) {j : ι → Op σ} {W : ι → Finset I}
    (hD : OnSites S D) (hZ : OnSites T Z) (hst : Disjoint S T)
    (hj : ∀ i ∈ s, OnSites (W i) (j i))
    (hm : ∀ i ∈ s, Disjoint S (W i) ∨ Disjoint (W i) T)
    (ht : tau (∑ i ∈ s, j i) = 0) :
    tau (D*(∑ i ∈ s, j i)*Z) - tau D * tau ((∑ i ∈ s, j i)*Z) -
      tau (D*(∑ i ∈ s, j i)) * tau Z = 0 := by
  have he := sum_congr (s₁ := s) rfl fun i hi => one_term hD hZ (hj i hi) hst (hm i hi)
  have hs (f : ι → Op σ) : tau (∑ i ∈ s, f i) = ∑ i ∈ s, tau (f i) := by
    rw [tau,trace_sum,Finset.sum_div]
    rfl
  rw [sum_sub_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
    Finset.sum_neg_distrib,← Finset.sum_mul,← Finset.mul_sum,← hs j,ht,mul_zero,zero_mul,neg_zero] at he
  simpa only [Matrix.mul_sum,Matrix.sum_mul,hs] using he

end Product

section Norm

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]

lemma norm_tau (D : Matrix K K ℂ) : ‖tau D‖ ≤ ‖D‖ := by
  have h := trace_cs (1 : Matrix K K ℂ) D
  have he : hsSq (1 : Matrix K K ℂ) = 1 := by
    rw [hsSq,star_one,one_mul,trace_one,Complex.natCast_re,div_self (by positivity)]
  rw [one_mul,he,Real.sqrt_one,one_mul] at h
  exact h.trans ((Real.sqrt_le_sqrt (hsSq_le_sq_opNorm D)).trans_eq (Real.sqrt_sq (norm_nonneg _)))

lemma norm_pair (D Z : Matrix K K ℂ) : ‖tau (D*Z)‖ ≤ ‖D‖ * ‖Z‖ :=
  (norm_tau _).trans (norm_mul_le _ _)

lemma split_norm (D J Z : Matrix K K ℂ) :
    splitError D J Z ≤ 3 * ‖J‖ * (‖D‖ * ‖Z‖) := by
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_pair _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul (norm_tau _) (norm_pair _ _)
      (norm_nonneg _) (norm_nonneg _)))))
    ((norm_mul_le _ _).trans (mul_le_mul (norm_pair _ _) (norm_tau _)
      (norm_nonneg _) (by positivity))) |>.trans_eq ?_)
  ring

/-- Each replacement costs its operator error times the norms of the
other two factors. The error in the current is not needed. -/
theorem split_approx (D D₀ J Z Z₀ : Matrix K K ℂ)
    (he : tau (D₀*J*Z₀) - tau D₀ * tau (J*Z₀) - tau (D₀*J) * tau Z₀ = 0) :
    splitError D J Z ≤ 3 * ‖J‖ * (‖D-D₀‖ * ‖Z‖ + ‖D₀‖ * ‖Z-Z₀‖) := by
  have h : tau (D*J*Z) - tau D * tau (J*Z) - tau (D*J) * tau Z =
      (tau ((D-D₀)*J*Z) - tau (D-D₀) * tau (J*Z) - tau ((D-D₀)*J) * tau Z) +
      (tau (D₀*J*(Z-Z₀)) - tau D₀ * tau (J*(Z-Z₀)) - tau (D₀*J) * tau (Z-Z₀)) := by
    simp only [sub_mul,mul_sub,tau_sub]
    linear_combination he
  rw [splitError,h,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (split_norm _ _ _) (split_norm _ _ _))

end Norm

section Ends

variable {I : Type*} {σ : I → Type*} [DecidableEq I] [Fintype I]
    [∀ i, DecidableEq (σ i)] [∀ i, Fintype (σ i)] [Nonempty (Config σ)]
    {S T : Finset I} {B₀ W₀ U : Op σ}

/-- Pairing a centered observable with a distant observable costs only
the two approximation errors. Centering the approximation is unnecessary. -/
theorem disjoint_error (B W : Op σ) (hw : tau W = 0)
    (hb : OnSites S B₀) (hz : OnSites T W₀) (hst : Disjoint S T) :
    ‖tau (B*W)‖ ≤ ‖B-B₀‖ * ‖W‖ + 2 * ‖B₀‖ * ‖W-W₀‖ := by
  have h : tau (B*W) = tau ((B-B₀)*W) + tau (B₀*(W-W₀)) - tau B₀ * tau (W-W₀) := by
    rw [sub_mul,mul_sub,tau_sub,tau_sub,tau_sub,hw,factor hb hz hst]
    ring
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_pair _ _) (norm_pair _ _)))
    ((norm_mul_le _ _).trans (mul_le_mul (norm_tau _) (norm_tau _)
      (norm_nonneg _) (norm_nonneg _)))).trans_eq ?_
  ring

/-- In the upper estimate, the evolved current difference is centered
because trace is invariant under the evolution. -/
theorem boundary_approx (hu : U ∈ unitary (Op σ)) (E F G J : Op σ)
    (hb : OnSites S B₀) (hz : OnSites T W₀) (hst : Disjoint S T) :
    ‖boundary U E F G J‖ ≤
      ‖E*coords U G*star (coords U F)-B₀‖ * ‖coords U J-J‖ +
      2 * ‖B₀‖ * ‖coords U J-J-W₀‖ :=
  disjoint_error _ _ (by rw [tau_sub,tau_coords hu,sub_self]) hb hz hst

/-- The complete spatial error in the remote-cut comparison. The four
approximations may use different neighborhoods. No dimension or number
of current terms appears outside the norms of the observables. -/
theorem spatial_approx {ι : Type*} (s : Finset ι)
    {j : ι → Op σ} {W : ι → Finset I} {J D₀ Z₀ : Op σ} {R Q : Finset I}
    (hu : U ∈ unitary (Op σ)) (E Y F G : Op σ)
    (hJ : J = ∑ i ∈ s, j i) (ht : tau J = 0)
    (hb : OnSites S B₀) (hz : OnSites T W₀) (hst : Disjoint S T)
    (hD : OnSites R D₀) (hZ : OnSites Q Z₀) (hrq : Disjoint R Q)
    (hj : ∀ i ∈ s, OnSites (W i) (j i))
    (hm : ∀ i ∈ s, Disjoint R (W i) ∨ Disjoint (W i) Q) :
    spatialCost U E Y F G J ≤
      (‖E*coords U G*star (coords U F)-B₀‖ * ‖coords U J-J‖ +
        2 * ‖B₀‖ * ‖coords U J-J-W₀‖) +
      3 * ‖J‖ * (‖F*star F-D₀‖ * ‖remote U E Y‖ + ‖D₀‖ * ‖remote U E Y-Z₀‖) := by
  refine add_le_add (boundary_approx hu E F G J hb hz hst) (split_approx _ _ _ _ _ ?_)
  subst J
  exact split_exact s hD hZ hrq hj hm ht

end Ends

end Mbl.Counting.Power

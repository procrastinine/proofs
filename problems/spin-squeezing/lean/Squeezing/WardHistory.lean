module

public import Squeezing.WardCongruence

@[expose] public section

/-!
# A sufficient history expansion for a reflection bound

For each cut one needs a contraction of the history amplitudes. As its
accuracy increases, it is enough to estimate two derivatives of the
relative error at zero. No common neighborhood in field strength or
uniform estimate on higher derivatives is required.
-/

noncomputable section
namespace Squeezing.Ward
open GuardHilbert TowerIdentity HybridGibbs ChainOperators Filter
open scoped InnerProductSpace Topology

variable {N : ℕ} {H Q B U Z : Op N} {E τ D R : ℝ}
  {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The first two derivative estimates after extracting the evolution
for the field B left over when the cut is erased. U and Z are the fields
of the two reflected configurations. -/
def HistoryApproximation (p : Halves (Space N) F) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (H Q B U Z : Op N) (E τ D R : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (T : ℝ → Op N) (M : ℝ → W →L[ℂ] W),
    (∀ᶠ u : ℝ in 𝓝 0, ‖M u‖ ≤ 1 ∧ Nonempty (p.Kernel (T u)
      (weight (field H U u) E τ) (weight (field H Z u) E τ) (M u))) ∧
    ContDiff ℝ 2 (relativeError H Q B E τ T) ∧ relativeError H Q B E τ T 0 = 0 ∧
    ‖deriv (relativeError H Q B E τ T) 0‖ ≤ D+d ∧
    ‖iteratedDeriv 2 (relativeError H Q B E τ T) 0‖ ≤ R+d

variable [FiniteDimensional ℂ F] [Nontrivial F] {p : Halves (Space N) F}

theorem HistoryApproximation.transfer (h : HistoryApproximation p W H Q B U Z E τ D R)
    (hH : H.toLinearMap.IsSymmetric) (hB : B.toLinearMap.IsSymmetric)
    (hU : U.toLinearMap.IsSymmetric) (hZ : Z.toLinearMap.IsSymmetric)
    (hE : ∀ v, E * ‖v‖^2 ≤ expval H v) (hτ : 0 ≤ τ) :
    Transfer H Q U Z E τ D (R/2 + τ*‖B‖*D) := by
  intro d hd
  let e := d / (2 + τ*‖B‖)
  have he : 0 < e := by unfold e; positivity
  have heq : e * (2 + τ*‖B‖) = d := div_mul_cancel₀ d (by positivity)
  obtain ⟨T,M,hk,hf,hz,hD,hR⟩ := h e he
  obtain ⟨A,ha,hr⟩ := restored_error hH hB hE hτ hf hz hD hR he
  refine ⟨T,A,kernel_norm hH hU hZ hτ hk,?_,?_⟩
  · have hpos : 0 ≤ e * τ * ‖B‖ := by positivity
    linarith only [he,heq,ha,hpos]
  · filter_upwards [hr] with u hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith only [he,heq]) (sq_nonneg _))

variable {A I : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [Fintype I]
  {δ L C ε : ℝ} {Y : A → Op N} {ψ : Space N}

/-- A family indexed by cuts, with a common derivative estimate. -/
def HistoryFamily (p : I → Halves (Space N) F) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (c : Cuts I A δ) (H : Op N) (Y : A → Op N)
    (E τ D C ε : ℝ) : Prop :=
  ∀ (i : I) (a : A), ‖a‖ = 1 → HistoryApproximation (p i) W H (Y a)
    (Y (a - (c.erase i a + c.correction (c.erase i a)))) (Y (c.left i a)) (Y (c.right i a))
      E τ D (C*‖c.erase i a‖^2 + ε)

/-- The energy cost of restoring the evolution is independent of the
number of terms in the Hamiltonian. -/
theorem HistoryFamily.transfer {p : I → Halves (Space N) F} {c : Cuts I A δ}
    (h : HistoryFamily p W c H Y E τ D C ε) (s : Sources Y ψ L)
    (g : Ground H E ψ) (hτ : 0 ≤ τ) (hD : 0 ≤ D) :
    TransferFamily c H Y E τ D (C/2) (ε/2 + τ*L*(2+δ)*D) := by
  intro i a ha d hd
  let b := a - (c.erase i a + c.correction (c.erase i a))
  have hsize : ‖c.erase i a‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le_one
    rw [← ha, ← c.square a]
    exact Finset.single_le_sum (f := fun j => ‖c.erase j a‖^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hsmall := (c.correction.le_opNorm (c.erase i a)).trans
    (mul_le_mul c.small hsize (norm_nonneg _) ((norm_nonneg _).trans c.small))
  have hnorm : ‖b‖ ≤ 2+δ := by
    refine (norm_sub_le _ _).trans ?_
    rw [ha]
    linarith only [norm_add_le (c.erase i a) (c.correction (c.erase i a)),hsize,hsmall]
  have hB : ‖Y b‖ ≤ L*(2+δ) := (s.bounded b).trans (mul_le_mul_of_nonneg_left hnorm s.nonneg)
  obtain ⟨T,A',hT,hA,hf⟩ := (h i a ha).transfer g.symmetric (s.symmetric b)
    (s.symmetric _) (s.symmetric _) g.minimum hτ d hd
  refine ⟨T,A',hT,hA,?_⟩
  filter_upwards [hf] with u hu
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hτ) hD
  unfold b at h'
  linarith only [h']

end Squeezing.Ward

module

public import Quench.Three.Line.Mode
public import Quench.Three.Spin.TableLimit
public import Quench.Thermal.Envelope

/-!
# An integrable envelope uniform in circumference and harmonic

On the first spatial period the angular average saves one power
of the pointwise singularity. Beyond that period the excited gap
multiplies the estimate at one period by an exponential. This
keeps the same susceptibility scale in both estimates.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular

variable {M : ℕ} [NeZero M] {S : RowSpectrum Colour M}
  {f : Colour → ℝ} {γ ζ : ℝ}

theorem IsolatedVacuum.short (h : IsolatedVacuum S)
    (hg : 1 ≤ growth Colour normalization M) (f : Colour → ℝ) (k : ℤ) (j : ℕ) :
    vacuumMode S f k j ≤ S.mode normalization f j M (harmonic k (1/(M:ℝ))) := by
  rw [← S.squareMode_mul calibrated,mode_outgoing]
  refine le_trans ?_ (le_mul_of_one_le_right (sum_nonneg fun i _ =>
    mul_nonneg (pow_nonneg ((S.line i).square_nonneg _ _) _) (outgoing_nonneg _ _ _ _ _))
    (one_le_pow₀ hg))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (Modular.window S origin))
    fun i _ _ => mul_nonneg (pow_nonneg ((S.line i).square_nonneg _ _) _)
      (outgoing_nonneg _ _ _ _ _))
  refine (sum_congr rfl fun i hi => ?_).le
  rw [h.equal _ hi,one_pow,one_mul]
  rfl

theorem IsolatedVacuum.long (h : IsolatedVacuum S)
    (hz : ∀ i ∈ Modular.window S origin, ∀ b ∈ Modular.window S origin, S.spin f i b = 0)
    (k : ℤ) {j t : ℕ} (ht : t ≤ j) :
    vacuumMode S f k j ≤ exp (-(1/4)*((j-t:ℕ):ℝ)/M) * vacuumMode S f k t := by
  simp only [vacuumMode, Finset.mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun b _ => ?_
  split
  · by_cases hb : b ∈ Modular.window S origin
    · simp [hz i hi b hb]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h₀ := (S.line b).square_nonneg (ringVacuum Colour M) ell
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (TraceBound.power_upper h₀ (h.drop b hb) _) (pow_nonneg h₀ t))
    rw [← pow_add,Nat.sub_add_cancel ht]
  rw [mul_zero]

theorem Reference.mode_short (h : Reference f γ ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] (T : RowSpectrum Colour m),
      T.Orthonormal → ∀ k j, j ≤ m →
      vacuumMode T f k j / ceiling f γ m ≤ C * ((m:ℝ)/(j+1:ℕ))^(ζ+γ-1) := by
  obtain ⟨U,hU,hp⟩ := ceiling_point h.record_exp h.decay_exp h.subcritical
  have hu : 1 < ζ+γ := by linarith [h.record_exp,h.decay_exp,pi_pos]
  have hcost := powerSumCost_pos hu
  let B := U * exp (4*2) * exp (4*2/1)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B * powerSumCost (ζ+γ),by positivity,?_⟩
  filter_upwards [square_gap,growth_ge] with m hm hg
  intro _ T ho k j hj
  have hm' := NeZero.pos m
  have hA := ceiling_pos h.centred h.unit γ hm'
  let : NeZero (j+m) := ⟨by omega⟩
  let i : Fin (j+m) := ⟨j,by omega⟩
  have h₁ : 1*(m:ℝ) ≤ (↑(min m (j+m)):ℝ) := by
    rw [one_mul,min_eq_left (by omega)]
  have h₂ : (↑(max m (j+m)):ℝ) ≤ 2*m := by
    rw [max_eq_right (by omega),Nat.cast_add]
    linarith [show (j:ℝ) ≤ m by exact_mod_cast hj]
  have hx := hp f h.centred h.unit m hm' m (j+m) 1 2 one_pos (by norm_num) h₁ h₂ i
  have hy := ho.mode_power calibrated f i _ (harmonic_period k m) (mul_pos hB hA).le
    hu h.subcritical hm' (fun p => (hx p).trans_eq (by unfold B;ring))
  rw [show span i = j by rw [span,show i.val = j by rfl,Nat.add_sub_cancel_left,min_eq_left hj],
    show i.val = j by rfl,Nat.add_sub_cancel_left,div_self (by positivity)] at hy
  rw [div_le_iff₀ hA]
  exact ((hm T).short hg f k j).trans (hy.trans_eq (by ring))

theorem site_abs (M : ℕ) (x : ℝ) :
    |sitePoint M x| = ((site M x).natAbs:ℝ) / M := by
  rw [sitePoint,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)]
  congr 1
  rcases site M x with n|n
  · simp
  · simp
    rw [show -(1:ℝ) + -(n:ℝ) = -((n:ℝ)+1) by ring,abs_neg,abs_of_nonneg (by positivity)]

omit [NeZero M] in
theorem site_upper (hM : 0 < M) (x : ℝ) :
    |x| ≤ ((↑((site M x).natAbs+1:ℕ)):ℝ) / M := by
  have hx := abs_le_sitePoint (show (0:ℝ) < M by positivity) x
  rw [site_abs] at hx
  rw [Nat.cast_add,Nat.cast_one,add_div,one_div]
  exact hx

theorem site_decay {x : ℝ} {j t : ℕ} (ht : t ≤ M) (ht' : t ≤ j)
    (hx : |x| ≤ (↑(j+1:ℕ):ℝ) / M) :
    exp (-(1/4)*((j-t:ℕ):ℝ)/M) ≤ exp (1/2) * exp (-(1/4)*|x|) := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast NeZero.pos M
  have hm' : (0:ℝ) < M := by linarith
  have ht'' : (t:ℝ) ≤ M := by exact_mod_cast ht
  rw [Nat.cast_add,Nat.cast_one,le_div_iff₀ hm'] at hx
  rw [← exp_add,exp_le_exp,div_le_iff₀ hm',Nat.cast_sub ht']
  linarith

theorem site_power {x a : ℝ} {j : ℕ} (ha : 0 ≤ a)
    (hx : |x| ≤ (↑(j+1:ℕ):ℝ) / M) (hx' : x ≠ 0) :
    ((M:ℝ) / (min M j + 1:ℕ))^a ≤ 1 + |x|^(-a) := by
  have hp := NeZero.pos M
  rcases le_total M j with h|h
  · rw [min_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr
      (Nat.cast_le.mpr (by omega))) ha
  rw [min_eq_right h,rpow_neg (abs_nonneg x),← inv_rpow (abs_nonneg x)]
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine rpow_le_rpow (by positivity) ?_ ha
  rw [← one_div,div_le_div_iff₀ (by positivity) (abs_pos.mpr hx'),one_mul,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hx

theorem Reference.mode_envelope (h : Reference f γ ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] (T : RowSpectrum Colour m),
      T.Orthonormal → ∀ (k : ℤ) (x : ℝ), x ≠ 0 →
      vacuumMode T f k (site m x).natAbs / ceiling f γ m ≤
        C * Thermal.axisWeight (2*(ζ+γ-1)) (1/4) x := by
  have hu : 0 ≤ ζ+γ-1 := by linarith [h.record_exp,h.decay_exp,pi_pos]
  obtain ⟨B,hB,hb⟩ := h.mode_short
  refine ⟨exp (1/2) * B,by positivity,?_⟩
  filter_upwards [hb,square_gap,neutral_pair origin origin (.inl rfl) (.inl rfl) f h.centred]
    with m hm h₀ hz
  intro _ T ho k x hx
  let j := (site m x).natAbs
  let t := min m j
  have h₁ : t ≤ m := min_le_left _ _
  have h₂ : t ≤ j := min_le_right _ _
  have h₃ := site_upper (NeZero.pos m) x
  have hA := ceiling_pos h.centred h.unit γ (NeZero.pos m)
  have hy := (div_le_div_of_nonneg_right ((h₀ T).long (hz T) k h₂) hA.le)
  rw [mul_div_assoc] at hy
  refine hy.trans ?_
  have h₄ := (hm T ho k t h₁).trans (mul_le_mul_of_nonneg_left (site_power hu h₃ hx) hB.le)
  refine le_trans (mul_le_mul (site_decay h₁ h₂ h₃) h₄
    (div_nonneg (vacuumMode_nonneg _ _ _ _) hA.le) (by positivity)) ?_
  rw [Thermal.axisWeight,show -(2*(ζ+γ-1))/2 = -(ζ+γ-1) by ring]
  exact le_of_eq (by ring)

end Quench.Potts.Three.Magnetic

module

public import Mbl.LateTime.Flip
public import Mbl.Memory.Chain

/-!
# Volume-independent constants for longitudinal spins

A local field and the total absolute bond strength incident to a
site bound half its flip cost. Ordered bond tables allow either
orientation of an edge, with each physical coupling entered once.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory Memory.Ising Memory.Ising.Chain

variable {I : Type*} [DecidableEq I] [Fintype I]
    {D : Bits I → ℝ} {V : I → ℝ} {i j : I} {L K g γ : ℝ}
    {U : Matrix (Bits I) (Bits I) ℂ} {E : Bits I → ℝ}

omit [Fintype I] in
lemma FlipBound.nonneg (h : FlipBound D i L) : 0 ≤ L := by
  have hh := (abs_nonneg _).trans (h (fun _ => false))
  linarith

omit [Fintype I] in
lemma FlipBound.mono (h : FlipBound D i L) (hl : L ≤ K) : FlipBound D i K :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_left hl (by norm_num))

theorem FlipBound.energy (h : FlipBound D i L) (f : I → ℝ) :
    FlipBound (Ising.energy D f) i (|f i| + L) := by
  intro x
  have he (y : Bits I) : Ising.energy D f y = D y + ∑ k, spin k y * f k := rfl
  rw [he, he, add_sub_add_comm, ← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _)]
  · rw [spin_flip]
    refine (abs_add_le _ _).trans ?_
    rw [show -spin i x * f i - spin i x * f i = -2 * (spin i x * f i) by ring,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2), abs_mul, abs_spin, one_mul]
    linarith only [h x]
  · intro k _ hk
    simp [spin,flip_other hk]

/-- Absolute incident coupling strength for a table of ordered bonds. -/
def incident (J : I → I → ℝ) (i : I) := (∑ j, |J i j|) + ∑ j, |J j i|

theorem bonds_flip (J : I → I → ℝ) (i : I) : FlipBound (bonds J) i (incident J i) := by
  intro x
  have ht (k l : I) : |J k l * spin k (flip i x) * spin l (flip i x) -
      J k l * spin k x * spin l x| ≤
      (if i = k then 2*|J k l| else 0) + (if i = l then 2*|J k l| else 0) := by
    have hh (y : Bits I) : |J k l * spin k y * spin l y| = |J k l| := by
      rw [abs_mul, abs_spin, mul_one, abs_mul, abs_spin, mul_one]
    have hu := abs_sub (J k l * spin k (flip i x) * spin l (flip i x))
      (J k l * spin k x * spin l x)
    rw [hh,hh] at hu
    by_cases hk : i = k
    · rw [ite_eq_left hk]
      split <;> linarith [abs_nonneg (J k l)]
    by_cases hl : i = l
    · rw [ite_eq_right hk, ite_eq_left hl]
      linarith
    · simp [spin, flip_other (Ne.symm hk), flip_other (Ne.symm hl), hk, hl]
  rw [bonds, bonds, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun e _ => ht e.1 e.2)).trans_eq ?_)
  rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [incident,sum_ite_irrel,← mul_sum,mul_add]

theorem incident_flip (J : I → I → ℝ) (f : I → ℝ) (i : I) :
    FlipBound (Ising.energy (bonds J) f) i (|f i| + incident J i) :=
  (bonds_flip J i).energy f

theorem ising_bonds_zz {J : I → I → ℝ} {f : I → ℝ}
    (hU : U ∈ unitary (Matrix (Bits I) (Bits I) ℂ))
    (hE : coords U (hamiltonian (Ising.energy (bonds J) f) V) = realDiag E)
    (h : Nonresonant E) (i j : I) :
    ∃ R, HasMean (fun t => hsSq
      (orbit (hamiltonian (Ising.energy (bonds J) f) V) (siteZ i) t * siteZ j -
       siteZ j * orbit (hamiltonian (Ising.energy (bonds J) f) V) (siteZ i) t)) R ∧
      2 * (spinVariance (V i) (|f i| + incident J i) *
        spinVariance (V j) (|f j| + incident J j)) ≤ R :=
  ising_zz hU hE h (incident_flip J f i) (incident_flip J f j)

lemma spinVariance_lower {v : ℝ} (hg : 0 < g) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hv : γ*g ≤ |v|) : γ^2 * spinVariance g L ≤ spinVariance v L := by
  rw [spinVariance, spinVariance]
  by_cases hz : v = 0
  · rw [hz, abs_zero] at hv
    have he : γ = 0 := by nlinarith
    rw [he, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  have hh := pow_le_pow_left₀ (mul_nonneg hγ hg.le) hv 2
  rw [sq_abs, mul_pow] at hh
  have h₁ : 0 < g^2 + L^2 := by positivity
  have h₂ : 0 < v^2 + L^2 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ h₁ h₂]
  have ht : γ^2 ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg L),
    mul_le_mul_of_nonneg_right ht (mul_nonneg (sq_nonneg g) (sq_nonneg v))]

/-- A deterministic lower bound of order γ⁴ for all sites whose two
transverse fields are at least γg in modulus. -/
theorem ising_uniform_zz (hU : U ∈ unitary (Matrix (Bits I) (Bits I) ℂ))
    (hE : coords U (hamiltonian D V) = realDiag E) (h : Nonresonant E)
    (hi : FlipBound D i L) (hj : FlipBound D j L)
    (hg : 0 < g) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hvi : γ*g ≤ |V i|) (hvj : γ*g ≤ |V j|) :
    ∃ R, HasMean (fun t => hsSq (orbit (hamiltonian D V) (siteZ i) t * siteZ j -
      siteZ j * orbit (hamiltonian D V) (siteZ i) t)) R ∧
      2 * γ^4 * spinVariance g L ^ 2 ≤ R := by
  obtain ⟨R,hr,hl⟩ := ising_zz hU hE h hi hj
  refine ⟨R,hr,le_trans ?_ hl⟩
  rw [show 2 * γ^4 * spinVariance g L ^ 2 =
      2 * ((γ^2 * spinVariance g L) * (γ^2 * spinVariance g L)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (spinVariance_lower hg hγ hγ' hvi)
    (spinVariance_lower hg hγ hγ' hvj) (mul_nonneg (sq_nonneg _) (spinVariance_nonneg _ _))
    (spinVariance_nonneg _ _)) (by norm_num)

end Mbl.LateTime

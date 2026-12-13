module

public import Squeezing.Ward

@[expose] public section

/-!
# Persistent magnetization in a field of order one over volume squared

Consider an extensive order observable X whose sign can be reversed without
changing the energy. In the zero-field ground space suppose one unit vector
has a second moment of X of order volume squared. An extensive bound on the
double commutator then implies an extensive first moment for every ground
state in a positive field at least the inverse volume squared.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Reversing the order parameter preserves the zero-field energy. -/
def SignSymmetry (H X : V →L[ℂ] V) : Prop :=
  ∀ v : V, ∃ w : V, ‖w‖^2 = ‖v‖^2 ∧ expval H w = expval H v ∧ expval X w = -expval X v

theorem SignSymmetry.reverse {H X : V →L[ℂ] V} (hs : SignSymmetry H X)
    {E h : ℝ} {ψ : V} (g : Ground (field H X h) E ψ) (v : V) :
    E * ‖v‖^2 ≤ expval (field H X (-h)) v := by
  obtain ⟨w, hw, hH, hX⟩ := hs v
  have ht := g.minimum w
  rw [hw, field_form, hH, hX] at ht
  rw [field_form]
  linarith

/-- A trial pair gives a lower bound for every positive or negative field,
without any assumption on odd moments of the zero-field ground vector. -/
theorem field_gain {H X : V →L[ℂ] V} {E₀ E h : ℝ} {v ψ : V}
    (hs : SignSymmetry H X) (hx : X.toLinearMap.IsSymmetric)
    (g₀ : Ground H E₀ v) (g : Ground (field H X h) E ψ) (s : ℝ) :
    2*h*s*‖X v‖^2 ≤ h*expval X ψ * (1 + s^2*‖X v‖^2) +
      s^2 * expval (comm X (comm H X)) v / 2 := by
  have ht := paired_trials g₀ hx (X v) s h (g.minimum _) (hs.reverse g _)
  rw [norm_square] at ht
  have h₀ := g₀.minimum ψ
  rw [g.unit] at h₀
  have hE := g.mean
  rw [field_form] at hE
  have hslope : E₀-E ≤ h * expval X ψ := by linarith
  rw [double_commutator H X v E₀ g₀.symmetric hx g₀.eigen]
  linarith only [ht, mul_le_mul_of_nonneg_right hslope
    (by positivity : 0 ≤ 1 + s^2 * ‖X v‖^2)]

/-- The prefactor can be chosen uniformly once the order parameter and
a bound for the energy of its fluctuations are fixed. -/
def fraction (a b : ℝ) : ℝ := b*a/(1+b^2*a)

theorem fraction_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < fraction a b := by
  unfold fraction
  positivity

theorem magnetization {H X : V →L[ℂ] V} {E₀ E h : ℝ} {v ψ : V}
    (hs : SignSymmetry H X) (hx : X.toLinearMap.IsSymmetric)
    (g₀ : Ground H E₀ v) (g : Ground (field H X h) E ψ)
    {N a b K : ℝ} (hN : 0 < N) (ha : 0 < a) (hb : 0 < b)
    (hscale : 1 ≤ h*N^2) (hsmall : b*K ≤ 2*a)
    (horder : a*N^2 ≤ ‖X v‖^2)
    (hcost : expval (comm X (comm H X)) v ≤ K*N) :
    fraction a b * N ≤ expval X ψ := by
  let A := ‖X v‖^2
  let D := expval (comm X (comm H X)) v
  let M := expval X ψ
  have hp : 0 < h := pos_of_mul_pos_left (by linarith : 0 < h*N^2) (sq_nonneg N)
  have hA : 0 < A := (by positivity : 0 < a*N^2).trans_le horder
  have hpair : 2*h*b*N*A ≤ h*M*(N^2 + b^2*A) + b^2*D/2 := by
    have h := field_gain hs hx g₀ g (b/N)
    field_simp at h
    dsimp only [A, M, D]
    linarith only [h]
  have hcost' : b*D ≤ 2*h*N*A := calc
    _ ≤ b*(K*N) := mul_le_mul_of_nonneg_left hcost hb.le
    _ ≤ 2*a*N := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall hN.le
    _ ≤ (2*a*N) * (h*N^2) := le_mul_of_one_le_right (by positivity) hscale
    _ = 2*h*N * (a*N^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left horder (by positivity)
  have hmain : b*N*A ≤ M*(N^2 + b^2*A) := by
    apply (mul_le_mul_iff_of_pos_left hp).mp
    linarith only [hpair, mul_le_mul_of_nonneg_left hcost' hb.le]
  apply le_trans _ ((div_le_iff₀ (by positivity : 0 < N^2 + b^2*A)).2 hmain)
  rw [fraction, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  change a*N^2 ≤ A at horder
  linarith only [mul_le_mul_of_nonneg_left horder (by positivity : 0 ≤ b*N)]

/-- A single ordered vector suffices. In particular it exists if the
normalized trace of the order observable squared on the ground space
is macroscopic. -/
theorem ordered_component {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : V →L[ℂ] V) (v : ι → V) {A : ℝ}
    (h : A ≤ (∑ i, ‖X (v i)‖^2) / Fintype.card ι) :
    ∃ i, A ≤ ‖X (v i)‖^2 := by
  classical
  by_contra! hn
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have ht := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => hn i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  rw [le_div_iff₀ hp] at h
  linarith

/-- A microscopic hypothesis using only the total interaction norm,
support sizes and commutation away from each support. -/
theorem magnetization_local {ι τ : Type*} [Fintype ι] [Fintype τ]
    (s : ι → V →L[ℂ] V) (A : τ → V →L[ℂ] V) (S : τ → Finset ι)
    {E₀ E h N a b J : ℝ} {v ψ : V} {k : ℕ}
    (hs : ∀ i j, i ≠ j → Commute (s i) (s j)) (hspin : ∀ i, ‖s i‖ ≤ 1/2)
    (hlocal : ∀ i j, j ∉ S i → Commute (s j) (A i))
    (hk : ∀ i, (S i).card ≤ k) (hbudget : ∑ i, ‖A i‖ ≤ J*N)
    (hsign : SignSymmetry (∑ i, A i) (∑ j, s j))
    (hx : (∑ j, s j).toLinearMap.IsSymmetric)
    (g₀ : Ground (∑ i, A i) E₀ v)
    (g : Ground (field (∑ i, A i) (∑ j, s j) h) E ψ)
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (hscale : 1 ≤ h*N^2)
    (hsmall : b*(J*k^2) ≤ 2*a)
    (horder : a*N^2 ≤ ‖(∑ j, s j) v‖^2) :
    fraction a b * N ≤ expval (∑ j, s j) ψ := by
  apply magnetization hsign hx g₀ g hN ha hb hscale hsmall horder
  apply le_trans (le_abs_self _)
  apply le_trans (abs_expval_le _ _ g₀.unit)
  exact TowerEnergy.extensive s A S k J N hs hspin hlocal hk hbudget

end Squeezing.FieldGround

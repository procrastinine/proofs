module

public import Squeezing.TowerIdentity
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-! # Locality bounds the energy cost of a collective-order fluctuation

Let X=∑ᵢ sᵢ be a collective spin coordinate and H=∑ₐ hₐ. For a term
supported on Sₐ, [X,[hₐ,X]] has at most |Sₐ|² contributions and each has
norm ≤ ‖hₐ‖ when ‖sᵢ‖≤1/2. The result only uses commutation off the
support, so a weight-summable long-range pair interaction qualifies, too.
The ring may in particular be a bounded-operator algebra with its operator norm. -/
namespace Squeezing.TowerEnergy
open scoped BigOperators

variable {A : Type*} [NormedRing A]
variable {ι τ : Type*} [Fintype ι] [Fintype τ]

def bracket (a b : A) : A := a*b-b*a

private theorem sum_right {ι : Type*} (a : A) (f : ι → A) (D : Finset ι) :
    bracket a (∑ j ∈ D, f j) = ∑ j ∈ D, bracket a (f j) := by
  simp only [bracket,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

private theorem sum_left {ι : Type*} (f : ι → A) (D : Finset ι) (a : A) :
    bracket (∑ j ∈ D, f j) a = ∑ j ∈ D, bracket (f j) a := by
  simp only [bracket,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

private theorem zero_of_commute {a b : A} (h : Commute a b) : bracket a b = 0 :=
  sub_eq_zero.mpr h.eq

/-- Standard bounded commutator inequality in a normed operator ring. -/
theorem norm_bracket (a b : A) : ‖bracket a b‖ ≤ 2*‖a‖*‖b‖ := by
  calc
    _ ≤ ‖a*b‖+‖b*a‖ := norm_sub_le _ _
    _ ≤ ‖a‖*‖b‖+‖b‖*‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

private theorem halfLeft (a b : A) (h : ‖a‖ ≤ 1/2) : ‖bracket a b‖ ≤ ‖b‖ := by
  have hb := mul_le_mul_of_nonneg_right h (norm_nonneg b)
  linarith [norm_bracket a b]

private theorem halfRight (a b : A) (h : ‖b‖ ≤ 1/2) : ‖bracket a b‖ ≤ ‖a‖ := by
  have ha := mul_le_mul_of_nonneg_left h (norm_nonneg a)
  nlinarith only [ha,norm_bracket a b]

/-- Both sums are truncated to the actual support of the Hamiltonian term. -/
theorem support_identity (s : ι → A) (h : A) (S : Finset ι)
    (hs : ∀ i j, i ≠ j → Commute (s i) (s j))
    (hlocal : ∀ i, i ∉ S → Commute (s i) h) :
    bracket (∑ i, s i) (bracket h (∑ i, s i)) =
      ∑ i ∈ S, ∑ j ∈ S, bracket (s i) (bracket h (s j)) := by
  classical
  let X := ∑ i, s i
  have hX (i : ι) : Commute (s i) X := by
    apply (show (s i)*X = X*(s i) → Commute (s i) X from fun h => h)
    dsimp [X]
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : i=j
    · rw [he]
    · exact (hs i j he).eq
  have inner : bracket h X = ∑ j ∈ S, bracket h (s j) := by
    dsimp only [X]
    rw [sum_right]
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hj
    exact zero_of_commute (hlocal j hj).symm
  have outer : bracket X (bracket h X) = ∑ i ∈ S, bracket (s i) (bracket h X) := by
    change bracket (∑ i, s i) (bracket h X) = _
    rw [sum_left]
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    exact zero_of_commute (((hlocal i hi).mul_right (hX i)).sub_right
      ((hX i).mul_right (hlocal i hi)))
  calc
    _ = ∑ i ∈ S, bracket (s i) (bracket h X) := outer
    _ = _ := by simp_rw [inner,sum_right]

/-- Finite-size bound with the actual interaction strengths and support sizes. -/
theorem weighted_locality (s : ι → A) (h : τ → A) (S : τ → Finset ι)
    (hs : ∀ i j, i ≠ j → Commute (s i) (s j))
    (hspin : ∀ i, ‖s i‖ ≤ 1/2)
    (hlocal : ∀ a i, i ∉ S a → Commute (s i) (h a)) :
    ‖bracket (∑ i, s i) (bracket (∑ a, h a) (∑ i, s i))‖ ≤
      ∑ a, ((S a).card : ℝ)^2*‖h a‖ := by
  have hterm (a : τ) :
      ‖bracket (∑ i, s i) (bracket (h a) (∑ i, s i))‖ ≤
        ((S a).card:ℝ)^2*‖h a‖ := by
    rw [support_identity s (h a) (S a) hs (hlocal a)]
    calc
      _ ≤ ∑ i ∈ S a, ‖∑ j ∈ S a, bracket (s i) (bracket (h a) (s j))‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S a, ∑ _j ∈ S a, ‖h a‖ := by
        apply Finset.sum_le_sum
        intro i _
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j _
        exact (halfLeft _ _ (hspin i)).trans (halfRight _ _ (hspin j))
      _ = _ := by simp [nsmul_eq_mul]; ring
  rw [sum_left h, sum_right]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => hterm a))

/-- For bounded interaction support and bounded interaction norm per site the
double commutator is extensive. No volume-independent spectral gap is required. -/
theorem extensive (s : ι → A) (h : τ → A) (S : τ → Finset ι) (k : ℕ) (J N : ℝ)
    (hs : ∀ i j, i ≠ j → Commute (s i) (s j))
    (hspin : ∀ i, ‖s i‖ ≤ 1/2)
    (hlocal : ∀ a i, i ∉ S a → Commute (s i) (h a))
    (hk : ∀ a, (S a).card ≤ k) (hbudget : ∑ a, ‖h a‖ ≤ J*N) :
    ‖bracket (∑ i, s i) (bracket (∑ a, h a) (∑ i, s i))‖ ≤ J*k^2*N := by
  calc
    _ ≤ _ := weighted_locality s h S hs hspin hlocal
    _ ≤ ∑ a, (k:ℝ)^2*‖h a‖ := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact_mod_cast Nat.pow_le_pow_left (hk a) 2
    _ = (k:ℝ)^2*(∑ a, ‖h a‖) := (Finset.mul_sum ..).symm
    _ ≤ (k:ℝ)^2*(J*N) := mul_le_mul_of_nonneg_left hbudget (sq_nonneg _)
    _ = _ := by ring

/-- Turning a macroscopic order fluctuation into an energy bound on the
specific tower trial state requires just the double-commutator identity. -/
theorem energy_shift {Etrial E D V κ N q : ℝ}
    (hN : 0 < N) (hq : 0 < q) (hV : q*N^2 ≤ V)
    (hf : Etrial-E = D/(4*V)) (hD : |D| ≤ κ*N) :
    |Etrial-E| ≤ κ/(4*q*N) := by
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hD) hN
  rw [hf,abs_div,abs_of_pos (by positivity : 0 < 4*V)]
  apply (div_le_div_iff₀ (by positivity : 0 < 4*V) (by positivity : 0 < 4*q*N)).2
  have h1 := mul_le_mul_of_nonneg_right hD (show 0 ≤ 4*q*N by positivity)
  have h2 := mul_le_mul_of_nonneg_left hV hκ
  nlinarith only [h1,h2]

/-- A single theorem on actual Hilbert-space operators. Every ordered energy
eigenvector satisfying the charge selection rule yields a trial state within
O(1/N) of its energy, for all finite-support, bounded-interaction models below. -/
theorem local_tower_state {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (s : ι → V →L[ℂ] V) (h : τ → V →L[ℂ] V) (S : τ → Finset ι)
    (g : V) (E J c N : ℝ) (k : ℕ)
    (hs : ∀ i j, i ≠ j → Commute (s i) (s j)) (hspin : ∀ i, ‖s i‖ ≤ 1/2)
    (hlocal : ∀ a i, i ∉ S a → Commute (s i) (h a)) (hk : ∀ a, (S a).card ≤ k)
    (hbudget : ∑ a, ‖h a‖ ≤ J*N)
    (hH : (∑ a, h a).toLinearMap.IsSymmetric) (hX : (∑ i, s i).toLinearMap.IsSymmetric)
    (hg : ‖g‖ = 1) (heig : (∑ a, h a) g = (E:ℂ) • g)
    (hzero : inner ℂ g ((∑ i, s i) g) = 0) (hN : 0 < N) (hc : 0 < c)
    (hordered : c*N^2 ≤ ‖(∑ i, s i) g‖^2) :
    |GuardHilbert.expval (∑ a, h a)
      (TowerIdentity.filtered (∑ i, s i) g ‖(∑ i, s i) g‖) - E| ≤ (J*k^2)/(4*c*N) := by
  apply TowerIdentity.ordered_energy_bound _ _ _ _ _ _ _ _ hH hX hg heig hzero rfl hN hc hordered
  exact extensive s h S k J N hs hspin hlocal hk hbudget

end Squeezing.TowerEnergy

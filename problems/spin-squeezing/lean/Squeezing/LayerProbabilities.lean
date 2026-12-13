module

public import Squeezing.LayerShellMass
public import Squeezing.QuarticThermalDistance

@[expose] public section

/-!
# Full and reduced probabilities in a common basis

We sum orthogonal Gibbs weights first over the hidden computational
basis. The remaining weights are diagonal in the same spin basis for
every choice of the charge coupling. The full energy separates into
exchange, the uncoupled dimer mean, and a bounded remainder.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Exchange QuarticThermal.Distance

abbrev Joint (n : ℕ) := Index n × Config (2*n)

variable {n : ℕ}

namespace Form

variable (F : Form)

def level (n : ℕ) (J κ : ℝ) (i : Joint n) :=
  -J*radial i.1/volume n + (F.value (q i.1) (Dimer.ell i.2) + Dimer.energy κ i.2)

def probability (n : ℕ) (J κ α : ℝ) := law (F.level n J κ) α

def mean (n : ℕ) (J κ α : ℝ) :=
  avg (boltzmann (F.level n J κ) α) (F.level n J κ)

def exchangeMean (n : ℕ) (J κ α : ℝ) :=
  radialMean n (α*J) (F.w n κ α)

theorem probability_pos (n : ℕ) (J κ α : ℝ) (i : Joint n) :
    0 < F.probability n J κ α i := law_pos _ _ _

theorem probability_sum (n : ℕ) (J κ α : ℝ) :
    ∑ i, F.probability n J κ α i = 1 := sum_law _ _

theorem split (J κ α : ℝ) (i : Index n) (x : Config (2*n)) :
    boltzmann (F.level n J κ) α (i,x) = Dimer.partition κ α ^ n *
      (exchangeWeight (α*J) i * (Dimer.weight κ α x*F.kernel α (q i) (Dimer.ell x))) := by
  rw [boltzmann,level,exchangeWeight,kernel]
  have he : -α*(-J*radial i/volume n + (F.value (q i) (Dimer.ell x)+Dimer.energy κ x)) =
      (-α*Dimer.energy κ x) + (α*J*radial i/volume n) +
      (-α*F.value (q i) (Dimer.ell x)) := by ring
  simp only [he,Real.exp_add,Dimer.factor]
  ring

theorem partial_partition (J κ α : ℝ) (i : Index n) :
    (∑ x, boltzmann (F.level n J κ) α (i,x)) =
      Dimer.partition κ α ^ n * (exchangeWeight (α*J) i * F.w n κ α (q i)) := by
  simp_rw [split,←Finset.mul_sum]
  rfl

theorem joint_partition (n : ℕ) (J κ α : ℝ) :
    partition (F.level n J κ) α = Dimer.partition κ α ^ n * F.denominator n (α*J) κ α := by
  rw [partition,Fintype.sum_prod_type]
  simp_rw [partial_partition,←Finset.mul_sum]
  rfl

theorem probability_eq (J κ α : ℝ) (i : Index n) (x : Config (2*n)) :
    F.probability n J κ α (i,x) =
      exchangeWeight (α*J) i * (Dimer.weight κ α x*F.kernel α (q i) (Dimer.ell x)) /
        F.denominator n (α*J) κ α := by
  rw [probability,law,split,joint_partition,
    mul_div_mul_left _ _ (pow_ne_zero _ (Dimer.partition_pos _ _).ne')]

theorem marginal (J κ α : ℝ) (i : Index n) :
    (∑ x, F.probability n J κ α (i,x)) = F.measured n (α*J) κ α i := by
  simp_rw [probability,law,←Finset.sum_div,partial_partition,joint_partition]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (Dimer.partition_pos _ _).ne')

theorem sum_measured_test (J κ α : ℝ) (f : Index n → ℝ) :
    (∑ i : Joint n, F.probability n J κ α i * f i.1) =
      ∑ i, F.measured n (α*J) κ α i * f i := by
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.sum_mul,marginal]

theorem test (J κ α : ℝ) (f : Joint n → ℝ) :
    (∑ i, F.probability n J κ α i * f i) =
      (∑ i : Index n, exchangeWeight (α*J) i * Dimer.E κ α
        (fun x => F.kernel α (q i) (Dimer.ell x) * f (i,x))) /
          F.denominator n (α*J) κ α := by
  rw [Fintype.sum_prod_type,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Dimer.E,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by rw [probability_eq]; ring

theorem mean_eq (n : ℕ) (J κ α : ℝ) :
    F.mean n J κ α = ∑ i, F.probability n J κ α i * F.level n J κ i := by
  simp only [mean,avg,probability,law,div_mul_eq_mul_div,←Finset.sum_div,partition]

theorem mean_radial (n : ℕ) (J κ α : ℝ) :
    (∑ i : Joint n, F.probability n J κ α i*casimirDensity i.1) =
      F.exchangeMean n J κ α := by
  rw [F.sum_measured_test J κ α casimirDensity,exchangeMean,radialMean,integral]
  simp only [measured,denominator,id_eq,div_mul_eq_mul_div,←Finset.sum_div]

theorem mean_residual (n : ℕ) (J κ α : ℝ) :
    (∑ i : Joint n, F.probability n J κ α i *
      (F.value (q i.1) (Dimer.ell i.2) + Dimer.energy κ i.2 - (n:ℝ)*Dimer.meanBond κ α)) =
      mass n (α*J) (F.remainder n κ α) / F.denominator n (α*J) κ α := by
  rw [test,mass]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold remainder
  congr 2
  funext x
  rw [mul_comm]

theorem mean_formula (hn : 0 < n) (J κ α : ℝ) :
    F.mean n J κ α =
      -J*volume n*F.exchangeMean n J κ α + (n:ℝ)*Dimer.meanBond κ α +
        mass n (α*J) (F.remainder n κ α) / F.denominator n (α*J) κ α := by
  have h := volume_pos hn
  have hp (i : Joint n) : F.probability n J κ α i * F.level n J κ i =
      -J*volume n*(F.probability n J κ α i*casimirDensity i.1) +
      (n:ℝ)*Dimer.meanBond κ α * F.probability n J κ α i +
      F.probability n J κ α i *
        (F.value (q i.1) (Dimer.ell i.2)+Dimer.energy κ i.2-(n:ℝ)*Dimer.meanBond κ α) := by
    rw [level,casimirDensity]
    field_simp
    ring
  rw [mean_eq]
  simp_rw [hp,Finset.sum_add_distrib,←Finset.mul_sum,probability_sum,mul_one,
    mean_radial,mean_residual]

end Form
end Squeezing.Layer.Thermal

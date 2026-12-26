import Kpz.WeakField.Cumulant

/-!
# A field and a second conserved test on periodic chains

For the lower bound we need convergence uniform in both parameters.
We use the convergence of single-bond expectations with the two
tilts included in the interaction.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

variable {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {K : ℝ}

/-- Local matrices whose sums on the ring give the energy, spin,
conserved test and measured current respectively. -/
structure Experiment (d : ℕ) [NeZero d] where
  h : Two d
  q : Two d
  x : Two d
  j : Two d
  β : ℝ
  energy : hᴴ = h
  spin : qᴴ = q
  test : xᴴ = x
  flux : jᴴ = j
  conserved : ∀ {n : ℕ} [NeZero n] (hn : 4 ≤ n),
    Commute (hamiltonian hn h) (hamiltonian hn q)
  invariant : ∀ {n : ℕ} [NeZero n] (hn : 4 ≤ n),
    Commute (hamiltonian hn h) (hamiltonian hn x)
  compat : ∀ {n : ℕ} [NeZero n] (hn : 4 ≤ n),
    Commute (hamiltonian hn q) (hamiltonian hn x)

namespace Experiment
variable (E : Experiment d)

structure Bounded (K : ℝ) : Prop where
  temp : |E.β| ≤ K
  energy : ‖E.h‖ ≤ K
  spin : ‖E.q‖ ≤ K
  test : ‖E.x‖ ≤ K
  flux : ‖E.j‖ ≤ K

lemma commute (hn : 4 ≤ n) (s : ℝ) :
    Commute (tilt (hamiltonian hn E.h) E.β (hamiltonian hn E.q) s)
      (hamiltonian hn E.x) :=
  ((E.invariant hn).smul_left E.β).add_left ((E.compat hn).smul_left s)

def domain (d : ℕ) [NeZero d] (K : ℝ) : Set (Experiment d × ℝ × ℝ) :=
  {w | w.1.Bounded K ∧ |w.2.1| ≤ 1 ∧ |w.2.2| ≤ 1}

def means (m n : ℕ) (w : Experiment d × ℝ × ℝ) :=
  fieldMean m w.1.h w.1.q w.1.x w.1.j w.1.β n w.2

theorem geometric (d m : ℕ) [NeZero d] [NeZero m] (hK : 0 ≤ K) :
    Geometric (domain d K) (means m) := by
  obtain ⟨C,ρ,hC,hp,hr,he⟩ := uniform_mean d (K*K+K+K) (by positivity)
  let u := fun w : Experiment d × ℝ × ℝ =>
    (bulkValue (openBond (fields_herm w.1.energy w.1.spin w.1.test w.1.β w.2))
      1 (toCfg w.1.j)).re / -(m:ℝ)
  refine Geometric.of_limit (u:=u) (C:=C*K) (by positivity) hp hr ?_
  filter_upwards [eventually_ge_atTop 12] with n hn
  let _ : NeZero n := ⟨by omega⟩
  rintro ⟨E,z⟩ ⟨h,h₁,h₂⟩
  have hb : ‖fields E.h E.q E.x E.β z‖ ≤ K*K+K+K := by
    refine (tilt_norm _ _ (T:=1) (by norm_num : |(1:ℝ)| ≤ 1) h₂).trans ?_
    rw [abs_one,one_mul]
    refine add_le_add ((tilt_norm E.h E.q h.temp h₁).trans ?_) h.test
    rw [abs_of_nonneg hK]
    exact add_le_add (mul_le_mul_of_nonneg_left h.energy hK) h.spin
  have ht := he (fields_herm E.energy E.spin E.test E.β z) hb E.j (by omega : 4 ≤ n) hn 0
  simp only [means,u,fieldMean_local E.j E.β (by omega : 4 ≤ n) z 0,← sub_div,
    abs_div,abs_neg,← Complex.sub_re]
  have hm : 1 ≤ |(m:ℝ)| := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast NeZero.pos m
  rw [mul_right_comm C]
  exact (div_le_self (abs_nonneg _) hm).trans ((Complex.abs_re_le_norm _).trans
    (ht.trans (mul_le_mul_of_nonneg_left h.flux (by positivity))))

end Experiment

end Kpz.WeakField

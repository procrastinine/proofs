module

public import Squeezing.HomogeneousComplete
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Exponential and power law exchange at arbitrary distinct sites

For a distance r, choose the matrix entry r for exponential decay or
log r for inverse powers. The coefficient multiplying the matrix in the
exponent is the only parameter varied, and there is no volume normalization.
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

open GraphEnergy GraphDynamics SpinTraces OAT HybridCasimir

variable {N : ℕ} {s : Set ℝ} {J Jz : ℝ}

theorem analytic_component {P : ℝ → Mat N}
    (ha : ∀ i j, AnalyticOnNhd ℝ (fun x => P x i j) s) (A : Single) :
    AnalyticOnNhd ℝ (fun t => component A (P t)) s := by
  intro t ht
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  have h : AnalyticAt ℝ (fun u => (P u i j:ℂ)) t :=
    (Complex.ofRealCLM.analyticAt _).comp (ha i j t ht)
  exact h.smul analyticAt_const

theorem analytic_bonds {P R : ℝ → Mat N}
    (hp : ∀ i j, AnalyticOnNhd ℝ (fun x => P x i j) s)
    (hr : ∀ i j, AnalyticOnNhd ℝ (fun x => R x i j) s) :
    AnalyticOnNhd ℝ (fun t => bonds (P t) (R t)) s := by
  have h : AnalyticOnNhd ℝ (fun t => V (P t) (P t) (R t)) s :=
    ((analytic_component hp X).add (analytic_component hp Y)).add (analytic_component hr Z)
  have hc : AnalyticOnNhd ℝ (fun _ : ℝ => ((1/2:ℝ):ℂ)) s := analyticOnNhd_const
  exact (hc.smul h).neg

def radial (D : Mat N) (a : ℝ) : Mat N :=
  Matrix.of fun i j => if i = j then 0 else Real.exp (-a * D i j)

/-- The diagonal is set to one only on the curve used for continuation. -/
def filled (D : Mat N) (a : ℝ) := radial D a + (1:Mat N)

theorem analytic_filled (D : Mat N) (J : ℝ) (i j : Fin N) :
    AnalyticOnNhd ℝ (fun t => (J • filled D t) i j) Set.univ := by
  simp only [filled,radial,Matrix.smul_apply,Matrix.add_apply,Matrix.of_apply,smul_eq_mul]
  by_cases h : i = j
  · simp only [ite_eq_left h]
    exact analyticOnNhd_const
  simp only [ite_eq_right h]
  intro t _
  have hh : AnalyticAt ℝ (fun u : ℝ => -u * D i j) t :=
    analyticAt_id.neg.mul analyticAt_const
  exact analyticAt_const.mul (hh.rexp.add analyticAt_const)

theorem filled_zero (D : Mat N) : filled D 0 = allPairs N := by
  ext i j
  by_cases h : i = j <;> simp [filled,radial,allPairs,h]

/-- Each component can use its own array of distances. -/
def exchange (J Jz : ℝ) (P R : Mat N) (a : ℝ) :=
  bonds (J • radial P a) (Jz • radial R a)

theorem exchange_twists (P R : Mat N) (hs : Separates J Jz) :
    ∀ᶠ a in cocountable, Twists (exchange J Jz P R a) := by
  let A := fun a => bonds (J • filled P a) (Jz • filled R a)
  have ha : AnalyticOnNhd ℝ A Set.univ :=
    analytic_bonds (analytic_filled P J) (analytic_filled R Jz)
  have ht : complete N J Jz ∈ closure (A '' Set.univ) := by
    exact subset_closure ⟨0,Set.mem_univ _,by simp only [A,filled_zero,complete]⟩
  have hr (t : ℝ) (_ : t ∈ Set.univ) : AffineImage (exchange J Jz P R t) (A t) := by
    simp only [A,filled,exchange,smul_add]
    exact affine_diagonal _ _ _ _
  filter_upwards [generic_affine isPreconnected_univ ha ht (bonds_physical _ _)
    (complete_twists _ hs) (fun t _ => bonds_physical _ _) hr] with t h
  exact h (Set.mem_univ _)

theorem exchange_late {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (P R : ∀ k, Mat (n k+2)) (hs : Separates J Jz) :
    ∀ᶠ a in cocountable, LateGain (fun k => exchange J Jz (P k) (R k) a) := by
  have ht : ∀ᶠ a in cocountable, ∀ k, Twists (exchange J Jz (P k) (R k) a) :=
    generic_forall fun k => exchange_twists _ _ hs
  filter_upwards [ht] with a h
  exact optimum hn h

end Squeezing.Homogeneous

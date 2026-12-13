module

public import Squeezing.HomogeneousPower

@[expose] public section

/-!
# Changing a fixed magnet by one family of summable bonds
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

open GraphEnergy GraphDynamics GraphEnergy.Torus

variable {N : ℕ} {J Jz : ℝ} {H K : Op N}

theorem SpinHamiltonian.plus (h : SpinHamiltonian H) (k : SpinHamiltonian K) :
    SpinHamiltonian (H+K) :=
  ⟨h.1.add k.1,h.2.add_left k.2⟩

theorem SpinHamiltonian.scale (h : SpinHamiltonian H) (r : ℝ) :
    SpinHamiltonian ((r:ℂ) • H) := by
  refine ⟨?_,HybridQuench.commute_scalar h.2 _⟩
  intro v w
  change ⟪(r:ℂ) • H v,w⟫_ℂ = ⟪v,(r:ℂ) • H w⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  exact congrArg _ (h.1 v w)

def background (K : Op N) (J Jz : ℝ) (s : ℝ) (P : Mat N) :=
  (s:ℂ) • K + bonds (J • P) (Jz • P)

theorem background_physical (h : SpinHamiltonian K) (J Jz s : ℝ) (P : Mat N) :
    SpinHamiltonian (background K J Jz s P) :=
  (h.scale _).plus (bonds_physical _ _)

theorem background_analytic {P : ℝ → Mat N} {s : ℝ → ℝ} {U : Set ℝ}
    (h : AnalyticOnNhd ℝ s U) (hp : ∀ i j, AnalyticOnNhd ℝ (fun t => P t i j) U)
    (K : Op N) (J Jz : ℝ) :
    AnalyticOnNhd ℝ (fun t => background K J Jz (s t) (P t)) U := by
  have hc : AnalyticOnNhd ℝ (fun t => (s t:ℂ)) U :=
    fun t ht => (Complex.ofRealCLM.analyticAt _).comp (h t ht)
  have hh (c : ℝ) (i j : Fin N) : AnalyticOnNhd ℝ (fun t => (c • P t) i j) U := by
    simp only [Matrix.smul_apply,smul_eq_mul]
    exact analyticOnNhd_const.mul (hp i j)
  exact (hc.smul (analyticOnNhd_const (v:=K))).add (analytic_bonds (hh J) (hh Jz))

theorem background_zero (K : Op N) (J Jz : ℝ) :
    background K J Jz 0 (allPairs N - 1) =
      bonds (J • (allPairs N - 1)) (Jz • (allPairs N - 1)) := by
  rw [background,Complex.ofReal_zero]
  module

theorem background_twists (K : Op N) (hs : Separates J Jz) :
    Twists (background K J Jz 0 (allPairs N - 1)) := by
  rw [background_zero]
  apply affine_twists (bonds_physical _ _) _ (complete_twists _ hs)
  have h := affine_diagonal (J • (allPairs N - 1)) (Jz • (allPairs N - 1)) J Jz
  rw [←smul_add,←smul_add,sub_add_cancel] at h
  exact h

/-- The denominator and the diagonal may depend on size. Only the
numerator and denominator must extend analytically to the test point. -/
theorem generic_pole {P : ℝ → Mat N} {s : ℝ → ℝ} {U : Set ℝ} {t : ℝ}
    (hU : IsPreconnected U) (ht : t ∈ U)
    (h : AnalyticOnNhd ℝ s U) (hp : ∀ i j, AnalyticOnNhd ℝ (fun x => P x i j) U)
    (h0 : s t = 0) (hp0 : P t = allPairs N - 1)
    (hk : SpinHamiltonian K) (hs : Separates J Jz) :
    ∀ᶠ x in cocountable, x ∈ U → Twists (background K J Jz (s x) (P x)) := by
  apply generic hU (background_analytic h hp K J Jz)
    (T:=background K J Jz 0 (allPairs N - 1)) _ (background_physical hk _ _ _ _)
    (background_twists K hs) (fun _ _ => background_physical hk _ _ _ _)
  exact subset_closure ⟨t,ht,by simp only [h0,hp0]⟩

theorem recover (K : Op N) (J Jz : ℝ) (P : Mat N) {s : ℝ} (hs : s ≠ 0) :
    AffineImage (K + bonds (J • (s⁻¹ • P)) (Jz • (s⁻¹ • P))) (background K J Jz s P) := by
  refine ⟨s,0,?_⟩
  rw [background,bonds,bonds,smul_comm J,smul_comm Jz,V_scale,
    Complex.ofReal_inv,Complex.ofReal_zero]
  have hh : (s:ℂ) ≠ 0 := by exact_mod_cast hs
  rw [smul_add,smul_neg,smul_comm (s:ℂ) ((1/2:ℝ):ℂ),smul_inv_smul₀ hh]
  module

end Squeezing.Homogeneous

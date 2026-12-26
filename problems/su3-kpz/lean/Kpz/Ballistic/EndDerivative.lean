import Kpz.Ballistic.EndTilt

/-!
# Differentiation of the boundary state

A conserved charge can be varied on the register and on all physical
sites at once. The step estimates for both the expectation and its
derivative are uniform on bounded sets of boundary insertions.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalHierarchy
namespace Boundary

/-- Conditions on the finite matrices for the field derivative. -/
structure Conserved (η : Bond d) (X : Term α d) (Q : Matrix α α ℂ) (q : One d) : Prop where
  hermitian : Xᴴ = X
  aux : Qᴴ = Q
  spin : qᴴ = q
  comm : ∀ n, Commute (exponent η X n) (fullCharge Q q (n+1))

lemma Conserved.mean_deriv (h : Conserved η X Q q) (E : Term α d) (n : ℕ) (t : ℝ) :
    HasDerivAt (sample η X E Q q n) (derivative η X E Q q n t) t :=
  Tilt.derivative (herm η h.hermitian _) (charge_herm h.aux h.spin _) (h.comm n) _ t

lemma Conserved.first_deriv (h : Conserved η X Q q) (E : Term α d) (n : ℕ) (t : ℝ) :
    HasDerivAt (derivative η X E Q q n) (second η X E Q q n t) t :=
  Tilt.derivative_first (herm η h.hermitian _) (charge_herm h.aux h.spin _) (h.comm n) _ t

lemma Conserved.second_bound (h : Conserved η X Q q) {K : ℝ} (hk : ‖E‖ ≤ K) (n : ℕ) (t : ℝ) :
    ‖second η X E Q q n t‖ ≤ (6*(‖Q‖+‖q‖)^2*K)*(n+1:ℕ)^2 := by
  refine (Tilt.second_le (herm η h.hermitian _) (charge_herm h.aux h.spin _) _ _).trans ?_
  have hm := total_norm Q q n
  have he := (term_norm (0 : Fin (n+1)) E).trans hk
  refine le_trans (b:=6*((‖Q‖+‖q‖)*(n+1:ℕ))^2*K) (by gcongr; exact hm) ?_
  exact le_of_eq (by ring)

theorem derivative_steps (η : Bond d) (Q : Matrix α α ℂ) (hq : qᴴ = q) (K : ℝ) (hk : 0 ≤ K) :
    ∃ M : Rate, ∀ X E : Term α d, Conserved η X Q q → ‖X‖+‖E‖ ≤ K →
      ∀ t : ℝ, |t| ≤ 1 → M.Controls (fun n => derivative η X E Q q n t) := by
  obtain ⟨L,hL⟩ := sample_steps η Q hq K hk
  obtain ⟨M,hM⟩ := L.derivative (D:=6*(‖Q‖+‖q‖)^2*K) (by positivity)
  exact ⟨M,fun X E h hE => hM _ _ _ (h.mean_deriv E) (h.first_deriv E)
    (hL X E h.hermitian h.aux hE) (h.second_bound (by linarith [norm_nonneg X]))⟩

def expectation (η : Bond d) (X E : Term α d) (Q : Matrix α α ℂ) (q : One d) (v : ℝ) : ℂ :=
  limUnder atTop (fun n => sample η X E Q q n v)

def response (η : Bond d) (X E : Term α d) (Q : Matrix α α ℂ) (q : One d) : ℂ :=
  limUnder atTop (fun n => derivative η X E Q q n 0)

lemma Conserved.mean_limit (h : Conserved η X Q q) (E : Term α d) (v : ℝ) (hv : |v| ≤ 2) :
    Tendsto (fun n => sample η X E Q q n v) atTop (𝓝 (expectation η X E Q q v)) := by
  obtain ⟨L,hL⟩ := sample_steps η Q h.spin (‖X‖+‖E‖) (by positivity)
  exact (hL X E h.hermitian h.aux le_rfl v hv).converges

lemma Conserved.response_limit (h : Conserved η X Q q) (E : Term α d) :
    Tendsto (fun n => derivative η X E Q q n 0) atTop (𝓝 (response η X E Q q)) := by
  obtain ⟨M,hM⟩ := derivative_steps η Q h.spin (‖X‖+‖E‖) (by positivity)
  exact (hM X E h le_rfl 0 (by simp)).converges

theorem Conserved.hasDerivAt (h : Conserved η X Q q) (E : Term α d) :
    HasDerivAt (expectation η X E Q q) (response η X E Q q) 0 := by
  obtain ⟨L,hL⟩ := sample_steps η Q h.spin (‖X‖+‖E‖) (by positivity)
  obtain ⟨M,hM⟩ := derivative_steps η Q h.spin (‖X‖+‖E‖) (by positivity)
  exact limit_derivative (h.mean_deriv E) (hL X E h.hermitian h.aux le_rfl)
    (hM X E h le_rfl)

end Boundary


namespace Boundary

omit [Nonempty α] in
lemma derivative_zero (η : Bond d) (X E : Term α d) (Q : Matrix α α ℂ) (q : One d) (n : ℕ) :
    derivative η X E Q q n 0 =
      connected (exponent η X n) 1 (fullCharge Q q (n+1)) (thA 0 E) := by
  rw [derivative,Tilt.first,tilt,neg_zero,zero_smul,one_smul,add_zero]

lemma Conserved.scale (h : Conserved η X Q q) (E : Term α d) (z : ℂ) :
    response η X (z • E) Q q = z * response η X E Q q := by
  refine tendsto_nhds_unique (h.response_limit _) (((h.response_limit E).const_mul z).congr
    (fun n => ?_))
  rw [derivative_zero,derivative_zero,map_smul,connected,connected,Matrix.mul_smul,
    gibbs_smul,gibbs_smul]
  ring

end Boundary

end Kpz.Ballistic

import Kpz.YangianEnergy.ConservedTilt

/-!
# Exponentially accurate pressure slopes on a ring

Take any two nearest-neighbour Hamiltonians which commute in each
sufficiently large volume. A derivative of the pressure is a local
mean. The uniform comparison between rings and free intervals gives
an exponentially small error, including after multiplication by
length. This supplies the complex disk needed for arbitrary
polynomially bounded insertions.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Thermodynamic Filter Topology
namespace Periodic

variable {d k n : ℕ} [NeZero d] [NeZero k] {h w : Two d}

def ringField (k : ℕ) (h : Two d) (n : ℕ) : Obs d (n*k) :=
  if hL : 4 ≤ n*k then
    let _ : NeZero (n*k) := ⟨by omega⟩
    hamiltonian hL h
  else 0

omit [NeZero d] [NeZero k] in
lemma ringField_eq [NeZero (n*k)] (hL : 4 ≤ n*k) (h : Two d) :
    ringField k h n = hamiltonian hL h := by
  rw [ringField, dite_eq_left hL]

variable (hh : hᴴ = h) (hw : wᴴ = w)
    (hc : ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n*k),
      Commute (hamiltonian hL h) (hamiltonian hL w))

include hh hw hc

omit [NeZero d] in
theorem ring_conserved :
    Conserved (ringField k h) (ringField k w) ((k:ℝ)*‖w‖) := by
  refine ⟨by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  let _ : NeZero n := ⟨by omega⟩
  have hL := hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos k))
  rw [ringField_eq hL, ringField_eq hL]
  refine ⟨hamiltonian_star hL hh,hamiltonian_star hL hw,hc hL,(ring_norm hL w).trans_eq ?_⟩
  rw [Nat.cast_mul,mul_assoc]

theorem ring_pressure_slope :
    PressureSlope (fun n => denominator (ringField k h n) (ringField k w n)) := by
  let K := ‖h‖ + ‖w‖
  obtain ⟨C,ρ,hc',hp,hr,he⟩ := uniform_mean d K (by unfold K; positivity)
  let b (s : ℝ) := (bulkValue (openBond (tilt_herm hh hw 1 s)) 1 (toCfg w)).re
  obtain ⟨q,hq,hq'⟩ := exists_between hr
  have hu := hp.trans hq
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (div_nonneg hp.le hu.le) ((div_lt_one hu).mpr hq)
  refine (ring_conserved hh hw hc).pressure_slope (b := fun s => (k:ℝ)*b s)
    (C := k * (C*‖w‖)) (by positivity) hu hq' ?_
  filter_upwards [eventually_ge_atTop 12,ht.eventually_le_const one_pos] with n hn ht'
  let _ : NeZero n := ⟨by omega⟩
  intro s hs
  have hl := Nat.le_mul_of_pos_right n (NeZero.pos k)
  have hL := hn.trans hl
  have hL' : 4 ≤ n*k := by omega
  have hk : ‖tilt h 1 w s‖ ≤ K := by
    simpa only [abs_one,one_mul] using tilt_norm h w (T := 1) (by norm_num : |(1:ℝ)| ≤ 1) hs
  have hx := he (tilt_herm hh hw 1 s) hk w hL' hL 0
  rw [pow_one, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hu _), one_mul] at ht'
  have hv : (n:ℝ)*ρ^(n*k) ≤ q^n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hr.le hl)
      (Nat.cast_nonneg n)).trans ht'
  rw [ringField_eq hL', ringField_eq hL', tilt_hamiltonian, sum_mean hL' _ _ 0,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Nat.cast_mul,
    ← mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
  unfold b
  rw [← Complex.sub_re]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hx) (by positivity)).trans ?_
  calc
    _ = k * (C*‖w‖) * (n * ρ^(n*k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

theorem ring_regular :
    Regular (fun n => denominator (ringField k h n) (ringField k w n)) :=
  (ring_conserved hh hw hc).normalized.regular (ring_pressure_slope hh hw hc)

theorem ring_analytic {A : ∀ n, Obs d (n*k)} {D : ℝ} (hD : 0 ≤ D) (p : ℕ)
    (ha : ∀ᶠ n : ℕ in atTop, ‖A n‖ ≤ D * (n:ℝ)^p)
    {f : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (he : ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n*k) (s : ℝ),
      f n s = (gibbs (hamiltonian hL (tilt h 1 w s)) 1 (A n)).re)
    (hg : Geometric (Set.Icc (-R) R) f)
    (hu : ∀ s : ℝ, |s| ≤ R → Tendsto (fun n => f n s) atTop (𝓝 (u s))) :
    AnalyticAt ℝ u 0 := by
  refine (ring_conserved hh hw hc).analytic_insert hD p ha (ring_pressure_slope hh hw hc)
    hR ?_ hg hu
  filter_upwards [eventually_ge_atTop 4] with n hn s
  let _ : NeZero n := ⟨by omega⟩
  have hL := hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos k))
  rw [ringField_eq hL,ringField_eq hL,tilt_hamiltonian]
  exact he hL s

end Periodic
end Kpz.Yangian

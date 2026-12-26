import Kpz.YangianBoundary.UniformBounds
import Kpz.ThermalCells.Spreading

/-!
# One propagation cone for bounded families of spin currents

A common bound on the bond, the current density and the inverse
temperature gives a single cone and a single summable error estimate.
Neither needs a lower bound on the ordered overlap.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Periodic

open Kpz.Setting

variable {ι : Type*} {d m : ℕ} [NeZero d] [NeZero m] {K : ℝ}

open Kpz.ThermalTransport Kpz.Singlet

theorem uniform_field_current (d : ℕ) [NeZero d] (hK : 0 ≤ K) :
    ∃ (v : ℝ) (ε : ℕ → ℝ), 0 < v ∧ Tendsto (fun n : ℕ => (n:ℝ)*ε n) atTop (𝓝 0) ∧
      ∀ {h W : Two d} (hh : hᴴ = h), ‖h‖ ≤ K → Wᴴ = W → ‖W‖ ≤ K →
      ∀ {β : ℝ}, |β| ≤ K → ∀ {f : One d} (G : GibbsLimit (openBond hh) β f),
      ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n), 64 ≤ n →
      ∀ {t : ℝ}, 0 ≤ t → v*t ≤ n →
      ‖fieldExtensive hL h W W β t f -
        G.equilibrium.phi (G.form.embed (bondDensity W)) (G.form.embed (bondDensity W)) 0 t‖ ≤ ε n := by
  obtain ⟨B⟩ := buffer_exists (factor_one K K hK)
  obtain ⟨C,σ,hc,hσ,hs,he⟩ := seam_uniform_field d K K hK
  let ρ := max (3/4) (max B.q⁻¹ σ)
  have hr : σ ≤ ρ := (le_max_right ..).trans (le_max_right ..)
  have hq : B.q⁻¹ ≤ ρ := (le_max_left ..).trans (le_max_right ..)
  have hl : ρ < 1 := max_lt (by norm_num) (max_lt (inv_lt_one_of_one_lt₀ B.rate) hs)
  have hp := hσ.trans_le hr
  let r := Real.exp (Real.log ρ / 64)
  let D := C+2*B.change
  let P := 4*K+1
  let F := (2*((4+3*D)*K*K) + (2+B.coeff)*K*K*ρ⁻¹*geomMass r)*ρ⁻¹
  have hp' : 0 < P := by unfold P; positivity
  have hv := speedFor_pos hp'
  refine ⟨128*speedFor P,fun n => F*n*r^n,by positivity,?_,?_⟩
  · have hr' : r < 1 := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (Real.log_neg hp hl) (by norm_num))
    have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 2
      (Real.exp_pos _).le hr').const_mul F
    rw [mul_zero] at ht
    exact ht.congr fun n => by ring
  intro h W hh hh' hw hw' β hβ f G n _ hL hn t ht ht'
  have hM : correctionBound (openBond hh) β ≤ Seam.factor K K := by
    have hm := hβ.trans (le_abs_self _)
    refine (factor_mono hh hh' β).trans ?_
    unfold Seam.factor
    gcongr
  have hM' : correctionBound (openBond hh) (β/2) ≤ Seam.factor K K :=
    (correctionBound_mono _ (by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_nonneg β])).trans hM
  have hi : ∀ {g : One d}, (openBond hh).Conserves g → gᴴ = g →
      ∀ {a b o j : ℕ} (ha : 4 ≤ a+1), 3*j+2 ≤ o → o+b+(3*j+1) ≤ a →
      FieldWindowError (openBond hh) β g (ringEnergy ha h β g) o b (D*ρ^j) := by
    intro g hg hg' a b o j ha ho hb A
    let X := padL d 0 (a+1) o (b+1) A
    have h₁ : Before (a+1-j) X := Before.weaken (pad_before A) (by omega)
    have h₂ : After j X := After.weaken (pad_after A) (by omega)
    have hx : ‖X‖ ≤ ‖A‖ := Kpz.Experiment.norm_padL_le (by omega) _ _
    have hs' := he hh hh' hβ hg hg' ha h₁ h₂
    have hu := FieldWindowError.chain hg hg' B hM ho hb A
    have := B.change_pos
    have := B.qpos
    rw [show D = C+2*B.change from rfl,add_mul,add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (gibbs (fieldEnergy (openBond hh) β g a) 1 X) _).trans (add_le_add (hs'.trans ?_) (hu.trans ?_))
    · gcongr
    gcongr
  let R : Comparison hh β := ⟨_,B,hM,hM',P,hp',by unfold P; linarith,
    D,by unfold D; linarith,ρ,le_max_left ..,hq,hl,hi⟩
  have hf : R.factor W W ≤ F := by
    have := B.coeff_pos
    have : 0 ≤ geomMass r := geomMass_nonneg (Real.exp_pos _).le
    have : 0 ≤ D := R.nonneg
    have : ‖toCfg W‖ ≤ K := (toCfg_norm W).trans hw'
    change (2*((4+3*D)*‖toCfg W‖*‖toCfg W‖) +
      (2+B.coeff)*‖toCfg W‖*‖toCfg W‖*ρ⁻¹*geomMass r)*ρ⁻¹ ≤ _
    unfold F
    gcongr
  exact (R.field_zero_wave G hL W W hw hn ht ht').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (by positivity))
      (pow_nonneg R.rate_positive.le _))

theorem uniform_current (d : ℕ) [NeZero d] (hK : 0 ≤ K) :
    ∃ (v : ℝ) (ε : ℕ → ℝ), 0 < v ∧ Tendsto (fun n : ℕ => (n:ℝ)*ε n) atTop (𝓝 0) ∧
      ∀ {h W : Two d} (hh : hᴴ = h), ‖h‖ ≤ K → Wᴴ = W → ‖W‖ ≤ K →
      ∀ {β : ℝ}, |β| ≤ K → ∀ G : GibbsLimit (openBond hh) β,
      ∀ {n : ℕ} [NeZero n] (hL : 4 ≤ n), 64 ≤ n →
      ∀ {t : ℝ}, 0 ≤ t → v*t ≤ n →
      ‖extensive hL h W W β t -
        G.equilibrium.phi (G.form.embed (bondDensity W)) (G.form.embed (bondDensity W)) 0 t‖ ≤ ε n := by
  obtain ⟨r,ε,hr,hε,he⟩ := uniform_field_current d hK
  refine ⟨r,ε,hr,hε,?_⟩
  intro h W hh hh' hw hw' β hβ G n _ hL hn t ht ht'
  simpa only [fieldExtensive_zero] using he hh hh' hw hw' hβ G hL hn ht ht'

end Kpz.Yangian.Periodic

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

variable {K : ℝ}

theorem uniform_comparison (hK : 0 ≤ K) :
    ∃ (r : ℝ) (ε : ℕ → ℝ), 0 < r ∧ Tendsto (fun n : ℕ => ((m*n:ℕ):ℝ)*ε n) atTop (𝓝 0) ∧
      ∀ {c : Flows} (hc : width c + 1 ≤ m) {β : ℝ}, Q.CellBounds hc v β K →
      ∀ {n : ℕ}, 64 ≤ n → ∀ {t : ℝ}, 0 ≤ t → r*t ≤ (m*n : ℕ) →
      (Q.countedRing hc β v n).autocorrelation β (m*n : ℕ) t ≤
        Q.cellCorrelation hc v β t + ε n := by
  obtain ⟨r,ε,hr,hε,he⟩ := uniform_current (d^m) hK
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨m*r,fun n => ε n / m,by positivity,?_,?_⟩
  · exact hε.congr fun n => by rw [Nat.cast_mul]; field_simp
  intro c hc β hb n hn t ht hrt
  let _ : NeZero n := ⟨by omega⟩
  have hv : r*t ≤ (n:ℝ) := by
    rw [Nat.cast_mul,mul_assoc] at hrt
    exact le_of_mul_le_mul_left hrt hm
  have hs := he (Q.localTerm (Nat.le_of_succ_le hc)).bond_herm hb.energy
    (Q.currentTerm hc v).bond_herm hb.flux hb.temp (Q.cellLimit hc β)
    (show 4 ≤ n by omega) hn ht hv
  rw [← sub_le_iff_le_add',Q.counted_connected hc v β (by omega),cellCorrelation,← sub_div,
    ← Complex.sub_re]
  exact div_le_div_of_nonneg_right (Complex.re_le_norm _ |>.trans hs) hm.le

end Kpz.Yangian.RationalSquare

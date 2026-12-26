import Kpz.WeakField.Polar

/-!
# Uniform comparison of the current and the static spin variance

A two-cell observable is summed over translates and divided by
the number of microscopic sites. Both the spin and the current
fit in the same propagation cone. Its constants are independent
of the field.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

open Kpz.Yangian.Cells

variable {N d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

open Kpz.ThermalTransport Kpz.Singlet
variable (μ : ℝ) (hv : V.act v ≠ 0)

variable {K : ℝ}

def pair (hn : 4 ≤ n) (W : Two (d^m)) (t : ℝ) :=
  let E := experiment Q hc v β
  let H := hamiltonian hn E.h
  let T := tilt H β (hamiltonian hn E.q) (-μ)
  let Y := hamiltonian hn W
  (connected T 1 Y (evo H t Y)).re / (m*n:ℕ)

lemma pair_eq (hn : 4 ≤ n) (W : Two (d^m)) (t : ℝ) :
    pair Q hc v β μ hn W t =
      (fieldExtensive hn (experiment Q hc v β).h W W β t (μ • cellSpin (V.act v) m)).re / m := by
  have hs := spin_energy Q hc v β μ hn
  dsimp only at hs
  rw [fieldExtensive,hs,← Complex.ofReal_natCast,Complex.div_ofReal_re,div_div,
    mul_comm (n:ℝ),← Nat.cast_mul]
  rfl

theorem comparison (hK : 0 ≤ K) :
    ∃ (r : ℝ) (ε : ℕ → ℝ), 0 < r ∧ Tendsto (fun n : ℕ => ((m*n:ℕ):ℝ)*ε n) atTop (𝓝 0) ∧
      ∀ {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) {β : ℝ}, Q.CellBounds hc v β K →
      ∀ (μ : ℝ) {W : Two (d^m)}, Wᴴ = W → ‖W‖ ≤ K →
      ∀ {n : ℕ} [NeZero n] (hn : 4 ≤ n), 64 ≤ n → ∀ {t : ℝ}, 0 ≤ t → r*t ≤ (m*n:ℕ) →
        |pair Q hc v β μ hn W t - measured Q hc v β μ W t| ≤ ε n := by
  obtain ⟨r,ε,hr,hε,he⟩ := uniform_field_current (d^m) hK
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨m*r,fun n => ε n / m,by positivity,?_,?_⟩
  · exact hε.congr fun n => by rw [Nat.cast_mul]; field_simp
  intro c hc v β hb μ W hw hw' n _ hn hn' t ht hrt
  have hv : r*t ≤ (n:ℝ) := by
    rw [Nat.cast_mul,mul_assoc] at hrt
    exact le_of_mul_le_mul_left hrt hm
  have hs := he (Q.localTerm (Nat.le_of_succ_le hc)).bond_herm hb.energy hw hw' hb.temp
    (state Q hc v β μ) hn hn' ht hv
  rw [pair_eq,measured,← sub_div,← Complex.sub_re,abs_div,abs_of_pos hm]
  exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hs) hm.le

theorem static_bound (hn : 4 ≤ n) {B : ℝ}
    (hb : (experiment Q hc v β).Variances m hn (-μ) B) :
    pair Q hc v β μ hn (experiment Q hc v β).q 0 ≤ B := by
  have hx := hb.1 0 (by norm_num)
  rw [connected,tilt_gibbs,tilt_gibbs] at hx
  unfold pair
  dsimp only
  rw [evo_zero_time,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _)),connected]
  exact (le_abs_self _).trans hx


end Kpz.WeakField

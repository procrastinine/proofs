import Kpz.WeakField.Scales

/-!
# A lower bound uniform in the flow, temperature and direction

The only quantitative inputs are bounds on local matrices and
strict positivity of the zero-field curvature. We first choose
one field interval and then a ring size depending only on time.
The two projections apply at the same volume and field.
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

variable {ι : Type*} {K a : ℝ} {b : ι → ℝ} {f : ι → Flows}
    (hw : ∀ i, width (f i) + 1 ≤ m) (p : ι → Fin N → ℝ)

open Kpz.ThermalTransport Kpz.Singlet

set_option maxHeartbeats 1000000 in
theorem joint_lower (hp : ∀ i, V.act (p i) ≠ 0) (hK : 1 ≤ K)
    (hb : ∀ i, Q.CellBounds (hw i) (p i) (b i) K)
    (ha : 0 < a)
    (ha' : ∀ i, 3*a ≤ G.Cadj/2 * hess (Q.moment (p i))
      (b i • f i) (shift (f i)) (shift (f i))) :
    ∃ δ k : ℝ, 0 < δ ∧ 0 < k ∧
      ∀ᶠ t : ℝ in atTop, ∀ i, ∀ μ : ℝ, |μ| ≤ δ →
        k*(t+μ^2*t^2) ≤ (physical Q (hw i) (p i) (b i) μ (hp i)).correlation.moment 2 t := by
  obtain ⟨δ,hδ,hd,hs⟩ := lower_slope Q hw p hp hK hb ha ha'
  obtain ⟨B,hB,hv⟩ := Experiment.uniform_variance (d^m) m hK
  obtain ⟨r,ε,hr,hε,he⟩ := comparison Q (m:=m) (zero_le_one.trans hK)
  let C := 24 * Real.exp B
  have hc : 0 < C := by unfold C; positivity
  refine ⟨δ,coefficient a B C r,hδ,by unfold coefficient; positivity,?_⟩
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hn : Tendsto (fun t : ℝ => ⌈r*t / m⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_id.const_mul_atTop' hr).atTop_div_const hm)
  have hε' := hε.eventually (ge_mem_nhds (show 0 < min 1 (a^2 / C / 2) by positivity))
  filter_upwards [eventually_ge_atTop (m:ℝ),hn.eventually (eventually_ge_atTop 64),
    hn.eventually hs,hn.eventually hε'] with t ht hn' hs' hε'' i μ hμ
  let n := ⌈r*t / m⌉₊
  change 64 ≤ n at hn'
  let _ : NeZero n := ⟨by omega⟩
  have hl : 4 ≤ n := by omega
  let E := experiment Q (hw i) (p i) (b i)
  let A := physical Q (hw i) (p i) (b i) μ (hp i)
  have htp := hm.trans_le ht
  have h₀ : r*t ≤ (↑(m*n):ℝ) := by
    rw [Nat.cast_mul,mul_comm (m:ℝ)]
    exact (div_le_iff₀ hm).mp (Nat.le_ceil _)
  have hL := (mul_pos hr htp).trans_le h₀
  have ht' : (↑(m*n):ℝ) ≤ (r+1)*t := by
    rw [Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one (show 0 ≤ r*t / m by positivity)).le hm.le
    rw [mul_add,mul_div_cancel₀ _ hm.ne',mul_one] at h
    unfold n
    linarith
  change ((m*n:ℕ):ℝ) * ε n ≤ min 1 (a^2 / C / 2) at hε''
  have hε₀ : ε n ≤ 1 := by
    rw [← mul_le_mul_iff_right₀ hL,mul_one]
    exact (hε''.trans (min_le_left ..)).trans (by exact_mod_cast NeZero.pos (m*n))
  have hμ' : |-μ| ≤ δ := by rwa [abs_neg]
  have hvar := hv E (bounded Q _ _ _ (hb i)) hl (-μ) (hμ'.trans (by linarith))
  have hχ : A.correlation.χ ≤ B+1 := by
    unfold A
    rw [susceptibility]
    have h := he (hw i) (p i) (hb i) μ E.spin (hb i).spin hl hn' le_rfl
      (by rw [mul_zero]; exact hL.le)
    have hq := static_bound Q (hw i) (p i) (b i) μ hl hvar
    unfold E at h
    linarith only [hq,(abs_le.mp h).1,hε₀]
  have hh := hs' i (-μ) hμ'
  have H := E.two_tests A m hl ha.le hB hvar hh.1 hh.2 htp.le (ε:=ε n) (by
    intro u hu
    have h := he (hw i) (p i) (hb i) μ E.flux (hb i).flux hl hn' hu.1
      ((mul_le_mul_of_nonneg_left hu.2 hr.le).trans h₀)
    unfold A
    rw [flux]
    exact sub_le_iff_le_add'.mp (abs_le.mp h).2)
  exact combine ha hB hc hr htp hL ht' (hε''.trans (min_le_right ..))
    A.correlation.χ_pos hχ H.1 H.2


end Kpz.WeakField

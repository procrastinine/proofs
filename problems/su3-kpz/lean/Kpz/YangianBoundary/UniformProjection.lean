import Kpz.YangianBoundary.UniformCurrent
import Kpz.YangianBoundary.UniformVariance

/-!
# The conserved product on bounded families of rings

The matrix element of the total spin times the centered successor,
paired with the total current and divided by the ring length, tends
to a positive multiple of the curvature in the shifted direction.
The convergence is uniform in both the interaction and the temperature.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

variable {ι : Type*} {K : ℝ} {b : ι → ℝ} {f : ι → Flows}
    (hw : ∀ i, width (f i) + 1 ≤ m)

variable (hv : V.act v ≠ 0)

include hv

theorem slope_curvature (c : Flows) (β : ℝ) :
    -deriv (fun s : ℝ => Q.drift v c (β • c + s • shift c)) 0 =
      G.Cadj/2 * hess (Q.moment v) (β • c) (shift c) (shift c) := by
  have R : Regular (Q.moment v) := Q.moment_regular v
  have he : (fun s : ℝ => Q.drift v c (β • c + s • shift c)) =
      fun s => -(G.Cadj/2) * direction (Q.moment v) (β • c + s • shift c) (shift c) := by
    funext s
    rw [(Q.microscopic_drift v).gradient (Q.statics v hv) R]
    have := G.Cadj_pos
    field_simp
  rw [he,((R.cross (β • c) (shift c) (shift c)).const_mul (-(G.Cadj/2))).deriv,neg_mul,neg_neg]

omit hv in
theorem slope_uniform_family (p : ι → Fin N → ℝ) (hp : ∀ i, V.act (p i) ≠ 0)
    (hK : 1 ≤ K) (hb : ∀ i, Q.CellBounds (hw i) (p i) (b i) K) :
    TendstoUniformlyOn (fun n i => -deriv ((Q.countedRing (hw i) (b i) (p i) n).drift
      (b i) (m*n : ℕ)) 0)
      (fun i => G.Cadj/2 * hess (Q.moment (p i)) (b i • f i) (shift (f i)) (shift (f i)))
      atTop Set.univ := by
  have hu := (Q.slope_geometric hw p hK hb).uniform
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn i hi
  have ht := hn i hi
  rw [(Q.counted_derivative_limit (p i) (hw i) (b i)).limUnder_eq] at ht
  rw [← Q.slope_curvature (p i) (hp i),dist_neg_neg]
  exact ht

theorem slope_uniform (hK : 1 ≤ K) (hb : ∀ i, Q.CellBounds (hw i) v (b i) K) :
    TendstoUniformlyOn (fun n i => -deriv ((Q.countedRing (hw i) (b i) v n).drift
      (b i) (m*n : ℕ)) 0)
      (fun i => G.Cadj/2 * hess (Q.moment v) (b i • f i) (shift (f i)) (shift (f i)))
      atTop Set.univ := by
  exact Q.slope_uniform_family hw (fun _ => v) (fun _ => hv) hK hb

theorem ring_curvature_uniform (hK : 1 ≤ K) (hb : ∀ i, Q.CellBounds (hw i) v (b i) K) :
    TendstoUniformlyOn (fun n i =>
      let P := Q.countedRing (hw i) (b i) v n
      (gibbs P.H (b i) (P.Q * P.X * P.J)).re / (m*n : ℕ))
      (fun i => G.Cadj/2 * hess (Q.moment v) (b i • f i) (shift (f i)) (shift (f i)))
      atTop Set.univ := by
  obtain ⟨B,_,hB⟩ := Q.smallFields_uniform (m:=m) v (zero_le_one.trans hK)
  have hu := Q.slope_uniform v hw hv hK hb
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε,eventually_ge_atTop 4] with n hn hN i hi
  let _ : NeZero n := ⟨by omega⟩
  have ht := hn i hi
  rw [ThermalHierarchy.Ring.derivative _ (hB (hw i) (hb i) hN)] at ht
  exact ht

theorem uniform_floor (hK : 1 ≤ K) (hb : ∀ i, Q.CellBounds (hw i) v (b i) K)
    (hχ : ∀ i, Q.susceptibility v (b i • f i) ≤ K) {a : ℝ} (ha : 0 < a)
    (ha' : ∀ i, 2*a ≤ G.Cadj/2 * hess (Q.moment v) (b i • f i) (shift (f i)) (shift (f i))) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ t in atTop, ∀ i, k*t ≤
      (Q.physicalCharge (hw i) v (b i) hv).correlation.moment 2 t := by
  have hk := zero_lt_one.trans_le hK
  obtain ⟨B,_,hB⟩ := Q.smallFields_uniform (m:=m) v hk.le
  obtain ⟨r,ε,hr,hε,he⟩ := Q.uniform_comparison (m:=m) v hk.le
  have hu := Metric.tendstoUniformlyOn_iff.mp (Q.slope_uniform v hw hv hK hb) a ha
  let C := 24 * Real.exp B
  have hc : 0 < C := by unfold C; positivity
  refine ⟨a^2 / C / 2 / (r+1) / K,by positivity,?_⟩
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hn : Tendsto (fun t : ℝ => ⌈r*t / m⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_id.const_mul_atTop' hr).atTop_div_const hm)
  have hε' := hε.eventually (ge_mem_nhds (show 0 < a^2 / C / 2 by positivity))
  filter_upwards [eventually_ge_atTop (m:ℝ),hn.eventually (eventually_ge_atTop 64),
    hn.eventually hu,hn.eventually hε'] with t ht hn' hu' hε'' i
  let n := ⌈r*t / m⌉₊
  let _ : NeZero n := ⟨by change 64 ≤ n at hn'; omega⟩
  let P := Q.countedRing (hw i) (b i) v n
  let A := Q.physicalCharge (hw i) v (b i) hv
  have hA : 0 < A.correlation.χ := A.correlation.χ_pos
  have hx : A.correlation.χ ≤ K := (Q.physical_susceptibility (hw i) v (b i) hv).le.trans (hχ i)
  have htp := hm.trans_le ht
  have h₀ : r*t ≤ (↑(m*n):ℝ) := by
    rw [Nat.cast_mul,mul_comm (m:ℝ)]
    exact (div_le_iff₀ hm).mp (Nat.le_ceil _)
  have hp := (mul_pos hr htp).trans_le h₀
  have ht' : (↑(m*n):ℝ) ≤ (r+1)*t := by
    rw [Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one (show 0 ≤ r*t / m by positivity)).le hm.le
    rw [mul_add,mul_div_cancel₀ _ hm.ne',mul_one] at h
    unfold n
    linarith
  have hd : a ≤ -deriv (P.drift (b i) (m*n : ℕ)) 0 := by
    have h := hu' i (Set.mem_univ _)
    rw [Real.dist_eq] at h
    exact le_trans (by linarith [ha' i] : a ≤
      G.Cadj/2 * hess (Q.moment v) (b i • f i) (shift (f i)) (shift (f i)) - a)
      (sub_le_comm.mp (abs_lt.mp h).2.le)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (by positivity) hA hx) htp.le).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hA]
  refine (finite_scale ha hc hr htp hp ht' hε'').trans
    (P.lower A (hB (hw i) (hb i) (by change 64 ≤ n at hn'; omega))
      hp ha.le hd htp.le ?_)
  intro s hs
  rw [← Q.physical_current (hw i) v (b i) hv]
  exact he (hw i) (hb i) hn' hs.1 ((mul_le_mul_of_nonneg_left hs.2 hr.le).trans h₀)

end Kpz.Yangian.RationalSquare

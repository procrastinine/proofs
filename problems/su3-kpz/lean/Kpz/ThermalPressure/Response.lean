import Kpz.ThermalPressure.Disk

/-!
# Uniform analyticity for a perturbation parameter
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


variable {η θ : Bond d} {r C : ℝ}

def test (η θ : Bond d) (z : ℂ) (X Y : Term α d) (w : ℂ) :=
  gauge η θ z (w • X) (w • Y)

def sample (η θ : Bond d) (z : ℂ) (X Y : Term α d) (n : ℕ) (w : ℂ) :=
  finite η θ n (z,entry η θ (w • X) (w • Y))

omit [NeZero d] [Nonempty α] in
lemma size_entry (X Y : Term α d) (w : ℂ) :
    ‖w • X‖ + ‖w • Y‖ = ‖w‖*(‖X‖+‖Y‖) := by
  rw [norm_smul,norm_smul,mul_add]

namespace Disk

variable (h : Disk η θ r C) {z : ℂ} (hz : z ∈ ball (0:ℂ) r)

include h hz

lemma tendsto {S : Set ℂ} {A B : ℂ → Term α d}
    (hb : ∀ w ∈ S, ‖A w‖ + ‖B w‖ ≤ 1) :
    TendstoUniformlyOn (fun n w => finite η θ n (z,entry η θ (A w) (B w)))
      (fun w => gauge η θ z (A w) (B w)) atTop S :=
  (h.uniform.comp (fun w => (z, entry η θ (A w) (B w)))).mono fun w hw =>
    ⟨hz,entry_mem _ _ (hb w hw)⟩

lemma holomorphic {S : Set ℂ} (ho : IsOpen S) {A B : ℂ → Term α d}
    (ha : DifferentiableOn ℂ A S) (hb : DifferentiableOn ℂ B S)
    (he : ∀ w ∈ S, ‖A w‖ + ‖B w‖ ≤ 1) :
    DifferentiableOn ℂ (fun w => gauge η θ z (A w) (B w)) S := by
  apply (h.tendsto hz he).tendstoLocallyUniformlyOn.differentiableOn _ ho
  filter_upwards with n
  have hm := (numerator_differentiable η θ A B ha hb n).comp
    ((differentiable_const z).prodMk differentiable_id).differentiableOn
    (fun w hw => ⟨Set.mem_univ _,hw⟩ : Set.MapsTo (fun w => (z,w)) S (Set.univ ×ˢ S))
  exact hm.div_const (openPartition η θ n z)

lemma test_bound (X Y : Term α d) {w : ℂ} (hw : ‖w‖*(‖X‖+‖Y‖) ≤ 1) :
    ‖test η θ z X Y w‖ ≤ C := h.bounded hz (by rwa [size_entry])

lemma test_diff (X Y : Term α d) {s : ℝ} (hs : s * (‖X‖+‖Y‖) ≤ 1) :
    DifferentiableOn ℂ (test η θ z X Y) (ball 0 s) :=
  h.holomorphic hz isOpen_ball (A := fun w => w • X) (B := fun w => w • Y)
    (by fun_prop) (by fun_prop)
    (fun _ hw => by rw [size_entry]; exact
      (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hw).le (by positivity)).trans hs)

lemma test_tendsto (X Y : Term α d) {s : ℝ} (hs : s * (‖X‖+‖Y‖) ≤ 1) :
    TendstoUniformlyOn (sample η θ z X Y) (test η θ z X Y) atTop (ball 0 s) :=
  h.tendsto hz (A := fun w => w • X) (B := fun w => w • Y) (fun _ hw => by
    rw [size_entry]
    exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hw).le (by positivity)).trans hs)

omit h hz [Nonempty α] in
lemma sample_diff (η θ : Bond d) (z : ℂ) (X Y : Term α d) (n : ℕ) :
    Differentiable ℂ (sample η θ z X Y n) := by
  have hm := numerator_differentiable η θ (fun w => w • X) (fun w => w • Y)
    (s := Set.univ) (by fun_prop) (by fun_prop) n
  rw [Set.univ_prod_univ,differentiableOn_univ] at hm
  exact (hm.comp ((differentiable_const z).prodMk differentiable_id)).div_const
    (openPartition η θ n z)

omit h hz in
lemma derivative_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℕ → ℂ → E} {f : ℂ → E} {s : ℝ} (hs : 0 < s)
    (hf : TendstoUniformlyOn F f atTop (ball 0 s)) (hg : ∀ n, Differentiable ℂ (F n))
    (j : ℕ) :
    Tendsto (fun n => iteratedDeriv j (F n) 0) atTop (𝓝 (iteratedDeriv j f 0)) := by
  have hd (j n : ℕ) : Differentiable ℂ (iteratedDeriv j (F n)) := by
    induction j with
    | zero => simpa using hg n
    | succ j ih => rw [iteratedDeriv_succ];exact ih.deriv
  have he : TendstoLocallyUniformlyOn (fun n => iteratedDeriv j (F n))
      (iteratedDeriv j f) atTop (ball 0 s) := by
    induction j with
    | zero => simpa using hf.tendstoLocallyUniformlyOn
    | succ j ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (Eventually.of_forall fun n => (hd j n).differentiableOn) isOpen_ball
  exact he.tendsto_at (mem_ball_self hs)

lemma test_deriv (X Y : Term α d) (j : ℕ) :
    Tendsto (fun n => iteratedDeriv j (sample η θ z X Y n) 0)
      atTop (𝓝 (iteratedDeriv j (test η θ z X Y) 0)) := by
  let s := (‖X‖+‖Y‖+1)⁻¹
  have hp : 0 < s := by unfold s;positivity
  have hs : s*(‖X‖+‖Y‖) ≤ 1 := by
    unfold s
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  exact derivative_limit hp (h.test_tendsto hz X Y hs) (sample_diff η θ z X Y) j

end Disk

end Kpz.ThermalPressure

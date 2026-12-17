import Kpz.ThermalState.BlockDomination

/-!
# A Cesàro limit of a renewal recurrence

A summable law is enough for passing to a cluster point. The test
values can depend on both the last block and the remaining length,
with an error tending to zero for each fixed last block.
-/

noncomputable section

open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalCurrent.Quadratic.Endpoint

def avg (f : ℕ → ℝ) (n : ℕ) := (n:ℝ)⁻¹ * ∑ i ∈ range n, f i

def delay (j : ℕ) (f : ℕ → ℝ) (n : ℕ) := if j ≤ n then f (n-j) else 0

variable {φ : ℕ → ℕ} {f g : ℕ → ℝ} {a B : ℝ}

private lemma avg_bound (hf : ∀ n, |f n| ≤ B) (n : ℕ) : |avg f n| ≤ B := by
  have hb := (abs_nonneg _).trans (hf 0)
  rw [avg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  have hm : |∑ x ∈ range n, f x| ≤ (n:ℝ) * B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (fun i _ => hf i : ∀ i ∈ range n, |f i| ≤ B)
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  by_cases h : n = 0
  · simpa [h] using hb
  · rw [inv_mul_cancel_left₀ (by exact_mod_cast h)]

private lemma forward (hf : ∀ n, |f n| ≤ B) (j : ℕ) :
    Tendsto (fun n => avg (fun x => f (x+j)) n - avg f n) atTop (𝓝 0) := by
  have h (n : ℕ) : avg (fun x => f (x+j)) n - avg f n =
      (n:ℝ)⁻¹ * ((∑ i ∈ range j, f (n+i)) - ∑ i ∈ range j, f i) := by
    have he := sum_range_add f n j
    rw [Nat.add_comm n, sum_range_add] at he
    simp only [avg, Nat.add_comm _ j, ← mul_sub]
    congr 1
    linarith
  simp_rw [h]
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine ht.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
    (a:=(j:ℝ)*B + |∑ i ∈ range j, f i|) (Eventually.of_forall ?_))
  intro n
  simp only [Function.comp_apply,Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add_left ((abs_sum_le_sum_abs _ _).trans ?_) _)
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (fun i _ => hf (n+i) : ∀ i ∈ range j, |f (n+i)| ≤ B)

private lemma weighted_avg (L : Law) (hφ : Tendsto φ atTop atTop)
    (hg : ∀ n, |g n| ≤ B) (he : Tendsto (fun n => g n - f n) atTop (𝓝 0))
    (hf : Tendsto (avg f ∘ φ) atTop (𝓝 a)) :
    Tendsto (avg (fun n => L.u n * g n) ∘ φ) atTop (𝓝 (L.c * a)) := by
  have hu := tendsto_sub_nhds_zero_iff.mpr L.converges
  have hz : Tendsto (fun n => (L.u n - L.c) * g n) atTop (𝓝 0) :=
    hu.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a:=B) (Eventually.of_forall fun n => by
      simpa only [Function.comp_apply,Real.norm_eq_abs] using hg n))
  have hd : Tendsto (fun n => L.u n * g n - L.c * f n) atTop (𝓝 0) := by
    have hv := hz.add (he.const_mul L.c)
    rw [mul_zero,add_zero] at hv
    exact hv.congr fun n => by ring
  have hl := (hd.cesaro.comp hφ).add (hf.const_mul L.c)
  rw [zero_add] at hl
  exact hl.congr fun n => by
    simp only [avg,Function.comp_apply,sum_sub_distrib,← Finset.mul_sum]
    ring

private lemma delay_avg (hφ : Tendsto φ atTop atTop) (hf : ∀ n, |f n| ≤ B)
    (ht : Tendsto (avg f ∘ φ) atTop (𝓝 a)) (j : ℕ) :
    Tendsto (avg (delay j f) ∘ φ) atTop (𝓝 a) := by
  have hd (n : ℕ) : |delay j f n| ≤ B := by
    unfold delay
    split
    · exact hf _
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hf 0)
  have he : (fun x => delay j f (x+j)) = f := by ext; simp [delay]
  have hv := forward hd j
  rw [he] at hv
  simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using ht.sub (hv.comp hφ)

private lemma triangle (w : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑' j, w j * avg (delay j (x j)) n) =
      avg (fun i => ∑ j ∈ range (i+1), w j * x j (i-j)) n := by
  rw [tsum_eq_sum (s:=range n)]
  · unfold avg
    have he (j : ℕ) : w j * ((n:ℝ)⁻¹ * ∑ i ∈ range n, delay j (x j) i) =
        (n:ℝ)⁻¹ * ∑ i ∈ range n, w j * delay j (x j) i := by
      rw [mul_left_comm,Finset.mul_sum]
    simp_rw [he]
    rw [← Finset.mul_sum,Finset.sum_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hn : i+1 ≤ n := mem_range.mp hi
    rw [← sum_subset (range_mono hn) (fun j _ hj =>
      show w j * delay j (x j) i = 0 from by
        rw [delay,ite_eq_right (by simp at hj; omega),mul_zero])]
    refine sum_congr rfl fun j hj => ?_
    rw [delay,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
  · intro j hj
    have he : ∑ i ∈ range n, delay j (x j) i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [delay,ite_eq_right (by simp only [mem_range] at hi hj; omega)]
    rw [avg,he,mul_zero,mul_zero]

/-- Averaging eliminates bounded delays in the renewal recurrence. -/
theorem invariant_average (L : Law) (hφ : Tendsto φ atTop atTop)
    {b : ℕ → ℝ} {A : ℝ} {x y : ℕ → ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ A) (hx : ∀ j n, |x j n| ≤ B)
    (he : ∀ j, Tendsto (fun n => x j n - y j n) atTop (𝓝 0))
    (hl : Tendsto (avg f ∘ φ) atTop (𝓝 a))
    (hy : ∀ j, Tendsto (avg (y j) ∘ φ) atTop (𝓝 (b j)))
    (hrec : ∀ n, L.u (n+1) * f (n+1) =
      ∑ j ∈ range (n+1), L.w j * (L.u (n-j) * x j (n-j))) :
    HasSum (fun j => L.w j * b j) a := by
  let z (j n : ℕ) := L.u n * x j n
  let D := (L.c + L.K) * B
  have hn := (abs_nonneg _).trans (hx 0 0)
  have hu := add_nonneg L.cpos.le L.bound
  have hz (j n : ℕ) : |z j n| ≤ D := by
    rw [show z j n = _ from rfl,abs_mul,abs_of_pos (L.upos _)]
    exact mul_le_mul (L.upper _) (hx j n) (abs_nonneg _) hu
  have hd (j n : ℕ) : |delay j (z j) n| ≤ D := by
    unfold delay
    split
    · exact hz _ _
    · rw [abs_zero]; exact mul_nonneg hu hn
  let F (n j : ℕ) := L.w j * avg (delay j (z j)) (φ n)
  have hb (n j : ℕ) : ‖F n j‖ ≤ L.w j * D := by
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (L.wpos _)]
    exact mul_le_mul_of_nonneg_left (avg_bound (hd j) _) (L.wpos _).le
  have ht (j : ℕ) : Tendsto (fun n => F n j) atTop (𝓝 (L.c * (L.w j * b j))) := by
    rw [mul_left_comm]
    exact (delay_avg hφ (hz j) (weighted_avg L hφ (hx j) (he j) (hy j)) j).const_mul (L.w j)
  have hs := L.normalized.summable.mul_right D
  have hc := tendsto_tsum_of_dominated_convergence hs ht (Eventually.of_forall hb)
  have ht' : Tendsto (fun n => ∑' j, F n j) atTop (𝓝 (L.c*a)) := by
    have hw := weighted_avg L hφ hf (by simp) hl
    have hb' (n : ℕ) : |L.u n * f n| ≤ (L.c+L.K)*A := by
      rw [abs_mul,abs_of_pos (L.upos _)]
      exact mul_le_mul (L.upper n) (hf n) (abs_nonneg _) hu
    have ht' := ((forward hb' 1).comp hφ).add hw
    rw [zero_add] at ht'
    refine ht'.congr fun n => ?_
    simp only [Function.comp_apply,sub_add_cancel,F,triangle]
    simp_rw [hrec]
    rfl
  apply (hasSum_mul_left_iff L.cpos.ne').mp
  have hg : Summable (fun j => L.c * (L.w j * b j)) :=
    Summable.of_norm_bounded hs (fun j => le_of_tendsto (ht j).norm
      (Eventually.of_forall fun n => hb n j))
  exact (tendsto_nhds_unique hc ht') ▸ hg.hasSum

end Kpz.ThermalCurrent.Quadratic.Endpoint

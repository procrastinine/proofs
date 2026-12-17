import Kpz.ThermalHierarchy.Tilt

/-!
# Passing field derivatives to the thermodynamic limit

For a function on rings of length n, an exponentially small change
when adding a site survives differentiation if a quadratic remainder
grows at most polynomially with n. Take a difference quotient at a
step equal to the square root of the exponential rate. Both its
finite-size error and its Taylor error remain exponentially small,
uniformly in any additional parameters.
-/

noncomputable section

open Set Filter Topology

namespace Kpz.Yangian.Periodic

variable {ι κ : Type*}

/-- A geometric bound for the change caused by adding one site. -/
def Geometric (S : Set ι) (f : ℕ → ι → ℝ) : Prop :=
  ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, |f (n+1) x - f n x| ≤ C * ρ^n

namespace Geometric

variable {f : ℕ → ι → ℝ} {S : Set ι}

lemma of_limit {u : ι → ℝ} {C ρ : ℝ} (hc : 0 ≤ C) (hp : 0 < ρ) (hr : ρ < 1)
    (he : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, |f n x - u x| ≤ C * ρ^n) : Geometric S f := by
  refine ⟨2*C,ρ,by positivity,hp,hr,?_⟩
  filter_upwards [he, (tendsto_add_atTop_nat 1).eventually he] with n hn hm
  intro x hx
  have hs := (hm x hx).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hp.le hr.le (Nat.le_succ n)) hc)
  refine (abs_sub_le (f (n+1) x) (u x) (f n x)).trans ?_
  rw [abs_sub_comm (u x), mul_assoc, two_mul]
  exact add_le_add hs (hn x hx)

theorem uniform (hf : Geometric S f) :
    TendstoUniformlyOn f (fun x => limUnder atTop fun n => f n x) atTop S := by
  obtain ⟨C,ρ,_,hp,hr,he⟩ := hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have ht : Tendsto (fun n : ℕ => C * ρ^n / (1-ρ)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hr).const_mul C).div_const (1-ρ)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop N, ht.eventually (gt_mem_nhds hε)] with n hn hε'
  intro x hx
  have hb (k : ℕ) : dist (f (k+n) x) (f (k+1+n) x) ≤ C * ρ^n * ρ^k := by
    rw [Real.dist_eq, abs_sub_comm, Nat.add_right_comm, mul_assoc, ← pow_add, add_comm n k]
    exact hN (k+n) (by omega) x hx
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric ρ (C * ρ^n) (f := fun k => f (k+n) x) hr hb)
  rw [dist_comm, ((tendsto_add_atTop_iff_nat n).mp ha).limUnder_eq]
  simpa only [zero_add] using (dist_le_of_le_geometric_of_tendsto₀
    ρ (C * ρ^n) (f := fun k => f (k+n) x) hr hb ha).trans_lt hε'

lemma limit (hf : Geometric S f) {x : ι} (hx : x ∈ S) :
    Tendsto (fun n => f n x) atTop (𝓝 (limUnder atTop fun n => f n x)) :=
  hf.uniform.tendsto_at hx

private lemma residual {a b A B x y δ C K : ℝ} (hd : 0 < δ)
    (ha : |a - A| ≤ C * δ^2) (hb : |b - B| ≤ C * δ^2)
    (hx : |a - b - δ*x| ≤ K * δ^2) (hy : |A - B - δ*y| ≤ K * δ^2) :
    |x-y| ≤ (2*C + 2*K) * δ := by
  apply le_of_mul_le_mul_left _ hd
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd]
  rw [abs_le] at ha hb hx hy ⊢
  constructor <;> linarith

private lemma slower {σ : ℝ} (hp : 0 < σ) (hr : σ < 1) (k : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ n : ℕ in atTop,
      σ^n ≤ ρ^n ∧ (n:ℝ)^k * σ^n ≤ ρ^n := by
  obtain ⟨ρ,hσ,hρ⟩ := exists_between hr
  have h := hp.trans hσ
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one k
    (div_nonneg hp.le h.le) ((div_lt_one h).mpr hσ)
  refine ⟨ρ,h,hρ,?_⟩
  filter_upwards [ht.eventually_le_const one_pos] with n hn
  refine ⟨pow_le_pow_left₀ hp.le hσ.le _, ?_⟩
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul] at hn
  exact hn

/-- The quadratic approximation can be in any chosen direction at
each parameter, and each parameter can have its own base point. -/
theorem derivative (hf : Geometric S f) {T : Set κ} (path : κ → ℝ → ι)
    (hs : ∀ x ∈ T, ∀ t ∈ Icc (0:ℝ) (1/2), path x t ∈ S)
    {g : ℕ → κ → ℝ} {K : ℝ} (hK : 0 ≤ K) (k : ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ x ∈ T, ∀ t : ℝ, 0 < t →
      |f n (path x t) - f n (path x 0) - t * g n x| ≤ K * (n:ℝ)^k * t^2) :
    Geometric T g := by
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := hf
  let σ := Real.sqrt ρ
  have hσ : 0 < σ := Real.sqrt_pos.mpr hp
  have hσ' : σ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hr)
  obtain ⟨r,hr₀,hr₁,hb⟩ := slower hσ hσ' k
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hσ.le hσ').eventually_le_const
    (show (0:ℝ)<1/2 by norm_num)
  refine ⟨2*C + 2*K*2^k,r,by positivity,hr₀,hr₁,?_⟩
  filter_upwards [he,hd,(tendsto_add_atTop_nat 1).eventually hd,hb,hl,
    eventually_ge_atTop 1] with n hn hn' hm hs' hl' hn₀
  intro x hx
  have ht := pow_pos hσ n
  have ht' : ρ^n = (σ^n)^2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hp.le]
  rw [ht'] at hn
  have hle : ((n+1:ℕ):ℝ) ≤ 2*(n:ℝ) := by
    push_cast
    linarith [show 1 ≤ (n:ℝ) by exact_mod_cast hn₀]
  have hu := residual ht (hn _ (hs x hx _ ⟨ht.le, hl'⟩)) (hn _ (hs x hx 0 (by constructor <;> norm_num)))
    (hm x hx _ ht) ((hn' x hx _ ht).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (Nat.le_succ n) : (n:ℝ) ≤ ((n+1:ℕ):ℝ)) k) hK) (by positivity))
  refine hu.trans ?_
  calc
    _ ≤ (2*C + 2 * (K * (2*(n:ℝ))^k)) * σ^n := by gcongr
    _ = 2*C*σ^n + (2*K*2^k)*((n:ℝ)^k*σ^n) := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hs'.1 (by positivity))
        (mul_le_mul_of_nonneg_left hs'.2 (by positivity))

/-- Inside an open parameter interval we can therefore differentiate
the infinite-volume expectation obtained by pointwise convergence. -/
theorem hasDerivAt {S : Set ℝ} {f : ℕ → ℝ → ℝ} (hs : IsOpen S)
    (hf : Geometric S f) (hg : Geometric S fun n => deriv (f n))
    (hd : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, DifferentiableAt ℝ (f n) x) {x : ℝ} (hx : x ∈ S) :
    HasDerivAt (fun t => limUnder atTop fun n => f n t)
      (limUnder atTop fun n => deriv (f n) x) x :=
  hasDerivAt_of_tendstoUniformlyOn hs hg.uniform
    (hd.mono fun _ hn t ht => (hn t ht).hasDerivAt) (fun _ ht => hf.limit ht) hx

theorem deriv_limit {S : Set ℝ} {f : ℕ → ℝ → ℝ} (hs : IsOpen S)
    (hf : Geometric S f) (hg : Geometric S fun n => deriv (f n))
    (hd : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, DifferentiableAt ℝ (f n) x)
    {u : ℝ → ℝ} (hu : ∀ x ∈ S, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    {x : ℝ} (hx : x ∈ S) :
    Tendsto (fun n => deriv (f n) x) atTop (𝓝 (deriv u x)) := by
  have he : u =ᶠ[𝓝 x] fun t => limUnder atTop fun n => f n t := by
    filter_upwards [hs.mem_nhds hx] with t ht
    exact (hu t ht).limUnder_eq.symm
  rw [he.deriv_eq, (hf.hasDerivAt hs hg hd hx).deriv]
  exact hg.limit hx

end Geometric
end Kpz.Yangian.Periodic

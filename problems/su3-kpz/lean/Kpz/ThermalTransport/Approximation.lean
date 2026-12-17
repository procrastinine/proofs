import Kpz.ThermalTransport.Resolve

/-!
# Representatives of countably many physical vectors

For each vector, choose local approximations whose physical errors are
small enough that even after amplification by the approximation index
the entire family is square summable. The integrable envelope then
controls all the amplified packet errors on one sequence of lengths.
-/

noncomputable section

open Filter MeasureTheory Set Kpz.Setting
open scoped Topology InnerProductSpace ENNReal

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {G : GibbsLimit η β} {α : Type*}

/-- A sequence of local approximations for each member of a family.
The same integrable function bounds the packet errors of the entire
family, after amplification by one plus the approximation index. -/
structure Approximation (G : GibbsLimit η β) (x : α → G.form.H) where
  a : α → ℕ → Loc d
  limit : ∀ i, Tendsto (fun n => G.form.embed (a i n)) atTop (𝓝 (x i))
  D : ℝ → ℝ
  nonneg : ∀ k, 0 ≤ D k
  integrable : IntegrableOn D (Ioc 0 (2*Real.pi))
  estimate : ∀ᵐ k, ∃ σ : Sampling, ∀ i n, ∀ᶠ j in atTop,
    ‖G.equilibrium.packet k (σ.index j) (x i - G.form.embed (a i n))‖^2 ≤
      D k / ((n:ℝ)+1)^2

/-- Separability of the full physical Hilbert space is unnecessary.
A single sequence of local vectors can test any given countable family. -/
theorem approximation [Nonempty α] [Countable α] (x : α → G.form.H) :
    Nonempty (G.Approximation x) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (α × ℕ)
  choose g hg using hf
  have ha (p : ℕ) : ∃ a : Loc d,
      ‖x (f p).1 - G.form.embed a‖ < (1/2 : ℝ)^p / (((f p).2 : ℝ)+1) := by
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp
      (G.form.dense (x (f p).1)) _ (show 0 < (1/2 : ℝ)^p / (((f p).2 : ℝ)+1) by positivity)
    exact ⟨a,by rwa [dist_eq_norm] at ha⟩
  choose a ha using ha
  let v (p : ℕ) :=
    (((((f p).2:ℝ)+1):ℝ):ℂ) • (x (f p).1 - G.form.embed (a p))
  have hv : Summable (fun p => ‖v p‖^2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
    intro p
    have h : ‖v p‖ ≤ (1/2:ℝ)^p := by
      rw [show v p = _ from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by positivity),mul_comm]
      exact ((lt_div_iff₀ (by positivity)).mp (ha p)).le
    exact (pow_le_of_le_one (norm_nonneg _) (h.trans
      (pow_le_one₀ (by norm_num) (by norm_num))) (by decide : 2 ≠ 0)).trans h
  let D (k : ℝ) := (G.equilibrium.envelope v k).toReal + 1
  refine ⟨fun i n => a (g (i,n)),?_,D,fun k => by unfold D; positivity,?_,?_⟩
  · intro i
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn
    have h := ha (g (i,n))
    rw [hg] at h
    rw [dist_comm,dist_eq_norm]
    exact h.trans_le ((div_le_div_of_nonneg_right
      (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)).trans hn.le)
  · simpa [D] using G.equilibrium.integrable_envelope v hv 0
  · filter_upwards [G.equilibrium.ae_envelope_finite v hv] with k hk
    obtain ⟨σ,hσ⟩ := G.equilibrium.sampling hk
    refine ⟨σ,fun i n => ?_⟩
    filter_upwards [hσ] with j hj
    have h := hj (g (i,n))
    unfold v at h
    rw [hg,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      mul_pow,mul_comm] at h
    exact (le_div_iff₀ (by positivity)).mpr h

namespace Approximation

variable {x : α → G.form.H} (A : G.Approximation x)

/-- An estimate along fixed lengths at one momentum. -/
def Good (k : ℝ) (σ : Sampling) : Prop :=
  ∀ i n, ∀ᶠ j in atTop,
    ‖G.equilibrium.packet k (σ.index j) (x i - G.form.embed (A.a i n))‖^2 ≤
      A.D k / ((n:ℝ)+1)^2

variable {A} {k : ℝ} {σ : Sampling}

theorem Good.exists_resolves (h : A.Good k σ) (i : α) :
    ∃ z, G.Resolves k σ (x i) z := by
  apply GibbsLimit.exists_resolves
  intro ε hε
  have ht : Tendsto (fun n : ℕ => A.D k / ((n:ℝ)+1)^2) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,mul_one_div,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (A.D k)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))).exists
  refine ⟨A.a i n,(h i n).mono fun j hj => ?_⟩
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hj.trans_lt hn)

end Approximation

end Kpz.ThermalTransport.GibbsLimit


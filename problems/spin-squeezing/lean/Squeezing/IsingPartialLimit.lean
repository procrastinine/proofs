module

public import Squeezing.IsingPartial

@[expose] public section

/-!
# The fifth-power threshold for pairwise phases
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}

open GuardHilbert Protection Conjecture
open Complex (I)
open MixedNoise ChargeLimit HybridGibbs Velocity.Pointer

open Filter
open scoped Topology

theorem partial_sharp {c : ℝ} (hc : 0 ≤ c) (hk : 8*c^3 < 9) :
    ∀ᶠ W : ℝ in atTop, ∀ (N : ℕ) (d : Angles N) (p t V q : ℝ),
      2 ≤ N → 0 < p → p ≤ 1 → p^2*V = W → d.Reach V →
      Witness (evolve (propagator d.H t) (Mixed.state N p 0)) q →
      c < W ^ ((2:ℝ)/3)*(p^2*q) := by
  filter_upwards [sharp_scalar hc hk] with W h
  rintro N d p t V q hn hp hb rfl hV hw
  obtain ⟨hq,he,_⟩ := d.mixed_finite hn hp hb hV hw
  exact h (p^2*q) (by positivity) he

theorem Angles.degree_le (d : Angles N) {V : ℝ} (hV : d.Reach V) (hn : 0 < N) :
    d.degree ≤ V := by
  rw [degree,div_le_iff₀ (by positivity),mul_comm V]
  refine le_trans (b:=∑ _ : Fin N, V) ?_ (by simp)
  refine Finset.sum_le_sum fun i _ => le_trans ?_ (hV i)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inl (Finset.mem_filter.mp hj).2)⟩

theorem necessary {n : ℕ → ℕ} {d : ∀ i, Angles (n i)}
    {p t q V : ℕ → ℝ}
    (hh : ∀ᶠ i in atTop, 2 ≤ n i ∧ 0 < p i ∧ p i ≤ 1 ∧ (d i).Reach (V i) ∧
      Witness (evolve (propagator (d i).H (t i)) (Mixed.state (n i) (p i) 0)) (q i))
    (hr : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun i => (d i).degree*(p i)^4) atTop atTop ∧
      Tendsto (fun i => V i*(p i)^5) atTop atTop := by
  have hd : Tendsto (fun i => (d i).degree*(p i)^4) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [hh,hr.eventually (gt_mem_nhds (by positivity : 0 < 1/(2+|x|)))]
      with i h hi
    obtain ⟨hn,hp,hb,hV,hw⟩ := h
    obtain ⟨hq,_,he⟩ := (d i).mixed_finite hn hp hb hV hw
    have h1 : p i^2 ≤ 1 := pow_le_one₀ hp.le hb
    by_contra! hx
    have hh' := mul_le_mul_of_nonneg_right (hx.le.trans (le_abs_self _)) hq
    rw [lt_div_iff₀ (by positivity)] at hi
    linarith only [he,hh',hi,mul_le_mul_of_nonneg_right h1 hq]
  refine ⟨hd,tendsto_atTop.2 fun x => ?_⟩
  have hv : Tendsto (fun i => p i^2*V i) atTop atTop := by
    apply tendsto_atTop_mono' _ _ hd
    filter_upwards [hh] with i h
    obtain ⟨hn,hp,hb,hV,_⟩ := h
    have hl := (d i).degree_le hV (by omega)
    have ht := mul_le_of_le_one_right (sq_nonneg (p i))
      (pow_le_one₀ hp.le hb (n:=2))
    rw [show (p i)^4=p i^2*p i^2 by ring,mul_comm _ (V i)]
    exact mul_le_mul hl ht (by positivity) ((d i).degree_nn.trans hl)
  have hq' := hr.pow 3
  rw [zero_pow (by decide : 3 ≠ 0)] at hq'
  filter_upwards [hh,hv.eventually (partial_sharp zero_le_one (by norm_num)),
    hq'.eventually (gt_mem_nhds (by positivity : 0 < 1/(1+x^2)))] with i h he hx
  obtain ⟨hn,hp,hb,hV,hw⟩ := h
  have h0 : 0 ≤ V i := le_trans (Nat.cast_nonneg _) (hV ⟨0,by omega⟩)
  have hq := ((d i).mixed_finite hn hp hb hV hw).1
  have hm := he _ (d i) _ (t i) (V i) _ hn hp hb rfl hV hw
  have hh' := pow_le_pow_left₀ zero_le_one hm.le 3
  rw [one_pow,mul_pow,←Real.rpow_mul_natCast (by positivity),
    show (2:ℝ)/3 * ((3:ℕ):ℝ) = 2 by norm_num,Real.rpow_two] at hh'
  rw [lt_div_iff₀ (by positivity)] at hx
  by_contra! hh''
  have hg := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh''.le 2)
    (pow_nonneg hq 3)
  linarith only [hh',hx,hg,pow_nonneg hq 3]

end Squeezing.Ising

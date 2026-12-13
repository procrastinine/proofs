import Gacs.QuantumLocal
import Gacs.PowerOutput

/-!
# A volume-independent threshold for power tails

The sum of the norms of perturbations incident to a given test from operations
of size at least `k` may decay as slowly as any power `k⁻ᵖ` with `p > 2`.
The size can be any upper bound on the number of tests affected by a gate.
A second statement expresses the condition using physical sites and stages.
-/

open Real Gacs.Toom

noncomputable section

namespace Gacs.Hybrid.Power

variable {Ω : Type*} (r : RecordBound Pt Ω)

/-- A bound on the number of incidences and on the cost at every individual test. -/
def LocalTail (p ρ : ℝ) : Prop :=
  ∃ size : ℕ → ℕ, (∀ (W : Finset Pt) (i : ℕ), r.degree W i ≤ size i) ∧
    ∀ u : Pt, ∀ k : ℕ, 1 ≤ k →
      (∑ i ∈ r.near u with k ≤ size i, r.b i) ≤ ρ / (k:ℝ)^p

theorem charge_test (W : Finset Pt) (J : Finset ℕ) :
    (∑ i ∈ J, (r.degree W i:ℝ) * r.b i) =
      ∑ u ∈ W, ∑ i ∈ J with i ∈ r.near u, r.b i := by
  have he (i : ℕ) : (r.degree W i:ℝ) * r.b i =
      ∑ u ∈ W, if i ∈ r.near u then r.b i else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_filter]

theorem choose_base {p : ℝ} (hp : 2 < p) :
    ∃ B : ℕ, 2 ≤ B ∧ rate B ≤ (B:ℝ)^p := by
  obtain ⟨B, hb⟩ := exists_nat_gt (max (2:ℝ) ((32:ℝ)^((p-2)⁻¹)))
  obtain ⟨hb, h⟩ := max_lt_iff.mp hb
  have hB : 2 ≤ B := by exact_mod_cast hb.le
  refine ⟨B, hB, ?_⟩
  have h₁ := Real.rpow_le_rpow (by positivity) h.le (sub_nonneg.mpr hp.le)
  rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by linarith : p-2 ≠ 0),
    Real.rpow_one, Real.rpow_sub (by positivity), Real.rpow_two] at h₁
  unfold rate
  nlinarith [(le_div_iff₀ (by positivity : 0 < (B:ℝ)^2)).mp h₁]

theorem decay_of_local {p ρ : ℝ} (hp : 2 < p) (hρ : 0 ≤ ρ)
    (ht : LocalTail r p ρ) {B : ℕ} (hB : 2 ≤ B) (hb : rate B ≤ (B:ℝ)^p) :
    Decay r B (ρ * rate B) := by
  obtain ⟨size, hsize, h⟩ := ht
  have hr : 1 ≤ rate B := by unfold rate; nlinarith [Nat.cast_nonneg (α := ℝ) B]
  intro W j
  rw [charge_test]
  let k := cap B j + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  have h₁ : rate B ^ j ≤ (k:ℝ)^p * rate B := by
    cases j with
    | zero =>
      simp only [k, cap, zero_add, Nat.cast_one, Real.one_rpow, one_mul, pow_zero]
      exact hr
    | succ j =>
      rw [pow_succ]
      apply mul_le_mul_of_nonneg_right _ (rate_pos B).le
      refine (pow_le_pow_left₀ (rate_pos B).le hb j).trans ?_
      rw [← Real.rpow_mul_natCast (by positivity), mul_comm p,
        Real.rpow_natCast_mul (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        (by unfold k cap; push_cast; linarith) (by linarith)
  have hsum (u : Pt) (_ : u ∈ W) :
      (∑ i ∈ r.bin W ∅ (cap B j) with i ∈ r.near u, r.b i) ≤ ρ / (k:ℝ)^p := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun i _ _ => r.nonneg i)) (h u k hk)
    intro i hi
    obtain ⟨h', hn⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hn,
      (Nat.succ_le_of_lt (Finset.mem_filter.mp h').2.2).trans (hsize W i)⟩
  refine (Finset.sum_le_card_nsmul _ _ _ hsum).trans ?_
  rw [nsmul_eq_mul, ← mul_div_assoc]
  have h₀ := rate_pos B
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (W.card:ℝ)*ρ)).trans_eq (by ring)

theorem parameters {B : ℕ} (hB : 2 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K N : ℕ) (ε : ℝ), 1 ≤ K ∧ 1 ≤ N ∧ 0 < ε ∧
       16 * B * coeff B K ε * (B+1:ℝ) ≤ 1 ∧
       (24*N:ℝ)^3 * ε + (exp (-(N:ℝ)/2) * (1-exp (-(N:ℝ)/2))⁻¹ +
        ε * (24*N*B:ℝ)^3 * (1-(1:ℝ)/8)⁻¹) ≤ δ := by
  obtain ⟨K, hK, ε₀, hε₀, hk⟩ := choose_params hB
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1:ℝ) (4/δ))
  obtain ⟨hn, hN⟩ := max_lt_iff.mp hN
  have hn' : 1 ≤ N := by exact_mod_cast hn.le
  let a := (24*N:ℝ)^3 + (24*N*B:ℝ)^3 * (1-(1:ℝ)/8)⁻¹
  have ha : 0 < a := by unfold a; norm_num; positivity
  let ε := min ε₀ (δ/2/a)
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have h₀ : ε ≤ ε₀ := min_le_left _ _
  have he : ε*a ≤ δ/2 := (le_div_iff₀ ha).mp (min_le_right _ _)
  refine ⟨K, N, ε, hK, hn', hε, ?_, ?_⟩
  · have h' : coeff B K ε ≤ coeff B K ε₀ := by
      unfold coeff
      exact add_le_add_right (mul_le_mul_of_nonneg_left h₀ (by positivity)) _
    exact le_trans (by gcongr) hk
  · have hx : 0 < exp ((N:ℝ)/2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have hz : exp (-(N:ℝ)/2) * (1-exp (-(N:ℝ)/2))⁻¹ = 1 / (exp ((N:ℝ)/2)-1) := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_eq_div_iff]
      · field_simp
      · exact sub_ne_zero.mpr (ne_of_lt
          (inv_lt_one_of_one_lt₀ (by linarith : 1 < exp ((N:ℝ)/2)))).symm
      · exact hx.ne'
    have hhalf : 1 / (exp ((N:ℝ)/2)-1) ≤ δ/2 := by
      rw [div_le_iff₀ hx]
      nlinarith [Real.add_one_le_exp ((N:ℝ)/2), (div_lt_iff₀ hδ).mp hN]
    rw [hz]
    unfold a at he
    linarith

end Gacs.Hybrid.Power

namespace Gacs.Hybrid.Power

open Real Gacs.Toom

/-- Weak enough algebraic tails at any exponent above two give uniform
single-site reliability, with no upper bound on the size of individual gates.
The quantity on the left is the Born probability in the completed circuit. -/
theorem coherent_threshold {p δ : ℝ} (hp : 2 < p) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω]
      (w : Wiring (ℤ × ℤ) Bool Ω (fun _ => necStep))
      (e : Experiment w (fun _ => true)), LocalTail e.records p ρ →
      ∀ t x, w.active t x → ‖select {a | w.record t x a = false} e.output‖ ^ 2 ≤ δ := by
  obtain ⟨B, hB, hb⟩ := choose_base hp
  obtain ⟨K, N, ε, hK, hN, hε, hk, h⟩ := parameters hB (Real.sqrt_pos.mpr hδ)
  have hr := rate_pos B
  refine ⟨ε/rate B, by positivity, ?_⟩
  intro Ω _ _ w e ht t x ha
  have hd := decay_of_local _ hp (by positivity) ht hB hb
  rw [div_mul_cancel₀ _ hr.ne'] at hd
  exact (pow_le_pow_left₀ (norm_nonneg _) ((output_bound e hB hK hN hε.le hd hk t x ha).trans h)
    2).trans_eq (Real.sq_sqrt hδ.le)

/-- Argument sets of the ordinary north-east-centre rule. -/
def NECInputs {Ω : Type*} (w : Wiring (ℤ × ℤ) Bool Ω (fun _ => necStep)) : Prop :=
  ∀ t x, w.inputs t x = {x, (x.1,x.2+1), (x.1+1,x.2)}

theorem readers {Ω : Type*} {w : Wiring (ℤ × ℤ) Bool Ω (fun _ => necStep)}
    (hi : NECInputs w) (t : ℕ) (y : ℤ × ℤ) :
    ∃ s : Finset (ℤ × ℤ), s.card ≤ 3 ∧ ∀ x, y ∈ w.inputs t x → x ∈ s := by
  refine ⟨{y, (y.1,y.2-1), (y.1-1,y.2)}, ?_, ?_⟩
  · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      ((Finset.card_insert_le ..).trans (by simp)) 1)
  · intro x h
    rw [hi] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl | rfl <;> simp

/-- The tail assumption in terms of physical support, with no factor depending on
the total number of sites or on how far apart the sites of a gate are. -/
def SiteTail {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Wiring (ℤ × ℤ) Bool Ω (fun _ => necStep)}
    (e : Experiment w (fun _ => true)) (p ρ : ℝ) : Prop :=
  ∃ s : ℕ → Finset (ℤ × ℤ), (∀ i y, w.touch i y → y ∈ s i) ∧
    ∀ t x, ∀ k : ℕ, 1 ≤ k →
      (∑ i ∈ w.atSite t x with k ≤ (s i).card, (e.c.cost i : ℝ)) ≤ ρ / (k:ℝ)^p

theorem charge_sites {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Wiring (ℤ × ℤ) Bool Ω (fun _ => necStep)}
    (e : Experiment w (fun _ => true)) (hi : NECInputs w)
    {p ρ : ℝ} (hp : 0 ≤ p) (hρ : 0 ≤ ρ) (h : SiteTail e p ρ) :
    LocalTail e.records p (4 * ρ * (4:ℝ)^p) := by
  obtain ⟨s, hs, hh⟩ := h
  refine ⟨fun i => (s i).card*4, fun W i => w.degree W i (readers hi) _ (hs i), ?_⟩
  rintro ⟨t,x⟩ k hk
  let j := (k+3)/4
  have hj : 1 ≤ j := by unfold j; omega
  have hkj : (k:ℝ) ≤ 4*j := by exact_mod_cast (by unfold j; omega : k ≤ 4*j)
  let a := fun i => if j ≤ (s i).card then e.c.cost i else 0
  have hq (u : ℕ) (y : ℤ × ℤ) :
      (↑(∑ i ∈ w.atSite u y, a i) : ℝ) ≤ ρ / (j:ℝ)^p := by
    have hb := hh u y j hj
    rw [Finset.sum_filter] at hb
    simpa [a, apply_ite] using hb
  have ha := NNReal.coe_le_coe.mpr (w.charge a t x)
  rw [NNReal.coe_add, NNReal.coe_sum, NNReal.coe_sum] at ha
  have hc : (w.inputs t x).card ≤ 3 := by
    rw [hi]
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      ((Finset.card_insert_le ..).trans (by simp)) 1)
  have hsum := Finset.sum_le_card_nsmul (w.inputs t x)
    (fun y => (↑(∑ i ∈ w.atSite t y, a i) : ℝ)) (ρ/(j:ℝ)^p) (fun y _ => hq t y)
  rw [nsmul_eq_mul] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hc : ((w.inputs t x).card:ℝ) ≤ 3) (by positivity))
  refine le_trans ?_ ((ha.trans (add_le_add hsum' (hq (t+1) x))).trans ?_)
  · rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun i h' => ?_
    have ht := w.relevant_lt (t,x) i h'
    by_cases hki : k ≤ (s i).card*4
    · have hj' : j ≤ (s i).card := by unfold j; omega
      simp [Experiment.records, a, hki, ht, hj']
    · simp [hki]
  · have hpow := Real.rpow_le_rpow (by positivity) hkj (by linarith : 0 ≤ p)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
    rw [show 3 * (ρ/(j:ℝ)^p) + ρ/(j:ℝ)^p = 4*ρ/(j:ℝ)^p by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 4 * ρ)).trans_eq (by ring)

/-- A per-site, per-stage threshold in the original site coordinates. -/
theorem site_threshold {p δ : ℝ} (hp : 2 < p) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω]
      (w : Wiring (ℤ × ℤ) Bool Ω (fun _ => necStep))
      (e : Experiment w (fun _ => true)), NECInputs w → SiteTail e p ρ →
      ∀ t x, w.active t x → ‖select {a | w.record t x a = false} e.output‖ ^ 2 ≤ δ := by
  obtain ⟨u, hu, ht⟩ := coherent_threshold hp hδ
  refine ⟨u / (4*4^p), by positivity, ?_⟩
  intro Ω _ _ w e hi hs
  have ha := charge_sites e hi (by linarith : 0 ≤ p) (by positivity) hs
  rw [show 4 * (u / (4*4^p)) * 4^p = u by field_simp] at ha
  exact ht Ω w e ha

end Gacs.Hybrid.Power

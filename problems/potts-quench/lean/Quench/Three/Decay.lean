module

public import Quench.Three.Pressure
public import Quench.Potts.Columns.Line

/-!
# Uniform Euclidean clustering at every rate below the spin gap
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three

open Real Matrix Spectral Spatial

variable {a b t L : ℝ} {ι : Type*} {N : ι → ℕ} {f : Filter ι}

variable {d β : ℝ}

theorem column_test (hd : d < 4*π/15) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ t : ℝ in atTop, 0 < ⌊L*t⌋₊ ∧
      ∀ e : ℝ, Spatial.ratio Colour e (t/velocity ell) ⌊L*t⌋₊ < exp (-d*L) := by
  have ht : Tendsto (fun L => exp ((4*π/15-d)*L)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hd))
  obtain ⟨L,hL,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    ((ratio_lead.eventually_lt_const (by norm_num : (4:ℝ) < 5)).and
      (ht.eventually (eventually_gt_atTop 5)))).exists
  have h : columnLimit L < exp (-d*L) := by
    apply lt_of_mul_lt_mul_left _ (exp_pos (4*π/15*L)).le
    rw [← exp_add,show 4*π/15*L + -d*L = (4*π/15-d)*L by ring]
    exact h₁.trans h₂
  obtain ⟨hn,hr⟩ := aspect_length hL
  refine ⟨L,hL,?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    (ratio_aspect 0 hn hL hr).eventually_lt_const h] with t hn' hv
  exact ⟨hn',fun e => by rw [ratio_shift Colour e 0];exact hv⟩

theorem blocks {n : ℕ} (hn : 0 < n) (ht : 0 < t) (hn' : (n:ℝ) ≤ L*t)
    (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ exp (-d*L)) (j : ℕ) :
    r ^ (j/n) ≤ exp (d*L)*exp (-d*(j/t)) := by
  refine (pow_le_pow_left₀ hr hr' _).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  have h₀ : (j:ℝ) ≤ ((j/n:ℕ)+1:ℝ)*n := by
    rw [mul_comm]
    exact_mod_cast le_of_lt (Nat.lt_mul_div_succ j hn)
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left hn' (by positivity))
  rw [← mul_assoc] at h₁
  have h₂ := (div_le_iff₀ ht).mpr h₁
  linarith [mul_le_mul_of_nonneg_left h₂ hd.le]

theorem thermal_test (hd : 0 < d) (hd' : d < 4*π/15) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ β : ℝ in atTop, 0 < β ∧
      ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ A * (velocity ell*β) ∧
        ∀ e : ℝ, Spatial.ratio Colour e β n < 1 ∧
          ∀ j : ℕ, Spatial.ratio Colour e β n ^ (j/n) ≤
            exp (d*A) * exp (-d * (j/(velocity ell*β))) := by
  obtain ⟨A,hA,h⟩ := column_test hd'
  have hv := velocity_pos ell_pos.le ell_upper
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_gt_atTop 0,(tendsto_id.const_mul_atTop hv).eventually h]
    with β hβ hx
  simp only [id_eq,mul_div_cancel_left₀ _ hv.ne'] at hx
  have h₁ := Nat.floor_le (show 0 ≤ A*(velocity ell*β) by positivity)
  refine ⟨hβ,_,hx.1,h₁, fun e => ⟨(hx.2 e).trans (exp_lt_one_iff.mpr ?_),
    blocks hx.1 (by positivity) h₁ hd (ratio_nonneg Colour hβ.le e hx.1) (hx.2 e).le⟩⟩
  rw [neg_mul]
  exact neg_lt_zero.mpr (by positivity)

/-- The constants work for all splittings of inverse temperature, including
equal time, and all centred preparations and bounded readouts. -/
theorem line_clustering (hd : 0 < d) (hd' : d < 4*π/15) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → t+u = β → ∀ e : ℝ,
      ∀ g h : Colour → ℝ, (∑ c, g c) = 0 →
        (∀ c, |g c| ≤ 1) → (∀ c, |h c| ≤ 1) → ∀ j : ℕ,
          |line e t u g h j| ≤ C * exp (-d * (j/(velocity ell*β))) := by
  obtain ⟨A,hA,h⟩ := thermal_test hd hd'
  refine ⟨exp (d*A),exp_pos _,?_⟩
  filter_upwards [h] with β hβ
  obtain ⟨_,n,hn,_,he⟩ := hβ
  rintro t u ht hu rfl e g k hg hh hk j
  exact (line_decay ht hu e zero_le_one zero_le_one hh hk hg hn (he e).1 j).trans
    (by simpa using (he e).2 j)


theorem exterior_clustering (hd : 0 < d) (hd' : d < 4*π/15) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → t+u = β → ∀ e : ℝ,
      ∀ g h : Colour → ℝ, (∀ c, |g c| ≤ 1) → (∀ c, |h c| ≤ 1) →
      ∀ j m : ℕ, (j:ℝ) + A*(velocity ell*β) ≤ m →
          |read e t u g h j m - line e t u g h j| ≤
            C * exp (-d * (((m-j:ℕ):ℝ)/(velocity ell*β))) := by
  obtain ⟨A,hA,h⟩ := thermal_test hd hd'
  refine ⟨A,2*exp (d*A),hA,by positivity,?_⟩
  filter_upwards [h] with β hβ
  obtain ⟨_,n,hn,hn',he⟩ := hβ
  rintro t u ht hu rfl e g k hh hk j m hm
  have hN : j+n ≤ m := by
    exact_mod_cast (add_le_add (le_refl (j:ℝ)) hn').trans hm
  refine (Spatial.line_error ht hu e zero_le_one zero_le_one hh hk hn (he e).1 hN).trans ?_
  rw [one_mul,mul_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((he e).2 _) (by norm_num)
end Quench.Potts.Three
end

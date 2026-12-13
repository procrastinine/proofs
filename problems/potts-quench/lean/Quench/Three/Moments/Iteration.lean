module

public import Quench.Three.Moments.Height

/-!
# Uniform real field bounds from a curvature bound at large sizes
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Real SpinTorus Spectral Modular FK Spatial.Field
open scoped Classical

variable {f : Colour → ℝ} {n j K : ℕ} {β U r B D t : ℝ}
local notation "A" => meanSpin normalization

namespace Point

variable {τ : ℝ}

theorem field_choice (f : Colour → ℝ) (N : ℕ) (W : ℝ) :
    ∃ s : ℝ, 0 < s ∧ s*W ≤ 1 ∧ ∀ n, n < N → ∀ i, s*|scale f n * f i| ≤ 1 := by
  have hb (a : ℝ) : ∀ᶠ s : ℝ in 𝓝[>] 0, s*a ≤ 1 := by
    have he := (continuous_id.mul (continuous_const (y := a))).continuousAt (x := (0:ℝ))
    exact (he.eventually (ge_mem_nhds (by simp : id (0:ℝ)*a < 1))).filter_mono nhdsWithin_le_nhds
  have h : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ n ∈ range N, ∀ i, s*|scale f n*f i| ≤ 1 := by
    rw [Finset.eventually_all]
    intro n _
    rw [eventually_all]
    exact fun _ => hb _
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,h₀,h₁⟩ := (hp.and ((hb W).and h)).exists
  exact ⟨s,hs,h₀,fun n hn => h₁ _ (mem_range.mpr hn)⟩

theorem curvature (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hu : 1 ≤ U) (hk : 0 < K) (hz : Uniform U K) :
    ∃ V : ℝ, 0 < V ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ τ, Match τ n →
      ∀ s t D : ℝ, |t| ≤ s/2 → square f τ n s ≤ D → square f τ n (-s) ≤ D →
        square f τ n t ≤ U + |t| * (8*V + (D+D)) := by
  obtain ⟨R,hR,h⟩ := site_bound hf hv
  have hU : 0 < U := zero_lt_one.trans_le hu
  refine ⟨U*R+1,by positivity,?_⟩
  filter_upwards [h] with n hh
  intro _ τ ht s t D h₁ h₂ h₃
  have hn := NeZero.pos n
  have hβ := ht.1
  have hp : 0 < (n:ℝ)*τ := by positivity
  have ha := full_positive hf hv n hn
  have hZ := hz.diagonal hk hn ht
  have he := mul_le_mul_of_nonneg_left (hh _ hp ht.2.2.2) (Kubo.partition_pos Colour n (n*τ)).le
  have hc := mul_le_mul_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_right hZ (by positivity))) (sq_nonneg (scale f n))
  have heq : U * (R * A f n) * scale f n ^ 2 = U*R := by
    rw [scale,inv_pow,sq_sqrt ha.le]
    field_simp
  rw [heq] at hc
  exact (Spatial.Field.small hp hf (by positivity : 0 ≤ U*R+1)
    (hc.trans_lt (lt_add_one _)) h₁ h₂ h₃).trans (add_le_add hZ le_rfl)

theorem iterate (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ s D : ℝ, 0 < s ∧ 0 < D ∧ ∀ n : ℕ, ∀ [NeZero n], ∀ τ, Match τ n →
      ∀ y, |y| ≤ s → square f τ n y ≤ D := by
  obtain ⟨K,hk,h⟩ := contracting hf hv
  obtain ⟨U,hu,hz⟩ := static_partition hk
  change Uniform U K at hz
  obtain ⟨V,hv',hv₀⟩ := curvature hf hv hu hk hz
  obtain ⟨M,hM⟩ := eventually_atTop.mp hv₀
  have hU : 0 < U := zero_lt_one.trans_le hu
  let D := max (exp 1*U) (height U ^ (K+1))
  have hD : 0 < D := lt_max_of_lt_left (by positivity)
  obtain ⟨s,hs,ha,hb⟩ := field_choice f (K*(M+1)) (8*V+(D+D))
  refine ⟨s,D,hs,hD,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro _ τ ht y hy
    have hn := NeZero.pos n
    have hβ := ht.1
    rcases lt_or_ge n (K*(M+1)) with he|he
    · apply le_max_of_le_left
      refine (Spatial.Field.base (t := y) (by positivity : 0 ≤ (n:ℝ)*τ) (scale f n) n f (D := 1) ?_).trans
        (mul_le_mul_of_nonneg_left (hz.diagonal hk hn ht) (exp_pos _).le)
      intro i
      rw [mul_assoc]
      exact (le_abs_self _).trans (by rw [abs_mul];exact
        (mul_le_mul_of_nonneg_right hy (abs_nonneg _)).trans (hb n he i))
    have hk' : K ≤ n := (Nat.le_mul_of_pos_right K (by omega : 0 < M+1)).trans he
    obtain ⟨j,hj,hjn,hnj,hc⟩ := h n hk'
    have hm := Nat.le_of_mul_le_mul_left (he.trans hnj) hk
    let : NeZero j := ⟨hj.ne'⟩
    have ht' := ht.down hj hjn.le
    obtain ⟨t,ht₀,h₀⟩ := step hf hv hu hk hz ht y hjn hnj hc
    have hy' : |t| ≤ s/2 := ht₀.trans (by linarith)
    have h₁ := ih j hjn τ ht'
    have h₂ := hM j (by omega) τ ht' s t D hy'
      (h₁ s (abs_of_pos hs).le) (h₁ (-s) (by rw [abs_neg,abs_of_pos hs]))
    exact le_max_of_le_right (h₀ (h₂.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right (by linarith : |t| ≤ s) (by positivity)).trans ha))))

end Point

end Quench.Potts.Three.Magnetic
end

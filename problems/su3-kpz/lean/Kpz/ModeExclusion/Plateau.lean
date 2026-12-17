import Kpz.ModeExclusion.GridCumulant

/-!
# A lower bound from a single almost conserved vector

Take the spatial limit before the time limit. If an observable
has static overlap c with an almost conserved normalized spatial
sum of norm σ, its late covariance cannot stay below c²/σ².
It suffices to compare a fixed finite number of well-separated
observation times before taking the spatial limit.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : ℝ → H} {U : ℝ → H →ₗᵢ[ℝ] H} {r M : ℝ}

/-- The witness may depend on the spatial window N. -/
structure Witness (U : ℝ → H →ₗᵢ[ℝ] H) (A : ℝ → H) (Y : ℕ → H) (c σ : ℝ) : Prop where
  bound : ∀ N, ‖Y N‖ ≤ σ
  static : Tendsto (fun N => ⟪pulse A N,Y N⟫) atTop (𝓝 c)
  conserved : ∀ t, 0 ≤ t → Tendsto (fun N => ‖U t (Y N)-Y N‖) atTop (𝓝 0)

lemma norm_sparse (V : ℕ → H) (m : ℕ) {a : ℝ}
    (hM : ∀ i, ‖V i‖^2 ≤ M)
    (h : ∀ i ∈ range m, ∀ j ∈ range m, j < i → ⟪V i,V j⟫ ≤ a) :
    ‖∑ i ∈ range m, V i‖^2 ≤ (m:ℝ) * (M-a) + (m:ℝ)^2*a := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  have he : (m:ℝ) * (M-a) + (m:ℝ)^2*a =
      ∑ _i ∈ range m, (M-a + m*a) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    ring
  rw [he]
  refine sum_le_sum fun i hi => ?_
  rw [inner_sum,show M-a = ∑ j ∈ range m, if j=i then M-a else 0 by simp [hi],
    show m*a = ∑ _j ∈ range m, a by simp [nsmul_eq_mul],← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rcases lt_trichotomy i j with e | e | e
  · rw [ite_eq_right e.ne',zero_add,real_inner_comm]
    exact h j hj i hi e
  · subst j
    rw [ite_eq_left rfl,sub_add_cancel,real_inner_self_eq_norm_sq]
    exact hM _
  · rw [ite_eq_right e.ne,zero_add]
    exact h i hi j hj e

namespace Witness

variable {c σ a : ℝ} {Y : ℕ → H} (h : Witness U A Y c σ) (ha : WhiteBlock A 1 M)
include h ha

lemma pairing {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N => ⟪U t (pulse A N),Y N⟫) atTop (𝓝 c) := by
  have h₀ := (h.conserved _ ht).const_mul (Real.sqrt M)
  rw [mul_zero] at h₀
  have hs : Tendsto (fun N => ⟪U t (pulse A N),U t (Y N)-Y N⟫) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun N => ?_) h₀
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [LinearIsometry.norm_map]
    exact Real.le_sqrt_of_sq_le (pulse_norm ha N)
  simpa only [inner_sub_right,LinearIsometry.inner_map_map,sub_sub_cancel,sub_zero]
    using h.static.sub hs

theorem covariance_lower (hh : Homogeneous U A A)
    (hb : ∀ᶠ t : ℕ in atTop, ∀ᶠ N in atTop, pairGrid U A A t N ≤ a) :
    c^2 ≤ a*σ^2 := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 hb
  have small (m : ℕ) : ((m:ℝ)*c)^2 ≤ ((m:ℝ)*(M-a)+(m:ℝ)^2*a)*σ^2 := by
    let V := fun N i => U (↑(i*T) : ℝ) (pulse A N)
    have ht : Tendsto (fun N => ⟪∑ i ∈ range m, V N i,Y N⟫) atTop (𝓝 ((m:ℝ)*c)) := by
      simp only [sum_inner]
      rw [show (m:ℝ)*c = ∑ _i ∈ range m, c by simp [nsmul_eq_mul]]
      exact tendsto_finsetSum _ fun i _ => h.pairing ha (by positivity)
    apply le_of_tendsto (ht.pow 2)
    have he : ∀ᶠ N in atTop, ∀ i ∈ range m, ∀ j ∈ range m, j < i → ⟪V N i,V N j⟫ ≤ a := by
      refine (eventually_all_finset _).2 fun i _ =>
        (eventually_all_finset _).2 fun j _ => ?_
      by_cases hji : j < i
      · have h₁ : T ≤ (i-j)*T := Nat.le_mul_of_pos_left T (by omega)
        filter_upwards [hT _ h₁] with N hN _
        unfold V
        rw [show (↑(i*T) : ℝ) = (↑(j*T) : ℝ) + ↑((i-j)*T) by
          exact_mod_cast (show i*T = j*T+(i-j)*T by rw [← add_mul,Nat.add_sub_of_le hji.le]),
          hh.pulse (by positivity) (by positivity)]
        exact hN
      · exact Eventually.of_forall fun _ h => (hji h).elim
    filter_upwards [he] with N he
    have h₁ := norm_sparse (V N) m (M:=M) (fun i => by
      unfold V
      rw [LinearIsometry.norm_map]
      exact pulse_norm ha N) he
    have h₂ : ‖Y N‖^2 ≤ σ^2 := by gcongr; exact h.bound _
    refine le_trans ?_ (mul_le_mul h₁ h₂ (sq_nonneg _) ((sq_nonneg _).trans h₁))
    rw [← mul_pow]
    exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))
  by_contra! hn
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 ((M-a)*σ^2/(c^2-a*σ^2)))
  have hp : 0 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  have ht := (div_lt_iff₀ (sub_pos.mpr hn)).mp ((le_max_right _ _).trans_lt hm)
  linarith only [small m,mul_lt_mul_of_pos_left ht hp]

end Witness
end Kpz.ModeExclusion

import Kpz.ModeExclusion.GridTransfer

/-!
# Averaging over observation times

The two limits are successive. First enlarge the spatial window
at fixed observation times, then let the number of times tend to
infinity. A finite number of short lags has vanishing total weight.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : ℝ → H} {U : ℝ → H →ₗᵢ[ℝ] H} {r M : ℝ}

def lagAverage (g : ℕ → ℕ → ℝ) (T N : ℕ) : ℝ :=
  (∑ i ∈ range T, ∑ j ∈ range T, g (Nat.dist i j) N) / (T:ℝ)^2

def UpperZero (g : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ᶠ N in atTop, g t N ≤ ε

def LowerGrid (b : ℝ) (g : ℕ → ℕ → ℝ) : Prop :=
  ∀ a < b, ∀ᶠ t in atTop, ∀ᶠ N in atTop, a ≤ g t N

/-- There is no need to measure the cumulant at lag zero. -/
def spatial (F : Kernel) (t N : ℕ) : ℝ := if t = 0 then 0 else grid (F t) N

def sumTest (F : Kernel) : ℕ → ℕ → ℝ := lagAverage (spatial F)

lemma LowerGrid.not_upper {b : ℝ} {g : ℕ → ℕ → ℝ} (h : LowerGrid b g) (hb : 0 < b) :
    ¬UpperZero g := by
  intro he
  obtain ⟨_,h₁,h₂⟩ := ((h (b/2) (by linarith)).and (he (b/4) (by linarith))).exists
  obtain ⟨_,h₃,h₄⟩ := (h₁.and h₂).exists
  linarith

private lemma short_lags (T L i : ℕ) :
    ((range T).filter (fun j => Nat.dist i j < L)).card ≤ 2*L+1 := by
  have hs : (range T).filter (fun j => Nat.dist i j < L) ⊆ Icc (i-L) (i+L) := by
    intro j hj
    rw [mem_Icc]
    have he := (mem_filter.mp hj).2
    rcases le_total i j with hh | hh
    · rw [Nat.dist_eq_sub_of_le hh] at he
      omega
    · rw [Nat.dist_eq_sub_of_le_right hh] at he
      omega
  exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)

theorem UpperZero.average {g : ℕ → ℕ → ℝ} (h : UpperZero g)
    (hm : ∀ t N, g t N ≤ M) : UpperZero (lagAverage g) := by
  intro ε hε
  obtain ⟨L,hL⟩ := eventually_atTop.mp (h (ε/2) (half_pos hε))
  let m := ((2*L+1:ℕ):ℝ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (m*|M|/(ε/2))),eventually_gt_atTop (0:ℕ)] with T hT hp
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hp
  have he : ∀ᶠ N in atTop, ∀ i ∈ range T, ∀ j ∈ range T, L ≤ Nat.dist i j →
      g (Nat.dist i j) N ≤ ε/2 := by
    refine (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun j _ => ?_
    by_cases hd : L ≤ Nat.dist i j
    · filter_upwards [hL _ hd] with _ h _
      exact h
    · exact Eventually.of_forall fun _ hh => (hd hh).elim
  filter_upwards [he] with N hN
  have hex : ε*(T:ℝ)^2 = ∑ _i ∈ range T, ε*T := by
    rw [sum_const,card_range,nsmul_eq_mul]
    ring
  rw [lagAverage,div_le_iff₀ (by positivity),hex]
  refine sum_le_sum fun i hi => ?_
  have hs : ∑ j ∈ range T, g (Nat.dist i j) N ≤
      ∑ j ∈ range T, (ε/2 + if Nat.dist i j < L then |M| else 0) := by
    refine sum_le_sum fun j hj => ?_
    split
    · exact (hm _ _).trans ((le_abs_self M).trans (by linarith))
    · rename_i hd
      rw [add_zero]
      exact hN i hi j hj (le_of_not_gt hd)
  refine hs.trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  have hc : (((range T).filter fun j => Nat.dist i j < L).card:ℝ) ≤ m := by
    unfold m
    exact_mod_cast short_lags T L i
  have ht := (div_lt_iff₀ (half_pos hε)).mp hT
  linarith only [ht,mul_le_mul_of_nonneg_right hc (abs_nonneg M)]

def selfGrid (U : ℝ → H →ₗᵢ[ℝ] H) (A : ℝ → H) (t N : ℕ) := pairGrid U A A t N

theorem Homogeneous.time_norm (h : Homogeneous U A A) (T N : ℕ) :
    lagAverage (selfGrid U A) T N =
      ‖∑ i ∈ range T, U i (ModeExclusion.pulse A N)‖^2 / (T:ℝ)^2 := by
  have he (i j : ℕ) (hji : j ≤ i) :
      selfGrid U A (Nat.dist i j) N = ⟪U i (ModeExclusion.pulse A N), U j (ModeExclusion.pulse A N)⟫ := by
    rw [selfGrid,Nat.dist_eq_sub_of_le_right hji,← h.pulse (s:=(j:ℝ)) (by positivity)
      (by positivity),Nat.cast_sub hji,add_sub_cancel]
  rw [lagAverage,← real_inner_self_eq_norm_sq,sum_inner]
  refine congrArg (· / (T:ℝ)^2) (sum_congr rfl fun i _ => ?_)
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases le_total j i with hh | hh
  · exact he i j hh
  · rw [Nat.dist_comm,he j i hh,real_inner_comm]

theorem Witness.time_lower {Y : ℕ → H} {c σ : ℝ}
    (h : Witness U A Y c σ) (ha : WhiteBlock A 1 M) (hh : Homogeneous U A A)
    (hs : 0 < σ) :
    LowerGrid (c^2/σ^2) (lagAverage (selfGrid U A)) := by
  intro b hb
  filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
  have hp : 0 < (T:ℝ) := by exact_mod_cast hT
  let V := fun N => ∑ i ∈ range T, U i (ModeExclusion.pulse A N)
  have ht : Tendsto (fun N => ⟪V N,Y N⟫) atTop (𝓝 ((T:ℝ)*c)) := by
    simp only [V,sum_inner]
    rw [show (T:ℝ)*c = ∑ _i ∈ range T, c by simp [nsmul_eq_mul]]
    exact tendsto_finsetSum _ fun i _ => h.pairing ha (by positivity)
  have h₀ : b*(T:ℝ)^2*σ^2 < ((T:ℝ)*c)^2 := by
    have h₁ := (lt_div_iff₀ (by positivity)).mp hb
    linarith only [mul_lt_mul_of_pos_left h₁ (sq_pos_of_pos hp)]
  filter_upwards [(ht.pow 2).eventually (lt_mem_nhds h₀)] with N hN
  rw [hh.time_norm,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
  refine hN.le.trans ?_
  rw [← mul_pow]
  apply sq_le_sq.mpr
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (h.bound N)
    (norm_nonneg (V N))).trans (le_abs_self _))

end Kpz.ModeExclusion

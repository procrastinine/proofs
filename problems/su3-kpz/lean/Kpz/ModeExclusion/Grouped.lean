import Kpz.ModeExclusion.GroupTail

/-!
# Summing over the translated groups

At any fixed time, discard the incomplete group at the right
boundary and estimate its error in second mean. For every initial
group the final groups have distinct labels. This is all that is
needed from stationarity and the choice of origin for the drift.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : ℝ → H} {U : ℝ → H →ₗᵢ[ℝ] H} {r M : ℝ}

def grouped (A : ℝ → H) (p i : ℕ) :=
  (Real.sqrt p)⁻¹ • ∑ l ∈ range p, A (↑(i*p+l))

def trimmed (A : ℝ → H) (p N : ℕ) :=
  (Real.sqrt N)⁻¹ • ∑ l ∈ range (N/p*p), A l

/-- Labels may incorporate translation, reflection or a change of
the origin. Their only role in the estimate is to count each offset
at most once. -/
def Matches (A B : ℝ → H) (p : ℕ) (b : ℤ → ℝ) : Prop :=
  ∀ i : ℕ, ∃ φ : ℕ → ℤ, Function.Injective φ ∧
    ∀ j : ℕ, ⟪grouped A p j,grouped B p i⟫ = b (φ j)

lemma grouped_blocks (A : ℝ → H) {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ∑ l ∈ range (m*p), A l = Real.sqrt p • ∑ i ∈ range m, grouped A p i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,sum_range_succ,smul_add,← ih,grouped,
      smul_inv_smul₀ (by positivity : Real.sqrt p ≠ 0)]

lemma raw_window (ha : WhiteBlock A 1 M) (s : Finset ℕ) :
    ‖∑ l ∈ s, A l‖^2 ≤ (s.card:ℝ)*M := by
  rw [orthogonal_sum (fun _ _ h => ha.pairwise h)]
  exact (sum_le_sum (g:=fun _ => M) (fun _ _ => ha.bound _)).trans
    (by rw [sum_const,nsmul_eq_mul])

lemma trimmed_norm (ha : WhiteBlock A 1 M) (p N : ℕ) :
    ‖trimmed A p N‖ ≤ Real.sqrt M := by
  have hm := ha.nonnegative
  apply Real.le_sqrt_of_sq_le
  by_cases hn : N=0
  · simpa [trimmed,hn] using hm
  have hp : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [trimmed,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hp.le,
    ← div_eq_inv_mul,div_le_iff₀ hp,mul_comm M]
  refine (raw_window ha _).trans ?_
  rw [card_range]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self N p) hm

lemma trim_error (ha : WhiteBlock A 1 M) {p : ℕ} (hp : 0 < p) :
    Tendsto (fun N => ‖pulse A N - trimmed A p N‖) atTop (𝓝 0) := by
  let s := fun N => Ico (N/p*p) N
  have h (N : ℕ) : ‖∑ l ∈ s N, A l‖ ≤ Real.sqrt ((p:ℝ)*M) := by
    apply Real.le_sqrt_of_sq_le
    refine (raw_window ha _).trans ?_
    apply mul_le_mul_of_nonneg_right _ ha.nonnegative
    unfold s
    rw [Nat.card_Ico,← Nat.mod_eq_sub_div_mul]
    exact_mod_cast (Nat.mod_lt N hp).le
  refine (small_transfer (X:=fun N => ∑ l ∈ s N, A l) h).congr'
    (Eventually.of_forall fun N => ?_)
  dsimp only
  rw [pulse,trimmed,← smul_sub,← sum_range_add_sum_Ico _ (Nat.div_mul_le_self N p),add_sub_cancel_left]

lemma trim_pair (ha : WhiteBlock A 1 M) (hb : WhiteBlock B 1 M)
    {p : ℕ} (hp : 0 < p) :
    Tendsto (fun N => ⟪pulse A N,pulse B N⟫ - ⟪trimmed A p N,trimmed B p N⟫)
      atTop (𝓝 0) := by
  have ht := ((trim_error ha hp).mul_const (Real.sqrt M)).add
    ((trim_error hb hp).const_mul (Real.sqrt M))
  rw [mul_zero,zero_mul,add_zero] at ht
  refine squeeze_zero_norm' (Eventually.of_forall fun N => ?_) ht
  rw [Real.norm_eq_abs,show ⟪pulse A N,pulse B N⟫ - ⟪trimmed A p N,trimmed B p N⟫ =
    ⟪pulse A N-trimmed A p N,pulse B N⟫ + ⟪trimmed A p N,pulse B N-trimmed B p N⟫ by
      rw [inner_sub_left,inner_sub_right]; ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (pulse_norm hb _)) (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (trimmed_norm ha p N) (norm_nonneg _))))

theorem Matches.bound {p : ℕ} {b : ℤ → ℝ} (h : Matches A B p b) (hp : 0 < p)
    (hs : Summable fun j => |b j|) (N : ℕ) :
    |⟪trimmed A p N,trimmed B p N⟫| ≤ ∑' j, |b j| := by
  let S := ∑' j, |b j|
  have hS : 0 ≤ S := tsum_nonneg fun _ => abs_nonneg _
  by_cases hn : N = 0
  · simpa [trimmed,hn] using hS
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he (i : ℕ) : |⟪∑ j ∈ range (N/p), grouped A p j,grouped B p i⟫| ≤ S := by
    obtain ⟨φ,hφ,hb⟩ := h i
    rw [sum_inner]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hh := hs.sum_le_tsum ((range (N/p)).image φ) (fun _ _ => abs_nonneg _)
    rw [sum_image (hφ.injOn)] at hh
    simpa only [hb] using hh
  have hu : |⟪∑ j ∈ range (N/p), grouped A p j,∑ i ∈ range (N/p), grouped B p i⟫| ≤
      ((N/p:ℕ):ℝ)*S := by
    rw [inner_sum]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => he i)).trans
      (by rw [sum_const,card_range,nsmul_eq_mul]))
  rw [trimmed,trimmed,grouped_blocks A hp,grouped_blocks B hp,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,
    real_inner_smul_right,← mul_assoc,← sq,inv_pow,Real.sq_sqrt hN.le,
    ← mul_assoc (Real.sqrt p),Real.mul_self_sqrt (by positivity),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)),← div_eq_inv_mul,div_le_iff₀ hN]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (p:ℝ))).trans ?_
  rw [← mul_assoc,mul_comm (p:ℝ),mul_comm _ (N:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self N p) hS

theorem GroupLaw.small {p : ℕ → ℕ} {b : ℕ → ℤ → ℝ} (h : GroupLaw p b)
    {V W : ℕ → ℝ → H} (ha : ∀ n, WhiteBlock (V n) 1 M) (hb : ∀ n, WhiteBlock (W n) 1 M)
    (he : ∀ᶠ t in atTop, Matches (V t) (W t) (p t) (b t)) :
    UpperZero (fun t N => |⟪pulse (V t) N,pulse (W t) N⟫|) := by
  intro ε hε
  obtain ⟨hs,ht⟩ := h.total
  filter_upwards [hs,ht.eventually (gt_mem_nhds (half_pos hε)),
    he,h.grows.eventually (eventually_gt_atTop 0)] with t h₁ h₂ h₃ hp
  filter_upwards [Metric.tendsto_nhds.mp (trim_pair (ha t) (hb t) hp) _ (half_pos hε)]
    with N hN
  rw [Real.dist_eq,sub_zero] at hN
  have hu := (h₃.bound hp h₁ N).trans h₂.le
  linarith only [hN,hu,abs_sub_abs_le_abs_sub ⟪pulse (V t) N,pulse (W t) N⟫
    ⟪trimmed (V t) (p t) N,trimmed (W t) (p t) N⟫]

end Kpz.ModeExclusion

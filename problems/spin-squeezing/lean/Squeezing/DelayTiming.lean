module

public import Squeezing.QuarticRevival

@[expose] public section

/-!
# Setting many charge phases with a single observation time

Correct the highest power first. Each subsequent correction changes
that power through the ratio of two frequencies. The estimate includes
both signs of every frequency and permits a half-integer charge.
-/

noncomputable section
namespace Squeezing.Delay
open ChainOperators Exchange GuardHilbert Conjecture ChargeWave SpinBath
open Real
open scoped InnerProductSpace
variable {N d : ℕ} {x y t h e p w : ℝ} {E b : ℕ → ℝ}


theorem forward_pos (he : 0 < e) (hp : 0 < p) (x b : ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ p / |e| ∧ ∃ k : ℤ, x + s*e - b = k*p := by
  let k := ⌈(x-b)/p⌉
  have h₁ : x-b ≤ k*p := (div_le_iff₀ hp).mp (Int.le_ceil _)
  have h₂ : (k:ℝ)*p ≤ x-b+p := by
    have hh := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one ((x-b)/p)).le hp.le
    rw [add_mul,one_mul,div_mul_cancel₀ _ hp.ne'] at hh
    exact hh
  refine ⟨(k*p-(x-b))/e, div_nonneg (sub_nonneg.mpr h₁) he.le, ?_, k, ?_⟩
  · rw [abs_of_pos he]
    exact div_le_div_of_nonneg_right (by linarith only [h₂]) he.le
  rw [div_mul_cancel₀ _ he.ne']
  ring

theorem forward (he : e ≠ 0) (hp : 0 < p) (x b : ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ p / |e| ∧ ∃ k : ℤ, x + s*e - b = k*p := by
  rcases lt_or_gt_of_ne he with hh|hh
  · obtain ⟨s,hs,h,k,hk⟩ := forward_pos (neg_pos.mpr hh) hp (-x) (-b)
    rw [abs_neg] at h
    exact ⟨s,hs,h,-k,by push_cast; linarith only [hk]⟩
  exact forward_pos hh hp x b

/-- The first coefficient multiplies the first power of the half-integer charge. -/
def period (j : ℕ) := 2*π*(2:ℝ)^(j+1)
def budget (E : ℕ → ℝ) (d : ℕ) := ∑ i ∈ Finset.range d, period i / |E i|

theorem period_pos (j : ℕ) : 0 < period j := by unfold period; positivity

def SetAt (E b : ℕ → ℝ) (d : ℕ) (t : ℝ) :=
  ∀ j < d, ∃ k : ℤ, |t*E j - b j - k*period j| ≤ budget E j * |E j|

theorem advance {u : ℝ} {j : ℕ} (hu : u ≤ t) (ht : t ≤ u + budget E j)
    (hk : ∃ k : ℤ, u*E j-b j = k*period j) :
    ∃ k : ℤ, |t*E j-b j-k*period j| ≤ budget E j * |E j| := by
  obtain ⟨k,hk⟩ := hk
  refine ⟨k,?_⟩
  rw [←hk,show t*E j-b j-(u*E j-b j) = (t-u)*E j by ring,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hu)]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (abs_nonneg _)

theorem timing (he : ∀ i < d, E i ≠ 0) (b : ℕ → ℝ) (t : ℝ) :
    ∃ T : ℝ, t ≤ T ∧ T ≤ t + budget E d ∧ SetAt E b d T := by
  induction d generalizing t with
  | zero =>
    refine ⟨t,le_rfl,by simp [budget],?_⟩
    intro j hj
    omega
  | succ d ih =>
    obtain ⟨s,hs,hb,hk⟩ := forward (he d (Nat.lt_succ_self _)) (period_pos d) (t*E d) (b d)
    obtain ⟨T,h₁,h₂,h₃⟩ := ih (fun i hi => he i (Nat.lt_succ_of_lt hi)) (t+s)
    refine ⟨T,(le_add_of_nonneg_right hs).trans h₁,?_,?_⟩
    · rw [budget,Finset.sum_range_succ,←budget]
      linarith only [hb,h₂]
    intro j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with hj'|hj'
    · subst j
      exact advance h₁ h₂ (by rw [add_mul]; exact hk)
    exact h₃ j hj'

/-- Start at the time fixed by the leading coefficient and pay only
for corrections of lower coefficients. -/
theorem from_top (he : ∀ i < d, E i ≠ 0) (ht : t*E d = b d) :
    ∃ T : ℝ, t ≤ T ∧ T ≤ t+budget E d ∧ SetAt E b (d+1) T := by
  obtain ⟨T,h₁,h₂,h₃⟩ := timing he b t
  refine ⟨T,h₁,h₂,?_⟩
  intro j hj
  rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with hj'|hj'
  · subst j
    exact advance h₁ h₂ ⟨0,by simp [ht]⟩
  exact h₃ j hj'

end Squeezing.Delay

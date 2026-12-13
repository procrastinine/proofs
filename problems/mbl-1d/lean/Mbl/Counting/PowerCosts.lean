module

public import Mbl.Counting.PowerDecay

/-!
# From the comparison at the second cut to uniform power decay

The remote cut can be taken at an arbitrarily large fixed multiple
of the averaging time. Its phase can be chosen arbitrarily small.
These two choices make the feedback into the angular and current
costs small. The constant on the dyadic loss may grow without limit
as the phase and the distance are changed.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.PowerCosts

open Real

/-- The transfer weight, the sum of both costs per unit time,
and the inverse time. -/
def budget (b h : ℕ → ℝ) (n : ℕ) := b n + h n / 2^n + 1/2^n

private theorem tune {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hs : ε ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∃ m : ℕ, 1 ≤ m ∧
        C * (κ + 1 / √(m:ℝ)) ≤ ε/4 := by
  let κ := ε / (8 * (C+1))
  have hk : 0 < κ := by unfold κ; positivity
  have hk' : κ ≤ 1 := (div_le_iff₀ (by positivity : 0 < 8*(C+1))).mpr (by linarith)
  obtain ⟨m,hm⟩ := exists_nat_gt ((1/κ)^2)
  have hp : 0 < (m:ℝ) := (sq_nonneg _).trans_lt hm
  have hh := (one_div_le (sqrt_pos.mpr hp) hk).mpr (le_sqrt_of_sq_le hm.le)
  refine ⟨κ,hk,hk',m,Nat.one_le_iff_ne_zero.mpr ?_,?_⟩
  · intro hz
    simp [hz] at hp
  · have he : 8*(C+1)*κ = ε := by
      unfold κ
      field_simp
    linarith only [he,hk,mul_le_mul_of_nonneg_left hh hC]

private theorem split {B Δ K ε : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ Δ) (he : 0 < ε) :
    K * √(B*Δ) ≤ ε/4*B + K^2/ε*Δ := by
  rw [sqrt_mul hb]
  have hc := sq_nonneg (ε * √B - 2*K*√Δ)
  rw [div_mul_eq_mul_div (K^2), ← sub_le_iff_le_add', le_div_iff₀ he]
  linarith only [hc,congrArg (fun r => ε^2*r) (sq_sqrt hb),
    congrArg (fun r => K^2*r) (sq_sqrt hd)]

/-- Young's inequality turns the product with the square root of
the dyadic loss into an arbitrarily small cost and a fixed multiple
of the loss. The constant on the latter is independent of time. -/
theorem loss {b b' x u ε t K : ℝ}
    (hb : 0 ≤ b) (hd : b' ≤ b) (hx : 0 ≤ x) (hu : 0 < u)
    (he : 0 < ε) (hs : ε ≤ 1) (ht : t ≤ ε/4)
    (hp : b ≤ t * (b+x+1/u) + K * √((b+x+1/u)*(b-b')) + K/u) :
    b ≤ (2*K^2/ε+1)*(b-b') + ε*x + (ε+2*K)/u := by
  have hB : 0 ≤ b+x+1/u := by positivity
  have hm := mul_le_mul_of_nonneg_right ht hB
  have hy := split (K := K) hB (sub_nonneg.mpr hd) he
  rw [add_div,mul_div_assoc,mul_div_assoc 2 K u]
  rw [div_eq_mul_one_div ε]
  linarith only [hp,hm,hy,hd,mul_le_mul_of_nonneg_right hs hb]

variable {ι : Type*} {b h : ι → ℕ → ℝ} {n₀ : ℕ} {C : ℝ}

/-- Uniform in the family index. Only the coefficient of the budget
must be bounded independently of both comparison parameters. -/
def Comparison (b h : ι → ℕ → ℝ) (n₀ : ℕ) (C : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ m : ℕ, 1 ≤ m → ∃ K : ℝ, 0 ≤ K ∧
    ∀ i n, n₀ ≤ n → b i n ≤
      C * (κ + 1 / √(m:ℝ)) * budget (b i) (h i) n +
      K * √(budget (b i) (h i) n * (b i n - b i (n+1))) + K / 2^n

/-- The coefficient on the per-time cost is freely selectable. -/
theorem prepare (hC : 0 ≤ C) (hb : ∀ i n, 0 ≤ b i n)
    (hd : ∀ i n, n₀ ≤ n → b i (n+1) ≤ b i n)
    (hh : ∀ i n, 0 ≤ h i n) (ht : Comparison b h n₀ C)
    {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1) :
    ∃ L : ℝ, 0 < L ∧ ∃ F : ℝ, 0 ≤ F ∧ ∀ i n, n₀ ≤ n →
      b i n ≤ L * (b i n - b i (n+1)) + ε * (h i n / 2^n) + F/2^n := by
  obtain ⟨κ,hk,hk',m,hm,hc⟩ := tune hC he hs
  obtain ⟨K,hK,hp⟩ := ht κ hk hk' m hm
  refine ⟨2*K^2/ε+1,by positivity,ε+2*K,by positivity,fun i n hn => ?_⟩
  exact loss (hb i n) (hd i n hn) (div_nonneg (hh i n) (by positivity)) (by positivity) he hs hc
    (hp i n hn)

/-- This applies both with growth coefficient one and with a loss
in the estimate of the cross terms on enlarging a box. -/
theorem uniform {A D E H : ℝ} (ha : 1 ≤ A) (hA : A < 2) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hb : ∀ i n, b i n ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ i n, n₀ ≤ n → b i (n+1) ≤ b i n)
    (hh : ∀ i n, 0 ≤ h i n) (hstart : ∀ i, h i n₀ / 2^n₀ ≤ H)
    (hg : ∀ i n, n₀ ≤ n → h i (n+1) ≤ A*h i n + D*2^n*b i n + E/2^n)
    (ht : Comparison b h n₀ C) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∃ K : ℝ, 0 < K ∧
      ∀ i n, b i n ≤ K * ((2:ℝ)^n)^(-c) := by
  let ε := (2-A)/(D+1)
  have he : 0 < ε := div_pos (by linarith) (by positivity)
  have hs : ε ≤ 1 := (div_le_iff₀ (by positivity : 0 < D+1)).mpr (by linarith)
  have hc : ε*D < 2-A := by
    have hr : ε*(D+1) = 2-A := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨L,hL,F,hF,hp⟩ := prepare hC (fun i n => (hb i n).1) hd hh ht he hs
  obtain ⟨c,hc',hc'',K,hK,hk⟩ := PowerDecay.uniform hA hL hD hE hF he.le hc n₀ hH
  exact ⟨c,hc',hc'',K,hK,fun i => hk (b i) (h i) (hb i) (hh i) (hstart i) (hg i) (hp i)⟩

end Mbl.Counting.PowerCosts


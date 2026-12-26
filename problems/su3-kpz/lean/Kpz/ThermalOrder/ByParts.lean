import Kpz.ThermalOrder.Smooth
import Kpz.ThermalOrder.Motion
import Kpz.ThermalOrder.Evolved
import Kpz.ThermalOrder.TestVector

/-!
# The time integral of a current times a distant charge

The products of a current with the charge at the distance of a smooth cutoff are integrated over a time that is short compared with the distance. An integration by parts in time and in the position of the
charge gives sums of products of the time integral of a weighted current with an evolved local operator. These are bounded by the time integral of the total current of a block.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Setting Kpz.Singlet Kpz.LaxFamily Kpz.Lax Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

section Weights

/-- The sum of the squares of a function with a short support along an injective sequence. -/
theorem square_window {φ : ℤ → ℤ} (hφ : Function.Injective φ) {u : ℤ → ℝ} {c : ℝ} {α : ℤ} {L : ℕ} (hs : ∀ r, u r ≠ 0 → α ≤ r ∧ r < α+L) (hc : ∀ r, |u r| ≤ c) (Y : Finset ℤ) : ∑ y ∈ Y, u (φ y)^2 ≤ L*c^2 := by
  have h₁ : ∑ y ∈ Y, u (φ y)^2 ≤ ∑ y ∈ Y.filter (fun y => φ y ∈ Ico α (α+L)), c^2 := by
    rw [sum_filter]
    refine sum_le_sum fun y _ => ?_
    split
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc _) 2
    · rename_i hy
      rw [by_contra fun hn => hy (mem_Ico.mpr (hs _ hn))]
      norm_num
  refine h₁.trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg c)
  have h₂ : (Y.filter fun y => φ y ∈ Ico α (α+L)).card ≤ L := by
    refine (card_le_card_of_injOn φ (fun y hy => (mem_filter.mp hy).2) hφ.injOn).trans_eq ?_
    rw [Int.card_Ico]
    omega
  exact_mod_cast h₂

variable {w : ℕ} {σ : ℤ}

/-- The difference of the weight at neighbouring positions of the charge. -/
def step₁ (w : ℕ) (σ r : ℤ) : ℝ := fall (profile w) (r+σ)-fall (profile w) r

theorem weight_facts (hw : 2 ≤ w) (hσ : Sign σ) :
    ((∀ r, fall (profile w) r ≠ 0 → 3*(w:ℤ) ≤ r ∧ r < 3*(w:ℤ)+(4*w:ℕ)) ∧ ∀ r, |fall (profile w) r| ≤ (w:ℝ)⁻¹) ∧
    ((∀ r, fall (profile w) (r-σ)-fall (profile w) r ≠ 0 → 3*(w:ℤ)-1 ≤ r ∧ r < 3*(w:ℤ)-1+(4*w:ℕ)) ∧ ∀ r, |fall (profile w) (r-σ)-fall (profile w) r| ≤ 2/(w:ℝ)^2) ∧
    ((∀ r, step₁ w σ r ≠ 0 → 3*(w:ℤ)-1 ≤ r ∧ r < 3*(w:ℤ)-1+(4*w:ℕ)) ∧ ∀ r, |step₁ w σ r| ≤ 2/(w:ℝ)^2) ∧
    ((∀ r, step₁ w σ (r-σ)-step₁ w σ r ≠ 0 → 3*(w:ℤ)-1 ≤ r ∧ r < 3*(w:ℤ)-1+(4*w:ℕ)) ∧ ∀ r, |step₁ w σ (r-σ)-step₁ w σ r| ≤ 4/(w:ℝ)^3) := by
  have hw₀ : 0 < w := by omega
  let g := fall (profile w)
  have h₀ (r : ℤ) (h : g r ≠ 0) := fall_support hw₀ h
  have h₁ (r : ℤ) : |g r-g (r+1)| ≤ 2/(w:ℝ)^2 := (fall_bounds hw₀ r).2.1
  have h₂ (r : ℤ) : |(g r-g (r+1))-(g (r+1)-g (r+1+1))| ≤ 4/(w:ℝ)^3 := (fall_bounds hw₀ r).2.2
  have near (r s : ℤ) (hs : |r-s| = 1) : |g r-g s| ≤ 2/(w:ℝ)^2 := by
    rcases (abs_eq zero_le_one).mp hs with h | h
    · rw [abs_sub_comm,show r = s+1 by omega]; exact h₁ s
    · rw [show s = r+1 by omega]; exact h₁ r
  have two (r : ℤ) : step₁ w σ (r-σ)-step₁ w σ r = -((g (r-1)-g r)-(g r-g (r+1))) := by
    rcases hσ with rfl | rfl
    · simp only [step₁,g,sub_add_cancel]; ring
    · simp only [step₁,g,sub_neg_eq_add,← sub_eq_add_neg,add_sub_cancel_right]; ring
  have hσ₁ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ₂ := abs_le.mp hσ₁.le
  have support (r : ℤ) (h : g r ≠ 0 ∨ g (r+σ) ≠ 0 ∨ g (r-σ) ≠ 0 ∨ g (r-1) ≠ 0 ∨ g (r+1) ≠ 0) : 3*(w:ℤ)-1 ≤ r ∧ r < 3*(w:ℤ)-1+(4*w:ℕ) := by
    push_cast
    rcases h with h | h | h | h | h <;> have := h₀ _ h <;> omega
  refine ⟨⟨fun r h => ?_,fun r => (fall_bounds hw₀ r).1⟩,⟨fun r h => support r ?_,fun r => near _ _ (by rw [sub_sub_cancel_left,abs_neg,hσ₁])⟩,⟨fun r h => support r ?_,fun r => near _ _ (by rw [add_sub_cancel_left,hσ₁])⟩,
    ⟨fun r h => support r ?_,fun r => ?_⟩⟩
  · have := h₀ r h
    push_cast
    omega
  · by_contra hc
    push Not at hc
    exact h (by change g _-g _ = 0; rw [hc.1,hc.2.2.1,sub_self])
  · by_contra hc
    push Not at hc
    exact h (by change g _-g _ = 0; rw [hc.1,hc.2.1,sub_self])
  · by_contra hc
    push Not at hc
    exact h (by rw [two,hc.1,hc.2.2.2.1,hc.2.2.2.2]; ring)
  · rw [two,abs_neg]
    have := h₂ (r-1)
    rwa [sub_add_cancel] at this

end Weights

variable {d n : ℕ} [NeZero d]

/-- Integration by parts in the time and in the position of the charge. -/
theorem drift_parts {η : Bond d} {p : One d} (hp : η.Conserves p) {J : ℤ → Obs d (n+1)} (b₀ : ℤ) (M : ℕ) (τ : ℝ) :
    let H₀ := η.HZ 0 (n+1)
    drift H₀ (∑ y ∈ Ico b₀ (b₀+M), J y*spinAt p n y) τ = ∑ y ∈ Ico b₀ (b₀+M), drift H₀ (J y) τ*evo H₀ τ (spinAt p n y)-
      ∫ s in (0:ℝ)..τ, (drift H₀ (J b₀) s*evo H₀ s (placeAt (η.jcur2 p) n (b₀-1))-drift H₀ (J (b₀+M)) s*evo H₀ s (placeAt (η.jcur2 p) n (b₀+M-1))+
        ∑ y ∈ Ico b₀ (b₀+M), drift H₀ (J (y+1)-J y) s*evo H₀ s (placeAt (η.jcur2 p) n y)) := by
  intro H₀
  let D := spinAt p n
  let j := placeAt (η.jcur2 p) n
  have e₁ : drift H₀ (∑ y ∈ Ico b₀ (b₀+M), J y*D y) τ = ∑ y ∈ Ico b₀ (b₀+M), drift H₀ (J y*D y) τ := by
    have := drift_sum H₀ (Ico b₀ (b₀+M)) (fun _ => 1) (fun y => J y*D y) τ
    simpa only [one_smul] using this
  have hc (y : ℤ) : Continuous fun s => drift H₀ (J y) s*evo H₀ s (spinDeriv H₀ (D y)) := (drift_continuous H₀ _).mul (evo_continuous H₀ _)
  rw [e₁,sum_congr rfl fun y _ => drift_mul H₀ (J y) (D y) τ,sum_sub_distrib,← intervalIntegral.integral_finsetSum fun y _ => (hc y).intervalIntegrable 0 τ]
  refine congrArg _ (intervalIntegral.integral_congr fun s _ => ?_)
  have e₂ (y : ℤ) : drift H₀ (J y) s*evo H₀ s (spinDeriv H₀ (D y)) = (drift H₀ (J y) s*evo H₀ s (j (y-1))-drift H₀ (J (y+1)) s*evo H₀ s (j (y+1-1)))+drift H₀ (J (y+1)-J y) s*evo H₀ s (j y) := by
    have e₃ : spinDeriv H₀ (D y) = j (y-1)-j y := spin_flow hp n y
    rw [e₃,evo_sub,drift_sub,add_sub_cancel_right,Matrix.mul_sub,Matrix.sub_mul]
    abel
  change ∑ y ∈ _, drift H₀ (J y) s*evo H₀ s (spinDeriv H₀ (D y)) = _
  rw [sum_congr rfl fun y _ => e₂ y,sum_add_distrib,sum_telescope fun y => drift H₀ (J y) s*evo H₀ s (j (y-1))]

variable {η : Bond d} {β : ℝ} {ψ : One d} {q p : One d}

/-- The weighted currents with a cutoff of width `w` and their differences. -/
theorem weighted_families (hψ : Admissible η ψ) (hc : η.Conserves q) : ∃ C : ℝ, 0 < C ∧ ∀ (n w : ℕ) (X : Finset ℤ) (σ t₀ b₀ : ℤ) (M : ℕ) (t μ : ℝ), 2 ≤ w → Sign σ → X ⊆ Ico 0 (n:ℤ) → 0 ≤ t → t ≤ w → 0 ≤ μ →
    (∀ s, 0 ≤ s → s ≤ t → deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ X, placeAt (η.jcur2 q) n x) s) ≤ μ) →
      √(∑ y ∈ Ico b₀ (b₀+M), deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ X, (fall (profile w) (σ*(y-x)-t₀):ℂ)•placeAt (η.jcur2 q) n x) t)^2) ≤ C*((μ+√(X.card:ℝ))/√(w:ℝ)) ∧
      √(∑ y ∈ Ico b₀ (b₀+M), deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ X, (step₁ w σ (σ*(y-x)-t₀):ℂ)•placeAt (η.jcur2 q) n x) t)^2)*w ≤ C*((μ+√(X.card:ℝ))/√(w:ℝ)) := by
  obtain ⟨C,hC,h⟩ := weighted_motion (β:=β) hψ hc
  refine ⟨4+8*C,by positivity,fun n w X σ t₀ b₀ M t μ hw hσ hX ht htw hμ hs => ?_⟩
  obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨c₁,c₂⟩,d₁,d₂⟩ := weight_facts hw hσ
  have hw₀ : (0:ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  let v := √(w:ℝ)
  have hv : 0 < v := Real.sqrt_pos.mpr hw₀
  have hv₂ : v^2 = w := Real.sq_sqrt hw₀.le
  have hX₀ : 0 ≤ √(X.card:ℝ) := Real.sqrt_nonneg _
  have hφ (x : ℤ) : Function.Injective fun y : ℤ => σ*(y-x)-t₀ := by
    rcases hσ with rfl | rfl <;> intro y y' hy <;> simp only at hy <;> omega
  have hφ' (y x : ℤ) : σ*(y-(x+1))-t₀ = σ*(y-x)-t₀-σ := by ring
  have sub {u : ℤ → ℝ} (x : ℤ) : ∑ y : ↥(Ico b₀ (b₀+M)), u (σ*((y:ℤ)-x)-t₀)^2 = ∑ y ∈ Ico b₀ (b₀+M), u (σ*(y-x)-t₀)^2 := sum_coe_sort _ fun y : ℤ => u (σ*(y-x)-t₀)^2
  have sub' {u : ℤ → ℝ} (x : ℤ) : ∑ y : ↥(Ico b₀ (b₀+M)), (u (σ*((y:ℤ)-(x+1))-t₀)-u (σ*((y:ℤ)-x)-t₀))^2 = ∑ y ∈ Ico b₀ (b₀+M), (fun r => u (r-σ)-u r) (σ*(y-x)-t₀)^2 := by
    rw [← sum_coe_sort _ fun y : ℤ => (fun r => u (r-σ)-u r) (σ*(y-x)-t₀)^2]
    refine sum_congr rfl fun y _ => ?_
    simp only [hφ']
  have key (u : ℤ → ℝ) {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (h₁ : ∀ x, ∑ y ∈ Ico b₀ (b₀+M), u (σ*(y-x)-t₀)^2 ≤ m^2) (h₂ : ∀ x, ∑ y ∈ Ico b₀ (b₀+M), (fun r => u (r-σ)-u r) (σ*(y-x)-t₀)^2 ≤ k^2) :
      √(∑ y ∈ Ico b₀ (b₀+M), deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ X, (u (σ*(y-x)-t₀):ℂ)•placeAt (η.jcur2 q) n x) t)^2) ≤ m*μ+C*t*k*(μ+√(X.card:ℝ)) := by
    have := h (Y:=↥(Ico b₀ (b₀+M))) n X (fun y x => u (σ*((y:ℤ)-x)-t₀)) m k μ t hX hm hk ht hμ (fun x => (sub x).trans_le (h₁ x)) (fun x => (sub' x).trans_le (h₂ x)) hs
    rwa [sum_coe_sort _ fun y : ℤ => deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ X, (u (σ*(y-x)-t₀):ℂ)•placeAt (η.jcur2 q) n x) t)^2] at this
  constructor
  · refine (key (fall (profile w)) (m:=2/v) (k:=4/(w*v)) (by positivity) (by positivity) (fun x => ?_) (fun x => ?_)).trans ?_
    · refine (square_window (hφ x) a₁ a₂ _).trans_eq ?_
      rw [div_pow,hv₂]
      push_cast
      field_simp
      norm_num
    · refine (square_window (hφ x) (u:=fun r => fall (profile w) (r-σ)-fall (profile w) r) b₁ b₂ _).trans_eq ?_
      rw [div_pow,div_pow,mul_pow,hv₂]
      push_cast
      field_simp
      norm_num
    · have k₁ : C*t*(4/(w*v))*(μ+√(X.card:ℝ)) ≤ 4*C*((μ+√(X.card:ℝ))/v) := by
        calc _ ≤ C*w*(4/(w*v))*(μ+√(X.card:ℝ)) := by gcongr
          _ = _ := by field_simp
      have k₂ : 2/v*μ ≤ 4*((μ+√(X.card:ℝ))/v) := by
        rw [div_mul_eq_mul_div,mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith) hv.le
      have k₃ : 0 ≤ C*((μ+√(X.card:ℝ))/v) := by positivity
      linarith
  · have k := key (step₁ w σ) (m:=4/(w*v)) (k:=8/(w^2*v)) (by positivity) (by positivity) (fun x => ?_) (fun x => ?_)
    · refine (mul_le_mul_of_nonneg_right k hw₀.le).trans ?_
      have k₁ : C*t*(8/(w^2*v))*(μ+√(X.card:ℝ))*w ≤ 8*C*((μ+√(X.card:ℝ))/v) := by
        calc _ ≤ C*w*(8/(w^2*v))*(μ+√(X.card:ℝ))*w := by gcongr
          _ = _ := by field_simp
      have k₂ : 4/(w*v)*μ*w ≤ 4*((μ+√(X.card:ℝ))/v) := by
        calc _ = 4*μ/v := by field_simp
          _ ≤ 4*(μ+√(X.card:ℝ))/v := div_le_div_of_nonneg_right (by linarith) hv.le
          _ = _ := by ring
      linarith
    · refine (square_window (hφ x) c₁ c₂ _).trans_eq ?_
      rw [div_pow,div_pow,mul_pow,hv₂]
      push_cast
      field_simp
      norm_num
    · refine (square_window (hφ x) (u:=fun r => step₁ w σ (r-σ)-step₁ w σ r) d₁ d₂ _).trans_eq ?_
      rw [div_pow,div_pow,mul_pow,hv₂]
      push_cast
      field_simp
      norm_num

end Kpz.ThermalOrder

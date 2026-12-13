module

public import Mbl.Jacobi.Amplitude
public import Mbl.Jacobi.Frequency
public import Mbl.Jacobi.Alphabet

/-!
# Detecting frequencies by central occupation patterns

Two differently weighted central modes suffice. For each candidate
letter at least one of those modes has coefficient separated from it.
The one-sided amplitude comparison makes that mode visible at both
test sites.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.Jacobi

open Probability Probability.Occupied

variable {n i j l r : ℕ} {A : Chain n} {M T H U W L N D w : ℝ}
    {d : Fin n → ℝ} {s : Finset ℝ} {S : Modes A}

def visibilityCost (n : ℕ) (M T H W N : ℝ) :=
  (2*N) * (W * amplitudeCost n M T H)^4

namespace Modes

/-- A pair of central modes whose coefficients differ by at least
the reciprocal of N. -/
def Variation (S : Modes A) (d : Fin n → ℝ) (l r : ℕ) (W N : ℝ) : Prop :=
  ∃ a b, S.Central a l r W ∧ S.Central b l r W ∧ 1 ≤ N * |d a - d b|

lemma Variation.apart (h : S.Variation d l r W N) (hN : 0 ≤ N) (z : ℝ) :
    ∃ a, S.Central a l r W ∧ 1 ≤ (2*N) * |d a - z| := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  by_cases hz : 1 ≤ (2*N) * |d a - z|
  · exact ⟨a,ha,hz⟩
  have ht := abs_sub_le (d a) z (d b)
  rw [abs_sub_comm z] at ht
  exact ⟨b,hb,by linarith [mul_le_mul_of_nonneg_left ht hN]⟩

lemma Variation.visible (h : S.Variation d l r W N) (hW : 0 ≤ W) (hN : 0 ≤ N)
    (hs : Strip A l r M T) (hH : 0 ≤ H)
    (hi : l ≤ i) (hi' : i ≤ r) (hj : l ≤ j) (hj' : j ≤ r)
    (hgi : A.WindowGap (above n i) (below n i) H)
    (hgj : A.WindowGap (above n j) (below n j) H) (s : Finset ℝ) :
    Hermite.Visible d (fun a => S.projection i j a ^ 2) s (visibilityCost n M T H W N) := by
  intro z _
  obtain ⟨a,ha,hz⟩ := h.apart hN z
  have h₁ := S.central_lower hs hH hi hi' hgi hW a ha
  have h₂ := S.central_lower hs hH hj hj' hgj hW a ha
  have hh := one_le_mul_of_one_le_of_one_le hz
    (one_le_pow₀ (n := 2) (one_le_mul_of_one_le_of_one_le h₁ h₂))
  refine ⟨a,hh.trans_eq ?_⟩
  simp only [visibilityCost, projection, abs_pow, abs_mul]
  ring

/-- When the weights are integers, any two distinct weights have at
least unit separation. -/
lemma variation_integer {b : Fin n → ℤ} {a c : Fin n}
    (ha : S.Central a l r W) (hc : S.Central c l r W) (hd : b a ≠ b c) :
    S.Variation (fun i => (b i : ℝ)) l r W 1 := by
  refine ⟨a,c,ha,hc,?_⟩
  rw [one_mul]
  have hh : 1 ≤ |b a - b c| := by
    have ha := le_abs_self (b a - b c)
    have hb := neg_le_abs (b a - b c)
    omega
  simpa only [Int.cast_one, Int.cast_abs, Int.cast_sub] using (Int.cast_le (R := ℝ)).mpr hh

end Modes

/-- Spectral conditions on all sites and pairs in one central interval.
All constants are inverse lower bounds. -/
structure SeparatedStrip (S : Modes A) (l r : ℕ) (M T L H U : ℝ) : Prop extends Strip A l r M T where
  product_nonneg : 0 ≤ L
  separation : ∀ a, 1 ≤ L * |S.separation a|
  cut_nonneg : 0 ≤ H
  cut : ∀ i, l ≤ i → i ≤ r → A.WindowGap (above n i) (below n i) H
  overlap_nonneg : 0 ≤ U
  overlap : ∀ i j, l ≤ i → i < j → j ≤ r → A.WindowGap (above n i) (below n j) U

variable {I : Type*} [DecidableEq I] {P : SpectralBlock I (Fin n)}
    {ξ : I → ℝ} {x y : Fin n}

theorem SeparatedStrip.prepare (h : SeparatedStrip S l r M T L H U)
    (ha : P.H ξ = A.matrix.map Complex.ofReal) (he : P.levels ξ = S.e)
    (hx : l ≤ site x) (hxy : site x < site y) (hy : site y ≤ r)
    (hW : 0 ≤ W) (hN : 0 ≤ N) (hv : S.Variation d l r W N)
    (hD : 0 ≤ D) (hd : ∀ i, |d i| ≤ D)
    (hw : 0 ≤ w) (hs : ∀ i, d i ∈ s) (hspan : ∀ i, ∀ a ∈ s, |d i - a| ≤ w) :
    Prepared P d ξ S x y s M L D U w (visibilityCost n M T H W N) := by
  refine ⟨ha,he,h.bound,h.product_nonneg,h.separation,hD,hd,h.overlap_nonneg,
    h.overlap _ _ hx hxy hy,hxy,hw,?_,hs,hspan,?_⟩
  · exact mul_nonneg (by positivity) (by positivity)
  · exact hv.visible hW hN h.toStrip h.cut_nonneg hx (by omega) (by omega) hy
      (h.cut _ hx (by omega)) (h.cut _ (by omega) hy) s

theorem SeparatedStrip.prepare_signed (h : SeparatedStrip S l r M T L H U)
    (ha : P.H ξ = A.matrix.map Complex.ofReal) (he : P.levels ξ = S.e)
    (hx : l ≤ site x) (hxy : site x < site y) (hy : site y ≤ r)
    {b : Fin n → ℤ} (hb : ∀ i, |b i| ≤ 1) (hW : 0 ≤ W)
    (hv : S.Variation (fun i => (b i : ℝ)) l r W 1) :
    Prepared P (fun i => (b i : ℝ)) ξ S x y ternary M L 1 U 2 (visibilityCost n M T H W 1) := by
  have hd (i) : |(b i : ℝ)| ≤ 1 := by exact_mod_cast hb i
  refine h.prepare ha he hx hxy hy hW zero_le_one hv zero_le_one hd (by norm_num) ?_ ?_
  · intro i
    have hh : b i = -1 ∨ b i = 0 ∨ b i = 1 := by have := abs_le.mp (hb i); omega
    rcases hh with hz | hz | hz <;> simp [ternary,hz]
  · intro i z hz
    have hz' : |z| ≤ 1 := by
      simp only [ternary, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> norm_num
    exact (abs_sub _ _).trans (by linarith [hd i])

end Mbl.Jacobi

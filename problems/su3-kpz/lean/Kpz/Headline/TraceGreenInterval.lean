import Kpz.Headline.TraceGreenCost

/-!
# Bounds for a dyadic difference of fluxes

Only widths between the two constant parts of the masks can
contribute. In particular the description of the source at width
one is unnecessary in this comparison.
-/

noncomputable section

open Real Filter Set MeasureTheory
namespace Kpz.Headline.Static.Comparison.Green
open Kpz.Profile.Scatter.Cell Kpz.Profile.Cut.Jet

variable {d n : ℕ} {E M L : ℝ} {p : Response d}

lemma masked_sum (C : Cutoff) (hM : 4 ≤ M) (hl : M ≤ L)
    (f : ℕ → ℝ) {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hf : ∀ n : ℕ, M ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 2*L → |f n| ≤ g n) :
    |∑ n ∈ Finset.range ⌊3*L⌋₊, (mask C L n-mask C M n)*f n| ≤
      ∑ n ∈ Finset.range ⌊3*L⌋₊, g n := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hz : mask C L n-mask C M n = 0
  · rw [hz,zero_mul,abs_zero]
    exact hg n
  obtain ⟨h₁,h₂⟩ := mask_support hM hl hz
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mask_abs C M L n)).trans (hf n h₁ h₂)

private lemma dyadic (hd : 2 ≤ d) (p : Response d) (C : Cutoff) (j : Fin 2)
    {A : ℝ} (ha : 0 ≤ A) (hm : 4 ≤ M)
    (hf : ∀ n : ℕ, M ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 4*M → |layer p j n| ≤ A) :
    |testedFlux p C j (2*M)-testedFlux p C j M| ≤ 6*M*A := by
  have h₁ : 0 < M := by linarith
  have h₂ : M ≤ 2*M := by linarith
  rw [abs_sub_comm,flux_sub p hd C j hm h₂]
  refine (masked_sum C hm h₂ _ (g := fun _ => A) (fun _ => ha) ?_).trans ?_
  · exact fun n hn hu => hf n hn (by linarith)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ ha
  exact (Nat.floor_le (by positivity : 0 ≤ 3*(2*M))).trans_eq (by ring)

def Controlled (p : Response d) (M L E : ℝ) :=
  ∀ n : ℕ, M ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 2*L → Bound p n E

theorem Controlled.dyadic (hd : 2 ≤ d) (C : Cutoff)
    (hm : 100*(d:ℝ) ≤ M) (he : 0 ≤ E) (hf : Controlled p M (2*M) E) :
    |testedFlux p C 0 (2*M)-testedFlux p C 0 M| ≤ 312*E*M^2 ∧
    |testedFlux p C 1 (2*M)-testedFlux p C 1 M| ≤ 324*E*M := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd₀ : 0 < (d:ℝ) := by linarith
  have hm' : 4 ≤ M := by linarith
  have hm₀ : 0 < M := by linarith
  constructor
  · refine (Green.dyadic hd p C 0 (by positivity : 0 ≤ 13*E*(4*M)) hm' ?_).trans_eq (by ring)
    intro n hn hu
    exact ((hf n hn (by linarith)).zero hd₀ (hm.trans hn) he).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
  · refine (Green.dyadic hd p C 1 (by positivity : 0 ≤ 54*E) hm' ?_).trans_eq (by ring)
    exact fun n hn hu => (hf n hn (by linarith)).one hd₀ (hm.trans hn) he

end Kpz.Headline.Static.Comparison.Green

import Kpz.Headline.TraceGreenRemainder
import Kpz.Profile.JetKernel

/-!
# Bounds on the two incoming Cauchy terms

At widths above a hundred times the dimension, the incoming weight
is a sum of two positive products of inverse quadratics. Both terms
obey the same first- and second-order rapidity estimates.
-/

noncomputable section

open Real Set MeasureTheory
namespace Kpz.Headline.Static.Comparison.Green
open Kpz.Profile.Scatter.Cell Kpz.Profile.Cut.Jet

variable {d : ℕ} {s A B z b c : ℝ}

structure Envelope (s : ℝ) (d : ℕ) (A : ℝ) (f : Fin 2 → ℝ → ℝ) : Prop where
  pos : ∀ u, 0 ≤ f 0 u
  weight : ∀ u, f 0 u*(s+|u|)^2 ≤ A*s^2/d/lower s u
  first : ∀ u, |f 1 u| * s ≤ 4.1*f 0 u
  second : ∀ δ, 0 ≤ δ → δ ≤ s/20 → ∀ u,
    |f 0 (u-δ)-f 0 u-δ*f 1 u| ≤ 28*(δ/s)^2*f 0 u

lemma Envelope.add {f g : Fin 2 → ℝ → ℝ} (hf : Envelope s d A f)
    (hg : Envelope s d B g) (hs : 0 < s) :
    Envelope s d (A+B) (fun j u => f j u+g j u) where
  pos u := add_nonneg (hf.pos u) (hg.pos u)
  weight u := (show (f 0 u+g 0 u)*(s+|u|)^2 ≤ _ by
    rw [add_mul]
    exact (add_le_add (hf.weight u) (hg.weight u)).trans_eq (by ring))
  first u := by
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hs.le).trans ?_
    rw [add_mul,mul_add]
    exact add_le_add (hf.first u) (hg.first u)
  second δ hδ hu u := by
    rw [add_sub_add_comm,mul_add δ,add_sub_add_comm,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hf.second δ hδ hu u) (hg.second δ hδ hu u))

private lemma rational_envelope (hs : 0 < s) (hb : 0.98*s ≤ b) (hc : 0.98*s ≤ c)
    (hz : 0 ≤ z) (hz' : z ≤ 0.18*s^2/d) :
    Envelope s d 1 (fun j u => rational j z u (denominator b u) (denominator c u)) := by
  have h₁ := lower_le hs hb
  have h₂ := lower_le hs hc
  have h₃ (u : ℝ) := (lower_pos hs u).trans_le (h₁ u)
  have h₄ (u : ℝ) := (lower_pos hs u).trans_le (h₂ u)
  have h₅ (u : ℝ) : 0 ≤ z/(denominator b u * denominator c u) :=
    div_nonneg hz (mul_pos (h₃ u) (h₄ u)).le
  constructor
  · intro u
    simpa only [rational,ite_true,mul_one] using h₅ u
  · intro u
    have hp := lower_pos hs u
    simp only [rational,ite_true,mul_one,one_mul]
    calc
      _ ≤ (0.18*s^2/d)/(lower s u*lower s u)*(5.25*lower s u) := by
        have hp₁ := h₃ u
        have hp₂ := h₄ u
        gcongr
        · exact h₁ u
        · exact h₂ u
        exact lower_weight s u
      _ = (0.18*5.25)*(s^2/d/lower s u) := by
        by_cases hd : d = 0
        · simp [hd]
        field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num)
  · intro u
    simp only [rational,ite_true,ite_eq_right (show (1:Fin 2) ≠ 0 by decide),mul_one]
    rw [abs_mul,abs_of_nonneg (h₅ u),mul_assoc,mul_comm (4.1:ℝ)]
    exact mul_le_mul_of_nonneg_left (slope hs (h₁ u) (h₂ u)) (h₅ u)
  exact fun _ hδ he u => rational_step hs hδ he hb hc hz u

private lemma edge_envelope (hd : 0 < (d:ℝ)) (hs : 0 < s) (hx : 0.98*s ≤ c-1)
    (ha : 0 ≤ A) (ha' : A ≤ 1.02*s) (hb : 0 ≤ B) (hb' : B ≤ 1.02*s) :
    Envelope s d 1 (fun j u => (A/d)*(B*Cauchy.edge j c u)) := by
  have hc : 1 < c := by linarith
  let z := A*B/(d*(2*π))
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 0.18*s^2/d := by
    unfold z
    field_simp
    linarith only [mul_le_mul ha' hb' hb (by positivity),
      mul_le_mul_of_nonneg_left Real.pi_gt_three.le (sq_nonneg s),sq_nonneg s]
  have he : (fun j u => (A/d)*(B*Cauchy.edge j c u)) =
      (fun j u => rational j z u (denominator (c-1) u) (denominator (c+1) u)) := by
    funext j u
    rw [Cauchy.edge,Cauchy.gap_eq j u hc]
    unfold rational z
    have : 0 < c := by linarith
    field_simp
  rw [he]
  exact rational_envelope hs hx (by linarith) hz hz'

theorem inward_envelope (a : Plane d) (n : ℕ)
    (hd : 100*(d:ℝ) ≤ n+1) :
    Envelope ((n:ℝ)+1) d 2 (fun j u => inward j a n u) := by
  let s := (n:ℝ)+1
  let r := (height a:ℝ)
  have h₁ : 1 ≤ r := by unfold r; exact_mod_cast height_pos a
  have h₂ : r < d := by unfold r; exact_mod_cast height_lt a
  have h₃ : 2 ≤ (d:ℝ) := by exact_mod_cast (show 2 ≤ d from by have := a.isLt; omega)
  have hd' : 100*(d:ℝ) ≤ s := hd
  have hs : 0 < s := by linarith
  have h₀ : 0 < (d:ℝ) := by linarith
  have ha : 0 ≤ s+d-r := by linarith
  have hb : s+d-r ≤ 1.02*s := by linarith
  have hl := edge_envelope (B := s+r-2) (c := s+r-1) h₀ hs (by linarith) ha hb
    (by linarith) (by linarith)
  have hr := edge_envelope (B := s+r+2) (c := s+r+1) h₀ hs (by linarith) ha hb
    (by linarith) (by linarith)
  have hw := hl.add hr hs
  norm_num only [one_add_one_eq_two] at hw
  simp_rw [Cauchy.inward_sum,mul_add]
  exact hw

end Kpz.Headline.Static.Comparison.Green

import Kpz.Profile.JetNeighbours

/-!
# Green identity for both sources on the rectangle graph

The difference of neighbouring Cauchy densities is harmonic away
from the smallest width. At that width the extension adds one strip
density or its negative derivative according to the source. This
proves the kernel identity used in the summation by parts.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Scatter.Cell

variable {d : ℕ}

namespace Cauchy

variable {x b : ℝ} (j : Fin 2) (u : ℝ)

def adjacent (j : Fin 2) (b u : ℝ) :=
  (component j (b-1) u + component j (b+1) u) / b

lemma component_step (hb : 0 ≤ b) :
    Integrable (fun y => strip (u-y) * component j b y) := by
  rcases eq_or_lt_of_le hb with hb|hb
  · subst b
    simp [component_zero]
  obtain ⟨C,hC⟩ := component_bound j hb
  exact extend_integrand (component_measurable j b) hC u

lemma adjacent_step (hb : 1 ≤ b) :
    Integrable (fun y => strip (u-y) * adjacent j b y) := by
  simp only [adjacent,← mul_div_assoc,mul_add]
  exact ((component_step j u (show 0 ≤ b-1 by linarith)).add
    (component_step j u (show 0 ≤ b+1 by linarith))).div_const b

lemma recover_adjacent (hb : 1 ≤ b) :
    component j b u / b =
      extend (adjacent j b) u + if b = 1 then initial j u else 0 := by
  rw [relation j hb u]
  simp only [extend,adjacent,← mul_div_assoc,mul_add,integral_div]
  rw [integral_add (component_step j u (by linarith)) (component_step j u (by linarith))]
  by_cases h : b = 1
  · simp [h]
  · simp [h]

lemma edge_split (hx : 2 ≤ x) :
    (x-2) * edge j (x-1) u + (x+2) * edge j (x+1) u =
     adjacent j (x-1) u - adjacent j (x+1) u := by
  have hm : 0 < x-1 := by linarith
  have hp : 0 < x+1 := by linarith
  have hq : 0 < x+2 := by linarith
  have hx' : 0 < x := by linarith
  simp only [edge, gap, adjacent, sub_add_cancel, add_sub_cancel_right,
    sub_sub, add_assoc, show (1:ℝ)+1=2 by norm_num]
  rcases eq_or_lt_of_le hx with hx|hx
  · subst x
    norm_num [component_zero]
    ring
  · have h : 0 < x-2 := by linarith
    field_simp
    ring

lemma recover_edges (hx : 2 ≤ x) (c : ℝ) :
    c * gap j x u = extend (fun y => c * ((x-2) * edge j (x-1) y +
      (x+2) * edge j (x+1) y)) u + c * (if x = 2 then initial j u else 0) := by
  simp_rw [fun y => edge_split j y hx]
  have hm : 1 ≤ x-1 := by linarith
  have hp : 1 ≤ x+1 := by linarith
  rw [gap,recover_adjacent j u hm,recover_adjacent j u hp,ite_eq_right (by linarith : x+1 ≠ 1)]
  have he : x-1=1 ↔ x=2 := by constructor <;> intro <;> linarith
  simp only [extend, he,mul_left_comm (strip _) c]
  rw [integral_const_mul]
  simp_rw [mul_sub (strip _)]
  rw [integral_sub (adjacent_step j u hm) (adjacent_step j u hp)]
  ring

end Cauchy

theorem kernelLaw (d : ℕ) : KernelLaw d := by
  intro j a n u
  rw [Cauchy.adjoint_eq]
  have hin := funext (fun v => Cauchy.inward_sum a n j v)
  rw [hin,Cauchy.recover_edges j u (Cauchy.leading a n)]
  congr 1
  have he : ((n:ℝ)+1+height a = 2) ↔ (n=0 ∧ a.val=0) := by
    unfold height
    exact_mod_cast (show n+1+(a.val+1) = 2 ↔ _ by omega)
  simp only [he]
  split
  · next h =>
      have hd : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      simp [h.1,h.2,height,add_comm,hd]
  · simp

end Kpz.Profile.Cut.Jet

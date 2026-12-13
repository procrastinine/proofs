module

public import Quench.FK.Colour
public import Quench.FK.Merger

/-!
# Potts weights and the random-cluster representation

Expand each factor of a ferromagnetic Potts weight according to whether
its equality constraint is used. The colour sum for a fixed resulting
edge set gives the cluster multiplicity. All boundary identifications
remain in the sum.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem equalities (ends : E → V × V) (c : V → C) (ω : Finset E) :
    (∏ e ∈ ω, δ (c (ends e).1) (c (ends e).2)) =
      if links ends ω ≤ Setoid.ker c then 1 else 0 := by
  split
  · rename_i h
    exact prod_eq_one fun e he => by simp [δ, Setoid.ker_def.mp (links_le.mp h e he)]
  · rename_i h
    simp only [links_le, Setoid.ker_def] at h
    push Not at h
    obtain ⟨e, he, hc⟩ := h
    exact prod_eq_zero he (by simp [δ, hc])

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E)

def spinWeight (c : V → C) : ℝ :=
  ∏ e ∈ T, (1 + P.odds e * δ (c (P.ends e).1) (c (P.ends e).2))

def spinTotal (f : (V → C) → ℝ) : ℝ :=
  colourSum r (fun c => P.spinWeight T c * f c)

def spinMean (f : (V → C) → ℝ) : ℝ :=
  P.spinTotal r T f / P.spinTotal r T (fun _ : V → C => 1)

def spinCov (f g : (V → C) → ℝ) : ℝ :=
  P.spinMean r T (fun c => f c * g c) - P.spinMean r T f * P.spinMean r T g

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem spinWeight_pos (c : V → C) : 0 < P.spinWeight T c := by
  refine prod_pos fun e _ => add_pos_of_pos_of_nonneg one_pos (mul_nonneg (P.nonneg e) ?_)
  unfold δ
  split <;> simp

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem spin_expand (c : V → C) :
    P.spinWeight T c = ∑ ω ∈ T.powerset,
      if links P.ends ω ≤ Setoid.ker c then P.openProd ω else 0 := by
  unfold spinWeight
  rw [prod_one_add]
  refine sum_congr rfl fun ω _ => ?_
  rw [prod_mul_distrib, equalities P.ends, mul_ite, mul_one, mul_zero]
  rfl

theorem spin_total (f : (V → C) → ℝ) :
    P.spinTotal r T f = ∑ ω ∈ T.powerset, P.openProd ω *
      colourSum (r ⊔ links P.ends ω) f := by
  unfold spinTotal
  rw [colour_quotient]
  simp only [spin_expand, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [colour_append, colour_quotient, mul_sum]
  exact sum_congr rfl fun c _ => by simp [ite_mul, mul_ite]

theorem spin_partition (hq : P.q = Potts.q C) :
    P.spinTotal r T (fun _ : V → C => 1) = P.Z r T := by
  rw [spin_total, Z_sum]
  simp only [weight, hq, colour_count]

theorem spin_numerator (hq : P.q = Potts.q C) (f : (V → C) → ℝ) :
    P.spinTotal r T f =
      P.total r T (fun ω => colourMean (r ⊔ links P.ends ω) f) := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by
    have hx := P.q_pos
    rw [hq, Potts.q] at hx
    exact_mod_cast hx)
  rw [spin_total]
  refine sum_congr rfl fun ω _ => ?_
  simp only [weight, hq, mul_assoc, colour_mean_eq]

theorem edwards_sokal (hq : P.q = Potts.q C) (f : (V → C) → ℝ) :
    P.spinMean r T f =
      P.mean r T (fun ω => colourMean (r ⊔ links P.ends ω) f) := by
  rw [spinMean, spin_numerator _ _ _ hq f, spin_partition _ _ _ hq, mean]

theorem spin_product {I : Type*} [Fintype I] (hq : P.q = Potts.q C)
    (x : I → V) (f : I → C → ℝ) :
    P.spinMean r T (fun c => ∏ i, f i (c (x i))) =
      P.mean r T (fun ω => ∏ k : Quotient (r ⊔ links P.ends ω),
        clusterMean (r ⊔ links P.ends ω) x f k) := by
  rw [edwards_sokal _ _ _ hq]
  exact P.mean_congr _ _ fun _ _ => cluster_product _ x f

theorem spin_pair [Nonempty C] (hq : P.q = Potts.q C)
    (x y : V) (f g : C → ℝ) (hf : ∑ c, f c = 0) :
    P.spinMean r T (fun c => f (c x) * g (c y)) =
      ((∑ c, f c * g c) / Potts.q C) * P.prob r T (x,y) := by
  rw [edwards_sokal _ _ _ hq, prob, ← mean_mul]
  exact P.mean_congr _ _ fun _ _ => colour_pair _ x y f g hf

theorem spin_sum_mul (x : ℝ) (f : (V → C) → ℝ) :
    P.spinTotal r T (fun c => x * f c) = x * P.spinTotal r T f := by
  unfold spinTotal
  simp only [mul_left_comm x, ← colour_sum_mul]

theorem spin_sum_sub (f g : (V → C) → ℝ) :
    P.spinTotal r T (fun c => f c - g c) = P.spinTotal r T f - P.spinTotal r T g := by
  simp only [spinTotal, mul_sub, colour_sum_sub]

theorem spin_mean_mul (x : ℝ) (f : (V → C) → ℝ) :
    P.spinMean r T (fun c => x * f c) = x * P.spinMean r T f := by
  rw [spinMean, spin_sum_mul, mul_div_assoc, spinMean]

theorem spin_mean_sub (f g : (V → C) → ℝ) :
    P.spinMean r T (fun c => f c - g c) = P.spinMean r T f - P.spinMean r T g := by
  rw [spinMean, spin_sum_sub, sub_div, spinMean, spinMean]

end Model

end Quench.FK

module

public import Monitored.Connectivity
public import Mathlib.Algebra.BigOperators.Field

/-!
# Bounding all further jumps

If the short-bond susceptibility times the maximum total incident
jump probability is below one half, the enhanced connection profile
has at most four times the squared norm of the original profile.
Together with the elementary bound by one this treats both sides of
the finite-volume crossover.
-/

@[expose] public section
noncomputable section

open Finset Monitored.Bonds

namespace Monitored.Wiring

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Wiring V E) (P : Bonds E) (J : E → Prop)

def energy (f : V → ℝ) := ∑ v, f v ^ 2

def MassBound (r : ℝ) : Prop :=
  ∀ v, ∑ d : Dart E, rate P J d.1 * flag (G.src d = v) ≤ r

def Susceptibility (s : ℝ) : Prop := ∀ v, ∑ z, G.arm P J {v} z ≤ s

omit [DecidableEq E] [Fintype E] in
theorem rate_nonneg (e : E) : 0 ≤ rate P J e := mul_nonneg (flag_nonneg _) (P.nonneg _)

variable {G P J} {r s : ℝ}

omit [DecidableEq E] in
theorem MassBound.src_sum (h : G.MassBound P J r) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) :
    ∑ d : Dart E, rate P J d.1 * f (G.src d) ≤ r * ∑ v, f v := by
  classical
  have he (d : Dart E) : rate P J d.1 * f (G.src d) =
      ∑ v, (rate P J d.1 * flag (G.src d = v)) * f v := by
    simp [flag, mul_ite, ite_mul]
  simp_rw [he]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h v) (hf _)

omit [DecidableEq E] in
theorem MassBound.dst_sum (h : G.MassBound P J r) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) :
    ∑ d : Dart E, rate P J d.1 * f (G.dst d) ≤ r * ∑ v, f v := by
  apply le_trans _ (h.src_sum hf)
  apply le_of_eq
  have hi : Function.Involutive (reverse (E := E)) := by
    rintro ⟨e,b⟩
    cases b <;> rfl
  refine Fintype.sum_bijective _ hi.bijective _ _ fun d => ?_
  rw [G.src_rev]
  rfl

omit [DecidableEq E] in
theorem MassBound.cross_energy (h : G.MassBound P J r) (f g : V → ℝ) :
    ∑ d : Dart E, rate P J d.1 * f (G.src d) * g (G.dst d) ≤
      r * (energy f + energy g) / 2 := by
  have hf := h.src_sum (f := fun v => f v ^ 2) (fun _ => sq_nonneg _)
  have hg := h.dst_sum (f := fun v => g v ^ 2) (fun _ => sq_nonneg _)
  rw [le_div_iff₀ (by norm_num), sum_mul, mul_add]
  apply le_trans _ (add_le_add hf hg)
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  nlinarith only [mul_nonneg (rate_nonneg P J d.1)
    (sq_nonneg (f (G.src d) - g (G.dst d)))]

def further (G : Wiring V E) (P : Bonds E) (J : E → Prop) (f : V → ℝ) (v : V) :=
  ∑ d : Dart E, rate P J d.1 * G.arm P J {v} (G.src d) * f (G.dst d)

theorem further_energy (h : G.MassBound P J r) (hs : G.Susceptibility P J s)
    (hr : 0 ≤ r) (hp : 0 ≤ s) (f : V → ℝ) :
    (∑ v, f v * G.further P J f v) ≤ r * s * energy f := by
  let w (v : V) (d : Dart E) := rate P J d.1 * G.arm P J {v} (G.src d)
  have hw (v : V) (d : Dart E) : 0 ≤ w v d :=
    mul_nonneg (rate_nonneg _ _ _) (P.prob_nonneg _)
  have h₁ : (∑ v, ∑ d : Dart E, w v d * f v ^ 2) ≤ r * s * energy f := by
    rw [energy, mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (h.src_sum (f := G.arm P J {v}) (fun _ => P.prob_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hs v) hr)
  have h₂ : (∑ v, ∑ d : Dart E, w v d * f (G.dst d) ^ 2) ≤ r * s * energy f := by
    rw [sum_comm, mul_comm r, mul_assoc, energy]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (h.dst_sum (f := fun v => f v^2) (fun _ => sq_nonneg _)) hp)
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    unfold w
    rw [← sum_mul, ← mul_sum]
    simp_rw [G.arm_symm P J _ (G.src d)]
    rw [mul_left_comm s, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hs _) (rate_nonneg _ _ _)) (sq_nonneg _)
  have he : 2 * (∑ v, f v * G.further P J f v) ≤
      (∑ v, ∑ d : Dart E, w v d * f v ^ 2) +
      ∑ v, ∑ d : Dart E, w v d * f (G.dst d) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    unfold further
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    change 2 * (f v * (w v d * f (G.dst d))) ≤ _
    nlinarith only [mul_nonneg (hw v d) (sq_nonneg (f v - f (G.dst d)))]
  linarith

theorem enhanced_energy (h : G.MassBound P J r) (hs : G.Susceptibility P J s)
    (hr : 0 ≤ r) (hp : 0 ≤ s) (hsmall : r * s ≤ 1/2) (B : Set V) :
    energy (fun v => G.crossing P {v} B) ≤ 4 * energy (G.arm P J B) := by
  let f := fun v => G.crossing P {v} B
  let g := G.arm P J B
  have hsub (v : V) : f v - g v ≤ G.further P J f v := by
    have hb := G.gain_bound P J {v} B
    rw [gain, original_singleton] at hb
    exact hb
  have he : energy f ≤ energy g + energy f / 4 + ∑ v, f v * G.further P J f v := by
    unfold energy
    rw [Finset.sum_div, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have hv : 0 ≤ f v := P.prob_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (hsub v) hv, sq_nonneg (g v - f v / 2)]
  have hn : 0 ≤ energy f := sum_nonneg fun _ _ => sq_nonneg _
  have hstep := (further_energy h hs hr hp f).trans (mul_le_mul_of_nonneg_right hsmall hn)
  change energy f ≤ 4 * energy g
  linarith

/-- A nonasymptotic bound for any independent short graph and
arbitrary independent extra bonds. The two boundary profiles and the
bulk susceptibility can be bounded separately. -/
theorem gain_upper (h : G.MassBound P J r) (hs : G.Susceptibility P J s)
    (hr : 0 ≤ r) (hp : 0 ≤ s) (A B : Set V)
    (ha : energy (G.arm P J A) ≤ s) (hb : energy (G.arm P J B) ≤ s) :
    G.gain P J A B ≤ (5/2) * min 1 (r * s) := by
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min ((G.gain_le_one P J A B).trans (by norm_num)) ?_
  by_cases hsmall : r * s ≤ 1/2
  · have he := enhanced_energy h hs hr hp hsmall B
    refine (G.gain_bound P J A B).trans ((h.cross_energy (G.arm P J A)
      (fun v => G.crossing P {v} B)).trans ?_)
    have hk := add_le_add ha (he.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
    linarith [mul_le_mul_of_nonneg_left hk hr]
  · linarith [G.gain_le_one P J A B]

end Monitored.Wiring

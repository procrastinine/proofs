module

public import Mbl.Heisenberg.Assembly.Support
public import Mbl.Heisenberg.Preparation.Fields
public import Mbl.Heisenberg.Preparation.Interpolation

/-!
# Variation of a cut term

A bounded holomorphic extension on a line gives a Lipschitz estimate
even if the two real endpoints lie in different components of the
allowed set. Conjugating the term also costs its norm multiplied by
the variation of the two gates.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator


open Spectral Metric Filter
open scoped Topology

variable {c : Cut} {x y : Sample} {u L a : ℝ} {Λ : Finset ℤ}

lemma term_size (T : c.Terms u Λ L) (hu : 0 < u) (hx : x ∈ c.domain u) :
    ‖T.op x‖ ≤ L :=
  CoreProblem.Along.norm (T.along _ hx 0 (by simp)) (by positivity) hx

private lemma term_lip_pos (T : c.Terms u Λ L) (hu : 1 < u)
    (hx : x ∈ c.domain u) (hy : y ∈ c.domain u)
    (ha : 0 < a) (hd : ∀ i ∈ c.sites, |x i - y i| ≤ a) :
    ‖T.op x - T.op y‖ ≤ 4*L*u^150*a := by
  have hp : 0 < u := by linarith
  have hr : 0 < (u^150)⁻¹ := by positivity
  have hs : (u^150)⁻¹ < (u^128)⁻¹ :=
    (inv_lt_inv₀ (by positivity) (by positivity)).mpr (pow_lt_pow_right₀ hu (by decide))
  by_cases h : a ≤ (u^150)⁻¹
  · let v : Sample := fun j => (x j - y j)/a
    have hv : ∀ i ∈ c.sites, |v i| ≤ 1 := by
      intro i hi
      dsimp only [v]
      rw [abs_div,abs_of_pos ha,div_le_iff₀ ha,one_mul]
      exact hd i hi
    have he : y + a • v = x := by
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,v]
      field_simp
      ring
    obtain ⟨F,hF,hb,hxF⟩ := T.along _ hy v hv
    have h0 : F 0 = T.op y := by
      simpa using hxF 0 (by simpa using hr.trans hs) (by simpa)
    have h₁ : F a = T.op x := by
      simpa only [he] using hxF a (by rw [abs_of_pos ha]; exact h.trans_lt hs) (he.symm ▸ hx)
    have hsub := closedBall_subset_ball (x := (0:ℂ)) hs
    have hc := dslope_max_half hr (hF.mono hsub) (fun z hz => hb z (hsub hz))
      (by rw [norm_zero]; positivity : ‖(0:ℂ)‖ ≤ (u^150)⁻¹/2)
      (show (a:ℂ) ∈ closedBall 0 (u^150)⁻¹ by
        rwa [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha])
    rw [div_inv_eq_mul] at hc
    rw [← h₁,← h0,← norm_dslope_identity,sub_zero,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ha,mul_comm a]
    exact mul_le_mul_of_nonneg_right hc ha.le
  · have hle : 1 ≤ u^150*a := by
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ (by positivity)).mp (not_le.mp h).le
    have hl := (norm_nonneg (T.op x)).trans (term_size T hp hx)
    refine (norm_sub_le _ _).trans ((add_le_add (term_size T hp hx) (term_size T hp hy)).trans ?_)
    rw [mul_assoc]
    exact (show L + L ≤ 4*L by linarith).trans (le_mul_of_one_le_right (by positivity) hle)

lemma term_lip (T : c.Terms u Λ L) (hu : 1 < u)
    (hx : x ∈ c.domain u) (hy : y ∈ c.domain u)
    (ha : 0 ≤ a) (hd : ∀ i ∈ c.sites, |x i - y i| ≤ a) :
    ‖T.op x - T.op y‖ ≤ 4*L*u^150*a := by
  have ht : Tendsto (fun h : ℝ => 4*L*u^150*h) (𝓝[>] a) (𝓝 (4*L*u^150*a)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul continuous_id).continuousAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact term_lip_pos T hu hx hy (ha.trans_lt hh) (fun i hi => (hd i hi).trans (le_of_lt hh))

lemma unitary_mul_variation {U V X Y : Op Λ} (hu : U ∈ unitary (Op Λ)) (hy : Y ∈ unitary (Op Λ)) :
    ‖U*X - V*Y‖ ≤ ‖U - V‖ + ‖X - Y‖ := by
  rw [show U*X - V*Y = (U-V)*Y + U*(X-Y) by rw [sub_mul,mul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ hy,CStarRing.norm_mem_unitary_mul _ hu]

lemma coords_variation {U V : Op Λ} (hu : U ∈ unitary (Op Λ)) (hv : V ∈ unitary (Op Λ))
    (X Y : Op Λ) :
    ‖coords U X - coords V Y‖ ≤ 2*‖X‖*‖U-V‖ + ‖X-Y‖ := by
  have he : coords U X - coords V X = star U * X * (U-V) + star (U-V) * X * V := by
    rw [star_sub,mul_sub,sub_mul,sub_mul,coords,coords]
    abel
  refine (norm_sub_le_norm_sub_add_norm_sub _ (coords V X) _).trans
    (add_le_add ?_ ?_)
  · rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mul_mem_unitary _ hv]
    refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu),norm_star]
    exact le_of_eq (by ring)
  · rw [← coords_sub,coords_norm hv]

end Mbl.Heisenberg.Rotation.Windows

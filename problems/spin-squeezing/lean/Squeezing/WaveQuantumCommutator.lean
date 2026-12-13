module

public import Squeezing.WaveQuantumGridSupport

@[expose] public section

/-!
# Influence of a cutoff bond from the two local commutators
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A B : Mode E} {X Y F : Block E} {l k r : ℕ} {R s c d D K : ℝ}

theorem grid_commutator (h : GridAdjoint l X Y) (hx : GridVariation l c d X)
    (hy : GridVariation l c d Y) (hr : r ≤ l) (hf : GridSupported r F) (hs : Scalar F)
    (hK : 0 ≤ K) (hbound : ∀ v, box l (F v) ≤ K*box l v) (v : ℕ → ℕ → E) :
    box l (bracket F X (trimBox l v)) ≤ 8*r*K*(c+d)*box l v := by
  have ht := hbound (trimBox l v)
  rw [trimBox_mass _ le_rfl] at ht
  have ht' := (box_mono _ hr).trans ht
  have ha := (hf.bound hr hbound (exclude X (trimBox l v))).trans
    (mul_le_mul_of_nonneg_left (h.rows hy hr v) hK)
  have hb := (hx.columns hr (F (trimBox l v))).trans
    (mul_le_mul_of_nonneg_left ht' (mul_nonneg (by positivity) (add_nonneg hx.first hx.second)))
  rw [hf.output] at hb
  have he : bracket F (exclude X) = bracket F X := by
    rw [exclude,bracket,mul_sub,sub_mul,hs,bracket]
    abel
  rw [←he,bracket,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp]
  exact (box_sub _ _ _).trans ((add_le_add ha hb).trans (le_of_eq (by ring)))

theorem cutoff_force_cost (hR : 8 ≤ R) (hs : 0 < s) (hK : 0 ≤ K) :
    8*(↑(edge R+1):ℝ)*(104*K*(R^2/s)*factor R 1^1) ≤
      2555904*K*(R^2*Real.sqrt R/s) := by
  have hp : 0 < R := by linarith
  have ht := Real.sqrt_pos.mpr hp
  have he : (↑(edge R+1):ℝ) ≤ 3*R := by
    push_cast
    linarith only [edge_le hR,hR]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8))
    (mul_nonneg (by positivity : 0 ≤ 104*K*(R^2/s)) (pow_nonneg (factor_nonneg hp 1) 1))).trans
  rw [pow_one,factor]
  push_cast
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

/-- Commuting a cutoff force with a field costs a single power of
the occupation threshold, independently of spectator dimensions. -/
theorem interaction_influence (hR : 8 ≤ R) (hk : (k:ℝ) ≤ R/4) (hs : 8*R ≤ s)
    (hk' : 1 ≤ k) (hl : edge R+k ≤ l) {J U : ℝ} (hJ : |J|+|U| ≤ K)
    (h : GridAdjoint l X Y) (hx : GridVariation l c d X) (hy : GridVariation l c d Y)
    (a : Bool × Bool) (v : ℕ → ℕ → E) :
    box l (bracket (bracket (input a) (interaction R k s J U)) X (trimBox l v)) ≤
      2555904*K*(R^2*Real.sqrt R/s)*(c+d)*box l v := by
  have hp : 0 < R := by linarith
  have ht : 0 < s := by linarith
  have hK : 0 ≤ K := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hJ
  have hh : GridSupported (edge R) (interaction R k s J U : Block E) := cutPair_support _ _ _
  have hc := interaction_scalar (E:=E) hR hk hs J U
  have hd : 0 ≤ 104*K*(R^2/s)*factor R 1^1 :=
    mul_nonneg (by positivity) (pow_nonneg (factor_nonneg hp _) _)
  have hb : ∀ w : ℕ → ℕ → E, box l (bracket (input a) (interaction R k s J U) w) ≤
      104*K*(R^2/s)*factor R 1^1*box l w :=
    fun w => nested_interaction hR hk hs hJ [a] hk' hl w
  apply (grid_commutator h hx hy (by omega) (hh.step a) (hc.step a) hd hb v).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cutoff_force_cost hR ht hK) (add_nonneg hx.first hx.second))
    (box_nonneg _ _)

theorem single_influence (hR : 8 ≤ R) (hk : (k:ℝ) ≤ R/4) (hs : 8*R ≤ s)
    (hk' : 1 ≤ k) (hl : edge R+k ≤ l) (U : ℝ) (h : AdjointOn l A B)
    (ha : Variation l D A) (hb : Variation l D B) (a : Bool) (v : ℕ → E) :
    mass l (bracket (bracket (letter a) (single R k s U)) A (trim l v)) ≤
      2555904*|U| * (R^2*Real.sqrt R/s)*D*mass l v := by
  have hp : 0 < R := by linarith
  have ht : 0 < s := by linarith
  have hg := (single_bound (E:=E) hR hk hs U).grow
    (show 96*|U| * (R^2/s) ≤ 104*|U| * (R^2/s) by gcongr; norm_num)
  have hh := hg.support.step a
  have hf := (hg.form 1 hk').difference (rate_nonneg hp 1) (rate_lower hp 1) a
  have hd : 0 ≤ 104*|U| * (R^2/s)*factor R 1^1 :=
    mul_nonneg (by positivity) (pow_nonneg (factor_nonneg hp _) _)
  have hr : edge R+1 ≤ l := by omega
  have hw (w : ℕ → E) :
      mass l (bracket (letter a) (single R k s U) w) ≤
        104*|U| * (R^2/s)*factor R 1^1*mass (edge R+1) w := by
    have he : bracket (letter a) (single R k s U) (trim (edge R+1) w) =
        bracket (letter a) (single R k s U) w :=
      hh.input _ _ (fun i hi => ite_eq_left hi)
    rw [←he]
    apply (hg.bound hR hk [a] hk' hl _).trans
    apply mul_le_mul_of_nonneg_left _ hd
    exact (mass_restrict (v:=trim (edge R+1) w)
      (fun i hi => ite_eq_right (not_lt.mpr hi)) l).trans (trim_mass _ _).le
  apply (commutator_bound h ha hb hr hh hd (hf.scalar _) hw v).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cutoff_force_cost hR ht (abs_nonneg U)) ha.positive)
    (mass_nonneg _ _)

end Squeezing.WaveQuantum

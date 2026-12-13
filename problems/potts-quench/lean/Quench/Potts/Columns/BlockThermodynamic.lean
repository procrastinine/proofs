module

public import Quench.Potts.Columns.BlockGap

/-!
# Thermodynamic release at an arbitrary homogeneous field
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Slab

open Matrix Heat
open scoped Classical

universe u
variable {C Y : Type u} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  {β d : ℝ} {n l p : ℕ} {a : C → ℝ}

local notation "Ω" n:arg => (Fin n → C)
local notation "Op" n:arg => (Matrix (Fin n → C) (Fin n → C) ℂ)

open Kubo Kubo.Locality NormedSpace
open scoped Matrix.Norms.L2Operator

variable [Nonempty C] {b t h F T ε : ℝ} {f : C → ℝ}

theorem bare_moment (hF : 0 ≤ F) (hf : ∀ c, |f c| ≤ F) (β b t : ℝ) (a : C → ℝ)
    (m : ℕ) [NeZero m] :
    Moment β a b t f m (Real.exp (1*(|b| * F))) 1 := by
  refine tilt_norm (X_hermitian _ _ _) (detector_hermitian _ _ _ _) ?_
  rw [detector,moved_eq,evolve_norm (hermitian _ _),norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (factor_norm hF fun x => hf _) (abs_nonneg _)

theorem leakage_limit (q F b t : ℝ) :
    Tendsto (leakage q F b t) atTop (𝓝 0) := by
  have h : Tendsto radius atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (2*m+1)] with i hi
    unfold radius
    omega
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp h
  unfold leakage
  simpa only [mul_zero,zero_mul, Function.comp_def] using
    (((ht.const_mul F).mul_const (Real.exp (16*q*|t|))).const_mul |b|)

theorem expense_limit (M R : ℝ) :
    Tendsto (expense R M (1/2)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp h
  unfold expense
  simpa only [mul_zero,zero_mul,zero_div,Function.comp_def] using
    (((ht.const_mul 4).mul_const (Real.sqrt (2 * (Real.exp R * M)))).div_const (R/2))

variable (C) in
theorem uniform_cauchy (hβ : 0 < β) (hF : 0 ≤ F) (T : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ l ≥ N, ∀ f : C → ℝ, (∀ c, |f c| ≤ F) →
      ∀ g : C → ℝ, ∀ h t : ℝ, |t| ≤ T →
        |spatial β t f n (fun _ => g) h - spatial β t f l (fun _ => g) h| < ε := by
  obtain ⟨d,hd,h⟩ := test C hβ (by norm_num : (0:ℝ) < 1/2)
  let M := Real.exp (1*(|(1:ℝ)| * F))
  have hkd : Tendsto (fun k : ℕ => k*d) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hd) tendsto_id
  have hl := (leakage_limit (q C) F 1 T).comp hkd
  have ht := (hl.const_mul 2).add (expense_limit M 1)
  rw [mul_zero,zero_add] at ht
  obtain ⟨k,hk,h₀,h₁⟩ := ((eventually_gt_atTop 0).and
    ((hl.eventually_lt_const zero_lt_one).and (ht.eventually_lt_const hε))).exists
  let : NeZero (k*d) := ⟨(Nat.mul_pos hk hd).ne'⟩
  refine ⟨3*(k*d),?_⟩
  intro n hn l hl' f hf g u t hT
  have hm := bare_moment hF hf β 1 t (field β u g) (k*d)
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  have hh : leakage (q C) F 1 t (k*d) ≤ leakage (q C) F 1 T (k*d) := by
    unfold leakage
    have hp : |t| ≤ |T| := hT.trans (le_abs_self _)
    gcongr
  have hc := lengths hβ hd hk rfl hn hl' (by norm_num) (by norm_num)
    (h (field β u g)) hF hf zero_lt_one (Real.exp_pos _) hm (hh.trans h₀.le)
  simp only [reading,one_mul] at hc
  refine lt_of_le_of_lt hc (lt_of_le_of_lt ?_ h₁)
  simp only [M,one_mul,Function.comp_def]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hh zero_le_two) _

/-- Release of a homogeneous real spin field in the infinite chain. -/
def signal (β t : ℝ) (f g : C → ℝ) (h : ℝ) :=
  atTop.limUnder fun n => spatial β t f n (fun _ => g) h

theorem signal_limit (hβ : 0 < β) (t : ℝ) (f g : C → ℝ) (h : ℝ) :
    Tendsto (fun n => spatial β t f n (fun _ => g) h) atTop (𝓝 (signal β t f g h)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  let F := ∑ c, |f c|
  have hF : 0 ≤ F := sum_nonneg fun _ _ => abs_nonneg _
  have hf (c) : |f c| ≤ F :=
    single_le_sum (f := fun c => |f c|) (fun _ _ => abs_nonneg _) (mem_univ c)
  obtain ⟨N,hN⟩ := uniform_cauchy C hβ hF |t| hε
  exact ⟨N,fun n hn l hl => by rw [Real.dist_eq]; exact hN n hn l hl f hf g h t le_rfl⟩

variable (C) in
theorem uniform_signal (hβ : 0 < β) (hF : 0 ≤ F) (T : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : C → ℝ, (∀ c, |f c| ≤ F) →
      ∀ g : C → ℝ, ∀ h t : ℝ, |t| ≤ T →
        |spatial β t f n (fun _ => g) h - signal β t f g h| ≤ ε := by
  obtain ⟨N,hN⟩ := uniform_cauchy C hβ hF T hε
  filter_upwards [eventually_ge_atTop N] with n hn
  intro f hf g h t ht
  refine le_of_tendsto ((signal_limit hβ t f g h).const_sub _).abs ?_
  filter_upwards [eventually_ge_atTop N] with l hl
  exact (hN n hn l hl f hf g h t ht).le

end Quench.Potts.Spatial.Slab
end

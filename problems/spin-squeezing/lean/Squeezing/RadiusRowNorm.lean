module

public import Squeezing.RadiusSandwich

@[expose] public section

/-!
# A row estimate for commuting Hermitian fields
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

variable {U : Fin N → Op N} {L : Op N}

theorem re_cross (x y : Space N) :
    (⟪x,y⟫_ℂ).re ≤ (‖x‖^2 + ‖y‖^2)/2 := by
  have h := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) x y)
  linarith only [h,sq_nonneg (‖x‖-‖y‖)]

theorem commuting_row (hu : ∀ i, star (U i) = U i)
    (hc : ∀ i j, Commute (U i) (U j)) (x : Fin N → Space N) :
    ‖∑ i, U i (x i)‖^2 ≤ ∑ i, ∑ j, ‖U j (x i)‖^2 := by
  have he (i j : Fin N) :
      ⟪U i (x i),U j (x j)⟫_ℂ = ⟪U j (x i),U i (x j)⟫_ℂ := by
    rw [← move (hu i),← mul_apply_eq_comp,(hc i j).eq,mul_apply_eq_comp,move (hu j)]
  have hn (v : Space N) : ‖v‖^2 = (⟪v,v⟫_ℂ).re := norm_sq_eq_re_inner (𝕜:=ℂ) v
  rw [hn,sum_inner]
  simp only [inner_sum,Complex.re_sum]
  have h (i j) : (⟪U i (x i),U j (x j)⟫_ℂ).re ≤
      (‖U j (x i)‖^2+‖U i (x j)‖^2)/2 := by
    rw [he]
    exact re_cross _ _
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    h i j).trans ?_
  simp only [← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => ‖U i (x j)‖^2)]
  linarith

theorem fields_commute (A : Mat N) (S : Single) (i j : Fin N) :
    Commute (field A S i) (field A S j) :=
  Commute.sum_left _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ =>
    commute_scales (parallel _ k l) _ _

theorem mass_mix (hb : Mixer B Δ K) (U V : Fin N → Op N) (v : Space N) :
    ∑ i, ∑ j, ‖U j (mix B V i v)‖^2 ≤ ∑ i, mass U (V i v) := by
  unfold mass
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun i j => ‖U j (V i v)‖^2)]
  apply Finset.sum_le_sum
  intro j _
  have he (i : Fin N) : U j (mix B V i v) = mix B (fun k => U j (V k v)) i := by
    rw [mix_apply]
    simp only [mix,map_sum,map_smul]
  simp only [he]
  exact hb.vectors _

theorem row_norm (hb : Mixer B Δ K) (A : Mat N) (hs : Axis S) (V : Fin N → Op N)
    (v : Space N) :
    ‖pair B (field A S) V v‖^2 ≤ ∑ i, mass (field A S) (V i v) := by
  rw [pair_eq,sum_apply]
  simp only [mul_apply_eq_comp]
  exact (commuting_row (field_star hs A) (fields_commute A S)
    (fun i => mix B V i v)).trans (mass_mix hb _ _ _)

/-- The local number is paid for by one factor of the maximal weight. -/
theorem residual_row_bound (ha : Averages A d) (hb : Mixer B Δ K)
    (v : Space N) (P : Op N)
    (hp : ‖P v‖^2 ≤ ∑ i, mass (field A Z) (count A i v)) :
    ‖P v‖^2 ≤
      2*K * (d * (‖M N (N*d) v‖ * ‖M N (N*d) (G (profile A B) Δ (N*d) v)‖ +
        2*K * expval (M N (N*d)) v)) := by
  refine hp.trans ?_
  refine (Finset.sum_le_sum fun i _ => z_control ha hb (count A i v)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (average_G ha hb v) (mul_nonneg (by norm_num) hb.positive.le)

theorem residual_row (ha : Averages A d) (hb : Mixer B Δ K) (v : Space N) :
    ‖pair B (field A Z) (count A) v‖^2 ≤
      2*K * (d * (‖M N (N*d) v‖ * ‖M N (N*d) (G (profile A B) Δ (N*d) v)‖ +
        2*K * expval (M N (N*d)) v)) :=
  residual_row_bound ha hb v _ (row_norm hb A z_axis (count A) v)

theorem profile_diag_of_contract (ha : Averages A d)
    (hc : ∀ f : Fin N → ℂ, ∑ i, ‖mix B f i‖^2 ≤ ∑ i, ‖f i‖^2) (i : Fin N) :
    |profile A B i i| ≤ d := by
  let f := fun j => A j i
  let g := fun j => ∑ l, B j l * f l
  have he (j : Fin N) : mix B (fun l => (f l:ℂ)) j = (g j:ℂ) := by
    simp only [mix,smul_eq_mul,g,Complex.ofReal_sum,Complex.ofReal_mul]
  have h := hc (fun j => (f j:ℂ))
  simp only [he,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  have hp : profile A B i i = ∑ j, f j * g j := by
    simp only [profile_apply,g,f,Finset.mul_sum,mul_assoc]
  rw [hp]
  have ht := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans
      (mul_le_mul (ha.col_sq i) (h.trans (ha.col_sq i))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha.positive)
  rw [←sq d] at ht
  exact (sq_le_sq.mp ht).trans_eq (abs_of_nonneg ha.positive)

theorem profile_diag (ha : Averages A d) (hb : Mixer B Δ K) (i : Fin N) :
    |profile A B i i| ≤ d := profile_diag_of_contract ha hb.contract i

theorem single_field {a : Fin N → ℝ} (ha : Averages A d) (hn : ∀ i, 0 ≤ a i)
    (hb : ∀ i, a i ≤ d) (v : Space N) :
    ‖row Y a v‖^2 ≤ N*d*d * expval (M N (N*d)) v := by
  have h := window_cap (fun _ : Unit => a) (u:=N*d) (w:=d) ha.positive
    (zero_le_one.trans ha.scale) (fun _ => hn)
    (fun _ => by simpa using Finset.sum_le_sum (s:=Finset.univ) fun i _ => hb i)
    (fun j => by simpa using hb j)
    (fun _ j => (hb j).trans (le_mul_of_one_le_right ha.positive ha.scale)) v
  simp only [Fintype.sum_unique] at h
  linarith only [h,sq_nonneg ‖nrow a v‖,sq_nonneg ‖row Z a v‖]

theorem signed_field {a : Fin N → ℝ} (ha : Averages A d) (hb : ∀ i, |a i| ≤ d)
    (v : Space N) : ‖row Y a v‖^2 ≤ 4 * (N*d*d) * expval (M N (N*d)) v := by
  let p := fun i => max (a i) 0
  let q := fun i => max (-a i) 0
  have hp := single_field ha (a:=p) (fun i => le_max_right _ _)
    (fun i => max_le ((le_abs_self _).trans (hb i)) ha.positive) v
  have hq := single_field ha (a:=q) (fun i => le_max_right _ _)
    (fun i => max_le ((neg_le_abs _).trans (hb i)) ha.positive) v
  have he : row Y a = row Y p - row Y q := by
    simp only [row,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh : a i = p i - q i := by
      unfold p q
      rcases le_total 0 (a i) with h | h <;> simp [h]
    rw [hh,Complex.ofReal_sub]
    module
  rw [he,sub_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (add_sq_le.trans ?_)
  linarith only [hp,hq]

end Squeezing.Radius

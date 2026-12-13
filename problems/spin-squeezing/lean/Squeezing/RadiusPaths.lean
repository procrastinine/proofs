module

public import Squeezing.RadiusTranslation

@[expose] public section

/-!
# Uniform exchange control by paths of overlapping translated windows
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ] [DecidableEq Γ]
variable {C S₀ : Finset Γ} {x : Γ}

omit [DecidableEq Γ] in
theorem step_path_sq (e : Fin N ≃ Γ) (v : Space N) (x y z : Γ) :
    stepCost e v x ^ 2 ≤ 8*stepCost e v (y+x-z)^2 + 2*stepCost e v (z-y)^2 := by
  have h := stepCost_path e v (y+x-z) (z-y)
  rw [show y+x-z+(z-y) = x by abel] at h
  refine (pow_le_pow_left₀ (stepCost_nn _ _ _) h 2).trans (add_sq_le.trans ?_)
  exact le_of_eq (by ring)

/-- A displacement common to a fixed fraction of the block costs at
most a constant times the block's mean pair cost. -/
theorem short_step (e : Fin N ≃ Γ) (v : Space N)
    (hs : S₀ ⊆ C) (hx : ∀ i ∈ S₀, i+x ∈ C) :
    (S₀.card:ℝ) * C.card * stepCost e v x^2 ≤
      10 * ((C.card:ℝ)^2 * singletCost (profile (block e C) 1) v) := by
  let f := fun a b => stepCost e v (a-b)^2
  have h1 : (∑ i ∈ S₀, ∑ j ∈ C, f (i+x) j) ≤ ∑ i ∈ C, ∑ j ∈ C, f i j := by
    have hu : S₀.image (· + x) ⊆ C := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      exact hx a ha
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => ∑ j ∈ C, f i j)
      hu (fun i _ _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    rw [Finset.sum_image (fun i _ j _ h => add_right_cancel h)] at h
    exact h
  have h2 : (∑ i ∈ S₀, ∑ j ∈ C, f j i) ≤ ∑ i ∈ C, ∑ j ∈ C, f i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun j _ _ => sq_nonneg _)
  have h := Finset.sum_le_sum (s:=S₀) fun i _ => Finset.sum_le_sum (s:=C) fun j _ =>
    step_path_sq e v x i j
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum] at h
  rw [← block_steps]
  dsimp only [f] at h1 h2
  linarith only [h,h1,h2]

open GraphEnergy.Torus (Point cube cube_card cube_mono)

variable {D L m b q : ℕ} [NeZero L]

omit [NeZero L] in
theorem short_cube {x : Point D L} (hb : 2*b ≤ m)
    (hx : ∀ i, (x i).val ≤ b) (y : Point D L) (hy : y ∈ cube D L b) :
    y+x ∈ cube D L m := by
  apply Fintype.mem_piFinset.mpr
  intro i
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have hh := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).2
  rw [Pi.add_apply,Fin.val_add]
  exact (Nat.mod_le _ _).trans_lt (by have := hx i; omega)

theorem cube_short_step (e : Fin N ≃ Point D L) (v : Space N) (hp : 0 < b)
    (hb : 2*b ≤ m) (hu : m ≤ 3*b) (hm : m ≤ L) (x : Point D L) (hx : ∀ i, (x i).val ≤ b) :
    stepCost e v x^2 ≤ 10 * (3:ℝ)^D * singletCost (profile (cubeAverage e m) 1) v := by
  have h := short_step e v (cube_mono D L (show b ≤ m by omega)) (short_cube hb hx)
  rw [cube_card D (show b ≤ L by omega),cube_card D hm,Nat.cast_pow,Nat.cast_pow] at h
  have hs : 0 ≤ singletCost (profile (cubeAverage e m) 1) v := by
    have ha := cube_averages e (m:=m) (by omega) hm
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (overlap_nonneg ha i j) (sq_nonneg _)
  have hb' : (m:ℝ)^D ≤ (3:ℝ)^D * b^D := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) D
  have hp' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < b^D * (m:ℝ)^D by positivity)
  unfold cubeAverage at hs ⊢
  linarith only [h,mul_le_mul_of_nonneg_right hb' (mul_nonneg (pow_nonneg hp'.le D) hs)]

/-- Split a periodic displacement into positive increments in all
coordinates. Each increment has length at most `b` in the maximum norm. -/
theorem cube_long_step (e : Fin N ≃ Point D L) (v : Space N) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ y : Point D L, (∀ i, (y i).val ≤ b) → stepCost e v y ≤ C)
    (hq : 0 < q) (x : Point D L) (hx : ∀ i, (x i).val < q*b) :
    stepCost e v x ≤ 2*q*C := by
  induction q generalizing x with
  | zero => omega
  | succ q ih =>
    by_cases hz : q = 0
    · subst q
      have h := he x fun i => by simpa using (hx i).le
      norm_num
      linarith only [hc,h]
    let y : Point D L := fun i => ⟨min (x i).val b,(min_le_left _ _).trans_lt (x i).isLt⟩
    have hy (i : Fin D) : (y i).val ≤ b := min_le_right _ _
    have hxy (i : Fin D) : ((x-y) i).val < q*b := by
      rw [Pi.sub_apply,Fin.sub_val_of_le (show y i ≤ x i from Fin.le_def.mpr (min_le_left _ _))]
      have hi := hx i
      rw [Nat.succ_mul] at hi
      have h0 : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hi)
      have hh : 0 < q*b := Nat.mul_pos (Nat.pos_of_ne_zero hz) h0
      change (x i).val - min (x i).val b < q*b
      omega
    have h := stepCost_path e v y (x-y)
    rw [add_sub_cancel] at h
    rw [Nat.cast_succ]
    linarith only [h,he y hy,ih (Nat.pos_of_ne_zero hz) (x-y) hxy]


theorem cube_paths (e : Fin N ≃ Point D L) (hn : 0 < N) (hp : 0 < b)
    (hb : 2*b ≤ m) (hu : m ≤ 3*b) (hm : m ≤ L)
    (hq : 0 < q) (hl : L ≤ q*b) (v : Space N) :
    expval (deficit N) v ≤
      40 * (q:ℝ)^2 * (3:ℝ)^D * singletCost (profile (cubeAverage e m) 1) v := by
  let C := 10 * (3:ℝ)^D * singletCost (profile (cubeAverage e m) 1) v
  have hc : 0 ≤ C := by
    have he := cube_short_step e v hp hb hu hm 0 (fun i => by simp)
    exact (sq_nonneg _).trans he
  have he (x : Point D L) (hx : ∀ i, (x i).val ≤ b) :
      stepCost e v x ≤ Real.sqrt C := Real.le_sqrt_of_sq_le
        (cube_short_step e v hp hb hu hm x hx)
  have hs (x : Point D L) : stepCost e v x^2 ≤ (2*q*Real.sqrt C)^2 :=
    pow_le_pow_left₀ (stepCost_nn e v x)
      (cube_long_step e v (Real.sqrt_nonneg _) he hq x
        (fun i => (x i).isLt.trans_le hl)) 2
  rw [deficit_steps e v hn]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i))
    (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,←Fintype.card_congr e,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity),mul_pow,Real.sq_sqrt hc]
  unfold C
  ring

end Squeezing.Radius

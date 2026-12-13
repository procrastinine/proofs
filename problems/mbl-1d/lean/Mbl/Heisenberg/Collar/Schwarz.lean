module

public import Mbl.Heisenberg.Collar.Vanishing
public import Mbl.Heisenberg.Preparation.Interpolation

/-!
# Smallness from missing bonds

Each bond whose removal forces a function to vanish gives a factor
four divided by the available complex radius. Apply the estimate on
successive coordinate lines, keeping all other coefficients arbitrary
throughout the induction.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Spectral Metric Function
open scoped Matrix.Norms.L2Operator

variable {Λ : Finset ℤ} {F : Point → Op Λ} {u : ℝ} {d : ℤ} {x : Point}

private def line (x : Point) (i : ℤ) (z : ℂ) : Point :=
  ⟨x.z,update x.bond i z⟩

private def radial (t z : ℂ) : Point := ⟨t,fun _ => z⟩

lemma Large.radius (h : Large u) : 2 ≤ u^(2048:ℤ) :=
  (le_trans (by norm_num) h.large).trans (h.base (by decide))

private lemma line_path (hx : Inner u x) (i : ℤ) :
    Path u (ball 0 (8*u^(2048:ℤ))) (line x i) := by
  refine ⟨isOpen_ball,?_,differentiableOn_const _,?_⟩
  · intro z hz
    rw [mem_ball,dist_zero_right] at hz
    refine ⟨hx.allowed.field,fun j => ?_⟩
    by_cases hj : j = i
    · simp only [hj,line,update_self]; exact hz.le
    simp only [line,update_of_ne hj]
    exact hx.allowed.bonds j
  · intro j
    by_cases hj : j = i
    · simp only [line,hj,update_self]; exact differentiableOn_id
    simp only [line,update_of_ne hj]
    exact differentiableOn_const _

private lemma line_inner (hx : Inner u x) (i : ℤ) {z : ℂ}
    (hz : z ∈ closedBall (0:ℂ) (u^(2048:ℤ))) : Inner u (line x i z) := by
  rw [mem_closedBall,dist_zero_right] at hz
  refine ⟨hx.field,fun j => ?_⟩
  by_cases hj : j = i
  · simp only [hj,line,update_self]; exact hz
  simp only [line,update_of_ne hj]
  exact hx.bonds j

private lemma radial_path {t : ℂ} (ht : ‖t‖ ≤ u^(-128:ℤ)) :
    Path u (ball 0 (8*u^(2048:ℤ))) (radial t) := by
  refine ⟨isOpen_ball,?_,differentiableOn_const _,fun _ => differentiableOn_id⟩
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  exact ⟨ht.trans (le_mul_of_one_le_left ((norm_nonneg _).trans ht) (by norm_num)),
    fun _ => hz.le⟩

private lemma gain (h : Regular u F d) (hu : Large u)
    {g : ℂ → Point} (hg : Path u (ball 0 (8*u^(2048:ℤ))) g) {M : ℝ}
    (hM : ∀ z ∈ closedBall (0:ℂ) (u^(2048:ℤ)), ‖F (g z)‖ ≤ M) (hzero : F (g 0) = 0) :
    ‖F (g 1)‖ ≤ (4/u^(2048:ℤ)) * M := by
  have hr := hu.radius
  have hs : closedBall (0:ℂ) (u^(2048:ℤ)) ⊆ ball 0 (8*u^(2048:ℤ)) :=
    closedBall_subset_ball (by linarith)
  have hy : (1:ℂ) ∈ closedBall (0:ℂ) (u^(2048:ℤ)) := by
    rw [mem_closedBall,dist_zero_right,norm_one]
    linarith
  have hd := dslope_max hr ((h.diff hg).mono hs) hM (by simp : ‖(0:ℂ)‖ ≤ 1) hy
  have he := norm_dslope_identity (fun z => F (g z)) 0 1
  rw [sub_zero,norm_one,one_mul,hzero,sub_zero] at he
  rw [← he,div_mul_eq_mul_div]
  exact hd

private lemma many_gains (h : Regular u F d) (hu : Large u) (S : Finset ℤ)
    (hz : ∀ i ∈ S, ∀ x, Allowed u x → RealPoint x → x.bond i = 0 → F x = 0)
    (hx : Inner u x) (hs : ∀ i ∈ S, x.bond i = 1) :
    ‖F x‖ ≤ (4/u^(2048:ℤ))^S.card * u^d := by
  induction S using Finset.induction_on generalizing x with
  | empty => simpa using h.bound x hx.allowed
  | @insert i S hi ih =>
    have h₀ : F (line x i 0) = 0 := h.continue_zero (hz i (mem_insert_self _ _))
      (line_inner hx i (mem_closedBall_self (hu.zp _).le)) (by simp [line])
    have he : line x i 1 = x := by
      rw [line,← hs i (mem_insert_self _ _),update_eq_self]
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    refine (congrArg (fun z => ‖F z‖) he.symm).trans_le (gain h hu (line_path hx i) ?_ h₀)
    intro z hz'
    refine ih (fun j hj => hz j (mem_insert_of_mem hj)) (line_inner hx i hz') ?_
    intro j hj
    simp only [line,update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    exact hs j (mem_insert_of_mem hj)

lemma Regular.first_order (h : Regular u F d) (hu : Large u) (hd : d ≤ 20)
    (hz : ∀ y, Allowed u y → (∀ i, y.bond i = 0) → F y = 0)
    {t : ℂ} (ht : ‖t‖ ≤ u^(-128:ℤ)) :
    ‖F (physical t)‖ ≤ (u^1000)⁻¹ := by
  have hg := radial_path ht
  have hs : closedBall (0:ℂ) (u^(2048:ℤ)) ⊆ ball 0 (8*u^(2048:ℤ)) :=
    closedBall_subset_ball (by linarith [hu.radius])
  have h₀ := hz _ (hg.allowed 0 (mem_ball_self (by linarith [hu.radius]))) (fun _ => rfl)
  refine (gain h hu hg (fun z h' => h.bound _ (hg.allowed z (hs h'))) h₀).trans ?_
  have he : u^(-1000:ℤ) = (u^1000)⁻¹ := by rw [_root_.zpow_neg,zpow_ofNat]
  rw [← he,div_eq_mul_inv,← _root_.zpow_neg,mul_assoc,← zpow_add₀ hu.pos.ne']
  exact hu.factor (by linarith [hu.big]) (by omega)

lemma Regular.high_order (h : Regular u F d) (hu : Large u) (hd : d ≤ 20)
    (S : Finset ℤ) (hs : 1 ≤ S.card)
    (hz : ∀ i ∈ S, ∀ y, Allowed u y → RealPoint y → y.bond i = 0 → F y = 0)
    {t : ℂ} (ht : ‖t‖ ≤ u^(-128:ℤ)) :
    ‖F (physical t)‖ ≤ u^(-1000*(S.card:ℤ)-4) := by
  have hx : Inner u (physical t) := ⟨ht,fun _ => by
    simp only [physical,norm_one]; linarith [hu.radius]⟩
  refine (many_gains h hu S hz hx (fun _ _ => rfl)).trans ?_
  have hh : 4/u^(2048:ℤ) ≤ u^(-2047:ℤ) := by
    rw [div_eq_mul_inv,← _root_.zpow_neg]
    exact hu.factor (by linarith [hu.big]) (by decide)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg (by norm_num) (hu.zp _).le) hh S.card) (hu.zp _).le).trans ?_
  rw [← zpow_natCast,← _root_.zpow_mul,← zpow_add₀ hu.pos.ne']
  exact hu.raise (by omega)

end Mbl.Heisenberg.Collar

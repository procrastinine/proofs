module

public import Squeezing.QuarticThermalFlux

@[expose] public section

/-!
# The cost of planar order in charge fluctuations

The unbounded linear test in the exact flux formula can be replaced by
$g_D(x)=Dx/(D+x^2)$, centred on the half-step. On adjacent charges the
loss in its slope is bounded by a second moment divided by $D$. The
same function controls the outward energy increment for a quartic
potential. Thus a lower bound on planar order yields a lower bound on
the charge width without inserting an estimate on the fourth moment.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open Axial

/-- A linear test near the centre which decays at large charge. -/
def probe (D x : ℝ) := D*x/(D+x^2)

theorem probe_sq {D : ℝ} (hD : 0 < D) (x : ℝ) : probe D x ^ 2 ≤ x^2 := by
  unfold probe
  rw [div_pow,mul_pow,div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hD.le (show D ≤ D+x^2 by nlinarith) 2) (sq_nonneg x)
  linarith

theorem probe_step {D : ℝ} (hD : 0 < D) (m : ℝ) :
    1 - 3*(m^2+1)/D ≤ probe D (m+1/2) - probe D (m-1/2) := by
  have h : 0 ≤ 11/4 * D^2 + D*(5*m^4 + 8*m^2 + 23/16) +
      3*(m^2+1)*(m^2-1/4)^2 := by positivity
  unfold probe
  field_simp
  linear_combination 16*h

theorem pointwise {D M r : ℝ} (hD : 0 < D) (hr : 0 ≤ r) (hm : r ≤ M) (m : ℝ) :
    r + m ≤ r * probe D (m+1/2) - (r + 2*m) * probe D (m-1/2) +
      (2+3*M/D)*(m^2+1) := by
  have h₁ := mul_le_mul_of_nonneg_left (probe_step hD m) hr
  have h₂ := mul_le_mul_of_nonneg_right hm (show 0 ≤ 3*(m^2+1)/D by positivity)
  have h₃ : 2*m*probe D (m-1/2) ≤ m^2+(m-1/2)^2 := by
    nlinarith only [sq_nonneg (m-probe D (m-1/2)),probe_sq hD (m-1/2)]
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem exp_difference (x y : ℝ) :
    Real.exp x - Real.exp y ≤ (x-y)*Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [←Real.exp_add,sub_add_cancel] at h
  linarith

/-- A bound on the outward energy cost, weighted by a half-step test. -/
def Growth (F : ℝ → ℝ) (D c : ℝ) : Prop :=
  ∀ m : ℝ, (F (m+1) - F m)*probe D (m+1/2) ≤ c*(m+1/2)^2

theorem weighted_step {F : ℝ → ℝ} {D c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hg : Growth F D c) (m E : ℝ) :
    let u := Real.exp (-β*(E+F m))
    let v := Real.exp (-β*(E+F (m+1)))
    (u-v)*probe D (m+1/2) ≤
      2*β*c * (u*(m^2+1) + v*((m+1)^2+1)) := by
  intro u v
  have hu : 0 < u := Real.exp_pos _
  have hv : 0 < v := Real.exp_pos _
  have hf := hg m
  rcases le_total 0 (probe D (m+1/2)) with hp|hp
  · have h : u-v ≤ β*(F (m+1)-F m) * u := by
      dsimp [u,v]
      apply (exp_difference _ _).trans
      exact le_of_eq (by ring)
    have ht : (m+1/2)^2 ≤ 2*(m^2+1) := by nlinarith [sq_nonneg (m-1/2)]
    linarith only [mul_le_mul_of_nonneg_right h hp,
      mul_le_mul_of_nonneg_left hf (mul_nonneg hβ hu.le),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ β*c*u by positivity),
      show 0 ≤ 2*β*c*v*((m+1)^2+1) by positivity]
  · have h : β*(F (m+1)-F m) * v ≤ u-v := by
      have hd := exp_difference (-β*(E+F (m+1))) (-β*(E+F m))
      dsimp [u,v]
      linarith only [hd]
    have ht : (m+1/2)^2 ≤ 2*((m+1)^2+1) := by nlinarith [sq_nonneg (m+3/2)]
    linarith only [mul_le_mul_of_nonpos_right h hp,
      mul_le_mul_of_nonneg_left hf (mul_nonneg hβ hv.le),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ β*c*v by positivity),
      show 0 ≤ 2*β*c*u*(m^2+1) by positivity]


variable {ι : Type*} [Fintype ι] {E m r : ι → ℝ}

theorem weighted_degree (d : Entries E m r) (p : ι → ℝ) :
    (∑ i, ∑ j, d.a i j * (p i+p j)) = ∑ i, 2*(r i + m i)*p i := by
  simp_rw [mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => d.a i j * p j)]
  simp_rw [←Finset.sum_mul,d.row,d.col]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem flux_upper (d : Entries E m r) {F : ℝ → ℝ} {D c β M : ℝ}
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hg : Growth F D c)
    (hM : ∀ i, r i + m i ≤ M) :
    let w (i : ι) := Real.exp (-β*(E i+F (m i)))
    (∑ i, w i * (r i * probe D (m i+1/2) - (r i+2*m i) * probe D (m i-1/2))) ≤
      4*β*c*M * ∑ i, w i * (m i^2+1) := by
  intro w
  let p (i : ι) := w i * (m i^2+1)
  have hp (i : ι) : 0 ≤ p i := mul_nonneg (Real.exp_pos _).le (by positivity)
  have hedge (i j : ι) : d.a i j * ((w i-w j)*probe D (m i+1/2)) ≤
      2*β*c * (d.a i j * (p i+p j)) := by
    by_cases hij : d.a i j = 0
    · simp [hij]
    rw [mul_left_comm (2*β*c)]
    apply mul_le_mul_of_nonneg_left _ (d.nonneg i j)
    obtain ⟨he,hm,_⟩ := d.jump i j hij
    dsimp [p,w]
    rw [he,hm]
    exact weighted_step hc hβ hg (m i) (E i)
  rw [flux d]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hedge i j))).trans
  simp_rw [←Finset.mul_sum,weighted_degree d]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change 2*β*c * (2*(r i+m i)*p i) ≤ 4*β*c*M*p i
  linarith only [mul_le_mul_of_nonneg_right (hM i) (show 0 ≤ β*c*p i by
    have := hp i
    positivity)]

theorem response [Nonempty ι] (d : Entries E m r) {F : ℝ → ℝ} {D c β M : ℝ}
    (hD : 0 < D) (hc : 0 ≤ c) (hβ : 0 ≤ β) (hg : Growth F D c)
    (hM : ∀ i, r i ≤ M ∧ r i+m i ≤ M) :
    let w (i : ι) := Real.exp (-β*(E i+F (m i)))
    (∑ i, w i*(r i+m i))/(∑ i,w i) ≤
      (2+3*M/D+4*β*c*M) * (1+(∑ i,w i*m i^2)/(∑ i,w i)) := by
  intro w
  have hz : 0 < ∑ i, w i := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hb := flux_upper d hc hβ hg (fun i => (hM i).2)
  let S (i : ι) := r i * probe D (m i+1/2) - (r i+2*m i) * probe D (m i-1/2)
  change (∑ i, w i*S i) ≤ 4*β*c*M * ∑ i, w i*(m i^2+1) at hb
  have hs (i : ι) : w i * (r i+m i) ≤
      w i*S i + (2+3*M/D) * (w i*(m i^2+1)) := by
    have hi : 0 ≤ w i := (Real.exp_pos _).le
    dsimp [S]
    linear_combination w i*pointwise hD (d.row_nonneg i) (hM i).1 (m i)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hh
  simp only [mul_add,mul_one,Finset.sum_add_distrib] at hb hh
  rw [div_le_iff₀ hz,mul_assoc,add_mul 1,one_mul,div_mul_cancel₀ _ hz.ne']
  simp only [mul_add,Finset.sum_add_distrib]
  linarith only [hb,hh]

end Squeezing.QuarticThermal

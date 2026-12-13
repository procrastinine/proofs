module

public import Squeezing.WaveQuantumIncident

@[expose] public section

/-!
# Interaction-picture control of all field words
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset


variable {T : Type*} [Ring T] [Algebra ℂ T]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {ι κ α : Type*} {P Q B Y t u M : ℝ} {k : ℕ}

def gauge (G : T →ₗ[ℂ] H) := (normSeminorm ℂ H).comp G

theorem gauge_apply (G : T →ₗ[ℂ] H) (A : T) : gauge G A = ‖G A‖ := rfl

theorem sign_swap (G : T →ₗ[ℂ] H) (A B : T) :
    ‖G (bracket A B)‖ = ‖G (bracket B A)‖ := by
  rw [show bracket A B = -bracket B A by rw [bracket,bracket,neg_sub],map_neg,norm_neg]

theorem transport (G : ℝ → T →ₗ[ℂ] H) (V : T) (W : ℝ → T) (hu : 0 ≤ u)
    (h : ∀ w ∈ Set.Icc 0 u, HasDerivAt (fun v => G v (W v)) (G w (bracket V (W w))) w)
    (hm : ∀ w ∈ Set.Icc 0 u, gauge (G w) (bracket (W w) V) ≤ M) :
    gauge (G u) (W u) ≤ gauge (G 0) (W 0)+u*M := by
  let f := fun v => G v (W v)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=f)
    (f':=fun v => G v (bracket V (W v)))
    (fun w hw => (h _ hw).hasDerivWithinAt)
    (fun w hw => (sign_swap _ _ _).le.trans (hm w hw)) (convex_Icc (0:ℝ) u)
    (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu)
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hu] at hh
  change ‖f u‖ ≤ ‖f 0‖+u*M
  linarith only [hh,norm_sub_norm_le (f u) (f 0)]

variable [Fintype α] [Fintype κ]

def word (a : ℝ → ι → T) (xs : List ι) (u : ℝ) := (xs.map (a u)).prod

/-- The bound uses the sum of incident weights at one site, even
when the perturbation is a sum over all bonds. The map G evaluates a
time-dependent word in the interaction picture. Only its ordinary
derivative along those words is required. -/
theorem interaction_moments (G : ℝ → T →ₗ[ℂ] H) (L : α → T) (V : κ → T)
    (cost : α → κ → ℝ) (a : ℝ → ι → α → ℂ)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hb : 0 ≤ B) (hy : 0 < Y)
    (hchoice : (k:ℝ)*(P*Q) ≤ Y/2) (hsmall : t*B ≤ 1/2)
    (hcoef : ∀ u ∈ Set.Icc 0 t, ∀ i, ∑ j, ‖a u i j‖ ≤ P)
    (hbond : ∀ u ∈ Set.Icc 0 t, Incident (gauge (G u)) L V cost k B Q)
    (hnorm : ∀ u ∈ Set.Icc 0 t, ‖G u 1‖ ≤ 1)
    (hinit : ∀ xs : List ι, xs.length ≤ k →
      ‖G 0 (word (fun u => mix L (a u)) xs 0)‖ ≤ (Y/2)^xs.length)
    (hflow : ∀ xs : List ι, xs.length ≤ k → ∀ u ∈ Set.Icc 0 t,
      HasDerivAt (fun w => G w (word (fun v => mix L (a v)) xs w))
        (G u (bracket (∑ e, V e) (word (fun v => mix L (a v)) xs u))) u) :
    ∀ xs : List ι, xs.length ≤ k → ∀ u ∈ Set.Icc 0 t,
      ‖G u (word (fun v => mix L (a v)) xs u)‖ ≤ Y^xs.length := by
  refine moments (fun u => gauge (G u)) (fun u => mix L (a u)) (fun _ => ∑ e, V e)
    hb (mul_nonneg hp hq) hy hchoice hsmall (fun u => map_zero _) (fun u => map_add_le_add _)
    hinit ?_ ?_ hnorm
  · intro u hu us vs h0 hk
    exact (hbond u hu).mixed (a u) hp (hcoef u hu) us h0 (by omega) _
  intro xs hx u hu M hm
  exact transport G _ (word (fun v => mix L (a v)) xs) hu.1
    (fun w hw => hflow xs hx w ⟨hw.1,hw.2.trans hu.2⟩) hm

end Squeezing.WaveQuantum

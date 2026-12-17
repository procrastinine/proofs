import Kpz.ThermalCurrent.VertexQuadraticEntrance

/-!
# Stationary marked evaluation

A test whose left part is a free sweep can have a moving measurement
on the remaining interval. After tracing out that interval, only
pointwise convergence of its register output is needed on each pair
of complete marked blocks. The proof works for an arbitrary unitary
gate with a limiting free output.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}


variable {R : Gate α d} {T : Fin N → Mat α} {E : Bool → PairM α (Fin d)}
    {n m : ℕ}


open Filter Topology Kpz.Rows.Finite
variable [Nonempty α] {D : ∀ n : ℕ, Joint α d n} {C : ℝ} {δ : ℕ → ℝ}

/-- A normalized test in the presence of an entrance insertion. -/
def observe (η : Bond d) (β : ℝ) (D : ∀ n : ℕ, Joint α d n) (M : Joint α d n) : ℂ :=
  tested (D n * M) (freeState η β n) / mass η β D n

/-- A test reduced at the left end of the marked portion. -/
def reduced (D : ∀ n : ℕ, Joint α d n) (k : ℕ) (M : Joint α d n) (A : Obs d n) :=
  tested (pad n 0 (D k) * M) A

private lemma change_limit {f g : ℕ → ℂ} {x : ℂ} {e : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, dist (f n) (g n) ≤ e n) :
    Tendsto f atTop (𝓝 x) := by
  have hz : Tendsto (fun n => f n - g n) atTop (𝓝 0) := by
    simp only [dist_eq_norm] at hf
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hf he)
  simpa only [sub_add_cancel,zero_add] using hz.add hg

namespace Localized

variable (h : Localized D C δ)
include h

lemma reduce_error (P : Segment d) (hk : 1 ≤ n) (hl : n ≤ P.len)
    (M : Joint α d P.len) {B : ℝ} (hb : ‖M‖ ≤ B) :
    dist (tested (D P.len * M) P.mat) (reduced D n M P.mat) ≤ δ n * B := by
  refine (tested_dist P.nonneg P.normalized _ _).trans ?_
  rw [← Matrix.sub_mul]
  have ht := h.tail hk hl
  exact (norm_mul_le ..).trans (mul_le_mul ht hb (norm_nonneg _) ((norm_nonneg _).trans ht))

lemma moving (S : Scale (Z η β)) (hm : Forgets η β R ρ)
    {z : ℂ} (hz : Tendsto (mass η β D) atTop (𝓝 z))
    {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) {Y : ℕ → Mat α} {X : Mat α}
    (hy : Tendsto Y atTop (𝓝 X)) :
    Tendsto (fun i => receive D R (Y i) (l i) (freeState η β (l i)))
      atTop (𝓝 (z*ntr (ρ*X))) := by
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp hy).const_mul C
  rw [mul_zero] at he
  refine change_limit ((h.receive_limit S hm hz X).comp hl) he (Eventually.of_forall fun i => ?_)
  change dist (tested (D (l i) * registerSweep R (Y i) (l i)) _)
    (tested (D (l i) * registerSweep R X (l i)) _) ≤ _
  refine (tested_dist (freeState_nonnegative _ _ _) (freeState_normalized _ _ _) _ _).trans ?_
  have hx : registerSweep R (Y i) (l i) - registerSweep R X (l i) =
      registerSweep R (Y i-X) (l i) := by
    rw [registerSweep,registerSweep,registerSweep,map_sub,Matrix.mul_sub,Matrix.sub_mul]
  rw [← Matrix.mul_sub,hx]
  exact (norm_mul_le ..).trans (mul_le_mul (h.bound _) (norm_spin R _ _) (norm_nonneg _) h.nonneg)

theorem marked (S : Scale (Z η β)) (hm : Forgets η β R ρ)
    {z : ℂ} (hz : Tendsto (mass η β D) atTop (𝓝 z)) (hne : z ≠ 0)
    {l r : ℕ → ℕ} (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop)
    (M : ℕ → ∀ n : ℕ, Joint α d n) (X : Mark → ℕ → Mat α) (Y : Mark → Mat α)
    {B : ℝ} (hb : 0 ≤ B) (hM : ∀ i n, l i+2 ≤ n → ‖M i n‖ ≤ B)
    (hX : ∀ b, Tendsto (X b) atTop (𝓝 (Y b)))
    (hp : ∀ b, ∀ᶠ i in atTop,
      let P := Mark.ambient η β (l i) (r i) b
      let k := l i - Mark.left b
      reduced D k (M i P.len) P.mat = receive D R (X b i) k (freeState η β k)) :
    Tendsto (fun i => observe η β D (M i (l i+r i+2))) atTop
      (𝓝 (∑' b, ((law η β S).mark b:ℂ) * ntr (ρ*Y b))) := by
  let F := fun i n => tested (D n * M i n)
  have he : Tendsto (fun i => F i (l i+r i+2) (freeState η β (l i+r i+2))) atTop
      (𝓝 (∑' b, ((law η β S).mark b:ℂ) * (z * ntr (ρ*Y b)))) := by
    refine free_mark_limit η β S F (k := 0) hl hr (mul_nonneg h.nonneg hb) ?_ ?_
    · intro i b h₁ h₂
      let P := Mark.ambient η β (l i) (r i) b
      have hn : l i+2 ≤ P.len := by rw [show P.len = _ from Mark.ambient_length η β h₁ h₂]; omega
      rw [pow_zero,mul_one]
      exact (tested_bound P.nonneg P.normalized _).trans ((norm_mul_le ..).trans
        (mul_le_mul (h.bound _) (hM _ _ hn) (norm_nonneg _) h.nonneg))
    · intro b
      have hk := (tendsto_sub_atTop_nat (Mark.left b)).comp hl
      have hg := (h.limit.comp hk).mul_const B
      rw [zero_mul] at hg
      refine change_limit (h.moving S hm hz hk (hX b)) hg ?_
      filter_upwards [hp b,hk.eventually (eventually_ge_atTop 1),
        hl.eventually (eventually_ge_atTop (Mark.left b)),
        hr.eventually (eventually_ge_atTop (Mark.right b))] with i hi h₀ h₁ h₂
      let P := Mark.ambient η β (l i) (r i) b
      have hn : l i+2 ≤ P.len := by rw [show P.len = _ from Mark.ambient_length η β h₁ h₂]; omega
      simp only [Function.comp_apply] at hi ⊢
      rw [← hi]
      exact h.reduce_error P h₀ (by dsimp only [Function.comp_apply,id_eq]; omega)
        _ (hM _ _ hn)
  have ht : Tendsto (fun i => l i+r i+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => by omega) hl
  have hf := he.div (hz.comp ht) hne
  have hi (b : Mark) : ((law η β S).mark b:ℂ) * (z * ntr (ρ*Y b)) =
      z * (((law η β S).mark b:ℂ) * ntr (ρ*Y b)) := mul_left_comm _ _ _
  simp_rw [hi] at hf
  rw [tsum_mul_left,mul_div_cancel_left₀ _ hne] at hf
  exact hf

end Localized
end Endpoint
end Quadratic
end Kpz.ThermalCurrent

import Kpz.Profile.WaveSquareAxisWindow
import Kpz.Profile.WaveSquareThreeChanges

/-!
# Averaging a newly attached edge

The two rectangles already present and the extended one have bounded
moments for bounded times. Rescaling the new edge before taking these
moments makes the bound independent of the length of the increment.
-/

noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Schur Square.Disk Square.Disk.Table Square.Circle Square.Cauchy

variable {n : ℕ} [NeZero n] {T : Bool → ℝ} {K₀ : Op Space} {r : ℝ}

def price (K₀ : Op Space) (e : Bool) (r : ℝ) (p : Coupling n) :=
  Circle.cost (rotor K₀ (enlarged e p)) (rotor K₀ (partialSquare e false p))
    (rotor K₀ (partialSquare e true p)) (fresh e r p)

def advance (T : Bool → ℝ) (e : Bool) (r : ℝ) := update T e (T e + r^2)

lemma advance_nonneg (ht : ∀ e, 0 ≤ T e) (e : Bool) (r : ℝ) :
    ∀ b, 0 ≤ advance T e r b :=
  update_nonneg ht e (add_nonneg (ht e) (sq_nonneg r))

lemma advance_upper {R : ℝ} (ht : ∀ e, T e ≤ R) (e : Bool) (hr : r ∈ Ioc 0 1) :
    ∀ b, advance T e r b ≤ R+1 := by
  intro b
  unfold advance update
  split
  · exact add_le_add (ht _) (pow_le_one₀ hr.1.le hr.2)
  linarith [ht b]

omit [NeZero n] in
lemma fresh_scaled (e : Bool) (hr : 0 < r) (p : Coupling n) :
    Scaled p.2 e (fresh e r p) r := fun z =>
  congrArg (fun B => value B z) (restore hr (Table.edge e false p.2))

variable (n : ℕ) [NeZero n]

lemma price_window {I : Type*} {T : I → Bool → ℝ} {R : ℝ} {r : I → ℝ}
    (ht : ∀ i e, 0 ≤ T i e) (hb : ∀ i e, T i e ≤ R)
    (hr : ∀ i, r i ∈ Ioc 0 1) (e : Bool) (K₀ : Op Space) :
    Windowed (fun i => intervalLaw n (T i) e ((r i)^2)) (fun i => price K₀ e (r i)) := by
  let μ := fun i => intervalLaw n (T i) e ((r i)^2)
  have hF : Windowed μ (fun _ p => rotor K₀ (enlarged e p)) :=
    (rotor_window n (fun i => advance_nonneg (ht i) e (r i))
      (fun i => advance_upper (hb i) e (hr i)) K₀).pull (a:=id)
      (b:=fun _ => enlarged e) (fun i => interval_new n (ht i) e (sq_nonneg (r i)))
  have hG (o : Bool) : Windowed μ (fun _ p => rotor K₀ (partialSquare e o p)) :=
    (rotor_window n ht hb K₀).pull (a:=id) (b:=fun _ => partialSquare e o)
      (fun i => (interval_old n (ht i) e o (sq_nonneg (r i))).1)
  have hX : Windowed μ (fun i p => edgeCost (fresh e (r i) p)) := by
    have h := Windowed.fixed (I:=I) (axis_size n zero_le_one 0)
    exact (Windowed.constant _ (8*(n:ℝ)^2)).mul
      (h.pull (a:=id) (b:=fun i => fresh e (r i))
        (fun i => fresh_preserving n (ht i) e (hr i).1))
  exact ((((Windowed.constant μ 1).add hF.norm).add (hG false).norm).add
    ((Windowed.constant μ 3).mul hX)).add (hG true).norm

variable {n}

def traceProjection (K₀ : Op Space) (A : Table n) := av (rotor K₀ A)

def traceDrift (K₀ : Op Space) (e : Bool) (A : Table n) :=
  Cauchy.source n e (multiplierAt e) (traceProjection K₀ A)

def traceChange (K₀ : Op Space) (e : Bool) (r : ℝ) (p : Table n × Edge n) :=
  av (localChange e r (multiplierAt e) (rotor K₀ p.1) p.2)

variable (n)

lemma projection_moments (ht : ∀ e, 0 ≤ T e) (K₀ : Op Space) :
    PolynomialMoments (timed n T) (traceProjection K₀) :=
  (rotor_moments ((actual n ht).local_bound ht) (actual n ht).factored K₀).linear av

lemma drift_moments (ht : ∀ e, 0 ≤ T e) (K₀ : Op Space) (e : Bool) :
    PolynomialMoments (timed n T) (traceDrift K₀ e) :=
  (projection_moments n ht K₀).drift n e _

lemma change_moments (ht : ∀ e, 0 ≤ T e) (e : Bool) (K₀ : Op Space) (r : ℝ) :
    PolynomialMoments ((timed n T).prod (axisLaw n 1)) (traceChange K₀ e r) :=
  impulse_moments (axis_increment n) ((actual n ht).local_bound ht) (actual n ht).factored K₀ e r _

def meanProjection (K₀ : Op Space) (T : Bool → ℝ) :=
  ∫ A, traceProjection K₀ A ∂timed n T

def meanDrift (K₀ : Op Space) (T : Bool → ℝ) (e : Bool) :=
  ∫ A, traceDrift K₀ e A ∂timed n T

variable (hk : ∀ j : ℤ, K₀ (basis j) = if 0 ≤ j then basis j else -(basis j))

include hk

theorem integrated_step (ht : ∀ e, 0 ≤ T e) (e : Bool) (hr : 0 < r) :
    (∫ p, traceChange K₀ e r (partialSquare e false p,fresh e r p) ∂intervalLaw n T e (r^2)) =
      r^2 • meanDrift n K₀ T e := by
  have hi := change_moments n ht e K₀ r
  rw [hi.transport (fresh_independent n ht e hr),integral_prod _ hi.integrable,
    meanDrift,← integral_smul]
  apply integral_congr_ae
  filter_upwards [(actual n ht).factored] with A hA
  exact (mean_local (axis_increment n) e r (multiplierAt e) (rotor K₀ A)).trans
    (congrArg (fun D => r^2 • D) (lead_av _ _ _ (rotor_condition hk hA e)))

theorem changes_ae (ht : ∀ e, 0 ≤ T e) (e : Bool) (hr : r ∈ Ioc 0 1) :
    ∀ᵐ p ∂intervalLaw n T e (r^2),
      let M := ‖price K₀ e r p‖^6
      let A := partialSquare e true p
      let B := enlarged e p
      ‖traceProjection K₀ B-traceProjection K₀ A-
        traceChange K₀ e r (partialSquare e false p,fresh e r p)‖ ≤ (40*r^3)*M ∧
      ‖traceProjection K₀ B-traceProjection K₀ A‖ ≤ (3*r)*M ∧
      ∀ b : Bool, ‖traceDrift K₀ b B-traceDrift K₀ b A‖ ≤ (120*r)*M := by
  have hB : ∀ᵐ p ∂intervalLaw n T e (r^2), p.2.Factorization :=
    measurePreserving_snd.quasiMeasurePreserving.ae
      (actual n (update_nonneg ht e (sq_nonneg r))).factored
  have hX := (fresh_preserving n ht e hr.1).quasiMeasurePreserving.ae
    (axis_ready n zero_le_one)
  filter_upwards [hB,hX,interval_identity n ht e (sq_nonneg r) K₀ hk] with p hp hX hi
  exact (fresh_scaled e hr.1 p).changes hp hX hr.1.le hr.2 hi.1 hi.2

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

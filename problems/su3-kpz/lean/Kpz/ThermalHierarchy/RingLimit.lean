import Kpz.ThermalHierarchy.RingDynamics
import Kpz.ThermalHierarchy.Fourth
import Kpz.ThermalHierarchy.Drift

/-!
# A linear lower bound even at an exceptional temperature

The finite-system assumptions are written in terms of Gibbs traces.
They concern a static equilibrium derivative, variances in fields
tending to zero and approximation of a current correlation for times
up to a fixed fraction of the circumference. The lower bound does
not use nonvanishing of the overlap with the ordered pairs.
-/

noncomputable section

open Matrix Filter Set Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport
open scoped Topology

namespace Kpz.ThermalHierarchy

/-- Finite-volume observables. H is the Hamiltonian, Q the total spin,
X the centered conserved charge of the next flow, J the total current. -/
structure Ring where
  ι : Type
  [finite : Fintype ι]
  [eq : DecidableEq ι]
  [nonempty : Nonempty ι]
  H : Matrix ι ι ℂ
  Q : Matrix ι ι ℂ
  X : Matrix ι ι ℂ
  J : Matrix ι ι ℂ
  energy : Hᴴ = H
  charge : Qᴴ = Q
  next : Xᴴ = X
  current : Jᴴ = J
  spin : Commute H Q
  flow : Commute H X
  compat : Commute Q X

attribute [instance] Ring.finite Ring.eq Ring.nonempty

namespace Ring

variable (P : Ring) {β L B : ℝ}

def drift (β L s : ℝ) := (gibbs (tilt P.H β P.X s) 1 (P.Q * P.J)).re / L

def autocorrelation (β L s : ℝ) := (gibbs P.H β (P.J * evo P.H s P.J)).re / L

/-- The window shrinks with L. -/
def SmallFields (β L B : ℝ) : Prop :=
  ∀ W ∈ ({P.Q,P.X} : Set (Matrix P.ι P.ι ℂ)), gibbs P.H β W = 0 ∧
    ∀ s ∈ Icc (-(Real.sqrt L)⁻¹) (Real.sqrt L)⁻¹,
      |(connected (tilt P.H β W s) 1 W W).re| ≤ B * L

theorem derivative (h : P.SmallFields β L B) :
    -deriv (P.drift β L) 0 = (gibbs P.H β (P.Q * P.X * P.J)).re / L := by
  have he := (tilt_product β P.energy P.next P.flow P.Q P.J P.compat L).deriv
  rw [centered,(h P.X (by simp)).1,zero_smul,sub_zero] at he
  unfold drift
  rw [he,neg_div,neg_neg]

theorem lower {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {E : Equilibrium F} (A : Charge E)
    {a t ε : ℝ} (h : P.SmallFields β L B) (hL : 0 < L)
    (ha : 0 ≤ a) (hd : a ≤ -deriv (P.drift β L) 0) (ht : 0 ≤ t)
    (hcomp : ∀ s ∈ Set.Icc 0 t, P.autocorrelation β L s ≤ (E.phi A.j A.j 0 s).re + ε) :
    (a^2 / (24 * Real.exp B * L) - ε) * t^2 ≤ A.correlation.moment 2 t * A.correlation.χ := by
  rw [P.derivative h] at hd
  have hq := h P.Q (by simp)
  have hx := h P.X (by simp)
  refine ring_bound A P.energy P.charge P.next P.current P.spin P.flow P.compat
    hL (by positivity) ?_ ?_ ha hd ht hcomp
  · exact fourth_moment P.energy P.charge P.spin (by rw [hq.1]; rfl) hL hq.2
  · exact fourth_moment P.energy P.next P.flow (by rw [hx.1]; rfl) hL hx.2

end Ring

lemma finite_scale {a B v L ε t : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hv : 0 < v) (ht : 0 < t)
    (hL : 0 < L) (hLt : L ≤ (v+1)*t) (he : L*ε ≤ a^2 / B / 2) :
    a^2 / B / 2 / (v+1) * t ≤ (a^2 / (B*L) - ε) * t^2 := by
  have hm : a^2 / B / 2 / L ≤ a^2 / (B*L) - ε := by
    rw [le_sub_iff_add_le,div_mul_eq_div_div,← mul_le_mul_iff_right₀ hL]
    rw [mul_add,mul_div_cancel₀ _ hL.ne',mul_div_cancel₀ _ hL.ne']
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  calc
    _ = a^2 / B / 2 / ((v+1)*t) * t^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) hL hLt) (sq_nonneg _)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {E : Equilibrium F} (A : Charge E) (P : ℕ → Ring)
    {β B v d : ℝ} {ε : ℕ → ℝ}

/-- Any fixed stride in the lengths suffices. This allows a finite-range
interaction to be represented on rings of whole cells, with the original
normalization by the number of microscopic sites. -/
theorem linear_lower_multiple (m : ℕ) [NeZero m] (hv : 0 < v) (hd : 0 < -d)
    (hlim : Tendsto (fun n => deriv ((P n).drift β (m*n : ℕ)) 0) atTop (𝓝 d))
    (hvar : ∀ᶠ n : ℕ in atTop, (P n).SmallFields β (m*n : ℕ) B)
    (herr : Tendsto (fun n : ℕ => ((m*n:ℕ):ℝ)*ε n) atTop (𝓝 0))
    (hcomp : ∀ᶠ n : ℕ in atTop, ∀ s, 0 ≤ s → v*s ≤ (m*n : ℕ) →
      (P n).autocorrelation β (m*n : ℕ) s ≤ (E.phi A.j A.j 0 s).re + ε n) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in atTop, a*t ≤ A.correlation.moment 2 t := by
  let a := -d/2
  let b := 24 * Real.exp B
  have ha : 0 < a := half_pos hd
  have hb : 0 < b := by unfold b; positivity
  have hχ := A.correlation.χ_pos
  refine ⟨a^2 / b / 2 / (v+1) / A.correlation.χ, by positivity, ?_⟩
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hn : Tendsto (fun t : ℝ => ⌈v*t / m⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_id.const_mul_atTop' hv).atTop_div_const hm)
  have hl := hlim.neg.eventually (le_mem_nhds (show a < -d from half_lt_self hd))
  have he := herr.eventually (ge_mem_nhds (show 0 < a^2 / b / 2 by positivity))
  filter_upwards [eventually_ge_atTop (m:ℝ),hn.eventually hcomp,hn.eventually hvar,
    hn.eventually hl,hn.eventually he] with t ht hs ht' hd' he'
  have htp : 0 < t := hm.trans_le ht
  have h0 : v*t ≤ (↑(m * ⌈v*t / m⌉₊) : ℝ) := by
    rw [Nat.cast_mul, mul_comm (m:ℝ)]
    exact (div_le_iff₀ hm).mp (Nat.le_ceil _)
  have hp := (mul_pos hv htp).trans_le h0
  have hu : (↑(m * ⌈v*t / m⌉₊) : ℝ) ≤ (v+1)*t := by
    rw [Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one (show 0 ≤ v*t / m by positivity)).le hm.le
    rw [mul_add, mul_div_cancel₀ _ hm.ne', mul_one] at h
    linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hχ]
  exact (finite_scale ha hb hv htp hp hu he').trans
    ((P _).lower A ht' hp ha.le hd' htp.le fun s h => hs s h.1
      ((mul_le_mul_of_nonneg_left h.2 hv.le).trans h0))

/-- For fixed β it is enough to compare the real correlations from
above to accuracy o(1/L) for times at most L/v. -/
theorem linear_lower (hv : 0 < v) (hd : 0 < -d)
    (hlim : Tendsto (fun n => deriv ((P n).drift β n) 0) atTop (𝓝 d))
    (hvar : ∀ᶠ n : ℕ in atTop, (P n).SmallFields β n B)
    (herr : Tendsto (fun n : ℕ => (n:ℝ)*ε n) atTop (𝓝 0))
    (hcomp : ∀ᶠ n : ℕ in atTop, ∀ s, 0 ≤ s → v*s ≤ n →
      (P n).autocorrelation β n s ≤ (E.phi A.j A.j 0 s).re + ε n) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in atTop, a*t ≤ A.correlation.moment 2 t := by
  simpa only [one_mul] using linear_lower_multiple A P (β := β) (B := B) (ε := ε) 1 hv hd
    (by simpa only [one_mul] using hlim) (by simpa only [one_mul] using hvar)
    (by simpa only [one_mul] using herr) (by simpa only [one_mul] using hcomp)

namespace Drift

variable {M χ : Flows → ℝ} {C : ℝ} {u : Flows →ₗ[ℝ] (Flows → ℝ)}
    (D : Drift χ u) (S : Static M χ C) (R : Regular M)
include D S R

/-- Static curvature determines an actual drift. Shift the time evolution
by one place, while keeping the Gibbs Hamiltonian fixed. -/
theorem successor_drift (c : Flows) (β : ℝ) :
    u (shift c) (β • c) = β * (C/2 * hess M (β • c) (shift c) (shift c)) := by
  have h := R.boost_deriv S.trace.boost (β • c) (shift c)
  rw [map_smul,R.hess_scale,D.gradient S R] at h
  have hC := S.casimir.ne'
  field_simp at h
  linarith

theorem successor_sign {c : Flows} (hc : c ≠ 0) {β : ℝ} (hβ : β ≠ 0) :
    0 < β * u (shift c) (β • c) := by
  rw [D.successor_drift S R,← mul_assoc,← sq]
  exact mul_pos (sq_pos_of_ne_zero hβ)
    (mul_pos (half_pos S.casimir) (S.potential.flow_curvature R S.trace.boost hc β))

theorem all_zero (x : Flows) : (∀ c, u c x = 0) ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hz := D.successor_sign S R hx (one_ne_zero : (1:ℝ) ≠ 0)
    simp [h] at hz
  rintro rfl c
  have he := D.gradient S R c 0
  rw [S.trace.trace_gradient] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (div_ne_zero (by norm_num) S.casimir.ne')

/-- A static derivative limit and local finite-ring comparisons suffice.
In particular there is no assumption that the conserved product has
positive overlap, or that the ordered-pair test has nonzero response. -/
theorem ring_lower {c : Flows} (hc : c ≠ 0) (hv : 0 < v)
    (hlim : Tendsto (fun n => deriv ((P n).drift β n) 0) atTop
      (𝓝 (deriv (fun t : ℝ => u c (β • c + t • shift c)) 0)))
    (hvar : ∀ᶠ n : ℕ in atTop, (P n).SmallFields β n B)
    (herr : Tendsto (fun n : ℕ => (n:ℝ)*ε n) atTop (𝓝 0))
    (hcomp : ∀ᶠ n : ℕ in atTop, ∀ s, 0 ≤ s → v*s ≤ n →
      (P n).autocorrelation β n s ≤ (E.phi A.j A.j 0 s).re + ε n) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in atTop, a*t ≤ A.correlation.moment 2 t :=
  linear_lower A P hv (D.slope S R hc β) hlim hvar herr hcomp

end Drift

end Kpz.ThermalHierarchy

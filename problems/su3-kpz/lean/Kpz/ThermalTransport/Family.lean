import Kpz.ThermalTransport.Flux
import Kpz.ThermalTransport.Uniform
import Kpz.ThermalCurrent.Mixing

/-!
# A common set of momenta for all rows and products

There are countably many row sizes and finite products of averages.
Together with the countable spanning family of the local algebra they
can be represented on one set of full measure. Products retain their
order, so this construction does not require the rows to commute with
each other.
-/

noncomputable section

open Filter MeasureTheory Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {G : GibbsLimit η β} {k : ℝ} {σ : Sampling}
    {M : G.form.H →L[ℂ] G.form.H} {v : G.form.H} {x : (G.momentum k).H}
    {q : One d}

theorem Lift.pow (L : G.Lift k σ M) (n : ℕ) (h : G.Resolves k σ v x) :
    G.Resolves k σ ((M^n) v) ((L.op^n) x) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact L.act ih

theorem Lift.fejer (L : G.Lift k σ M) (n : ℕ) (h : G.Resolves k σ v x) :
    G.Resolves k σ (Kpz.fejer M n v) (Kpz.fejer L.op n x) := by
  simp only [Kpz.fejer,smul_apply,sum_apply]
  exact (Resolves.sum _ (fun i _ => L.pow i h)).smul _

theorem Lift.product {T : ℕ → G.form.H →L[ℂ] G.form.H} (L : ∀ s, G.Lift k σ (T s))
    (P : List (ℕ × ℕ)) (h : G.Resolves k σ v x) :
    G.Resolves k σ (prodOp T P v) (prodOp (fun s => (L s).op) P x) := by
  induction P with
  | nil => exact h
  | cons p P ih => exact (L p.1).fejer p.2 ih

namespace PhysicalCut

variable (R : ℕ → G.PhysicalCut q)

/-- Physical operators and their products on the centered Gibbs space. -/
def operator (s : ℕ) := (R s).T

def applied (P : List (ℕ × ℕ)) := prodOp (operator R) P (G.normalizedCurrent q)

/-- Transported spins, row images of local words, and products on the current. -/
abbrev Index (d : ℕ) [NeZero d] := ℕ ⊕ (ℕ × LocalIndex d) ⊕ List (ℕ × ℕ)

def test : Index d → G.form.H
  | .inl s => (R s).b
  | .inr (.inl (s,i)) => (R s).T (G.form.embed (localWord i))
  | .inr (.inr P) => applied R P

/-- All the rows at one momentum. -/
structure Field (A : G.Approximation (test R)) (k : ℝ) where
  seq : Sampling
  good : A.Good k seq
  row : ∀ s, (R s).At k seq

variable {R} (A : G.Approximation (test R))

/-- The set of momenta where the whole countable construction works. -/
def domain : Set ℝ := {k | Nonempty (Field R A k)}

theorem ae_domain : ∀ᵐ k, k ∈ domain A := by
  filter_upwards [A.estimate] with k hk
  obtain ⟨σ,hσ⟩ := hk
  have h : A.Good k σ := hσ
  have existsRow (s : ℕ) : Nonempty ((R s).At k σ) := by
    obtain ⟨b,hb⟩ := h.exists_resolves (.inl s)
    obtain ⟨L⟩ := lift_of_words (R s).contraction (R s).spatial
      (fun i => h.exists_resolves (.inr (.inl (s,i))))
    exact ⟨L,b,hb⟩
  exact ⟨σ,h,fun s => Classical.choice (existsRow s)⟩

def field (k : domain A) : Field R A k := Classical.choice k.property

def family (hc : η.Conserves q) (hp : 0 < G.susceptibility q) :
    Family (fun k : domain A => (G.charge q hc hp).spectrum.I k) where
  F k := G.realization q hc hp k
  cut k s := ((field A k).row s).cut

variable (hc : η.Conserves q) (hp : 0 < G.susceptibility q)

theorem resolves_applied (P : List (ℕ × ℕ)) (k : domain A) :
    G.Resolves k (field A k).seq (applied R P) ((family A hc hp).applied P k) :=
  Lift.product (T := operator R) (fun s => ((field A k).row s).lift) P (G.resolves_current q _ _)

/-- Uniform fibre gain implies the sharp bound for every finite test in
the physical state. No pointwise choice of a measurable vector is required. -/
theorem uniform_applied (P : List (ℕ × ℕ)) {B : ℝ}
    (h : ∀ k, ‖(family A hc hp).applied P k‖^2 ≤ B) :
    A.Uniform (.inr (.inr P)) B := by
  filter_upwards [ae_domain A] with k hk
  let z : domain A := ⟨k,hk⟩
  exact ⟨_,_,(field A z).good,resolves_applied A hc hp P z,h z⟩

theorem pairing_limit (P : List (ℕ × ℕ)) (s n : ℕ) (k : domain A) :
    Tendsto (fun j =>
        ⟪G.equilibrium.packet k ((field A k).seq.index j) (applied R P),
          G.equilibrium.packet k ((field A k).seq.index j)
            (((R s).T^n) (applied R P))⟫_ℂ) atTop
      (𝓝 ⟪(family A hc hp).applied P k,
        ((family A hc hp).T k s ^ n) ((family A hc hp).applied P k)⟫_ℂ) := by
  have h := resolves_applied A hc hp P k
  exact h.inner (((field A k).row s).lift.pow n h)

theorem spin_limit (s : ℕ) (k : domain A) :
    Tendsto (fun j => ‖G.equilibrium.packet k ((field A k).seq.index j) (R s).b‖)
      atTop (𝓝 ‖((family A hc hp).cut k s).b‖) :=
  ((field A k).row s).spin.norm

theorem overlap_limit (s : ℕ) (k : domain A) :
    Tendsto (fun j =>
        ⟪G.equilibrium.packet k ((field A k).seq.index j) (G.normalizedCurrent q),
          G.equilibrium.packet k ((field A k).seq.index j) (R s).b⟫_ℂ) atTop
      (𝓝 ⟪((family A hc hp).F k).x,((family A hc hp).cut k s).b⟫_ℂ) :=
  (G.resolves_current q _ _).inner ((field A k).row s).spin

end PhysicalCut
end Kpz.ThermalTransport.GibbsLimit


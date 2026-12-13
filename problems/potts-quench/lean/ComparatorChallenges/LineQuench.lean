module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Potts Hamiltonian on a finite graph and critical periodic rings

These definitions use only Mathlib. Matrix indices are strings of colours.
The chain is periodic and the exchange and transverse couplings are both one.
The thermodynamic and low-temperature limits are stated in `Quench.Headline.Main`.
-/

@[expose] public section
noncomputable section

open Filter Matrix Real Set
open scoped Topology

namespace Quench.Headline

/-- A basis vector is labelled by one of three colours at each of n sites. -/
abbrev Config (n : ℕ) := Fin n → Fin 3

/-- A positive bond of strength one lowers the energy by q when its ends agree. -/
def equalBond (q : ℕ) {n : ℕ} (i j : Fin n) :
    Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ :=
  diagonal fun a => if a i = a j then q else 0

/-- The all-ones matrix at j, tensored with the identity elsewhere. -/
def transverse (q : ℕ) {n : ℕ} (j : Fin n) : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ :=
  fun a b => if ∀ k, k ≠ j → a k = b k then 1 else 0

/-- The bond ending at j favours a change of colour k j, measured
modulo q. A zero array gives the ordinary critical ring. -/
def twistedRing {q n : ℕ} [NeZero q] (k : Fin n → Fin q) :
    Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ :=
  ∑ j : Fin n, ((2:ℝ) • (1 : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ) -
    diagonal (fun a => if a j + k j = a ((finRotate n).symm j) then (q:ℝ) else 0) -
    transverse q j)

/-- Arbitrary exchanges and transverse fields. The bond list can
contain repeated pairs, and its orientation is immaterial. -/
def networkHamiltonian (q : ℕ) {n m : ℕ} (edge : Fin m → Fin n × Fin n)
    (J : Fin m → ℝ) (h : Fin n → ℝ) :
    Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ :=
  (∑ e, J e • (1 - equalBond q (edge e).1 (edge e).2)) +
    ∑ i, h i • (1 - transverse q i)

/-- Any two vertices can be joined by undirected edges with positive exchange. -/
def connected {n m : ℕ} (edge : Fin m → Fin n × Fin n) (J : Fin m → ℝ) : Prop :=
  ∀ i j, Relation.EqvGen (fun x y => ∃ e, 0 < J e ∧ edge e = (x,y)) i j

def energyOf {I : Type*} [Fintype I] (H : Matrix I I ℝ) (E : ℝ) : Prop :=
  ∃ ψ : I → ℂ, ψ ≠ 0 ∧ H.map Complex.ofReal *ᵥ ψ = (E : ℂ) • ψ

/-- In the periodic chain, the successor of the last site is the first
site. The two scalar units per site make the Hamiltonian traceless for n ≥ 2. -/
def periodicRing (q n : ℕ) : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ :=
  ∑ j : Fin n, ((2 : ℝ) • (1 : Matrix (Fin n → Fin q) (Fin n → Fin q) ℝ) -
    equalBond q j (finRotate n j) - transverse q j)

/-- Lowest eigenvalue of the q-colour ring on n sites. -/
def ringGround (q n : ℕ) : ℝ := sInf {E : ℝ | energyOf (periodicRing q n) E}

/-- The least eigenvalue strictly above the ground energy. -/
def ringExcited (q n : ℕ) : ℝ :=
  sInf {E : ℝ | ringGround q n < E ∧ energyOf (periodicRing q n) E}

/-- Three colours with unit couplings. -/
def hamiltonian (n : ℕ) : Matrix (Config n) (Config n) ℝ := periodicRing 3 n

def isEnergy (n : ℕ) (E : ℝ) : Prop := energyOf (hamiltonian n) E

def groundEnergy (n : ℕ) : ℝ := ringGround 3 n

def firstEnergy (n : ℕ) : ℝ := ringExcited 3 n

/-- The next distinct energy, used for sufficiently large rings. -/
def secondEnergy (n : ℕ) : ℝ :=
  sInf {E : ℝ | firstEnergy n < E ∧ isEnergy n E}

def multiplicityAt (n : ℕ) (E : ℝ) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace
    (Matrix.toLin' ((hamiltonian n).map Complex.ofReal)) (E : ℂ))

/-- Ground energy per site in the thermodynamic limit. -/
def bulkEnergy : ℝ := limUnder atTop (fun n : ℕ => groundEnergy n / n)

/-- A real spin with mean zero and variance one for a uniform colour. -/
def unitSpin (f : Fin 3 → ℝ) : Prop :=
  (∑ c, f c) = 0 ∧ (∑ c, (f c)^2) / 3 = 1

def spin {n : ℕ} (j : Fin n) (f : Fin 3 → ℝ) : Matrix (Config n) (Config n) ℝ :=
  diagonal fun a => f (a j)

def cosineField (n : ℕ) (p : ℝ) (f : Fin 3 → ℝ) : Matrix (Config n) (Config n) ℝ :=
  ∑ j : Fin n, cos (p * j.val) • spin j f

/-- The static source B is subtracted from the preparing Hamiltonian. -/
def gibbsState (n : ℕ) (β : ℝ) (B : Matrix (Config n) (Config n) ℝ) :=
  let W := NormedSpace.exp ((-β) • (hamiltonian n - B))
  (trace W)⁻¹ • W

/-- A cosine field of amplitude h and wave number p. -/
def gibbs (n : ℕ) (β p h : ℝ) (f : Fin 3 → ℝ) :=
  gibbsState n β (h • cosineField n p f)

/-- Time evolution after switching the field off. -/
def evolution (n : ℕ) (t : ℝ) : Matrix (Config n) (Config n) ℂ :=
  NormedSpace.exp ((-Complex.I * t) • (hamiltonian n).map Complex.ofReal)

/-- Expectation of the spin at site zero in the evolved state. -/
def spinSignal (n : ℕ) (t : ℝ) (f : Fin 3 → ℝ) (ρ : Matrix (Config n) (Config n) ℝ) : ℝ :=
  if hn : n = 0 then 0 else
    let j : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    (trace ((spin j f).map Complex.ofReal * evolution n t *
      ρ.map Complex.ofReal * evolution n (-t))).re

def observedSpin (n : ℕ) (β p t : ℝ) (f : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  spinSignal n t f (gibbs n β p h f)

/-- The derivative is with respect to the preparing field, at zero field. -/
def linearResponse (n : ℕ) (β p t : ℝ) (f : Fin 3 → ℝ) : ℝ :=
  deriv (observedSpin n β p t f) 0

/-- The preparing field acts only at site j modulo n. -/
def pointSignal (n j : ℕ) (β t : ℝ) (f : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  if hn : n = 0 then 0 else
    let k : Fin n := ⟨j % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
    spinSignal n t f (gibbsState n β (h • spin k f))

def pointResponse (n j : ℕ) (β t : ℝ) (f : Fin 3 → ℝ) : ℝ :=
  deriv (pointSignal n j β t f) 0

/-- Round down to a momentum of the periodic ring. -/
def allowedMomentum (n : ℕ) (p : ℝ) : ℝ :=
  2*π*⌊p/(2*π)*n⌋ / (n:ℝ)

/-- Take the ring limit at fixed temperature and physical time. -/
def lineResponse (β p t : ℝ) (f : Fin 3 → ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => linearResponse n β (allowedMomentum n p) t f)

/-- Speed in sites per unit time. -/
def velocity : ℝ := 3 * √3 / 2

/-- The normalized curve at wave number κ = pvβ/(2π) and age T = 2πt/β.
The beta factor is B(x/2,1-x). Integration is over u > |T| and |r| < u. -/
def curve (x κ T : ℝ) : ℝ :=
  let B := Gamma (x/2) * Gamma (1-x) / Gamma (x/2 + (1-x))
  2 / B^2 * ∫ u in Ioi |T|, ∫ r in Ioo (-u) u, cos (κ*r) / (2*(cosh u - cosh r))^x

/-- Spatial profile for a source at scaled distance r from the detector. -/
def pointCurve (x r T : ℝ) : ℝ :=
  let B := Gamma (x/2) * Gamma (1-x) / Gamma (x/2 + (1-x))
  2 / B^2 * ∫ u in Ioi (max |r| |T|), (2*(cosh u - cosh r))^(-x)

/-- Signed distance to site zero, in units of the thermal length vβ/(2π). -/
def scaledSite {n : ℕ} (β : ℝ) (j : Fin n) : ℝ :=
  let d : ℤ := if 2*j.val < n then j.val else (j.val:ℤ) - n
  (d:ℝ) / (velocity*β/(2*π))

/-- The thermodynamic limit is independent of the approximating momenta and times. The static response is positive at low temperature, and the line has the same limiting curve as long rings. -/
theorem line_quench (f : Fin 3 → ℝ) (hf : unitSpin f) :
    (∀ b k s : ℝ, 0 < b → ∀ (L : ℕ → ℕ) (p t : ℕ → ℝ),
      Tendsto L atTop atTop → Tendsto p atTop (𝓝 k) → Tendsto t atTop (𝓝 s) →
      (∀ᶠ i in atTop, ∃ m : ℤ, p i * L i = 2*π*m) →
      Tendsto (fun i => linearResponse (L i) b (p i) (t i) f) atTop
        (𝓝 (lineResponse b k s f))) ∧
    (∀ (β : ℕ → ℝ), Tendsto β atTop atTop → ∀ᶠ i in atTop, 0 < lineResponse (β i) 0 0 f) ∧
    (∀ (β p t : ℕ → ℝ) (κ T : ℝ), Tendsto β atTop atTop →
      Tendsto (fun i => p i * (velocity * β i)) atTop (𝓝 (2*π*κ)) →
      Tendsto (fun i => 2*π*t i/β i) atTop (𝓝 T) →
      Tendsto (fun i => lineResponse (β i) (p i) (t i) f / lineResponse (β i) 0 0 f)
        atTop (𝓝 (curve (2/15) κ T))) := by
  sorry

end Quench.Headline
end

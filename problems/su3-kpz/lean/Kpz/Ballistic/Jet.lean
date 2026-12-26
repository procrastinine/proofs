import Kpz.Ballistic.Cut

/-!
# Differentiated transport of the Hamiltonian

A train transports the Hamiltonian with one boundary term to the
Hamiltonian with the other. Its derivative gives an extensive
observable whose time derivative is a difference of bounded terms.
We keep a distinction between the physical Hamiltonian and the
exponent of the Gibbs state, so the field need not be small.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}

/-- The boundary terms and their derivatives along a family of trains. -/
structure Jet (η : Bond d) (R : Gate α d) where
  train : Train η R
  C : Bool → Term α d
  E : Bool → Term α d
  real : ∀ b, (C b)ᴴ = C b
  localize : ∀ n b, train.C n b = thA (endSite b n) (C b)
  change : ∀ n, spinDeriv (free η α n + train.C n false) (passSum R (C false) (n+1)) =
    R.Ugᴴ * thA (endSite true n) (E true) * R.Ug - thA (endSite false n) (E false)

namespace Jet

variable (J : Jet η R)

/-- Centering is needed for the derivative of the pass and for the
sum of register charges sampled after successive gates. -/
def Sufficient (ψ : One d) (Q : Matrix α α ℂ) : Prop :=
  ∀ (hp : ψᴴ = ψ) (β : ℝ),
    Admits (fieldAt η β hp false) 1 R (passSum R (J.C false)) ∧
    Admits (fieldAt η β hp false) 1 R (passSum R (auxHom α _ Q))

omit [Nonempty α] in
lemma of_simple (ψ : One d) (Q : Matrix α α ℂ) (h : Simple R) : J.Sufficient ψ Q :=
  fun _ _ => ⟨h.admits _ _ _,h.admits _ _ _⟩

/-- A charge conserved in the bulk, at a gate and at the attached ends. -/
structure Symmetry (Q : Matrix α α ℂ) (q : One d) : Prop where
  aux : Qᴴ = Q
  physical : Admissible η q
  gate : Commute R.R (localCharge Q q)
  boundary : ∀ b, Commute (J.C b) (localCharge Q q)

def energy (b : Bool) (n : ℕ) := free η α n + J.train.C n b

def field (β : ℝ) (P : Matrix α α ℂ) (b : Bool) : Term α d :=
  (β:ℂ) • J.C b - auxHom α _ P

def state (β : ℝ) (P : Matrix α α ℂ) (ψ : One d) (b : Bool) (n : ℕ) :=
  endWeight η β ψ (J.field β P b) b n

def extensive (n : ℕ) := passSum R (J.C false) (n+1)

def last (b : Bool) (n : ℕ) := thA (endSite b n) (J.E b)

def farEnd (n : ℕ) := R.Ugᴴ * J.last true n * R.Ug

omit [Nonempty α] in
lemma state_eq (β : ℝ) (P : Matrix α α ℂ) (ψ : One d) (b : Bool) (n : ℕ) :
    J.state β P ψ b n = (β:ℂ) • J.energy b n - fullCharge P ψ (n+1) := by
  rw [state,endWeight,fieldEnergy,← Complex.coe_smul,map_sub,map_smul,field,map_sub,map_smul,
    thA_aux,energy,Auxiliary.free,J.localize,smul_add,fullCharge,chargeOn]
  abel

omit [Nonempty α] in
lemma field_herm (hP : Pᴴ = P) (β : ℝ) (b : Bool) : (J.field β P b)ᴴ = J.field β P b := by
  rw [field,conjTranspose_sub,conjTranspose_smul,conjTranspose_auxHom,J.real,hP,
    Complex.star_def,Complex.conj_ofReal]

omit [Nonempty α] in
lemma state_herm (h : J.Symmetry P ψ) (β : ℝ) (b : Bool) (n : ℕ) :
    (J.state β P ψ b n)ᴴ = J.state β P ψ b n :=
  weight_herm h.physical.herm (J.field_herm h.aux β b)

omit [Nonempty α] in
lemma conserve (h : J.Symmetry Q q) (b : Bool) (n : ℕ) :
    Commute (J.energy b n) (fullCharge Q q (n+1)) := by
  rw [energy,J.localize]
  exact (energy_charge h.physical.conserved Q n).add_left
    (charge_comm (h.boundary b) (mem_univ _))

omit [Nonempty α] in
lemma stationary (h : J.Symmetry P ψ) (β : ℝ) (b : Bool) (n : ℕ) :
    Commute (J.state β P ψ b n) (J.energy b n) := by
  rw [J.state_eq]
  exact ((Commute.refl _).smul_left _).sub_left (J.conserve h b n).symm

omit [Nonempty α] in
lemma slide (h : J.Symmetry P ψ) (β : ℝ) (n : ℕ) :
    SemiconjBy R.Ug (J.state β P ψ false n) (J.state β P ψ true n) := by
  rw [J.state_eq,J.state_eq,SemiconjBy,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,energy,energy,(J.train.slide n).eq,(charge_pass h.gate _).eq]

omit [Nonempty α] in
lemma rate (n : ℕ) :
    spinDeriv (J.energy false n) (J.extensive n) = J.farEnd n - J.last false n := J.change n

lemma rate_bound (n : ℕ) :
    ‖spinDeriv (J.energy false n) (J.extensive n)‖ ≤ ‖J.E true‖ + ‖J.E false‖ := by
  rw [J.rate]
  have hu := norm_unitary (R.Ug_unitary (r:=n+1)).1
  refine (norm_sub_le _ _).trans (add_le_add ?_ (term_norm _ _))
  refine (norm_mul_le _ _).trans ?_
  rw [hu,mul_one]
  refine (norm_mul_le _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose,hu,one_mul]
  exact term_norm _ _

end Jet

end Kpz.Ballistic

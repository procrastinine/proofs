import Kpz.ThermalCurrent.VertexQuadraticPairSeries
import Kpz.ThermalCurrent.VertexSpectator

/-!
# Conditional two-cut measurements inside a Gibbs interval

A contraction on an interval splits at a renewal time. When the later
observable reaches only into the left part, a centered current in
the right part has zero expectation. Otherwise the two cuts can be
evaluated together from the first marked site.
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


variable (η : Bond d) (β : ℝ) (R : Gate α d) (Q ρ : Mat α) (O : Insertion d)

variable {j : ℤ} {b : Mark} {k r : ℕ}

lemma extend_contraction (P : Obs d n) (A : Obs d m) (U : Joint α d n)
    (Y : Joint α d m) :
    contract (tensor P A) (pad (n+m) 0 U * extendLeft R (n+m) n Y) =
      contract P (U * registerSweep R (contract A Y) n) := by
  rw [extendLeft_eq,← pad_prefix R (by omega : n ≤ n+m),← pad_star,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← pad_mul _ _ (by omega),contract_parts]
  simp only [registerSweep,Matrix.mul_assoc]

lemma reduce_inside (P : Obs d n) (A : Obs d m) (hk : k+2 ≤ m)
    (hj : -(k:ℤ) ≤ j) (ht : (k:ℤ)+1+j ≤ m) :
    reduced D n (jointTest R Q O (n+k) j (n+m)) (tensor P A) =
      receive D R (contract A (jointTest R Q O k j m)) n P := by
  have he : (((n+k:ℕ):ℤ)+1+j).toNat = n+((k:ℤ)+1+j).toNat := by omega
  rw [reduced,tested_apply,jointTest,he,O.local_extend R Q hk,
    ← extend_register R Q (by omega : ((k:ℤ)+1+j).toNat ≤ m),extend_pair,
    extend_contraction,receive,tested_apply]
  rfl

lemma reduce_zero (P : Obs d n) (A : Obs d m) (hk : k+2 ≤ m)
    (hj : j < -(k:ℤ)) (Y : Obs d 2)
    (hz : ntr (A * (padL d 0 m k 2 Y)ᴴ) = 0) :
    reduced D n (jointTest R Q (.current Y) (n+k) j (n+m)) (tensor P A) = 0 := by
  have he : (((n+k:ℕ):ℤ)+1+j).toNat ≤ n := by omega
  have hi : (Insertion.current Y).localOp R Q (n+k) (n+m) =
      pad (n+m) n (siteHom α _ (padL d 0 m k 2 Y)) := by
    rw [Insertion.localOp,pad_site,pad_nested le_rfl hk]
  rw [reduced,tested_apply,jointTest,hi,prefix_pad R Q he,← pad_star,
    ← Matrix.mul_assoc,contract_parts,conjTranspose_siteHom,contract_site,hz,
    zero_smul,map_zero,Matrix.mul_zero,Matrix.zero_mul,map_zero,ntr_zero]

lemma output_after (A : Obs d n) (P : Obs d m) (Y : Joint α d n)
    (hk : k ≤ m) :
    contract (tensor A P) ((pad (n+m) 0 Y)ᴴ * prefixRegister R Q (n+m) (n+k)) =
      contract A (Yᴴ * registerSweep R
        (contract (marginal 0 k P) (registerSweep R Q k)) n) := by
  rw [← extend_register R Q hk,← pad_star,extend_contraction,
    prefixRegister_eq_pad R Q hk,contract_marginal]

/-- Value on a marked portion followed by a free interval. The argument
`Y` stands for the register output of that interval. -/
def active (b : Mark) (j : ℤ) (Y : Mat α) : Mat α :=
  if j < -(Mark.left b:ℤ) then 0 else if j < Mark.endpoint b then
    partialMatrix η β R Q O b j else fullMatrix η β R Q O b Y

omit [Nonempty α] in
lemma active_continuous (b : Mark) (j : ℤ) : Continuous (active η β R Q O b j) := by
  unfold active
  split_ifs <;> first | exact continuous_const | exact (fullMatrix η β R Q O b).continuous

def later (b : Mark) (j : ℤ) (r : ℕ) : Mat α :=
  let k := (j-Mark.endpoint b).toNat
  contract (marginal 0 k (freeState η β (r-Mark.right b))) (registerSweep R Q k)

lemma marked_output (hr : Mark.right b ≤ r)
    (ha : -(Mark.left b:ℤ) ≤ j) (hb : j ≤ (r:ℤ)+1) :
    contract (tensor (Mark.matrix η β b) (freeState η β (r-Mark.right b)))
      (jointTest R Q O (Mark.left b) j (Mark.width b+(r-Mark.right b))) =
      active η β R Q O b j (later η β R Q b j r) := by
  rw [jointTest,O.local_front R _ (Mark.bounds b),active,ite_eq_right (not_lt.mpr ha)]
  split_ifs with hj
  · have hk : ((Mark.left b:ℤ)+1+j).toNat ≤ Mark.width b := by
      unfold Mark.width
      unfold Mark.endpoint at hj
      omega
    rw [prefix_pad R Q hk,← pad_star,← pad_mul _ _ (by omega),
      contract_front _ _ _ (freeState_normalized _ _ _)]
    rfl
  · have hk : (j-Mark.endpoint b).toNat ≤ r-Mark.right b := by
      unfold Mark.endpoint at *
      omega
    have hx : ((Mark.left b:ℤ)+1+j).toNat = Mark.width b + (j-Mark.endpoint b).toNat := by
      unfold Mark.width
      unfold Mark.endpoint at *
      omega
    rw [hx,output_after R Q _ _ _ hk]
    rfl

end Endpoint
end Quadratic
end Kpz.ThermalCurrent

import Kpz.ThermalRegister.CurrentExponential

/-!
# The error at one mark

The endpoint phase breaks the cancellation of the one-site
insertion. Its loss is controlled by the block width times the
frequency. Only the constant part of the phase requires an
expansion to third or fourth order.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}
    {t C K : ℝ} {A : PairM α (Fin d)} {R : Gate α d} {H : Mat α}

open Kpz.Profile (normalizedHS normalizedHS_nonneg)

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] [Nonempty α] {η : Bond d} {h : Two d} {σ β T : ℝ} {v y : Fin N → ℝ}


lemma test_bound (η : Bond d) (β : ℝ) (j : Obs d 2) (B : ∀ n, Obs d n) (m : Mark) :
    ‖markedPair η β j B m‖ ≤ ‖j‖ * ‖B (Mark.width m)‖ :=
  (state_estimate (Mark.nonnegative η β m) (Mark.normalized η β m) _).trans
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (Kpz.Experiment.norm_padL_le (Mark.bounds m) 0 j) (norm_nonneg _)))

/-- A current tested on groups of r consecutive microscopic spins. -/
structure Readout (d r : ℕ) {p : ℕ} [NeZero p] (ξ : Bond p) (β : ℝ) (j : Obs p 2) where
  read : (∀ n, Obs d n) →ₗ[ℂ] Mark → ℂ
  bound : ∀ B m, ‖read B m‖ ≤ ‖j‖ * ‖B (r * Mark.width m)‖

variable {p r : ℕ} [NeZero p] {ξ : Bond p} {j : Obs p 2} {U : Gate α p}

/-- The scalar term has zero current trace in every complete block. -/
def Readout.detects (F : Readout d r ξ β j) (R : Gate α d) (U : Gate α p) :=
  ∀ (Z H : Mat α) (m : Mark), localPair ξ β U H j Z m =
    F.read (fun _ => multiple R Z H univ) m + F.read (sumSpin (localMatrix R Z H)) m

def direct (η : Bond d) (β : ℝ) (j : Obs d 2) : Readout d 1 η β j where
  read :=
    { toFun := markedPair η β j
      map_add' := by
        intro A B
        ext1 m
        simp only [markedPair,Pi.add_apply,Matrix.mul_add,ntr_add]
      map_smul' := by
        intro z A
        ext1 m
        simp only [markedPair,Pi.smul_apply,RingHom.id_apply,Matrix.mul_smul,ntr_smul,
          smul_eq_mul] }
  bound := by
    intro B m
    rw [one_mul]
    exact test_bound η β j B m

namespace Expansion

variable (hex : Expansion L ε t C R A) (hk : 0 ≤ K) (hH : Smooth L ε (H-1) (K*t^2))
include hex hk hH

omit [NeZero d] in
lemma localMatrix_norm (Z : Mat α) :
    ‖localMatrix R Z H‖ ≤
      (Fintype.card (Index d):ℝ) * (ε * firstSize C K * t^2 * normalizedHS Z) := by
  have hb (p : Index d) :
      ‖ntr (weight R p H * Z) • (eu p.1.1 p.1.2 * eu p.2.1 p.2.2)‖ ≤
        ε * firstSize C K * t^2 * normalizedHS Z := by
    rw [norm_smul]
    have hu : ‖eu p.1.1 p.1.2 * eu p.2.1 p.2.2‖ ≤ 1 :=
      (norm_mul_le _ _).trans ((mul_le_mul (norm_eu_le _ _) (norm_eu_le _ _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    refine (mul_le_of_le_one_right (norm_nonneg _) hu).trans ?_
    exact (norm_ntr_mul _ _).trans
      (mul_le_mul_of_nonneg_right (hex.first_bound hk hH p).norm (normalizedHS_nonneg _))
  exact (norm_sum_le_of_le univ fun p _ => hb p).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

omit hex hk hH in
private lemma phase_scalar (a b c d e f g j : ℝ) :
    a * (j * (b * c * d * e) + j * (f * (b * g * c * d) * a^1)) =
    b * c * d * j * (a * e + a^2 * f * g) := by ring

variable {F : Readout d r ξ β j}

lemma phase_norm [NeZero r] (hε : ε ≤ 1) (ht : t ≤ T) (Z : Mat α)
    (hF : F.detects R U) (m : Mark) :
    (Mark.width m:ℝ) * ‖localPair ξ β U H j Z m‖ ≤
      ε * t^2 * normalizedHS Z * ‖j‖ * budget d (r * Mark.width m) C K T := by
  have hε' := hex.width
  have ht' := hex.small
  have hz := normalizedHS_nonneg Z
  have hp : ε^2 * t^3 ≤ ε * t^2 := by
    rw [sq ε,pow_succ t 2,mul_mul_mul_comm]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_left ht' hε).trans hex.size)
  have ha := (hex.multiple_size hk hH Z (r * Mark.width m)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hz)
      (envelope_nonneg _ _ hex.nonneg hk _))
  have hb := (spin_norm (localMatrix R Z H) (r * Mark.width m)).trans
    (mul_le_mul_of_nonneg_right (hex.localMatrix_norm hk hH Z) (by positivity))
  refine (mul_le_mul_of_nonneg_right (show (Mark.width m:ℝ) ≤ ((r*Mark.width m:ℕ):ℝ) by
    exact_mod_cast Nat.le_mul_of_pos_left _ (NeZero.pos _)) (norm_nonneg _)).trans ?_
  rw [hF Z H m]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add
    ((F.bound (fun _ => multiple R Z H univ) m).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
    ((F.bound (sumSpin (localMatrix R Z H)) m).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))))
    (by positivity : 0 ≤ ((r*Mark.width m:ℕ):ℝ))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (phase_le d (r * Mark.width m) hex.nonneg hk ht)
    (by positivity : 0 ≤ ε * t^2 * normalizedHS Z * ‖j‖))
  exact (phase_scalar ..).le

end Expansion
end Kpz.ThermalRegister.Response


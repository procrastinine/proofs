import Kpz.ThermalRegister.CurrentMarkBounds

/-!
# Signed current estimates with a common summable bound

At zero frequency the average of every one-site term vanishes.
After subtracting its zero-frequency average, any frequency is
admissible and appears linearly in the remainder.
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


private lemma combine {x y z p : ℂ} {n r e t w j q k : ℝ}
    (hp : ‖p-1‖ ≤ |k| * n) (hx : n * ‖x‖ ≤ e * t^2 * q * j * w)
    (hy : ‖x - y - z‖ ≤ j * (e^2 * r * q * w)) :
    ‖p*x - y - z‖ ≤ (e^2 * r + |k| * e*t^2) * q * j * w := by
  rw [show p*x - y - z = (p-1)*x + (x-y-z) by ring]
  have he : ‖(p-1)*x‖ ≤ |k| * (e * t^2 * q * j * w) := by
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (mul_assoc ..)).trans
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  exact (norm_add_le ..).trans ((add_le_add he hy).trans_eq (by ring))

variable {p₀ r : ℕ} [NeZero p₀] {ξ : Bond p₀} {j : Obs p₀ 2} {U : Gate α p₀}
    {F : Readout d r ξ β j}

omit [NeZero d] in
lemma test_sub_bound (F : Readout d r ξ β j) (B P : ∀ n, Obs d n)
    (z : ℂ) (m : Mark) {b : ℝ}
    (hb : ‖B (r*Mark.width m) - z • P (r*Mark.width m)‖ ≤ b) :
    ‖F.read B m - z * F.read P m‖ ≤ ‖j‖ * b := by
  have ht := F.bound (B-z • P) m
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

namespace Expansion

variable (hex : Expansion L ε t C R A) (hk : 0 ≤ K) (hH : Smooth L ε (H-1) (K*t^2))
    (hε : ε ≤ 1) (ht : t ≤ T) (Z : Mat α) (hF : F.detects R U)

include hex hk hH hε ht hF

omit [Nonempty α] [NeZero d] hH hε in
lemma rest_bound {P : ∀ n, Obs d n} {z : ℂ} {p : ℕ}
    (hz : ∀ n, ‖multiple R Z H univ - z • P n‖ ≤
      ε^2 * t^p * normalizedHS Z * envelope d n C K t) (m : Mark) :
    ‖localPair ξ β U H j Z m -
      F.read (sumSpin (localMatrix R Z H)) m -
      z * F.read P m‖ ≤
      ‖j‖ * (ε^2*t^p * normalizedHS Z * budget d (r*Mark.width m) C K T) := by
  have hn := normalizedHS_nonneg Z
  have ht' := hex.small
  have he' := (hz (r*Mark.width m)).trans
    (mul_le_mul_of_nonneg_left (budget_le d (r*Mark.width m) hex.nonneg hk ht) (by positivity))
  rw [hF Z H m,add_sub_cancel_right]
  exact test_sub_bound F (fun _ => multiple R Z H univ) P z m he'

variable [NeZero r]

lemma single_mark {P : ∀ n, Obs d n} {z : ℂ} {p : ℕ}
    (hz : ∀ n, ‖multiple R Z H univ - z • P n‖ ≤
      ε^2 * t^p * normalizedHS Z * envelope d n C K t) (k : ℝ) (m : Mark) :
    ‖ph k (Mark.endpoint m) * localPair ξ β U H j Z m -
      F.read (sumSpin (localMatrix R Z H)) m -
      z * F.read P m‖ ≤
      (ε^2*t^p + |k| * ε*t^2) * normalizedHS Z * ‖j‖ *
        budget d (r*Mark.width m) C K T := by
  refine combine (r := t^p) (q := normalizedHS Z) (t := t) (e := ε) (j := ‖j‖)
    (w := budget d (r*Mark.width m) C K T) (endpoint_phase m k) (hex.phase_norm hk hH hε ht Z hF m)
    (hex.rest_bound hk ht Z hF hz m)

theorem average {P : ∀ n, Obs d n} {z J : ℂ} {p : ℕ}
    (hz : ∀ n, ‖multiple R Z H univ - z • P n‖ ≤
      ε^2 * t^p * normalizedHS Z * envelope d n C K t) (k : ℝ)
    (μ : Law)
    (h₀ : HasSum (fun m => (μ.mark m:ℂ) * F.read (sumSpin (localMatrix R Z H)) m) 0)
    (hj : HasSum (fun m => (μ.mark m:ℂ) *
      F.read P m) J)
    {D : ℝ} (hd : HasSum (fun m => μ.mark m * budget d (r*Mark.width m) C K T) D) :
    ‖marked ξ β μ U H j k Z - z * J‖ ≤
      ‖j‖ * D * (ε^2*t^p + |k| * ε*t^2) * normalizedHS Z := by
  have hh := ((marked_hasSum ξ β μ U H j k Z).sub h₀).sub
    (hj.mul_left z)
  rw [sub_zero] at hh
  refine hh.norm_le_of_bounded
    (((hd.mul_left ‖j‖).mul_right (ε^2*t^p + |k| * ε*t^2)).mul_right
      (normalizedHS Z)) fun m => ?_
  let B := μ
  rw [summand,show ph k (Mark.endpoint m) * ((B.mark m:ℂ) *
    localPair ξ β U H j Z m) -
      (B.mark m:ℂ) * F.read (sumSpin (localMatrix R Z H)) m -
      z * ((B.mark m:ℂ) * F.read P m) =
    (B.mark m:ℂ) * (ph k (Mark.endpoint m) * localPair ξ β U H j Z m -
      F.read (sumSpin (localMatrix R Z H)) m -
      z * F.read P m) by ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (B.mark_pos _)]
  exact (mul_le_mul_of_nonneg_left
    (hex.single_mark hk hH hε ht Z hF hz k m) (B.mark_pos m).le).trans_eq (by ring)

end Expansion
end Kpz.ThermalRegister.Response

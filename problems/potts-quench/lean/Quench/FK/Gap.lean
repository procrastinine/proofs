module

public import Quench.FK.GroundMixing
public import Quench.Matrices.HeatLeading
public import Quench.Potts.RingEnergy

/-!
# The first Potts excitation is detected by uniform magnetization

Fix any nonempty finite network, nonnegative exchange couplings and
strictly positive transverse fields. Every nonzero centred colour
function gives a collective spin with nonzero overlap at the very first
excited energy of the full Hamiltonian. No spatial symmetry or critical
tuning is needed.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Network

open Matrix Potts Filter Topology

variable {J E C : Type*} [Fintype J] [DecidableEq J] [Fintype E] [Fintype C] [DecidableEq C]
  {P : Network J E}

theorem H_symm (P : Network J E) : (P.H C)ᵀ = P.H C := by
  have h := P.raw_symm (C := C)
  rw [raw_eq, transpose_sub, transpose_smul, transpose_one] at h
  exact sub_right_inj.mp h

theorem H_hermitian (P : Network J E) : (P.H C).IsHermitian := by
  rw [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact P.H_symm

namespace Ground

variable (Ω : Ground P C) {σ : C → ℝ}

/-- A first excited energy with its nonzero component of the collective
spin. The minimality quantifier ranges over the entire state space. -/
structure First (Ω : Ground P C) (σ : C → ℝ) extends Heat.Leading (P.H C) (Ω.magnet σ) where
  excited : Ω.energy < level
  minimal : ∀ {y : (J → C) → ℝ} {e : ℝ}, y ≠ 0 →
    P.H C *ᵥ y = e • y → Ω.energy < e → level ≤ e

theorem magnet_ne [Nonempty J] (hσ : σ ≠ 0) : Ω.magnet σ ≠ 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hσ
  intro h
  have he := congrFun h (fun _ => a)
  simp only [magnet, Matrix.mulVec_diagonal, magnetization, sum_const, card_univ,
    nsmul_eq_mul, Pi.zero_apply] at he
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) ha)
    (Ω.pos _).ne' he

theorem orthogonal {y : (J → C) → ℝ} {e : ℝ}
    (he : P.H C *ᵥ y = e • y) (h : Ω.energy < e) : y ⬝ᵥ Ω.x = 0 := by
  have hs := Matrix.dotProduct_mulVec y (P.H C) Ω.x
  rw [← mulVec_transpose, P.H_symm, he, Ω.eigen, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at hs
  exact (mul_eq_mul_right_iff.mp hs).resolve_left h.ne

variable [Nonempty C]

theorem leading_excited (hp : ∀ j, 0 < P.field j) (hq : 2 ≤ q C)
    (hσ : ∑ a, σ a = 0) (L : Heat.Leading (P.H C) (Ω.magnet σ)) :
    Ω.energy < L.level := by
  have hn : L.vector ≠ 0 := fun h => by
    have hp := L.positive
    rw [h, dotProduct_zero] at hp
    exact lt_irrefl _ hp
  have hc := Ω.minimum L.vector
  rw [L.eigen, dotProduct_smul, smul_eq_mul] at hc
  apply lt_of_le_of_ne ((mul_le_mul_iff_left₀ (Heat.norm_pos hn)).mp hc)
  intro he
  have hz := Heat.vector_limit (Ω.heat_limit hp) (Ω.magnet σ)
  rw [he] at hz
  have h : L.vector = Perron.projection Ω.x *ᵥ Ω.magnet σ :=
    tendsto_nhds_unique L.limit hz
  apply hn
  rw [h, Perron.projection, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    dotProduct_comm Ω.x (Ω.magnet σ), Ω.magnet_orthogonal hp hq hσ]
  simp

theorem leading_minimal (hp : ∀ j, 0 < P.field j) (hq : 2 ≤ q C)
    (hσ : ∑ a, σ a = 0) (hσ₀ : σ ≠ 0) (L : Heat.Leading (P.H C) (Ω.magnet σ))
    {y : (J → C) → ℝ} {e : ℝ} (hy : y ≠ 0)
    (he : P.H C *ᵥ y = e • y) (h : Ω.energy < e) : L.level ≤ e := by
  obtain ⟨K,hK,hb⟩ := Ω.magnet_controls hp hq hσ hσ₀ y (Ω.orthogonal he h)
  have hn := Heat.norm_pos hy
  have hm : 0 < Ω.magnet σ ⬝ᵥ Ω.magnet σ :=
    Heat.norm_pos (fun h => by
      have hp := L.positive
      simp [h] at hp)
  apply (sub_le_sub_iff_left Ω.energy).mp
  apply exp_rate (div_pos (mul_pos hK hm) hn)
  intro t ht
  have hc := (hb t ht).trans (mul_le_mul_of_nonneg_left (L.upper Ω.energy t ht) hK.le)
  rw [heat, Heat.eigen_exp he, dotProduct_smul, smul_eq_mul, abs_of_pos (mul_pos
    (Real.exp_pos _) hn)] at hc
  rw [div_mul_eq_mul_div, le_div_iff₀ hn, mul_assoc K]
  exact hc

/-- Uniform magnetization detects the first gap for any nonzero
centred one-colour function and for every integer q at least two. -/
theorem first_exists [Nonempty J] (hp : ∀ j, 0 < P.field j) (hq : 2 ≤ q C)
    (hσ : ∑ a, σ a = 0) (hσ₀ : σ ≠ 0) : Nonempty (First Ω σ) := by
  obtain ⟨L⟩ := Heat.leading_exists P.H_hermitian (Ω.magnet_ne hσ₀)
  exact ⟨⟨L, Ω.leading_excited hp hq hσ L, fun {_ _} =>
    Ω.leading_minimal hp hq hσ hσ₀ L⟩⟩

end Ground

end Quench.FK.Network

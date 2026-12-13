module

public import Squeezing.ChargeLimitDiagonal

@[expose] public section

/-!
# How weak polarization constrains a physical spin axis
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

open DiffuseSpin (product_density detector detector_sq detector_pos detector_plane)
variable {a c y r w : ℝ}

theorem inverse_charge (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N)) :
    jz N * star U = star U * jz N := by
  calc
    _ = star U * (U * jz N) * star U := by
      rw [←mul_assoc,(Unitary.mem_iff.mp hu).1,one_mul]
    _ = _ := by rw [hz.eq,mul_assoc,mul_assoc,(Unitary.mem_iff.mp hu).2,mul_one]

theorem conjugate_charge (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N)) (a b : ℝ) :
    let A := star U * transverse N a b * U
    A * jz N - jz N * A = Complex.I • ((a:ℂ) • (star U * jx N * U)) := by
  let T := transverse N a b
  have hh := (SpinLimit.transverse_brackets N a b).1
  calc
    _ = star U * (T*jz N - jz N*T) * U := by
      rw [mul_sub,sub_mul]
      dsimp only [T]
      rw [mul_assoc _ U (jz N),hz.eq,←mul_assoc (jz N) (star U * transverse N a b),
        ←mul_assoc (jz N),inverse_charge hu hz]
      simp only [mul_assoc]
    _ = _ := by
      unfold T
      rw [hh,mul_scalar,scalar_mul,smul_smul,mul_comm Complex.I]

theorem mean_dual (U σ A : Op N) : mean (evolve U σ) A = mean σ (star U*A*U) := by
  rw [mean,evolve,mul_assoc U σ,mul_assoc,cyclic U,mean]
  simp only [mul_assoc]

theorem detector_score (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N))
    (hp : 0 < p) (hb : p ≤ 1) (hn : 2 ≤ N) (a b : ℝ) :
    let η := evolve U (state N p 0)
    |a| * |magnetization η| ≤ p * detector η a b := by
  let σ := state N p 0
  let η := evolve U σ
  let A := star U * transverse N a b * U
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd := (product_density N hp.le hb).positive
  have hs := DiffuseSpin.score_identity p (conjugate_charge hu hz a b)
  rw [mean_scale,←mean_dual] at hs
  have hy : star (jy N) = jy N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transverse_symmetric 1 0)
  have ha : star A = A := by
    rw [show A = star U * transverse N a b * U from rfl,star_mul,star_mul,star_star,
      show star (transverse N a b) = transverse N a b from
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transverse_symmetric a b),mul_assoc]
  have hi := prepared_inner (A:=A) (B:=jy N) hd
  have hj := prepared_inner (A:=jy N) (B:=A) hd
  rw [ha] at hi
  rw [hy] at hj
  have hl : prepared σ (jy N) = Real.sqrt N/2 := by
    apply (sq_eq_sq₀ prepared_nonneg (by positivity)).mp
    rw [prepared_sq hd,hy,←sq,jy,DiffuseSpin.initial_noise hn hp.le hb,
      div_pow,Real.sq_sqrt hN.le]
    ring
  have hw : prepared σ A = prepared η (transverse N a b) := (rms_dual hu _ _).symm
  have hx : |a| * |mean η (jx N)| ≤ p * (prepared η (transverse N a b)*Real.sqrt N) := by
    rw [←abs_mul,hs,abs_mul,abs_of_pos hp]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hp.le
    rw [hl,hw] at hi hj
    linarith only [hi,hj]
  change |a| * |magnetization η| ≤ p * detector η a b
  rw [magnetization,abs_mul,abs_of_pos (show 0 < 2/(N:ℝ) by positivity),
    mul_left_comm,detector]
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hN.le,mul_comm]

theorem signal (hu : U ∈ unitary (Op N)) (hp : 0 < p) (hb : p ≤ 1)
    (h : Centered (evolve U (state N p 0))) :
    |magnetization (evolve U (state N p 0))| ≤ p := by
  rcases hb.eq_or_lt with rfl|ht
  · exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,one_pow];exact h.contrast)
  simpa only [abs_of_pos hp] using product_signal hu (show |p| < 1 by rwa [abs_of_pos hp])


theorem axis (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N))
    (hp : 0 < p) (hb : p ≤ 1) (hn : 2 ≤ N)
    (h : Centered (evolve U (state N p 0))) (hw : Witness (evolve U (state N p 0)) q) :
    ∃ a b : ℝ, a^2 + b^2 = 1 ∧ |a| ≤ p * Real.sqrt q ∧
      prepared (evolve U (state N p 0)) (transverse N a b) ≤
        p * Real.sqrt q * Real.sqrt N/2 := by
  let η := evolve U (state N p 0)
  obtain ⟨hm,a,b,he,hs⟩ := (detector_plane h).mp hw
  have hq := h.witness_nonnegative hw
  have hv : detector η a b ≤ Real.sqrt q * |magnetization η| := by
    apply (sq_le_sq₀ (detector_pos _ _ _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hq,sq_abs]
    exact hs
  refine ⟨a,b,he,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (abs_pos.mpr hm)
    rw [mul_assoc]
    exact (detector_score hu hz hp hb hn a b).trans (mul_le_mul_of_nonneg_left hv hp.le)
  have hi := hv.trans (mul_le_mul_of_nonneg_left (signal hu hp hb h) (Real.sqrt_nonneg q))
  rw [detector,div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.size))] at hi
  linarith only [hi]

end Squeezing.ChargeLimit

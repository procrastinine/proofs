import Kpz.Setting.SwapDefinition
import Kpz.Fibre.ChargeWave
import Kpz.Setting.OpenChain
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Open-boundary spin-matrix dynamics and its thermodynamic limit in normalized trace. -/
noncomputable section
open Matrix Filter
open scoped InnerProductSpace Topology Matrix.Norms.Operator
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Kpz.Setting
open Kpz.Lax
variable {d L : ℕ} [NeZero d]

/-- The positive-sign unitary `exp(it H)` for the finite open SWAP Hamiltonian on `L` sites. -/
def spinUnitary (d L : ℕ) [NeZero d] (t : ℝ) : Matrix (Cfg d L) (Cfg d L) ℂ :=
  NormedSpace.exp (t • (Complex.I • HI d L))

/-- The finite spin Heisenberg dynamics `exp(itH) X exp(-itH)`. -/
def heisenberg (t : ℝ) (X : Matrix (Cfg d L) (Cfg d L) ℂ) : Matrix (Cfg d L) (Cfg d L) ℂ :=
  spinUnitary d L t * X * spinUnitary d L (-t)

lemma spinUnitary_zero : spinUnitary d L 0 = 1 := by
  unfold spinUnitary; rw [zero_smul,NormedSpace.exp_zero]

lemma spinUnitary_add (s t : ℝ) :
    spinUnitary d L (s+t) = spinUnitary d L s * spinUnitary d L t := by
  unfold spinUnitary
  rw [add_smul]; exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left s).smul_right t)

lemma spinUnitary_adjoint (t : ℝ) : (spinUnitary d L t)ᴴ = spinUnitary d L (-t) := by
  unfold spinUnitary
  rw [← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,HI_conjTranspose]
  congr 1
  simp [neg_smul]

lemma spinUnitary_mem_unitary (t : ℝ) : spinUnitary d L t ∈ unitary (Matrix (Cfg d L) (Cfg d L) ℂ) := by
  rw [Unitary.mem_iff,Matrix.star_eq_conjTranspose,spinUnitary_adjoint,←spinUnitary_add,←spinUnitary_add,
    neg_add_cancel,add_neg_cancel,spinUnitary_zero]
  exact ⟨rfl,rfl⟩

lemma heisenberg_zero (X : Matrix (Cfg d L) (Cfg d L) ℂ) : heisenberg 0 X = X := by
  simp [heisenberg,spinUnitary_zero]

/-- Matrix conjugation agrees with the continuous unitary evolution of every
finite observable after embedding it in the interval `[b,b+L)`: the swap-bond case of
`Kpz.Setting.Bond.emb_evo`, since `heisenberg t = Kpz.Singlet.evo (HI d L) t` and
`HI d L = (swapBond d).HZ b L` (`HZ_swap`). -/
theorem UΛ_emb_heisenberg (b : ℤ) (L : ℕ) (t : ℝ) (X : Matrix (Cfg d L) (Cfg d L) ℂ) :
    UΛ b L t (emb b L X) = emb b L (heisenberg t X) := by
  have h := (swapBond d).emb_evo b L X t
  rw [HZ_swap] at h
  exact h.symm

/-- Normalized infinite-temperature trace with the adjoint convention on the first observable. -/
def spinPair (X Y : Matrix (Cfg d L) (Cfg d L) ℂ) : ℂ :=
  ((d:ℂ)^L)⁻¹ * trace (Xᴴ*Y)

theorem spinPair_heisenberg (b : ℤ) (t : ℝ) (X Y : Matrix (Cfg d L) (Cfg d L) ℂ) :
    spinPair X (heisenberg t Y) = ⟪emb b L X,UΛ b L t (emb b L Y)⟫_ℂ := by
  rw [UΛ_emb_heisenberg,inner_emb]; rfl

/-- The literal one-site charge in the open frame, with zero returned for sites outside it. -/
def siteCharge (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (L : ℕ) (x : ℤ) : Matrix (Cfg d L) (Cfg d L) ℂ :=
  if h : b ≤ x ∧ x < b+L then loc ⟨(x-b).toNat,by omega⟩ q else 0

lemma emb_siteCharge (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (L : ℕ) (x : ℤ) (h : b ≤ x ∧ x < b+L) :
    emb b L (siteCharge q b L x) = qv q x := by
  rw [siteCharge,dite_eq_left h,←toMat_qv h.1 h.2]
  exact emb_eq_of_mem (HL_mono (Iv_one_subset x b L h.1 h.2) (qv_mem x))

/-- Finite, susceptibility-normalized spin correlation on the `2N+1` sites `[-N,N]`.
Both matrices are actual tensor-site charges. -/
def finiteSpinCorrelation (q : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) (t : ℝ) (x : ℤ) : ℂ :=
  spinPair (siteCharge q (-(N:ℤ)) (2*N+1) x)
    (heisenberg t (siteCharge q (-(N:ℤ)) (2*N+1) 0)) / (chi q:ℂ)

/-- The finite open-chain normalized spin trace tends to the physical correlation at each fixed
time and separation. The complex-valued trace converges to the real correlation. -/
theorem tendsto_finiteSpinCorrelation {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (t : ℝ) (x : ℤ) :
    Tendsto (fun N : ℕ => finiteSpinCorrelation q N t x) atTop (𝓝 (ct q t x : ℂ)) := by
  rw [(swapBond d).ct_eq hH]
  have h := (tendsto_const_nhds (x:=qv q x)).inner (𝕜:=ℂ) ((swapBond d).tendsto_UΛ t (qv q 0))
  apply (h.div_const (chi q:ℂ)).congr'
  filter_upwards [eventually_ge_atTop x.natAbs] with N hN
  have hx : -(N:ℤ) ≤ x ∧ x < -(N:ℤ)+(2*N+1:ℕ) := by
    push_cast; omega
  have hz : -(N:ℤ) ≤ 0 ∧ 0 < -(N:ℤ)+(2*N+1:ℕ) := by push_cast; omega
  rw [finiteSpinCorrelation,spinPair_heisenberg (-(N:ℤ)),emb_siteCharge _ _ _ _ hx,emb_siteCharge _ _ _ _ hz]

/-- The same convergence holds for every pair of fixed local observables. The finite
matrices are the exact restrictions of those observables to the centered frame. -/
theorem tendsto_local_spinPair {v w : Hs d} (hv : v ∈ Loc d) (hw : w ∈ Loc d) (t : ℝ) :
    Tendsto (fun N : ℕ => spinPair (toMat (-(N:ℤ)) (2*N+1) v)
      (heisenberg t (toMat (-(N:ℤ)) (2*N+1) w))) atTop (𝓝 ⟪v,U t w⟫_ℂ) := by
  obtain ⟨Nv,hv⟩ := hv
  obtain ⟨Nw,hw⟩ := hw
  apply ((tendsto_const_nhds (x:=v)).inner (𝕜:=ℂ) ((swapBond d).tendsto_UΛ t w)).congr'
  filter_upwards [eventually_ge_atTop Nv,eventually_ge_atTop Nw] with N hNv hNw
  have sub {n : ℕ} (hn : n ≤ N) : Iv (-(n:ℤ)) (2*n+1) ⊆ Iv (-(N:ℤ)) (2*N+1) :=
    Iv_subset (by omega) (by push_cast; omega)
  rw [spinPair_heisenberg (-(N:ℤ)),emb_eq_of_mem (HL_mono (sub hNv) hv),emb_eq_of_mem (HL_mono (sub hNw) hw)]

lemma siteCharge_hermitian {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (b : ℤ) (L : ℕ) (x : ℤ) :
    (siteCharge q b L x)ᴴ = siteCharge q b L x := by
  unfold siteCharge; split_ifs <;> simp [conjTranspose_loc,hH]

/-- Direct scalar form containing only the trace of finite tensor-product matrices on
the left. The volume normalization is the Hilbert-space dimension times the local susceptibility. -/
theorem tendsto_trace_swap_chain {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (t : ℝ) (x : ℤ) :
    Tendsto (fun N : ℕ => trace (siteCharge q (-(N:ℤ)) (2*N+1) x *
      (spinUnitary d (2*N+1) t * siteCharge q (-(N:ℤ)) (2*N+1) 0 * spinUnitary d (2*N+1) (-t))) /
      ((d:ℂ)^(2*N+1)*(chi q:ℂ))) atTop (𝓝 (ct q t x : ℂ)) := by
  apply (tendsto_finiteSpinCorrelation hH t x).congr
  intro N
  simp only [finiteSpinCorrelation,spinPair,siteCharge_hermitian hH,heisenberg,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

end Kpz.Experiment


import Kpz.LaxFamily.Coherent
import Kpz.LaxFamily.Create

/-!
# prop:block for every Lax family

Let `G` be the zero-rapidity gate `R(0) = iZ/√W` of a Lax family (`G.R = Rof A κX c Ws 0`),
commuting with `π_s(γ) ⊗ π_V(γ)` (lem:lf-onesite(iv)), and `laxFrame` its frame (lem:create).

* `IsCoh S G θ δ`: the coherent bound of (R4) for one gate, `‖R(ξ ⊗ ψ) - ω ξ ⊗ π_V(g_0)ψ‖ ≤ δ‖ψ‖`
  with `π_V(g_0) = e^{iπ_V(θ)}`; `isCoh_of_nsq` obtains it from (R4) with `δ = C_coh/√s`, and
  `abs_cadj_lt` gives `|c_adj| < 1` from the second condition of (R4).
* `adjA`: the adjoint component `1 ⊗ 𝒜_I`; it lies in the `V`-commutant and is invariant under
  the channels and the pattern projections (`adjA_chan`, `adjA_PS`).
* `chan_adj` (lem:coherent-channel with lem:adjoint-scalar): `‖𝒯_T z - c_adj z‖ ≤ 2|T|δ‖z‖`
  for `z ∈ 1 ⊗ 𝒜_I` acting trivially off `T`; `chan_iter_adj`: `‖𝒯_I^m z‖ ≤ (|c_adj| + 2rδ)^m‖z‖`
  (the bound used in prop:one-row).
* `hH2_lax` (Step 2 of prop:block) and `block_lax` (prop:block, with the constants of the proof
  of thm:lax-family: `κ(D) = κ_X √(c_V C_deg)(D+3)/√W`, the identity-to-identity cost
  `(κ_X² c_V/(2W)) C_deg (2J+1)²` per site, `ε₂ = 2Jδ`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.CurrentBound Kpz.Lax Kpz.Rows
open Kpz.Rows.Finite (ptrA_siteHom_mul ptrA_mul_siteHom)
open Kpz.Singlet (expI)
open scoped Kronecker

namespace Kpz.LaxFamily

/-! ### The coherent bound of (R4) for one gate -/

section Coh

variable {N n : ℕ} (S : Setting N n) {α : Type} [Fintype α] [DecidableEq α]

/-- The coherent bound of (R4) for one gate: `‖R(ξ ⊗ ψ) - ω ξ ⊗ π_V(g_0)ψ‖ ≤ δ‖ψ‖` with
`π_V(g_0) = e^{iπ_V(θ)}`, `‖ξ‖ = 1`, `|ω| = 1`. -/
def IsCoh (G : Gate α n) (θ : Fin N → ℝ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∃ ξ : α → ℂ, star ξ ⬝ᵥ ξ = 1 ∧ ∃ ω : ℂ, ‖ω‖ = 1 ∧
    ∀ ψ : Fin n → ℂ, vn ((G.R * Kz ξ - ω • (Kz ξ * expI (S.V.act θ) 1)) *ᵥ ψ) ≤ δ * vn ψ

variable {S}

lemma kvec_eq_Kz {β : Type*} [Fintype β] [DecidableEq β] (ξ : α → ℂ) (ψ : β → ℂ) :
    kvec ξ ψ = Kz ξ *ᵥ ψ :=
  funext fun x => (Kz_mulVec ξ ψ x).symm

lemma dotProduct_star_self_eq_nsq (ξ : α → ℂ) : star ξ ⬝ᵥ ξ = ((nsq ξ : ℝ) : ℂ) := by
  simp only [dotProduct, nsq, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']

/-- (R4) at one `s` gives the coherent bound with `δ = C_coh/√s`. -/
lemma isCoh_of_nsq (G : Gate α n) (θ : Fin N → ℝ) {ξ : α → ℂ} (hξ : nsq ξ = 1) {ω : ℂ}
    (hω : ‖ω‖ = 1) {C : ℝ} {s : ℕ} (hs : 1 ≤ s)
    (h : ∀ ψ : Fin n → ℂ, nsq (G.R *ᵥ kvec ξ ψ
        - ω • kvec ξ (NormedSpace.exp (Complex.I • S.V.act θ) *ᵥ ψ)) ≤ C ^ 2 / s * nsq ψ) :
    IsCoh S G θ (|C| / Real.sqrt s) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hv : ∀ {m : Type} [Fintype m] [DecidableEq m] (w : m → ℂ), nsq w = vn w ^ 2 :=
    fun w => by rw [vn_sq]; rfl
  refine ⟨by positivity, ξ, by rw [dotProduct_star_self_eq_nsq, hξ, Complex.ofReal_one], ω, hω,
    fun ψ => ?_⟩
  have e : (G.R * Kz ξ - ω • (Kz ξ * expI (S.V.act θ) 1)) *ᵥ ψ
      = G.R *ᵥ kvec ξ ψ - ω • kvec ξ (NormedSpace.exp (Complex.I • S.V.act θ) *ᵥ ψ) := by
    rw [sub_mulVec, ← mulVec_mulVec, smul_mulVec, ← mulVec_mulVec, expI_one_eq, kvec_eq_Kz,
      kvec_eq_Kz]
  rw [e]
  have h2 := h ψ
  rw [hv, hv] at h2
  have e2 : C ^ 2 / s * vn ψ ^ 2 = (|C| / Real.sqrt s * vn ψ) ^ 2 := by
    rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt hs'.le]
  rw [e2] at h2
  exact (pow_le_pow_iff_left₀ (vn_nonneg _) (mul_nonneg (by positivity) (vn_nonneg _))
    two_ne_zero).mp h2

/-- The second condition of (R4) gives `|c_adj| < 1`. -/
lemma abs_cadj_lt {θ : Fin N → ℝ}
    (h : ‖∑ b, ntr (S.V.T b * NormedSpace.exp (Complex.I • S.V.act θ) * S.V.T b
      * (NormedSpace.exp (Complex.I • S.V.act θ))ᴴ)‖ < N * S.V.cT) : |cadj S θ| < 1 := by
  have hpos : 0 < (N : ℝ) * S.V.cT := lt_of_le_of_lt (norm_nonneg _) h
  rw [cadj, abs_div, abs_of_pos hpos, div_lt_one hpos]
  exact lt_of_le_of_lt (Complex.abs_re_le_norm _) h

end Coh

/-! ### The adjoint component `1 ⊗ 𝒜_I` -/

section AdjA

variable {N n : ℕ} {S : Setting N n} {α : Type} [Fintype α] [DecidableEq α] {r : ℕ} [NeZero n]
  [Nonempty α]

variable (S α r) in
/-- The adjoint component `1 ⊗ 𝒜_I` in `End(Aux ⊗ (ℂ^n)^{⊗r})`. -/
def adjA : Submodule ℂ (Matrix (α × Cfg n r) (α × Cfg n r) ℂ) :=
  (adjC S r).map (siteHom α (Cfg n r)).toLinearMap

lemma siteHom_mem_adjA {Y : Matrix (Cfg n r) (Cfg n r) ℂ} (hY : Y ∈ adjC S r) :
    siteHom α (Cfg n r) Y ∈ adjA S α r :=
  Submodule.mem_map_of_mem hY

lemma exists_of_mem_adjA {z : Matrix (α × Cfg n r) (α × Cfg n r) ℂ} (hz : z ∈ adjA S α r) :
    ∃ Y ∈ adjC S r, z = siteHom α (Cfg n r) Y := by
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.mp hz
  exact ⟨Y, hY, rfl⟩

/-- A linear map whose values on `1 ⊗ Alg_I` lie in `1 ⊗ Alg_I` and which commutes with the
conjugation by `1 ⊗ π_V(γ)^{⊗r}` preserves `1 ⊗ 𝒜_I`. -/
lemma adjA_map (L : Matrix (α × Cfg n r) (α × Cfg n r) ℂ →ₗ[ℂ] Matrix (α × Cfg n r) (α × Cfg n r) ℂ)
    (hLs : ∀ Y, L (siteHom α (Cfg n r) Y) = siteHom α (Cfg n r) (ptrA (L (siteHom α (Cfg n r) Y))))
    (hLg : ∀ (γ : FreeGroup (Fin N → ℝ)) (Y : Matrix (Cfg n r) (Cfg n r) ℂ),
      L (siteHom α (Cfg n r) (tp (S.V.grp γ)) * siteHom α (Cfg n r) Y
          * siteHom α (Cfg n r) (tp (S.V.grp γ)ᴴ))
        = siteHom α (Cfg n r) (tp (S.V.grp γ)) * L (siteHom α (Cfg n r) Y)
          * siteHom α (Cfg n r) (tp (S.V.grp γ)ᴴ))
    {z : Matrix (α × Cfg n r) (α × Cfg n r) ℂ} (hz : z ∈ adjA S α r) : L z ∈ adjA S α r := by
  obtain ⟨Y, hY, rfl⟩ := exists_of_mem_adjA hz
  rw [hLs]
  refine siteHom_mem_adjA
    (adjC_map (ptrAL ∘ₗ L ∘ₗ (siteHom α (Cfg n r)).toLinearMap) (fun γ Y => ?_) hY)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ptrAL_apply]
  rw [tp_conjTranspose, map_mul (siteHom α (Cfg n r)), map_mul (siteHom α (Cfg n r)), hLg,
    ptrA_mul_siteHom, ptrA_siteHom_mul]

variable {F : Frame (α × Cfg n r) n r α} (hF : F.IsStd)
include hF

lemma adjA_VComm {z : Matrix (α × Cfg n r) (α × Cfg n r) ℂ} (hz : z ∈ adjA S α r) : F.V.Comm z := by
  obtain ⟨Y, -, rfl⟩ := exists_of_mem_adjA hz
  exact hF.VComm_siteHom Y

lemma adjA_PS (T : Finset (Fin r)) {z : Matrix (α × Cfg n r) (α × Cfg n r) ℂ}
    (hz : z ∈ adjA S α r) : F.PS T z ∈ adjA S α r :=
  adjA_map (F.PS T) (fun Y => hF.eq_siteHom (F.VComm_PSl T (lI r) (hF.VComm_siteHom Y)))
    (fun γ _ => hF.PS_conj (S.V.grp_unitary γ) T _) hz

end AdjA

/-! ### The frame of a Lax gate -/

section LaxBlock

variable {N n r : ℕ} {S : Setting N n} {α : Type} [Fintype α] [DecidableEq α] {A : Rep S.𝔤 α}
  [NeZero n] [Nonempty α]
  (G : Gate α n) {κX c Ws Cdeg : ℝ} (hG : G.R = Rof A κX c Ws 0) (hκ : 0 ≤ κX) (hW : 0 < Ws)
  (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1) (Fl : LaxData.Filtration A Cdeg)

lemma laxFrame_isStd : (laxFrame G hG hκ hW hZ Fl r).IsStd := ⟨rfl, fun _ => rfl⟩

lemma laxFrame_chan_siteHom (T : Finset (Fin r)) (Y : Matrix (Cfg n r) (Cfg n r) ℂ) :
    (laxFrame G hG hκ hW hZ Fl r).chan T (siteHom α (Cfg n r) Y)
      = siteHom α (Cfg n r) (ptrA (((((lI r).filter (· ∈ T)).map G.Rg).prod)ᴴ
          * siteHom α (Cfg n r) Y * (((lI r).filter (· ∈ T)).map G.Rg).prod)) := by
  rw [Frame.chan_apply, Frame.conjL_eq, (laxFrame_isStd (r := r) G hG hκ hW hZ Fl).Vptr]
  rfl

variable (hGc : ∀ γ, Commute (A.grp γ ⊗ₖ S.V.grp γ) G.R)
include hGc

lemma laxFrame_comm_grp (γ : FreeGroup (Fin N → ℝ)) (j : Fin r) :
    (A.grp γ ⊗ₖ (tp (S.V.grp γ) : Matrix (Cfg n r) (Cfg n r) ℂ))
        * (laxFrame G hG hκ hW hZ Fl r).R j
      = (laxFrame G hG hκ hW hZ Fl r).R j
        * (A.grp γ ⊗ₖ (tp (S.V.grp γ) : Matrix (Cfg n r) (Cfg n r) ℂ)) := by
  show grpK A r γ * G.Rg j = G.Rg j * grpK A r γ
  calc grpK A r γ * G.Rg j = grpK A r γ * G.Rg j * ((grpK A r γ)ᴴ * grpK A r γ) := by
        rw [grpK_unitary', Matrix.mul_one]
    _ = (grpK A r γ * G.Rg j * (grpK A r γ)ᴴ) * grpK A r γ := by simp only [Matrix.mul_assoc]
    _ = G.Rg j * grpK A r γ := by rw [Rg_conj_grp G hGc j γ]

lemma adjA_chan (T : Finset (Fin r)) {z : Matrix (α × Cfg n r) (α × Cfg n r) ℂ}
    (hz : z ∈ adjA S α r) : (laxFrame G hG hκ hW hZ Fl r).chan T z ∈ adjA S α r := by
  have hF := laxFrame_isStd (r := r) G hG hκ hW hZ Fl
  refine adjA_map _ (fun Y => hF.eq_siteHom ?_) (fun γ Y => ?_) hz
  · rw [Frame.chan_apply]; exact (laxFrame G hG hκ hW hZ Fl r).V.comm_ptr _
  · exact hF.chan_conj (A.grp_unitary γ) (S.V.grp_unitary γ)
      (laxFrame_comm_grp G hG hκ hW hZ Fl hGc γ) T (hF.VComm_siteHom Y)

variable {θ : Fin N → ℝ} {δ : ℝ} (hcoh : IsCoh S G θ δ) (hN : 0 < N)
include hcoh hN

/-- **lem:coherent-channel with lem:adjoint-scalar for every Lax family**:
`‖𝒯_T z - c_adj z‖ ≤ 2|T|δ‖z‖` for `z ∈ 1 ⊗ 𝒜_I` acting trivially off `T`. -/
theorem chan_adj (T : Finset (Fin r)) {z : Matrix (α × Cfg n r) (α × Cfg n r) ℂ}
    (hz : z ∈ adjA S α r) (hloc : ∀ j ∉ T, ((laxFrame G hG hκ hW hZ Fl r).U j).Comm z) :
    hn ((laxFrame G hG hκ hW hZ Fl r).chan T z - (cadj S θ : ℂ) • z)
      ≤ 2 * (T.card * δ) * hn z := by
  obtain ⟨hδ, ξ, hξ, ω, hω, h1⟩ := hcoh
  obtain ⟨Y, hY, rfl⟩ := exists_of_mem_adjA hz
  have hF := laxFrame_isStd (r := r) G hG hκ hW hZ Fl
  rw [laxFrame_chan_siteHom, show (cadj S θ : ℂ) • siteHom α (Cfg n r) Y
      = siteHom α (Cfg n r) ((cadj S θ : ℂ) • Y) from (map_smul _ _ _).symm, ← map_sub,
    hn_siteHom, hn_siteHom]
  have h := coh_adj G hGc θ ξ hξ hω hδ h1 hN T hY fun j hj => hF.siteMU_comm (hloc j hj)
  calc Real.sqrt (Fintype.card α) * hn (ptrA (((((lI r).filter (· ∈ T)).map G.Rg).prod)ᴴ
          * siteHom α (Cfg n r) Y * (((lI r).filter (· ∈ T)).map G.Rg).prod) - (cadj S θ : ℂ) • Y)
      ≤ Real.sqrt (Fintype.card α) * (2 * (T.card * δ) * hn Y) :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = 2 * (T.card * δ) * (Real.sqrt (Fintype.card α) * hn Y) := by ring

/-- The input of prop:one-row: `‖𝒯_I^m z‖ ≤ (|c_adj| + 2rδ)^m ‖z‖` on `1 ⊗ 𝒜_I`. -/
theorem chan_iter_adj {z : Matrix (α × Cfg n r) (α × Cfg n r) ℂ} (hz : z ∈ adjA S α r) (m : ℕ) :
    hn (((laxFrame G hG hκ hW hZ Fl r).chan univ)^[m] z)
      ≤ (|cadj S θ| + 2 * (r * δ)) ^ m * hn z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (adjA_chan G hG hκ hW hZ Fl hGc univ hz)).trans ?_
    have h := chan_adj G hG hκ hW hZ Fl hGc hcoh hN univ hz (fun j hj => absurd (mem_univ j) hj)
    rw [card_univ, Fintype.card_fin] at h
    have h2 : hn ((laxFrame G hG hκ hW hZ Fl r).chan univ z)
        ≤ (|cadj S θ| + 2 * (r * δ)) * hn z := by
      calc hn ((laxFrame G hG hκ hW hZ Fl r).chan univ z)
          = hn ((cadj S θ : ℂ) • z
              + ((laxFrame G hG hκ hW hZ Fl r).chan univ z - (cadj S θ : ℂ) • z)) := by
            rw [add_sub_cancel]
        _ ≤ hn ((cadj S θ : ℂ) • z)
              + hn ((laxFrame G hG hκ hW hZ Fl r).chan univ z - (cadj S θ : ℂ) • z) :=
            hn_add_le _ _
        _ ≤ |cadj S θ| * hn z + 2 * (r * δ) * hn z := by
            rw [hn_smul, Complex.norm_real, Real.norm_eq_abs]; gcongr
        _ = (|cadj S θ| + 2 * (r * δ)) * hn z := by ring
    have hc : 0 ≤ |cadj S θ| + 2 * (r * δ) := by have := hcoh.1; positivity
    calc (|cadj S θ| + 2 * (r * δ)) ^ m * hn ((laxFrame G hG hκ hW hZ Fl r).chan univ z)
        ≤ (|cadj S θ| + 2 * (r * δ)) ^ m * ((|cadj S θ| + 2 * (r * δ)) * hn z) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hc m)
      _ = (|cadj S θ| + 2 * (r * δ)) ^ (m + 1) * hn z := by ring

/-- **Step 2 of prop:block for every Lax family**: for `z ∈ 1 ⊗ 𝒜_I` with `P_S z = z` and
`|S| ≤ J`, `‖P_S 𝒯_S z - c_adj z‖ ≤ 2Jδ‖z‖`. -/
theorem hH2_lax (J : ℕ) (T : Finset (Fin r)) (hTJ : T.card ≤ J)
    {z : Matrix (α × Cfg n r) (α × Cfg n r) ℂ} (hz : z ∈ adjA S α r)
    (hPz : (laxFrame G hG hκ hW hZ Fl r).PS T z = z) :
    hn ((laxFrame G hG hκ hW hZ Fl r).PS T ((laxFrame G hG hκ hW hZ Fl r).chan T z)
        - (cadj S θ : ℂ) • z) ≤ 2 * (J * δ) * hn z := by
  set F := laxFrame G hG hκ hW hZ Fl r with hFdef
  have e1 : F.PS T (F.chan T z) - (cadj S θ : ℂ) • z = F.PS T (F.chan T z - (cadj S θ : ℂ) • z) := by
    rw [map_sub, map_smul, hPz]
  rw [e1]
  refine (F.hn_PS_le T _).trans ((chan_adj G hG hκ hW hZ Fl hGc hcoh hN T hz fun j hj => ?_).trans ?_)
  · rw [← hPz]; exact F.UComm_PS hj z
  · have hJ : (T.card : ℝ) ≤ J := by exact_mod_cast hTJ
    have := hcoh.1
    have := hn_nonneg z
    gcongr

/-- **prop:block for every Lax family** (with the constants of the proof of thm:lax-family):
if `κ(4(J+1)) √((J+1)r) ≤ μ²` with `κ(D) = κ_X √(c_V C_deg)(D+3)/√W`, and
`|c_adj| + r (κ_X² c_V/(2W)) C_deg (2J+1)² + 2Jδ + 8μ ≤ ρ < 1`, then every
`x ∈ 1 ⊗ 𝒜_I ∩ Ran P_2` obeys `‖𝒯_I^m x‖ ≤ ρ^m‖x‖ + 8/(1-ρ) √r μ^J ‖x‖`. -/
theorem block_lax (J : ℕ) (hJ : 2 ≤ J) {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2)
    (hκJ : κX * Real.sqrt (S.V.cT * Cdeg) * (((4 * (J + 1) + 2 : ℕ) : ℝ) + 1) / Real.sqrt Ws
      * Real.sqrt (((J + 1 : ℕ) : ℝ) * r) ≤ μ ^ 2)
    (hρ : |cadj S θ| + ((r : ℝ) * (κX ^ 2 * S.V.cT / (2 * Ws)
      * (Cdeg * (((2 * J : ℕ) : ℝ) + 1) ^ 2)) + 2 * (J * δ) + 8 * μ) ≤ ρ) (hρ1 : ρ < 1)
    {x : Matrix (α × Cfg n r) (α × Cfg n r) ℂ} (hx : x ∈ adjA S α r)
    (hx2 : (laxFrame G hG hκ hW hZ Fl r).Pi 2 x = x) (m : ℕ) :
    hn (((laxFrame G hG hκ hW hZ Fl r).chan univ)^[m] x)
      ≤ ρ ^ m * hn x + 8 / (1 - ρ) * Real.sqrt r * μ ^ J * hn x := by
  have hF := laxFrame_isStd (r := r) G hG hκ hW hZ Fl
  have hδ := hcoh.1
  exact (laxFrame G hG hκ hW hZ Fl r).block_abstract J hJ hμ0 hμ (by positivity) hκJ (adjA S α r)
    (fun z hz => adjA_VComm hF hz) (fun z hz => adjA_chan G hG hκ hW hZ Fl hGc univ hz)
    (fun T z hz => adjA_PS hF T hz)
    (fun T hT z hz hPz => hH2_lax G hG hκ hW hZ Fl hGc hcoh hN J T hT hz hPz) hρ hρ1 hx hx2 m

end LaxBlock

end Kpz.LaxFamily

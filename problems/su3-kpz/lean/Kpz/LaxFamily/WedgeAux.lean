import Kpz.LaxFamily.GlCalc
import Kpz.LaxFamily.Perm
import Kpz.LaxFamily.Fresh
import Kpz.LaxFamily.WedgeDefs

/-!
# Exterior-power sites: the Lax data, (R1), (R7), (R8)

Setting of sec:wedge: `D` is the defining representation of `SU(d)` on `ℂ^d`
(`IsDefiningRep`), the site is `V = ∧^a ℂ^d` with `D^b_V = π_V(t^b) = Σ_pq t^b_pq e^∧_pq`, and the
auxiliary spaces are `Aux_s = Sym^s ℂ^d`, carrying the representations `symAux` of the
permutation chain (`T^b = Q(t^b) = Σ_ij t^b_ij G_ij`).

* `fundSetting`: the defining site `ℂ^d` with the swap bond, a `Setting` through which the
  representations `symAux` of `Kpz.LaxFamily.PermAux` are reused.
* `wedgeData`: the Lax data of thm:wedge, `κ_X = 2`, `c_s = sa/d - (s-a)/2`, `W_s = (s+a)²/4`.
* `wedgeData_X`, `wedgeData_Z`: `X_s = ½(X^{𝔤𝔩} - sa/d)` and `Z_s = X^{𝔤𝔩} - (s-a)/2` with
  `X^{𝔤𝔩} = Σ_pq G_pq ⊗ e^∧_qp` (lem:wedge-basic).
* `wedge_R1`: (R1) from lem:wedge-basic(i) (`wsq`).
* `wedge_cV`, `wedge_κ`, `wedge_γ`: `c_V = a(d-a)/(2d(d-1))`, `κ = κ_a = a(d-a)/(d-1)`,
  `γ_s = s(s+d)/((d+1)κ_a)` (lem:wedge-basic(ii), sec:wedge).
* `wedge_R8`, `wedge_R7`: (R8) with `σ = 1/2`, `Γ = 1/((d+1)κ_a)`, and (R7) from the general
  fresh-register lemma (`lfFreshR7`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.CurrentBound Kpz.Rows.Finite

/-! ### The swap -/

section Swap

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

lemma swapM_mul_apply (M : Matrix (κ × κ) ι ℂ) (x y : κ) (i : ι) :
    ((swapM : Matrix (κ × κ) (κ × κ) ℂ) * M) (x, y) i = M (y, x) i := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (y, x)]
  · simp [swapM]
  · rintro ⟨u, v⟩ h
    have : ¬ (x = v ∧ y = u) := fun ⟨h1, h2⟩ => h (by rw [h1, h2])
    simp [swapM, this]

lemma mul_swapM_apply (M : Matrix ι (κ × κ) ℂ) (i : ι) (x y : κ) :
    (M * (swapM : Matrix (κ × κ) (κ × κ) ℂ)) i (x, y) = M i (y, x) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (y, x)]
  · simp [swapM]
  · rintro ⟨u, v⟩ h
    have : ¬ (u = y ∧ v = x) := fun ⟨h1, h2⟩ => h (by rw [h1, h2])
    simp [swapM, this]

lemma swapM_herm : (swapM : Matrix (κ × κ) (κ × κ) ℂ)ᴴ = swapM := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [conjTranspose_apply, swapM, of_apply]
  by_cases h : x = y' ∧ y = x'
  · rw [if_pos h, if_pos ⟨h.2.symm, h.1.symm⟩]; simp
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.symm, h'.1.symm⟩)]; simp

lemma swapM_mul_swapM : (swapM : Matrix (κ × κ) (κ × κ) ℂ) * swapM = 1 := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [swapM_mul_apply]
  simp only [swapM, of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : x = x' ∧ y = y'
  · rw [if_pos ⟨h.2, h.1⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩), if_neg h]

lemma swapM_inv (T : Matrix κ κ ℂ) :
    swapM * (T ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix κ κ ℂ) ⊗ₖ T)
      = (T ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix κ κ ℂ) ⊗ₖ T) * swapM := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [swapM_mul_apply, mul_swapM_apply]
  simp only [Matrix.add_apply, kronecker_apply]
  ring

lemma swapM_ne {d : ℕ} (hd : 2 ≤ d) (z : ℂ) :
    (swapM : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ≠ z • 1 := by
  intro h
  set i0 : Fin d := ⟨0, by omega⟩
  set i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have := congrFun (congrFun h (i0, i1)) (i1, i0)
  simp only [swapM, of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul,
    and_self, if_true] at this
  rw [if_neg (fun h' => h01 h'.1), mul_zero] at this
  exact one_ne_zero this

end Swap

/-! ### The defining site as a `Setting` -/

section Fund

variable {N d : ℕ}

/-- The defining site `ℂ^d` of `D` with the swap bond `h = P`: the setting of the permutation
chain (the permutation-chain example after def:lax-family), used here to carry the auxiliary representations `Sym^s ℂ^d`. -/
def fundSetting (𝔤 : LieAlg N) (D : Rep 𝔤 (Fin d)) (hd : 2 ≤ d) : Setting N d where
  𝔤 := 𝔤
  V := D
  two_le := hd
  h := swapM
  h_herm := swapM_herm
  h_inv b := swapM_inv (D.T b)
  h_swap := by rw [swapM_mul_swapM, Matrix.one_mul]
  h_ne := swapM_ne hd

lemma fund_isDefiningSU {𝔤 : LieAlg N} {D : Rep 𝔤 (Fin d)} (hd : 2 ≤ d)
    (hD : IsDefiningRep D) : IsDefiningSU (fundSetting 𝔤 D hd) := hD

/-- The completeness relation `Σ_b t^b_ij t^b_pq = ½(δ_iq δ_jp - δ_ij δ_pq/d)`, summed against an
arbitrary family. -/
lemma complete_sum {𝔤 : LieAlg N} {D : Rep 𝔤 (Fin d)} (hd : 2 ≤ d) (hD : IsDefiningRep D)
    {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Fin d → Fin d → Fin d → Fin d → M) :
    ∑ b, ∑ i, ∑ j, ∑ p, ∑ q, (D.T b i j * D.T b p q) • f i j p q
      = (1 / 2 : ℂ) • (∑ i, ∑ j, f i j j i - (1 / (d : ℂ)) • ∑ i, ∑ p, f i i p p) := by
  have hc : ∀ i j k l, ∑ b, D.T b i j * D.T b k l
      = (1 / 2 : ℂ) * ((if i = l ∧ j = k then 1 else 0) - (if i = j ∧ k = l then 1 else 0) / d) :=
    (fund_isDefiningSU hd hD).completeness
  have e1 : ∑ b, ∑ i, ∑ j, ∑ p, ∑ q, (D.T b i j * D.T b p q) • f i j p q
      = ∑ i, ∑ j, ∑ p, ∑ q, (∑ b, D.T b i j * D.T b p q) • f i j p q := by
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
  rw [e1]
  simp_rw [hc, mul_sub, sub_smul, Finset.sum_sub_distrib, smul_sub]
  congr 1
  · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro q _ hq; simp [Ne.symm hq]
      · simp
    · intro p _ hp; apply Finset.sum_eq_zero; intro q _; simp [Ne.symm hp]
    · simp
  · rw [smul_smul, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · simp only [and_self, if_true]
      · intro q _ hq; simp [Ne.symm hq]
      · simp
    · intro j _ hj; apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro q _
      simp [Ne.symm hj]
    · simp

end Fund

/-! ### The Lax data -/

section Data

variable {N n d a : ℕ} {S : Setting N n} (D : Rep S.𝔤 (Fin d)) (hd : 2 ≤ d)
  (hD : IsDefiningRep D) (w : Fin n ≃ WIdx d a)

/-- The Lax data of thm:wedge: `Aux_s = Sym^s ℂ^d` with `T^b = Q(t^b)`, `κ_X = 2`,
`c_s = sa/d - (s-a)/2`, `W_s = (s+a)²/4`. -/
def wedgeData (a : ℕ) : LaxData S (fun s => SymIdx d s) where
  aux s := symAux (fundSetting S.𝔤 D hd) (fund_isDefiningSU hd hD) s
  κX := 2
  c s := (s : ℝ) * a / d - ((s : ℝ) - a) / 2
  W s := ((s : ℝ) + a) ^ 2 / 4

lemma wedgeData_T (s : ℕ) (b : Fin N) :
    ((wedgeData D hd hD a).aux s).T b = (symRep d s).Q (D.T b) := rfl

/-- `G_pq ⊗ 1` on `Aux_s ⊗ V`. -/
abbrev wL (d n s : ℕ) : GlRel (Matrix (SymIdx d s × Fin n) (SymIdx d s × Fin n) ℂ) d s :=
  (symRep d s).map (auxHom (SymIdx d s) (Fin n))

/-- `1 ⊗ e^∧_pq` on `Aux_s ⊗ V`. -/
abbrev wE (s : ℕ) : WRel (Matrix (SymIdx d s × Fin n) (SymIdx d s × Fin n) ℂ) d a :=
  (wedgeRel w).map (siteHom (SymIdx d s) (Fin n))

/-- `X^{𝔤𝔩} = Σ_pq G_pq ⊗ e^∧_qp` on `Aux_s ⊗ V` (lem:wedge-basic). -/
abbrev wXgl (s : ℕ) : Matrix (SymIdx d s × Fin n) (SymIdx d s × Fin n) ℂ :=
  icOm (wL d n s).g (wE w s).g

lemma wLE_comm (s : ℕ) (p q r t : Fin d) : Commute ((wL d n s).g p q) ((wE w s).g r t) :=
  aux_site_comm _ _

lemma wXgl_eq (s : ℕ) : wXgl w s = ∑ p, ∑ q, (symRep d s).g p q ⊗ₖ wedgeE w q p := by
  unfold wXgl icOm
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [GlRel.map_g, WRel.map_g, auxHom_apply, siteHom_apply, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]
  rfl

/-- `X_s = Σ_b T^b ⊗ D^b_V = ½(X^{𝔤𝔩} - sa/d)`. -/
lemma wedgeData_X (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (s : ℕ) :
    (wedgeData D hd hD a).X s = (1 / 2 : ℂ) • (wXgl w s - ((s : ℂ) * a / d) • 1) := by
  have h1 : (wedgeData D hd hD a).X s
      = ∑ b, ∑ i, ∑ j, ∑ p, ∑ q, (D.T b i j * D.T b p q)
          • ((symRep d s).g i j ⊗ₖ wedgeE w p q) := by
    unfold LaxData.X
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [wedgeData_T, hV b]
    unfold GlRel.Q wedgeOf
    rw [sum_kron]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_kron]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_kronecker, kron_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [kron_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [kronecker_smul, smul_smul]
  rw [h1, complete_sum hd hD, wXgl_eq]
  have h2 : ∑ i, ∑ p, (symRep d s).g i i ⊗ₖ wedgeE w p p
      = ((s : ℂ) * a) • (1 : Matrix (SymIdx d s × Fin n) (SymIdx d s × Fin n) ℂ) := by
    simp only [← kron_sum]
    rw [← sum_kron, wedgeE_tr, (symRep d s).tr, smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
  rw [h2, smul_smul]
  congr 2
  · ring

/-- `Z_s = X^{𝔤𝔩} - (s-a)/2` (lem:wedge-basic). -/
lemma wedgeData_Z (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (s : ℕ) :
    (wedgeData D hd hD a).Z s = wXgl w s - (((s : ℂ) - a) / 2) • 1 := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [LaxData.Z, wedgeData_X D hd hD w hV]
  change ((2 : ℝ) : ℂ) • _ + (((s : ℝ) * a / d - ((s : ℝ) - a) / 2 : ℝ) : ℂ) • _ = _
  push_cast
  rw [smul_smul, smul_sub, smul_smul]
  have : (2 : ℂ) * (1 / 2) = 1 := by norm_num
  rw [this, one_smul]
  module

/-- (R1) for exterior-power sites: `Z_s² = (s+a)²/4` (lem:wedge-basic(i)). -/
theorem wedge_R1 (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) : (wedgeData D hd hD a).R1 := by
  intro s hs
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  refine ⟨by change (0 : ℝ) < ((s : ℝ) + a) ^ 2 / 4; positivity, ?_⟩
  rw [wedgeData_Z D hd hD w hV]
  have hsq := wsq (wL d n s) (wE w s) (wLE_comm w s)
  change wXgl w s * wXgl w s = _ at hsq
  change _ = ((((s : ℝ) + a) ^ 2 / 4 : ℝ) : ℂ) • _
  push_cast
  calc (wXgl w s - (((s : ℂ) - a) / 2) • 1) * (wXgl w s - (((s : ℂ) - a) / 2) • 1)
      = wXgl w s * wXgl w s - ((s : ℂ) - a) • wXgl w s
          + ((((s : ℂ) - a) / 2) ^ 2) • (1 : Matrix (SymIdx d s × Fin n) (SymIdx d s × Fin n) ℂ) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
          Matrix.mul_one, smul_smul]
        module
    _ = _ := by rw [hsq]; module

/-! ### The constants -/

include hd hD in
/-- `Σ_b D^b_V D^b_V = ½(a(d+1-a) - a²/d)`. -/
lemma wedge_sum_sq (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) :
    ∑ b, S.V.T b * S.V.T b
      = ((1 / 2 : ℂ) * ((a : ℂ) * ((d : ℂ) + 1 - a) - (1 / (d : ℂ)) * ((a : ℂ) * a))) • 1 := by
  have h1 : ∑ b, S.V.T b * S.V.T b
      = ∑ b, ∑ i, ∑ j, ∑ p, ∑ q, (D.T b i j * D.T b p q) • (wedgeE w i j * wedgeE w p q) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hV b]
    unfold wedgeOf
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_mul_smul_comm]
  rw [h1, complete_sum hd hD]
  have h2 : ∑ i, ∑ j, wedgeE w i j * wedgeE w j i = ((a : ℂ) * ((d : ℂ) + 1 - a)) • 1 :=
    (wedgeRel w).wcas
  have h3 : ∑ i, ∑ p, wedgeE w i i * wedgeE w p p = ((a : ℂ) * a) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, wedgeE_tr, smul_mul_smul_comm, Matrix.mul_one]
  rw [h2, h3, smul_smul, ← sub_smul, smul_smul]

include hd hD in
lemma wedge_cV (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (ha : 1 ≤ a) (had : a + 1 ≤ d) :
    S.V.cT = (a : ℝ) * ((d : ℝ) - a) / (2 * d * ((d : ℝ) - 1)) := by
  have hS := fund_isDefiningSU hd hD
  have hN : (N : ℝ) = (d : ℝ) ^ 2 - 1 := hS.card
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd2 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hn : (Fintype.card (Fin n) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]; exact_mod_cast (show n ≠ 0 by have := S.two_le; omega)
  haveI := S.nonempty
  have h1 : ∑ b, ntr (S.V.T b * S.V.T b) = (N : ℂ) * S.V.cT := by
    simp_rw [S.V.trace_orth, if_true]
    simp
  rw [← ntr_sum, wedge_sum_sq D hd hD w hV, ntr_smul, ntr_one, mul_one] at h1
  have h2 : (((N : ℝ) * S.V.cT : ℝ) : ℂ)
      = ((((a : ℝ) * ((d : ℝ) + 1 - a) - (a : ℝ) * a / d) / 2 : ℝ) : ℂ) := by
    push_cast
    rw [← h1]
    ring
  have h3 : (N : ℝ) * S.V.cT = ((a : ℝ) * ((d : ℝ) + 1 - a) - (a : ℝ) * a / d) / 2 := by
    exact_mod_cast h2
  rw [hN, show (d : ℝ) ^ 2 - 1 = ((d : ℝ) + 1) * ((d : ℝ) - 1) by ring] at h3
  have h4 : ((d : ℝ) + 1) * ((d : ℝ) - 1) ≠ 0 := mul_ne_zero hd2 hd1
  have h5 : S.V.cT = (((a : ℝ) * ((d : ℝ) + 1 - a) - (a : ℝ) * a / d) / 2)
      / (((d : ℝ) + 1) * ((d : ℝ) - 1)) := by
    rw [← h3]; field_simp
  rw [h5]
  field_simp
  ring

/-- `κ_a = a(d-a)/(d-1)`. -/
abbrev kappaA (d a : ℕ) : ℝ := (a : ℝ) * ((d : ℝ) - a) / ((d : ℝ) - 1)

lemma kappaA_pos (ha : 1 ≤ a) (had : a + 1 ≤ d) : 0 < kappaA d a := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) + 1 ≤ d := by exact_mod_cast had
  unfold kappaA
  apply div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

include hd hD in
lemma wedge_N_pos : 0 < N := by
  have hN : (N : ℝ) = (d : ℝ) ^ 2 - 1 := (fund_isDefiningSU hd hD).card
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have : (0 : ℝ) < N := by rw [hN]; nlinarith
  exact_mod_cast this

lemma wedge_κ (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (ha : 1 ≤ a) (had : a + 1 ≤ d) :
    (wedgeData D hd hD a).κ = kappaA d a := by
  have hS := fund_isDefiningSU hd hD
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [LaxData.κ, wedge_cV D hd hD w hV ha had]
  have hC : S.𝔤.Cadj = d := hS.Cadj (wedge_N_pos D hd hD)
  rw [hC]
  change (2 : ℝ) ^ 2 * _ * _ / 2 = _
  unfold kappaA
  field_simp

lemma wedge_γ (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (ha : 1 ≤ a) (had : a + 1 ≤ d) (s : ℕ) :
    (wedgeData D hd hD a).γ s = (s : ℝ) * ((s : ℝ) + d) / (((d : ℝ) + 1) * kappaA d a) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd2 : (d : ℝ) + 1 ≠ 0 := by positivity
  have h1 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have h2 : (d : ℝ) - a ≠ 0 := by
    have : (a : ℝ) + 1 ≤ d := by exact_mod_cast had
    linarith
  rw [LaxData.γ, wedge_cV D hd hD w hV ha had]
  change (s : ℝ) * (s + d) / (2 * d * (d + 1)) / _ = _
  unfold kappaA
  field_simp

/-- (R8) for exterior-power sites, with `σ = 1/2` and `Γ = 1/((d+1)κ_a)`. -/
theorem wedge_R8 (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (ha : 1 ≤ a) (had : a + 1 ≤ d) :
    (wedgeData D hd hD a).R8 := by
  have hk := kappaA_pos ha had
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ha' : (0 : ℝ) ≤ a := by positivity
  refine ⟨1 / 2, 1 / (((d : ℝ) + 1) * kappaA d a),
    (a : ℝ) / 2 + (a : ℝ) ^ 2 / 4 + d / (((d : ℝ) + 1) * kappaA d a),
    by norm_num, by positivity, ?_⟩
  intro s hs
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hq : (0 : ℝ) ≤ d / (((d : ℝ) + 1) * kappaA d a) := by positivity
  constructor
  · change |((s : ℝ) + a) ^ 2 / 4 - (1 / 2) ^ 2 * (s : ℝ) ^ 2| ≤ _ * (s : ℝ)
    have e : ((s : ℝ) + a) ^ 2 / 4 - (1 / 2) ^ 2 * (s : ℝ) ^ 2 = (a : ℝ) * s / 2 + (a : ℝ) ^ 2 / 4 := by
      ring
    rw [e, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg ha' ha']
  · rw [wedge_γ D hd hD w hV ha had]
    have e : (s : ℝ) * ((s : ℝ) + d) / (((d : ℝ) + 1) * kappaA d a)
        - 1 / (((d : ℝ) + 1) * kappaA d a) * (s : ℝ) ^ 2
        = d / (((d : ℝ) + 1) * kappaA d a) * s := by
      field_simp; ring
    rw [e, abs_of_nonneg (by positivity)]
    have : (0 : ℝ) ≤ (a : ℝ) / 2 + (a : ℝ) ^ 2 / 4 := by positivity
    nlinarith

/-- (R7) for exterior-power sites, from the general fresh-register lemma (lem:wedge-fresh). -/
theorem wedge_R7 (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (ha : 1 ≤ a) (had : a + 1 ≤ d) :
    (wedgeData D hd hD a).R7 :=
  lfFreshR7 _ _ S _ _ (wedge_R1 D hd hD w hV) (wedge_R8 D hd hD w hV ha had)

end Data

end Kpz.LaxFamily

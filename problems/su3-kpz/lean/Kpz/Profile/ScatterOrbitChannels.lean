import Kpz.Profile.ScatterOrbitBlocks
import Kpz.Profile.ScatterProductPair

/-!
# Transporting a pencil splitting along an interval

For two different auxiliary spaces, block identities on their one-site
gates extend to the conjugated observable on every interval. The
entries of the finite transfer channel can then be compared by a
single auxiliary trace test.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Rows.Gate Kpz.Setting

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d r : ℕ} [NeZero d]

namespace Pencil

variable {P : Pencil (Fin d) (Matrix ι ι ℂ)} {Q : Pencil (Fin d) (Matrix κ κ ℂ)}
  {A : Matrix (ι × Fin d) (ι × Fin d) ℂ} {B : Matrix (κ × Fin d) (κ × Fin d) ℂ}

lemma Blocks.place (h : P.Blocks Q A B) (j : Fin r) :
    P.Blocks Q (thA j A) (thA j B) := by
  have hm (i k : Fin d) :
      P.Matches Q (flatten.symm A i k) (flatten.symm B i k) := h i k
  rw [← flatten.apply_symm_apply A, ← flatten.apply_symm_apply B]
  simp only [flatten_expansion, map_sum, map_mul, thA_aux, thA_site]
  exact Blocks.sum fun i => Blocks.sum fun k =>
    (Blocks.aux (hm i k)).mul (Blocks.site _)

lemma Blocks.interval (h : P.Blocks Q A B) (r : ℕ) :
    P.Blocks Q (UgOf (r := r) A) (UgOf B) := by
  unfold UgOf
  induction lI r with
  | nil => exact Blocks.one
  | cons j l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact (h.place j).mul ih

lemma Blocks.channel (h : P.Blocks Q A B) (Y : Matrix (Cfg d r) (Cfg d r) ℂ)
    (i j : Cfg d r) :
    P.Consistent Q
      (blkM ((UgOf A)ᴴ * siteHom ι (Cfg d r) Y * UgOf A) i j)
      (blkM ((UgOf B)ᴴ * siteHom κ (Cfg d r) Y * UgOf B) i j) :=
  ((((h.interval r).adjoint.mul (Blocks.site Y)).mul (h.interval r)) i j).forward

def atParameter (P : Pencil (Fin d) (Matrix ι ι ℂ)) (u c : ℂ) :=
  c • flatten (u^2 • (1 : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) +
    (u * Complex.I) • P.S - P.C)

lemma atParameter_product (X Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) (u c : ℂ) :
    (pencil X Y).atParameter u c = c • flatten (spectralFactor X u 0 * spectralFactor Y u 0) := by
  rw [spectral_product, zero_add]
  rfl

lemma matches_parameter (P : Pencil (Fin d) (Matrix ι ι ℂ))
    (Q : Pencil (Fin d) (Matrix κ κ ℂ)) (u c : ℂ) :
    P.Blocks Q (P.atParameter u c) (Q.atParameter u c) := by
  intro i j
  have h : P.Matches Q ((1 : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) i j)
      ((1 : Matrix (Fin d) (Fin d) (Matrix κ κ ℂ)) i j) := by
    rw [Matrix.one_apply, Matrix.one_apply]
    split
    · exact Matches.one
    exact Matches.zero
  rw [atParameter, atParameter, blkM_smul, blkM_smul, flatten_block, flatten_block]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
  exact (((h.smul _).add ((Matches.linear _ _).smul _)).sub (Matches.constant _ _)).smul _

end Pencil

lemma composite_site (G : Gate ι d) (H : Gate κ d) (r : ℕ) :
    eA2 κ (G.Ug (r := r)) * eB2 ι H.Ug = UgOf (eA1 κ d G.R * eB1 ι d H.R) := by
  have h (i j : Fin r) (hij : i ≠ j) :
      Commute (eA2 κ (G.Rg i)) (eB2 ι (H.Rg j)) :=
    commute_eA2_eB2 hij G.R H.R
  rw [Gate.Ug, Gate.Ug, map_list_prod, map_list_prod, List.map_map, List.map_map]
  simp only [Function.comp_def]
  rw [zip_words _ _ h (lI_nodup r), UgOf]
  simp only [Gate.Rg, map_mul, eA2_thA, eB2_thA]

lemma composite_channel (G : Gate ι d) (H : Gate κ d) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    H.TcU (G.TcU Y) = TcOf (eA1 κ d G.R * eB1 ι d H.R) Y := by
  rw [TcU_comp', composite_site]
  rfl

lemma row_eq_of_interval {A B : Hs d →L[ℂ] Hs d}
    (h : ∀ (p : ℤ) (r : ℕ) (x : Hs d), x ∈ HL (Set.Iic (p + r - 1)) →
      toMat p r (A x) = toMat p r (B x)) : A = B := by
  refine eq_of_local fun a r Y => ext_coef fun w => ?_
  let m := Kpz.Setting.bd w + a.natAbs + r + 1
  have hw : SuppIn (Iv (-(m:ℤ)) (2*m+1)) w := suppIn_bd w (by dsimp [m]; omega)
  have hx : emb a r Y ∈ HL (Set.Iic (-(m:ℤ) + ((2*m+1:ℕ):ℤ) - 1)) := by
    apply HL_mono _ (emb_mem_Iic a r Y)
    refine Set.Iic_subset_Iic.mpr ?_
    dsimp [m]
    omega
  rw [← wd_rst hw, ← cf_toMat, ← cf_toMat, h _ _ _ hx]

end Kpz.Profile.Scatter

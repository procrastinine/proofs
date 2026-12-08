import Kpz.Setting.OpenChain
import Kpz.Singlet.Main

/-!
# The open singlet-projector chains and the infinite chain

thm:singlet-bond is a statement about the infinite-chain variance
`V(t) = ‖∫_0^t τ_u(j_0) du‖²` of the charge transferred through one bond, with the current
`j_x = i[h_{x,x+1}, X_{x+1}]`. The elementary statement `Kpz.Singlet.SingletBondDiffusive`
(`Kpz/Singlet/Defs.lean`) works instead with the open chains of `2n` sites and their transfer
variance `Kpz.Singlet.transferVariance`, and takes `V(t)` to be the limit `n → ∞`. This file
shows that this limit is the infinite-chain `V(t)` (the qualitative form of
eq:singlet-LR).

* `loc_mul_loc_apply`, `singletBond_eq_sum`: the bond `h_{ij} = |s⟩⟨s|` of def:singlet as a sum of products of one-site matrix units.
* `padL_singletBond`: the two-site bond placed on the sites `o, o+1` of a frame is the bond
  `Kpz.Singlet.singletBond J o (o+1)` of the open chain.
* `sBond J`: the bond `|s⟩⟨s|` as a Hermitian bond of the general chain; `sBond_conserves`:
  it conserves every Hermitian `X` with `Xᵀ J = -J X`
  (sec:singlet, `[h_{x,x+1}, X_x+X_{x+1}] = 0`).
* `HZ_sBond`: the open-chain Hamiltonian of every frame of `L` sites is
  `Kpz.Singlet.hamiltonian J L`.
* `emb_leftCharge`: the left-half charge of the open chain on `[1-n, n]` is
  `Q_n = Σ_{1-n ≤ x ≤ 0} X_x`.
* `transferVariance_eq_norm`: `transferVariance J X n t = ‖Q_n - τ^{Λ_n}_t(Q_n)‖²`.
* `tendsto_transferVariance`: **`transferVariance J X n t → V(t) = ‖∫_0^t τ_u(j_0) du‖²`**.
* `Vt_bounds`: with `Kpz.Singlet.singletBondDiffusive`, the infinite-chain `V(t)` obeys the
  bounds of thm:singlet-bond, `c χ √|t| ≤ V(t) ≤ C χ √(1 + |t|)`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Matrix Finset Filter Topology Kpz.Lax

namespace Kpz.Singlet

open Kpz.CurrentBound Kpz.Rows Kpz.Setting


variable {d : ℕ} [NeZero d]

/-! ### The singlet bond in one-site matrix units -/

/-- Entries of `A_i B_j` for two different sites `i ≠ j`. -/
lemma loc_mul_loc_apply {L : ℕ} {i j : Fin L} (hij : i ≠ j) (A B : Matrix (Fin d) (Fin d) ℂ)
    (w w' : Cfg d L) :
    (loc i A * loc j B) w w' =
      if ∀ k, k ≠ i → k ≠ j → w k = w' k then A (w i) (w' i) * B (w j) (w' j) else 0 := by
  have e := Kpz.Singlet.siteOp_mul_apply i A (loc j B) w w'
  change (loc i A * loc j B) w w' = ∑ a, A (w i) a * siteOp j B (Function.update w i a) w' at e
  rw [e]
  simp_rw [Kpz.Singlet.siteOp_apply, Function.update_of_ne hij.symm]
  by_cases h : ∀ k, k ≠ i → k ≠ j → w k = w' k
  · rw [if_pos h, Finset.sum_eq_single (w' i)]
    · rw [if_pos]
      intro m hm
      by_cases hmi : m = i
      · subst hmi; simp
      · rw [Function.update_of_ne hmi]; exact h m hmi hm
    · intro a _ ha
      rw [if_neg, mul_zero]
      intro h'
      apply ha
      have := h' i hij
      simpa using this
    · intro hni; exact absurd (Finset.mem_univ _) hni
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg, mul_zero]
    intro h'
    apply h
    intro m hmi hmj
    have := h' m hmj
    rwa [Function.update_of_ne hmi] at this

/-- `h_{ij} = Σ_{a,b,c,e} (Jᴴ)_{ab} conj((Jᴴ)_{ce}) E^{ac}_i E^{be}_j` (def:singlet). -/
lemma singletBond_eq_sum {L : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) {i j : Fin L} (hij : i ≠ j) :
    (singletBond J i j : Matrix (Cfg d L) (Cfg d L) ℂ) =
      ∑ a, ∑ b, ∑ c, ∑ e, (Jᴴ a b * star (Jᴴ c e)) •
        (loc i (Matrix.single a c (1 : ℂ)) * loc j (Matrix.single b e 1)) := by
  ext w w'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, loc_mul_loc_apply hij]
  unfold singletBond
  by_cases h : ∀ k, k ≠ i → k ≠ j → w k = w' k
  · simp only [if_pos h, Matrix.single_apply]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp only [if_neg h, mul_zero, Finset.sum_const_zero]

/-- The singlet bond is Hermitian. -/
lemma singletBond_conjTranspose {L : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) (i j : Fin L) :
    (singletBond J i j : Matrix (Cfg d L) (Cfg d L) ℂ)ᴴ = singletBond J i j := by
  ext w w'
  simp only [conjTranspose_apply, singletBond]
  by_cases h : ∀ k, k ≠ i → k ≠ j → w k = w' k
  · rw [if_pos h, if_pos fun k hi hj => (h k hi hj).symm]
    simp only [star_mul', star_star, conjTranspose_apply]
    ring
  · rw [if_neg h, if_neg fun h' => h fun k hi hj => (h' k hi hj).symm, star_zero]

/-- The two-site singlet bond placed on the sites `o, o+1` of a frame of `L` sites is the bond
`h_{o,o+1}` of the open chain. -/
lemma padL_singletBond {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (J : Matrix (Fin d) (Fin d) ℂ) :
    padL d b L o 2 (singletBond J 0 1) =
      singletBond J (⟨o, by omega⟩ : Fin L) ⟨o + 1, by omega⟩ := by
  rw [singletBond_eq_sum J (i := (0 : Fin 2)) (j := 1) (by decide),
    singletBond_eq_sum J (i := (⟨o, by omega⟩ : Fin L)) (j := ⟨o + 1, by omega⟩)
      (by simp [Fin.ext_iff])]
  simp only [map_sum, map_smul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b' _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun e _ => ?_
  congr 1
  exact padL_tp2 hL b _ _

/-! ### The singlet bond as a bond of the general chain -/

/-- The bond `h = |s⟩⟨s|`, `s = Σ_{a,b} (Jᴴ)_{ab} |a b⟩`, of def:singlet as a
Hermitian bond of the general chain. -/
def sBond (J : Matrix (Fin d) (Fin d) ℂ) : Bond d :=
  Bond.ofHerm (singletBond J 0 1) (singletBond_conjTranspose J 0 1)

/-- Every Hermitian `X` with `Xᵀ J = -J X` is conserved by the singlet bond:
`[h_{x,x+1}, X_x + X_{x+1}] = 0` (sec:singlet). -/
theorem sBond_conserves (J X : Matrix (Fin d) (Fin d) ℂ) (hX : Xᴴ = X)
    (hXJ : Xᵀ * J = -(J * X)) : (sBond J).Conserves X := by
  have hXJ' : X * Jᴴ = -(Jᴴ * Xᵀ) := by
    have hXt : Xᵀᴴ = Xᵀ := by
      ext i j
      simp only [conjTranspose_apply, transpose_apply]
      conv_rhs => rw [← hX]
      rfl
    have h1 := congrArg conjTranspose hXJ
    rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul, hX, hXt] at h1
    rw [h1, neg_neg]
  have e1 := Kpz.Singlet.ketbra_mul_siteOp_left (L := 2) (i := 0) (j := 1) (by decide) X Jᴴ Jᴴ
  have e2 := Kpz.Singlet.ketbra_mul_siteOp_right (L := 2) (i := 0) (j := 1) (by decide) X Jᴴ Jᴴ
  have e3 := Kpz.Singlet.siteOp_left_mul_ketbra (L := 2) (i := 0) (j := 1) (by decide) X Jᴴ Jᴴ
  have e4 := Kpz.Singlet.siteOp_right_mul_ketbra (L := 2) (i := 0) (j := 1) (by decide) X Jᴴ Jᴴ
  rw [hX] at e1 e2
  show (singletBond J 0 1 : Kpz.Singlet.Op d 2) * (siteOp 0 X + siteOp 1 X)
    = (siteOp 0 X + siteOp 1 X) * singletBond J 0 1
  rw [Kpz.Singlet.singletBond_eq_ketbra, Matrix.mul_add, Matrix.add_mul, e1, e2, e3, e4, hXJ']
  ext w w'
  simp only [Matrix.add_apply, Kpz.Singlet.ketbra, Matrix.neg_apply, star_neg]
  split_ifs <;> ring

/-- The open-chain Hamiltonian of a frame of `L` sites is the Hamiltonian
`H = Σ_i h_{i,i+1}` of `Kpz/Singlet/Defs.lean`. -/
theorem HZ_sBond (J : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (L : ℕ) :
    (sBond J).HZ b L = hamiltonian J L := by
  unfold Bond.HZ hamiltonian
  rw [Ico_eq_image, Finset.sum_image (fun x _ y _ h => by
    apply Fin.ext; have : (x : ℤ) = y := by linarith
    exact_mod_cast this)]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Bond.bondF
  have hx := x.isLt
  by_cases h : x.val + 1 < L
  · rw [dif_pos (by constructor <;> omega), dif_pos h,
      show (b + ((x : ℕ) : ℤ) - b).toNat = (x : ℕ) by omega]
    exact padL_singletBond (by omega) b J
  · rw [dif_neg (by omega), dif_neg h]

/-! ### The transferred charge -/

/-- The charge `Q_L = Σ_{i<n} X_i` of the left half of the open chain on the frame `[b, b+2n)` is
`Σ_{b ≤ x < b+n} X_x`. -/
theorem emb_leftCharge (X : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (n : ℕ) :
    Setting.emb b (2 * n) (leftCharge X n) = qL X b n := by
  unfold leftCharge qL
  rw [Setting.emb_sum]
  have h : ∀ i : Fin (2 * n), Setting.emb b (2 * n) (if (i : ℕ) < n then siteOp i X else 0)
      = if (i : ℕ) < n then qv X (b + ((i : ℕ) : ℤ)) else 0 := by
    intro i
    split_ifs
    · exact emb_loc b i X
    · exact Rows.emb_zero _ _
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then qv X (b + (i : ℤ)) else 0) (2 * n),
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **The transfer variance of the open chain of `2n` sites is `‖Q_n - τ^{Λ_n}_t(Q_n)‖²`**, for
the frame `Λ_n = [1-n, n]` whose middle bond is `{0, 1}` and `Q_n = Σ_{1-n ≤ x ≤ 0} X_x`
(open chains, sec:singlet). -/
theorem transferVariance_eq_norm (J X : Matrix (Fin d) (Fin d) ℂ) (hX : Xᴴ = X) (n : ℕ)
    (t : ℝ) :
    transferVariance J X n t = ‖qL X (1 - (n : ℤ)) n
      - (sBond J).UΛ (1 - (n : ℤ)) (2 * n) t (qL X (1 - (n : ℤ)) n)‖ ^ 2 := by
  unfold transferVariance
  rw [Kpz.Singlet.evolve_eq_evo, ← HZ_sBond J (1 - (n : ℤ)) (2 * n)]
  have hQ : (leftCharge X n)ᴴ = leftCharge X n := by
    unfold leftCharge
    rw [conjTranspose_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [Kpz.Singlet.siteOp_conjTranspose, hX]
    · exact conjTranspose_zero
  have hH := (sBond J).HZ_conjTranspose (1 - (n : ℤ)) (2 * n)
  have hY : (leftCharge X n - Kpz.Singlet.evo ((sBond J).HZ (1 - (n : ℤ)) (2 * n)) t
      (leftCharge X n))ᴴ = leftCharge X n - Kpz.Singlet.evo ((sBond J).HZ (1 - (n : ℤ)) (2 * n))
        t (leftCharge X n) := by
    rw [conjTranspose_sub, Kpz.Singlet.evo_conjTranspose hH, hQ]
  rw [← emb_leftCharge X (1 - (n : ℤ)) n, ← (sBond J).emb_evo, ← Setting.emb_sub, norm_emb, nrmA,
    Real.sq_sqrt (div_nonneg (by rw [← hn_sq]; positivity) (by positivity)), hY]

/-- **The transfer variance of the open singlet-projector chains converges to the infinite-chain
`V(t) = ‖∫_0^t τ_u(j_0) du‖²`** of thm:singlet-bond (qualitative form of
eq:singlet-LR), for every Hermitian `X` with `Xᵀ J = -J X`. -/
theorem tendsto_transferVariance (J X : Matrix (Fin d) (Fin d) ℂ) (hX : Xᴴ = X)
    (hXJ : Xᵀ * J = -(J * X)) (t : ℝ) :
    Tendsto (fun n : ℕ => transferVariance J X n t) atTop (𝓝 ((sBond J).Vt X t)) := by
  simp_rw [transferVariance_eq_norm J X hX]
  exact (sBond J).tendsto_transfer (sBond_conserves J X hX hXJ) t

/-- **thm:singlet-bond for the infinite chain**: for `d ≥ 3` there are constants
`0 < c`, `0 < C`, `0 < t₀` depending only on `d` such that for every unitary `J` and every
Hermitian `X` with `Xᵀ J = -J X`, the infinite-chain variance
`V(t) = ‖∫_0^t τ_u(j_0) du‖²` satisfies `V(t) ≤ C χ √(1+|t|)`, and `c χ √|t| ≤ V(t)` for
`|t| ≥ t₀`. -/
theorem Vt_bounds (hd : 3 ≤ d) : ∃ c C t₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < t₀ ∧
    ∀ J X : Matrix (Fin d) (Fin d) ℂ, J ∈ unitaryGroup (Fin d) ℂ → Xᴴ = X →
      Xᵀ * J = -(J * X) → ∀ t : ℝ,
        (sBond J).Vt X t ≤ C * susceptibility X * Real.sqrt (1 + |t|) ∧
        (t₀ ≤ |t| → c * susceptibility X * Real.sqrt |t| ≤ (sBond J).Vt X t) := by
  obtain ⟨c, C, A, t₀, hc, hC, hA, ht₀, h⟩ := Kpz.Singlet.singletBondDiffusive d hd
  refine ⟨c, C, t₀, hc, hC, ht₀, fun J X hJ hX hXJ t => ?_⟩
  obtain ⟨-, V, hV, hVb⟩ := h J X hJ hX hXJ
  have e : V t = (sBond J).Vt X t :=
    tendsto_nhds_unique (hV t) (tendsto_transferVariance J X hX hXJ t)
  rw [← e]
  exact hVb t

end Kpz.Singlet

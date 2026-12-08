import Kpz.Singlet.Gauss.LRCore
import Kpz.TraceState.BlockCLT

/-! lem:factorize: twists far apart factorize under the trace state, and translated twists have
the same trace.

For a Hermitian `H` and a matrix `B` the cocycle `e^{is(H+B)} e^{-isH}` (`coc H B s`) solves
`W' = i W τ^H_s(B)`, `W(0) = 1`, with `τ^H_s(B) = e^{isH} B e^{-isH}` (`hasDerivAt_coc`). On the open
chain of `L` sites let `Δ` act on the sites `p, …, q` (`IsLoc (sites p q) Δ`) and let
`H_𝔯 = win (p-1) q (𝔯-1)` be the bonds acting on the `𝔯`-neighbourhood `p - 𝔯, …, q + 𝔯`. The
Lieb–Robinson bound with the core as a prefactor (`lr_window_core`) gives
`‖τ^N_s(Δ) - τ^{H_𝔯}_s(Δ)‖ ≤ (q + 1 - p) ‖Δ‖ e^{16d|s|} 4^{-𝔯}` (`norm_evo_tlH_sub_win_le`), and
lem:chf (iv) turns this into a bound on the difference of the cocycles of `H_N` and `H_𝔯`
(`norm_coc_tlH_sub_win_le`). The window cocycle acts on the `𝔯`-neighbourhood; for two twists with
disjoint `𝔯`-neighbourhoods the window cocycles commute, their product is the window cocycle of
the sum, and the trace of the product is the product of the traces. This is `factorize`:

  `|τ(W) - τ(W₁) τ(W₂)| ≤ 2|t| (|X₁| ‖Δ₁‖₂ + |X₂| ‖Δ₂‖₂) e^{16d|t|} 4^{-𝔯}`,

with the normalized Hilbert–Schmidt norm `‖·‖₂ = n2`, which is at most the operator norm
(`Kpz.TraceState.n2_le_opN`). The manuscript's constants `C_LR`, `v_LR`, `e^{-𝔯}` are `1`, `16d`,
`4^{-𝔯}` here.

For the translation part the sites are relabelled by a permutation `π` that shifts the
`𝔯`-neighbourhood of the second twist onto that of the first (`relabel`); relabelling is a
`*`-algebra automorphism commuting with the exponential and preserving `τ` and the
Hilbert–Schmidt norm, it maps the window Hamiltonian to the window Hamiltonian (`relabel_win`), so
the two window cocycles have the same trace (`translate`). -/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.Frobenius

namespace Kpz.Singlet

open Kpz.TraceState (IsLoc tau n2 n2_eq norm_tau_le n2_unitary tau_mul_of_disjoint expI_add_matrix
  expI_unitary_left norm_sub_le_of_cocycle isLoc_zero tau_sub)

/-! ### Cocycles -/

section Cocycle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cocycle `e^{is(H+B)} e^{-isH}`. -/
def coc (H B : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ := expI (H + B) s * expI H (-s)

@[simp] theorem coc_zero (H B : Matrix ι ι ℂ) : coc H B 0 = 1 := by simp [coc]

/-- The cocycle solves `W' = i W τ^H_s(B)`. -/
theorem hasDerivAt_coc (H B : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (coc H B) (Complex.I • (coc H B s * evo H s B)) s := by
  have h := (hasDerivAt_expI (H + B) s).mul (hasDerivAt_expI_neg H s)
  refine h.congr_deriv ?_
  have e : coc H B s * evo H s B = expI (H + B) s * B * expI H (-s) := by
    unfold coc evo
    calc expI (H + B) s * expI H (-s) * (expI H s * B * expI H (-s))
        = expI (H + B) s * (expI H (-s) * expI H s) * B * expI H (-s) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [expI_neg_mul, Matrix.mul_one]
  rw [e]
  simp only [smul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]
  abel

theorem continuous_evo (H A : Matrix ι ι ℂ) : Continuous fun s => evo H s A :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_evo H A s).continuousAt

theorem coc_unitary {H B : Matrix ι ι ℂ} (hH : Hᴴ = H) (hB : Bᴴ = B) (s : ℝ) :
    (coc H B s)ᴴ * coc H B s = 1 := by
  have hHB : (H + B)ᴴ = H + B := by rw [conjTranspose_add, hH, hB]
  unfold coc
  rw [conjTranspose_mul]
  calc (expI H (-s))ᴴ * (expI (H + B) s)ᴴ * (expI (H + B) s * expI H (-s))
      = (expI H (-s))ᴴ * ((expI (H + B) s)ᴴ * expI (H + B) s) * expI H (-s) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [expI_unitary_left hHB, Matrix.mul_one, expI_unitary_left hH]

/-- **lem:chf (iv)** for two cocycles:
`‖coc H B t - coc H' B' t‖ ≤ |∫₀ᵗ ‖τ^H_s(B) - τ^{H'}_s(B')‖ ds|`. -/
theorem norm_coc_sub_le {H B H' B' : Matrix ι ι ℂ} (hH : Hᴴ = H) (hB : Bᴴ = B) (hH' : H'ᴴ = H')
    (hB' : B'ᴴ = B') (t : ℝ) :
    ‖coc H B t - coc H' B' t‖ ≤ |∫ s in (0 : ℝ)..t, ‖evo H s B - evo H' s B'‖| :=
  norm_sub_le_of_cocycle (fun s => by rw [evo_conjTranspose hH, hB])
    (fun s => by rw [evo_conjTranspose hH', hB']) (continuous_evo H B) (continuous_evo H' B')
    (hasDerivAt_coc H B) (hasDerivAt_coc H' B') (coc_zero H B) (coc_zero H' B') t

end Cocycle

theorem abs_integral_le_mul_exp {f : ℝ → ℝ} {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hf : ∀ s, |f s| ≤ K * Real.exp (c * |s|)) (t : ℝ) :
    |∫ s in (0 : ℝ)..t, f s| ≤ |t| * (K * Real.exp (c * |t|)) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (C := K * Real.exp (c * |t|)) (f := f) (fun s hs => by
      rw [Real.norm_eq_abs]
      refine (hf s).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc)) hK)
      rcases Set.mem_uIoc.1 hs with h | h
      · rw [abs_of_pos h.1, abs_of_pos (h.1.trans_le h.2)]; exact h.2
      · rw [abs_of_nonpos h.2, abs_of_neg (h.1.trans_le h.2)]; linarith [h.1])
  rw [Real.norm_eq_abs, sub_zero] at h
  linarith [h]

/-! ### Locality on the open chain -/

variable {d L : ℕ}

/-- The sites `p, …, q`. -/
def sites (p q : ℕ) : Finset (Fin L) := univ.filter fun k => p ≤ k.val ∧ k.val ≤ q

theorem mem_sites {p q : ℕ} {k : Fin L} : k ∈ sites p q ↔ p ≤ k.val ∧ k.val ≤ q := by
  simp [sites]

theorem isLoc_tl {S : Finset (Fin L)} {i j : Fin L} (hi : i ∈ S) (hj : j ∈ S) :
    IsLoc S (tl i j : Op d L) := by
  refine ⟨fun w w' ⟨k, hk, hne⟩ => ?_, fun w w' u u' hwu hwu' hww' huu' => ?_⟩
  · rw [tl_apply]
    refine ite_eq_right fun h => ?_
    exact hne (h.2.2 k (fun e => hk (e ▸ hi)) (fun e => hk (e ▸ hj)))
  · rw [tl_apply, tl_apply]
    refine if_congr ?_ rfl rfl
    rw [hwu i hi, hwu j hj, hwu' i hi, hwu' j hj]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k =>
      imp_congr_right fun _ => imp_congr_right fun _ => ?_
    by_cases hk : k ∈ S
    · rw [hwu k hk, hwu' k hk]
    · exact iff_of_true (hww' k hk) (huu' k hk)

theorem isLoc_bond (l : ℕ) : IsLoc (sites l (l + 1)) (bond l : Op d L) := by
  unfold bond
  split_ifs with h
  · exact isLoc_tl (mem_sites.2 ⟨le_refl _, by simp⟩) (mem_sites.2 ⟨by simp, le_refl _⟩)
  · exact isLoc_zero _

theorem commute_bond_of_isLoc {p q : ℕ} {A : Op d L} (hA : IsLoc (sites p q) A) {l : ℕ}
    (hl : l + 1 < p ∨ q < l) : Commute (bond l : Op d L) A :=
  (isLoc_bond l).commute hA (by
    rw [Finset.disjoint_left]
    intro k hk hk'
    rw [mem_sites] at hk hk'
    omega)

/-- The bonds within distance `r` of the bonds `a, …, b` act on the sites `a - r, …, b + r + 1`. -/
theorem isLoc_win (a b r : ℕ) : IsLoc (sites (a - r) (b + r + 1)) (win a b r : Op d L) := by
  unfold win
  refine IsLoc.sum _ fun l _ => ?_
  split_ifs with h
  · exact (isLoc_bond l).mono fun k hk => by rw [mem_sites] at hk ⊢; omega
  · exact isLoc_zero _

/-- **Lieb–Robinson bound in sites**: for `Δ` acting on the sites `p, …, q` and the bonds `H_𝔯`
acting on the `𝔯`-neighbourhood `p - 𝔯, …, q + 𝔯`,
`‖τ^N_s(Δ) - τ^{H_𝔯}_s(Δ)‖ ≤ (q + 1 - p) ‖Δ‖ e^{16d|s|} 4^{-𝔯}`. -/
theorem norm_evo_tlH_sub_win_le (hd : 0 < d) {p q 𝔯 : ℕ} (hpq : p ≤ q) (h𝔯 : 1 ≤ 𝔯)
    {A : Op d L} (hA : IsLoc (sites p q) A) (s : ℝ) :
    ‖evo (tlH d L) s A - evo (win (p - 1) q (𝔯 - 1)) s A‖ ≤
      (q + 1 - p : ℝ) * ‖A‖ * Real.exp (16 * d * |s|) / 4 ^ 𝔯 := by
  have hR : (win (p - 1) q (L + p + 𝔯) : Op d L) = tlH d L := win_eq_tlH (by omega) (by omega)
  rw [← hR]
  have key := lr_window_core hd (show p - 1 ≤ q by omega) (A := A)
    (fun l hl => commute_bond_of_isLoc hA (by omega)) (show 𝔯 - 1 ≤ L + p + 𝔯 by omega) s
  rw [show 𝔯 - 1 + 1 = 𝔯 by omega] at key
  refine key.trans ?_
  have h1 : ((q : ℝ) + 1 - ((p - 1 : ℕ) : ℝ)) / 2 ≤ q + 1 - p := by
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp
      have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      simp only [Nat.zero_sub, Nat.cast_zero, sub_zero]
      linarith
    · rw [Nat.cast_sub hp]
      have : (p : ℝ) ≤ q := by exact_mod_cast hpq
      push_cast
      linarith
  have h2 : 0 ≤ ‖A‖ * Real.exp (16 * d * |s|) / 4 ^ 𝔯 := by positivity
  calc _ = ((q : ℝ) + 1 - ((p - 1 : ℕ) : ℝ)) / 2 * (‖A‖ * Real.exp (16 * d * |s|) / 4 ^ 𝔯) := by
        ring
    _ ≤ (q + 1 - p : ℝ) * (‖A‖ * Real.exp (16 * d * |s|) / 4 ^ 𝔯) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by ring

/-- The window cocycle approximates the cocycle of the chain:
`‖coc H_N Δ t - coc H_𝔯 Δ t‖ ≤ |t| (q + 1 - p) ‖Δ‖ e^{16d|t|} 4^{-𝔯}`. -/
theorem norm_coc_tlH_sub_win_le (hd : 0 < d) {p q 𝔯 : ℕ} (hpq : p ≤ q) (h𝔯 : 1 ≤ 𝔯)
    {A : Op d L} (hAh : Aᴴ = A) (hA : IsLoc (sites p q) A) (t : ℝ) :
    ‖coc (tlH d L) A t - coc (win (p - 1) q (𝔯 - 1)) A t‖ ≤
      |t| * ((q + 1 - p : ℝ) * ‖A‖ * Real.exp (16 * d * |t|) / 4 ^ 𝔯) := by
  refine (norm_coc_sub_le tlH_conjTranspose hAh (win_conjTranspose _ _ _) hAh t).trans ?_
  have hq : (0 : ℝ) ≤ q + 1 - p := by
    have : (p : ℝ) ≤ q := by exact_mod_cast hpq
    linarith
  have key := abs_integral_le_mul_exp (K := (q + 1 - p : ℝ) * ‖A‖ / 4 ^ 𝔯) (c := 16 * d)
    (by positivity) (by positivity) (f := fun s => ‖evo (tlH d L) s A - evo (win (p - 1) q (𝔯 - 1)) s A‖)
    (fun s => by
      rw [abs_of_nonneg (norm_nonneg _)]
      refine (norm_evo_tlH_sub_win_le hd hpq h𝔯 hA s).trans (le_of_eq ?_)
      ring) t
  refine key.trans (le_of_eq ?_)
  ring

/-! ### Factorization -/

/-- **lem:factorize**, first part. Let `Δ₁, Δ₂` be Hermitian, acting on the sites `p₁, …, q₁` and
`p₂, …, q₂` whose `𝔯`-neighbourhoods are disjoint (`q₁ + 𝔯 < p₂ - 𝔯`), and let
`W(t) = e^{it(H_N + Δ₁ + Δ₂)} e^{-itH_N}`, `W_i(t) = e^{it(H_N + Δ_i)} e^{-itH_N}`. Then
`|τ(W(t)) - τ(W₁(t)) τ(W₂(t))| ≤ 2|t| (|X₁| ‖Δ₁‖₂ + |X₂| ‖Δ₂‖₂) e^{16d|t|} 4^{-𝔯}`. -/
theorem factorize (hd : 0 < d) {p₁ q₁ p₂ q₂ 𝔯 : ℕ} (h₁ : p₁ ≤ q₁) (h₂ : p₂ ≤ q₂) (h𝔯 : 1 ≤ 𝔯)
    (hsep : q₁ + 2 * 𝔯 < p₂) {Δ₁ Δ₂ : Op d L} (hΔ₁ : Δ₁ᴴ = Δ₁) (hΔ₂ : Δ₂ᴴ = Δ₂)
    (hl₁ : IsLoc (sites p₁ q₁) Δ₁) (hl₂ : IsLoc (sites p₂ q₂) Δ₂) (t : ℝ) :
    ‖tau (expI (tlH d L + Δ₁ + Δ₂) t * expI (tlH d L) (-t)) -
        tau (expI (tlH d L + Δ₁) t * expI (tlH d L) (-t)) *
          tau (expI (tlH d L + Δ₂) t * expI (tlH d L) (-t))‖ ≤
      2 * |t| * ((q₁ + 1 - p₁ : ℝ) * n2 Δ₁ + (q₂ + 1 - p₂ : ℝ) * n2 Δ₂) *
        Real.exp (16 * d * |t|) / 4 ^ 𝔯 := by
  set H := tlH d L with hH
  set G₁ : Op d L := win (p₁ - 1) q₁ (𝔯 - 1) with hG₁def
  set G₂ : Op d L := win (p₂ - 1) q₂ (𝔯 - 1) with hG₂def
  set S₁ : Finset (Fin L) := sites (p₁ - 𝔯) (q₁ + 𝔯) with hS₁
  set S₂ : Finset (Fin L) := sites (p₂ - 𝔯) (q₂ + 𝔯) with hS₂
  have hS : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    rw [hS₁, mem_sites] at hk
    rw [hS₂, mem_sites] at hk'
    omega
  have hG₁ : IsLoc S₁ G₁ :=
    (isLoc_win (p₁ - 1) q₁ (𝔯 - 1)).mono fun k hk => by rw [mem_sites] at hk ⊢; omega
  have hG₂ : IsLoc S₂ G₂ :=
    (isLoc_win (p₂ - 1) q₂ (𝔯 - 1)).mono fun k hk => by rw [mem_sites] at hk ⊢; omega
  have hD₁ : IsLoc S₁ Δ₁ := hl₁.mono fun k hk => by rw [mem_sites] at hk ⊢; omega
  have hD₂ : IsLoc S₂ Δ₂ := hl₂.mono fun k hk => by rw [mem_sites] at hk ⊢; omega
  have hc : ∀ {X Y : Op d L}, IsLoc S₁ X → IsLoc S₂ Y → Commute X Y :=
    fun hX hY => hX.commute hY hS
  have hHh : Hᴴ = H := tlH_conjTranspose
  have hG₁h : G₁ᴴ = G₁ := win_conjTranspose _ _ _
  have hG₂h : G₂ᴴ = G₂ := win_conjTranspose _ _ _
  have hΔh : (Δ₁ + Δ₂)ᴴ = Δ₁ + Δ₂ := by rw [conjTranspose_add, hΔ₁, hΔ₂]
  have hGh : (G₁ + G₂)ᴴ = G₁ + G₂ := by rw [conjTranspose_add, hG₁h, hG₂h]
  -- the window cocycles
  set V₁ := coc G₁ Δ₁ t with hV₁def
  set V₂ := coc G₂ Δ₂ t with hV₂def
  have hV₁ : IsLoc S₁ V₁ := ((hG₁.add hD₁).expI t).mul (hG₁.expI (-t))
  have hV₂ : IsLoc S₂ V₂ := ((hG₂.add hD₂).expI t).mul (hG₂.expI (-t))
  have hV : coc (G₁ + G₂) (Δ₁ + Δ₂) t = V₁ * V₂ := by
    have e1 : G₁ + G₂ + (Δ₁ + Δ₂) = (G₁ + Δ₁) + (G₂ + Δ₂) := by abel
    have e2 : Commute (expI G₁ (-t)) (expI (G₂ + Δ₂) t) :=
      hc (hG₁.expI _) ((hG₂.add hD₂).expI _)
    unfold coc
    rw [e1, expI_add_matrix (hc (hG₁.add hD₁) (hG₂.add hD₂)), neg_eq_neg_one_mul,
      expI_add_matrix (hc hG₁ hG₂)]
    rw [hV₁def, hV₂def]
    unfold coc
    rw [← neg_eq_neg_one_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (expI G₁ (-t)) (expI (G₂ + Δ₂) t), e2.eq, Matrix.mul_assoc]
  have hevo : ∀ s, evo (G₁ + G₂) s (Δ₁ + Δ₂) = evo G₁ s Δ₁ + evo G₂ s Δ₂ := by
    intro s
    rw [evo_add]
    have e1 : evo (G₁ + G₂) s Δ₁ = evo G₁ s Δ₁ :=
      evo_add_of_commute (hc hG₁ hG₂).symm (hc hD₁ hG₂).symm s
    have e2 : evo (G₁ + G₂) s Δ₂ = evo G₂ s Δ₂ := by
      rw [add_comm G₁ G₂]
      exact evo_add_of_commute (hc hG₁ hG₂) (hc hG₁ hD₂) s
    rw [e1, e2]
  -- the three comparisons, in Hilbert--Schmidt norm
  set E := Real.exp (16 * d * |t|) with hE
  set a₁ := (q₁ + 1 - p₁ : ℝ) * ‖Δ₁‖ with ha₁
  set a₂ := (q₂ + 1 - p₂ : ℝ) * ‖Δ₂‖ with ha₂
  have hq₁ : (0 : ℝ) ≤ q₁ + 1 - p₁ := by
    have : (p₁ : ℝ) ≤ q₁ := by exact_mod_cast h₁
    linarith
  have hq₂ : (0 : ℝ) ≤ q₂ + 1 - p₂ := by
    have : (p₂ : ℝ) ≤ q₂ := by exact_mod_cast h₂
    linarith
  have hW1 : ‖coc H Δ₁ t - V₁‖ ≤ |t| * (a₁ * E / 4 ^ 𝔯) :=
    norm_coc_tlH_sub_win_le hd h₁ h𝔯 hΔ₁ hl₁ t
  have hW2 : ‖coc H Δ₂ t - V₂‖ ≤ |t| * (a₂ * E / 4 ^ 𝔯) :=
    norm_coc_tlH_sub_win_le hd h₂ h𝔯 hΔ₂ hl₂ t
  have hWV : ‖coc H (Δ₁ + Δ₂) t - V₁ * V₂‖ ≤ |t| * ((a₁ + a₂) * E / 4 ^ 𝔯) := by
    rw [← hV]
    refine (norm_coc_sub_le hHh hΔh hGh hΔh t).trans ?_
    have key := abs_integral_le_mul_exp (K := (a₁ + a₂) / 4 ^ 𝔯) (c := 16 * d)
      (by positivity) (by positivity)
      (f := fun s => ‖evo H s (Δ₁ + Δ₂) - evo (G₁ + G₂) s (Δ₁ + Δ₂)‖) (fun s => by
        rw [abs_of_nonneg (norm_nonneg _), hevo, evo_add]
        have e : evo H s Δ₁ + evo H s Δ₂ - (evo G₁ s Δ₁ + evo G₂ s Δ₂) =
            (evo H s Δ₁ - evo G₁ s Δ₁) + (evo H s Δ₂ - evo G₂ s Δ₂) := by abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        have b1 := norm_evo_tlH_sub_win_le hd h₁ h𝔯 hl₁ s
        have b2 := norm_evo_tlH_sub_win_le hd h₂ h𝔯 hl₂ s
        calc _ ≤ (q₁ + 1 - p₁ : ℝ) * ‖Δ₁‖ * Real.exp (16 * d * |s|) / 4 ^ 𝔯 +
              (q₂ + 1 - p₂ : ℝ) * ‖Δ₂‖ * Real.exp (16 * d * |s|) / 4 ^ 𝔯 := add_le_add b1 b2
          _ = _ := by rw [ha₁, ha₂]; ring) t
    refine key.trans (le_of_eq ?_)
    ring
  -- traces
  have hτV : tau (V₁ * V₂) = tau V₁ * tau V₂ := tau_mul_of_disjoint hV₁ hV₂ hS
  have hu1 : ‖tau V₁‖ ≤ 1 :=
    (norm_tau_le hd _).trans (le_of_eq (n2_unitary hd (coc_unitary hG₁h hΔ₁ t)))
  have hu2 : ‖tau (coc H Δ₂ t)‖ ≤ 1 :=
    (norm_tau_le hd _).trans (le_of_eq (n2_unitary hd (coc_unitary hHh hΔ₂ t)))
  have hsq : 0 < √((d : ℝ) ^ L) := Real.sqrt_pos.2 (by positivity)
  have hn : ∀ X : Op d L, ‖tau X‖ ≤ ‖X‖ / √((d : ℝ) ^ L) := fun X =>
    (norm_tau_le hd X).trans (le_of_eq (n2_eq X))
  have e : tau (coc H (Δ₁ + Δ₂) t) - tau (coc H Δ₁ t) * tau (coc H Δ₂ t) =
      tau (coc H (Δ₁ + Δ₂) t - V₁ * V₂) + tau V₁ * tau (V₂ - coc H Δ₂ t) +
        tau (V₁ - coc H Δ₁ t) * tau (coc H Δ₂ t) := by
    rw [tau_sub, tau_sub, tau_sub, hτV]; ring
  have hlhs : tau (expI (tlH d L + Δ₁ + Δ₂) t * expI (tlH d L) (-t)) -
      tau (expI (tlH d L + Δ₁) t * expI (tlH d L) (-t)) *
        tau (expI (tlH d L + Δ₂) t * expI (tlH d L) (-t)) =
      tau (coc H (Δ₁ + Δ₂) t) - tau (coc H Δ₁ t) * tau (coc H Δ₂ t) := by
    simp only [coc, hH, add_assoc]
  rw [hlhs, e]
  have t1 := hn (coc H (Δ₁ + Δ₂) t - V₁ * V₂)
  have t2 : ‖tau V₁ * tau (V₂ - coc H Δ₂ t)‖ ≤ ‖V₂ - coc H Δ₂ t‖ / √((d : ℝ) ^ L) := by
    rw [norm_mul]
    calc _ ≤ 1 * ‖tau (V₂ - coc H Δ₂ t)‖ :=
          mul_le_mul_of_nonneg_right hu1 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hn _
  have t3 : ‖tau (V₁ - coc H Δ₁ t) * tau (coc H Δ₂ t)‖ ≤ ‖V₁ - coc H Δ₁ t‖ / √((d : ℝ) ^ L) := by
    rw [norm_mul]
    calc _ ≤ ‖tau (V₁ - coc H Δ₁ t)‖ * 1 :=
          mul_le_mul_of_nonneg_left hu2 (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hn _
  rw [norm_sub_rev] at hW1 hW2
  have hsum := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)
  refine hsum.trans ?_
  rw [n2_eq, n2_eq]
  have hb : ‖coc H (Δ₁ + Δ₂) t - V₁ * V₂‖ + ‖V₂ - coc H Δ₂ t‖ + ‖V₁ - coc H Δ₁ t‖ ≤
      2 * |t| * (a₁ + a₂) * E / 4 ^ 𝔯 := by
    have := add_le_add (add_le_add hWV hW2) hW1
    refine this.trans (le_of_eq ?_)
    ring
  calc ‖coc H (Δ₁ + Δ₂) t - V₁ * V₂‖ / √((d : ℝ) ^ L) + ‖V₂ - coc H Δ₂ t‖ / √((d : ℝ) ^ L) +
        ‖V₁ - coc H Δ₁ t‖ / √((d : ℝ) ^ L)
      = (‖coc H (Δ₁ + Δ₂) t - V₁ * V₂‖ + ‖V₂ - coc H Δ₂ t‖ + ‖V₁ - coc H Δ₁ t‖) /
          √((d : ℝ) ^ L) := by ring
    _ ≤ 2 * |t| * (a₁ + a₂) * E / 4 ^ 𝔯 / √((d : ℝ) ^ L) :=
        div_le_div_of_nonneg_right hb hsq.le
    _ = _ := by rw [ha₁, ha₂, hE]; field_simp

/-! ### Translation -/

/-- The relabelling `w ↦ w ∘ π` of the words. -/
def cfgPerm (π : Equiv.Perm (Fin L)) : Equiv.Perm (Config d L) where
  toFun w := w ∘ π
  invFun w := w ∘ π.symm
  left_inv w := by funext k; simp
  right_inv w := by funext k; simp

/-- The sites relabelled by `π`: `(relabel π A) w w' = A (w ∘ π) (w' ∘ π)`. -/
def relabel (π : Equiv.Perm (Fin L)) : Op d L ≃ₐ[ℂ] Op d L :=
  Matrix.reindexAlgEquiv ℂ ℂ (cfgPerm π).symm

theorem relabel_apply (π : Equiv.Perm (Fin L)) (A : Op d L) (w w' : Config d L) :
    relabel π A w w' = A (w ∘ π) (w' ∘ π) := rfl

theorem relabel_expI (π : Equiv.Perm (Fin L)) (H : Op d L) (t : ℝ) :
    relabel π (expI H t) = expI (relabel π H) t := by
  unfold expI
  refine (NormedSpace.map_exp (relabel π) (by
    change Continuous fun M : Op d L => M.submatrix (cfgPerm π) (cfgPerm π)
    exact continuous_id.matrix_submatrix _ _) (t • (Complex.I • H))).trans ?_
  congr 1

theorem relabel_coc (π : Equiv.Perm (Fin L)) (H B : Op d L) (t : ℝ) :
    relabel π (coc H B t) = coc (relabel π H) (relabel π B) t := by
  unfold coc
  rw [map_mul, relabel_expI, relabel_expI, map_add]

theorem tau_relabel (π : Equiv.Perm (Fin L)) (A : Op d L) : tau (relabel π A) = tau A := by
  unfold tau
  congr 1
  exact Equiv.sum_comp (cfgPerm π) (fun w => A w w)

theorem norm_relabel (π : Equiv.Perm (Fin L)) (A : Op d L) : ‖relabel π A‖ = ‖A‖ := by
  have h : ∑ w, ∑ w', ‖A (cfgPerm π w) (cfgPerm π w')‖ ^ (2 : ℝ) =
      ∑ w, ∑ w', ‖A w w'‖ ^ (2 : ℝ) := by
    rw [← Equiv.sum_comp (cfgPerm π) (fun w => ∑ w', ‖A w w'‖ ^ (2 : ℝ))]
    exact Finset.sum_congr rfl fun w _ =>
      Equiv.sum_comp (cfgPerm π) (fun w' => ‖A (cfgPerm π w) w'‖ ^ (2 : ℝ))
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  exact congrArg (· ^ (1 / 2 : ℝ)) h

theorem n2_relabel (π : Equiv.Perm (Fin L)) (A : Op d L) : n2 (relabel π A) = n2 A := by
  rw [n2_eq, n2_eq, norm_relabel]

theorem relabel_tl (π : Equiv.Perm (Fin L)) (i j : Fin L) :
    relabel π (tl i j : Op d L) = tl (π i) (π j) := by
  ext w w'
  rw [relabel_apply, tl_apply, tl_apply]
  refine if_congr (and_congr Iff.rfl (and_congr Iff.rfl ?_)) rfl rfl
  constructor
  · intro h k hki hkj
    have := h (π.symm k) (fun e => hki (by rw [← e]; simp)) (fun e => hkj (by rw [← e]; simp))
    simpa using this
  · intro h k hki hkj
    exact h (π k) (fun e => hki (π.injective e)) (fun e => hkj (π.injective e))

theorem relabel_bond {π : Equiv.Perm (Fin L)} {l s : ℕ} (hl : l + 1 < L) (_hs : s ≤ l)
    (h0 : ((π ⟨l, by omega⟩ : Fin L) : ℕ) = l - s) (h1 : ((π ⟨l + 1, hl⟩ : Fin L) : ℕ) = l - s + 1) :
    relabel π (bond l : Op d L) = bond (l - s) := by
  rw [bond_of_lt hl, bond_of_lt (show l - s + 1 < L by omega), relabel_tl]
  congr 1 <;> ext <;> simp [h0, h1]

/-- Relabelling by a shift maps the window Hamiltonian to the window Hamiltonian. -/
theorem relabel_win {π : Equiv.Perm (Fin L)} {a b r s : ℕ} (hra : r ≤ a) (hb : b + s + r + 1 < L)
    (hπ : ∀ k : Fin L, a - r + s ≤ k.val → k.val ≤ b + r + 1 + s → (π k).val + s = k.val) :
    relabel π (win (a + s) (b + s) r : Op d L) = win a b r := by
  unfold win
  rw [map_sum]
  simp only [apply_ite (relabel π), map_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun l => l - s) (fun l => l + s) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
    omega
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
    omega
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_range] at hl
    omega
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_range] at hl
    omega
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_range] at hl
    refine relabel_bond (by omega) (by omega) ?_ ?_
    · have := hπ ⟨l, by omega⟩ (by simp only; omega) (by simp only; omega)
      simp only at this
      omega
    · have := hπ ⟨l + 1, by omega⟩ (by simp only; omega) (by simp only; omega)
      simp only at this
      omega

/-- **lem:factorize**, translation part. Let `Δ` act on the sites `p, …, q` and `Δ'` on the
sites `p + s, …, q + s`, with `relabel π Δ' = Δ` for a permutation `π` of the sites that shifts
the `𝔯`-neighbourhood of `Δ'` onto that of `Δ`, both neighbourhoods inside the chain. Then the
traces of `e^{it(H_N + Δ')} e^{-itH_N}` and `e^{it(H_N + Δ)} e^{-itH_N}` differ by at most
`2|t| (q + 1 - p) ‖Δ‖₂ e^{16d|t|} 4^{-𝔯}`. -/
theorem translate (hd : 0 < d) {p q s 𝔯 : ℕ} (hpq : p ≤ q) (h𝔯 : 1 ≤ 𝔯) (hp : 𝔯 ≤ p)
    (hq : q + s + 𝔯 < L) {π : Equiv.Perm (Fin L)}
    (hπ : ∀ k : Fin L, p - 𝔯 + s ≤ k.val → k.val ≤ q + 𝔯 + s → (π k).val + s = k.val)
    {Δ Δ' : Op d L} (hΔ : Δᴴ = Δ) (hΔ' : Δ'ᴴ = Δ') (hl : IsLoc (sites p q) Δ)
    (hl' : IsLoc (sites (p + s) (q + s)) Δ') (hrel : relabel π Δ' = Δ) (t : ℝ) :
    ‖tau (expI (tlH d L + Δ') t * expI (tlH d L) (-t)) -
        tau (expI (tlH d L + Δ) t * expI (tlH d L) (-t))‖ ≤
      2 * |t| * (q + 1 - p : ℝ) * n2 Δ * Real.exp (16 * d * |t|) / 4 ^ 𝔯 := by
  have hwin : relabel π (win (p + s - 1) (q + s) (𝔯 - 1) : Op d L) = win (p - 1) q (𝔯 - 1) := by
    rw [show p + s - 1 = p - 1 + s by omega]
    exact relabel_win (by omega) (by omega) fun k h1 h2 => hπ k (by omega) (by omega)
  have hV : tau (coc (win (p + s - 1) (q + s) (𝔯 - 1)) Δ' t) =
      tau (coc (win (p - 1) q (𝔯 - 1)) Δ t) := by
    rw [← tau_relabel π, relabel_coc, hwin, hrel]
  have hn2 : n2 Δ' = n2 Δ := by rw [← hrel, n2_relabel]
  have b1 := norm_coc_tlH_sub_win_le hd (show p + s ≤ q + s by omega) h𝔯 hΔ' hl' t
  have b2 := norm_coc_tlH_sub_win_le hd hpq h𝔯 hΔ hl t
  have hsq : 0 < √((d : ℝ) ^ L) := Real.sqrt_pos.2 (by positivity)
  have hn : ∀ X : Op d L, ‖tau X‖ ≤ ‖X‖ / √((d : ℝ) ^ L) := fun X =>
    (norm_tau_le hd X).trans (le_of_eq (n2_eq X))
  have e : tau (expI (tlH d L + Δ') t * expI (tlH d L) (-t)) -
      tau (expI (tlH d L + Δ) t * expI (tlH d L) (-t)) =
      tau (coc (tlH d L) Δ' t - coc (win (p + s - 1) (q + s) (𝔯 - 1)) Δ' t) +
        tau (coc (win (p - 1) q (𝔯 - 1)) Δ t - coc (tlH d L) Δ t) := by
    rw [tau_sub, tau_sub, hV]; simp only [coc]; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (hn _) (hn _)).trans ?_)
  rw [norm_sub_rev (coc (win (p - 1) q (𝔯 - 1)) Δ t)]
  have hc : ((q + s : ℕ) : ℝ) + 1 - ((p + s : ℕ) : ℝ) = q + 1 - p := by push_cast; ring
  rw [hc] at b1
  have hb := add_le_add b1 b2
  calc _ = (‖coc (tlH d L) Δ' t - coc (win (p + s - 1) (q + s) (𝔯 - 1)) Δ' t‖ +
        ‖coc (tlH d L) Δ t - coc (win (p - 1) q (𝔯 - 1)) Δ t‖) / √((d : ℝ) ^ L) := by ring
    _ ≤ (|t| * ((q + 1 - p : ℝ) * ‖Δ'‖ * Real.exp (16 * d * |t|) / 4 ^ 𝔯) +
        |t| * ((q + 1 - p : ℝ) * ‖Δ‖ * Real.exp (16 * d * |t|) / 4 ^ 𝔯)) / √((d : ℝ) ^ L) :=
        div_le_div_of_nonneg_right hb hsq.le
    _ = 2 * |t| * (q + 1 - p : ℝ) * n2 Δ * Real.exp (16 * d * |t|) / 4 ^ 𝔯 := by
        have hnorm : ‖Δ'‖ = ‖Δ‖ := by rw [← hrel, norm_relabel]
        rw [hnorm, n2_eq]
        field_simp
        ring

end Kpz.Singlet

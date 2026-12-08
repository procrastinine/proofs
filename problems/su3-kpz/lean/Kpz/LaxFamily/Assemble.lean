import Kpz.Rows.Window
import Kpz.Rows.Commute
import Kpz.LaxFamily.SectorChain
import Kpz.LaxChain.OfLax
import Kpz.LaxChain.Interface

/-!
# The fibre data of a Lax family: the fields proved so far

For a two-eigenvalue Lax family `F` with nonzero charge `y` (def:lax-family), this file
assembles, at every wavevector `k` with `D_k ≠ 0`, all fields of `LFibre` (`Kpz/LaxChain/
Interface.lean`) except `T_comm`, `one_row` and `localize_mixed`, with the constants
`toLConsts F hF hy K` (proof of thm:lax-family):

* `LFibreCore`: the fields of `LFibre` without `T_comm`, `one_row`, `localize_mixed`, and
  `LFibreCore.toLFibre`, which completes it given those three fields;
* `laxRow F hF u k s`: the fibre `T_{s,u}(k)` of the row of `R_s(u)` (and `0` for `s = 0`);
* `laxFibreCore`: the core at `k` with `D_k ≠ 0`, for chain constants `K` whose window constants
  satisfy `lax_window_consts` (with `ι`, `ρ`, `A`, ... arbitrary);
* `ae_Dk_ne_zero`: `D_k ≠ 0` for almost every `k`;
* `lax_window_chainConsts`: the window part of `K` can be chosen;
* `laxRow_comm`: the field `T_comm` (from (R3) and prop:absorption, `lax_rows`).

The spectral fields come from `Bond.fibreData`, `T_norm` and `Tu_norm` from `Gate.norm_Tf_le`,
`TP_comm` and `TuP_comm` from `lax_Tf_Pk`, `window` from `lax_window` (prop:window, with the
proof of thm:lax-family), and `overlap` from `lax_overlap` (proof of thm:floor with the proof of
thm:lax-family).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Matrix Kpz.Lax MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Kpz.LaxFamily

open Kpz.Fibre Kpz.LaxChain Kpz.Rows


/-- The fields of `LFibre` other than `T_comm`, `one_row` and `localize_mixed`. -/
structure LFibreCore (c : LConsts) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (k : ℝ) (I S : Measure ℝ) where
  x : H
  e : H
  P : Set ℝ → (H →L[ℂ] H)
  T : ℕ → (H →L[ℂ] H)
  Tu : ℕ → ℚ → (H →L[ℂ] H)
  P_adj : ∀ B, MeasurableSet B → ContinuousLinearMap.adjoint (P B) = P B
  P_univ : P univ = 1
  P_inter : ∀ A B, MeasurableSet A → MeasurableSet B → P (A ∩ B) = P A * P B
  P_union : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → P (A ∪ B) = P A + P B
  I_eq : ∀ B, MeasurableSet B → I B = ENNReal.ofReal (‖P B x‖ ^ 2)
  S_eq : ∀ B, MeasurableSet B → S B = ENNReal.ofReal (‖P B e‖ ^ 2)
  T_norm : ∀ s, 1 ≤ s → ‖T s‖ ≤ 1
  TP_comm : ∀ s B, 1 ≤ s → MeasurableSet B → T s * P B = P B * T s
  window : ∀ (s : ℕ) (v : ℝ), c.s0 ≤ s → 0 < v →
    ‖P (Icc (-v) v) (x - T s x)‖ ≤ c.CW * (s : ℝ) ^ 2 * v
  Tu_norm : ∀ s q, 1 ≤ s → ‖Tu s q‖ ≤ 1
  TuP_comm : ∀ s q B, 1 ≤ s → MeasurableSet B → Tu s q * P B = P B * Tu s q
  overlap : ∀ (s : ℕ) (q : ℚ), 1 ≤ s → q ≠ 0 →
    ⟪x, Tu s q e⟫_ℂ = ∑' m : ℤ, Complex.exp (-(k : ℂ) * Complex.I) ^ m *
      (c.ovj s (q : ℝ) (m - 1) - c.ovj s (q : ℝ) m)

/-- An `LFibreCore` together with the fields `T_comm`, `one_row` and `localize_mixed` is an
`LFibre`. -/
def LFibreCore.toLFibre {c : LConsts} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {k : ℝ} {I S : Measure ℝ} (F : LFibreCore c H k I S)
    (T_comm : ∀ s t, 1 ≤ s → 1 ≤ t → F.T s * F.T t = F.T t * F.T s)
    (one_row : ∀ s n : ℕ, c.s0 ≤ s → 1 ≤ n →
      ‖⟪F.x, (F.T s ^ n) F.x⟫_ℂ‖ ≤ c.A * c.ρ ^ n + c.A * c.alpha s n)
    (localize_mixed : ∀ (G : List (ℕ × ℕ)) (β Υ : ℕ), c.LValid G → 1 ≤ β → 3 ≤ Υ →
      cost G ≤ Υ → (∀ p ∈ G, p.1 ≤ Υ) →
      ∃ R₀ : ℕ, 2 ≤ R₀ ∧
        (R₀ : ℝ) ≤ max 2 (c.Cloc * β * (Real.log Υ) ^ 2 * (1 + (cost G : ℝ))) ∧
        ∃ o : H,
          ‖ContinuousLinearMap.adjoint (prodOp F.T G) (prodOp F.T G F.x) - o‖ ≤ ((Υ : ℝ) ^ β)⁻¹ ∧
          ∀ s J n : ℕ, c.s0 ≤ s → 2 ≤ J → c.lam R₀ s J ≤ c.eps0 →
            ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ c.eps0 → 1 ≤ n →
            ‖⟪o, (F.T s ^ n) F.x⟫_ℂ‖ ≤ ‖o‖ * (c.A * c.ρ ^ n
              + c.Cblk * Real.sqrt ((R₀ : ℝ) + 1) * c.lam R₀ s J ^ ((J : ℝ) / 2)
              + c.A * Real.sqrt R₀ * c.alpha s n)) :
    LFibre c H k I S where
  x := F.x
  e := F.e
  P := F.P
  T := F.T
  Tu := F.Tu
  P_adj := F.P_adj
  P_univ := F.P_univ
  P_inter := F.P_inter
  P_union := F.P_union
  I_eq := F.I_eq
  S_eq := F.S_eq
  T_norm := F.T_norm
  T_comm := T_comm
  TP_comm := F.TP_comm
  window := F.window
  one_row := one_row
  localize_mixed := localize_mixed
  Tu_norm := F.Tu_norm
  TuP_comm := F.TuP_comm
  overlap := F.overlap

/-- `D_k ≠ 0` for almost every `k` (`D_k = 0` only on `2πℤ`). -/
theorem ae_Dk_ne_zero : ∀ᵐ k : ℝ, Dk k ≠ 0 := by
  have hc : ({k : ℝ | Dk k = 0}).Countable := by
    refine (Set.countable_range (fun m : ℤ => 2 * (m : ℝ) * Real.pi)).mono ?_
    intro k hk
    simp only [Set.mem_setOf_eq, Dk] at hk
    have h0 : Real.sin (k / 2) = 0 := by
      have : |Real.sin (k / 2)| = 0 := by linarith [abs_nonneg (Real.sin (k / 2))]
      exact abs_eq_zero.1 this
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
    exact ⟨m, by simp only; linarith⟩
  rw [ae_iff]
  simpa using hc.measure_zero volume

section Lax

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]

/-- `T_{s,u}(k)`: the fibre of the row of `R_s(u)` for `s ≥ 1` (`0` for `s = 0`, where no row is
defined). -/
def laxRow [NeZero n] (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (u k : ℝ)
    (s : ℕ) : Kf n →L[ℂ] Kf n :=
  if hs : 1 ≤ s then
    haveI := nonempty_aux F hF.r4 hs
    (laxGate F hF.r1 s hs u).Tf k
  else 0

lemma laxRow_of [NeZero n] (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (u k : ℝ)
    {s : ℕ} (hs : 1 ≤ s) :
    haveI := nonempty_aux F hF.r4 hs
    laxRow F hF u k s = (laxGate F hF.r1 s hs u).Tf k := by
  unfold laxRow
  rw [dif_pos hs]

/-- **The fields of `LFibre` proved so far, for a Lax family**, at every `k` with `D_k ≠ 0`,
with the constants `toLConsts F hF hy K` (proof of thm:lax-family); `K` is only required to have window
constants as in `lax_window_consts`. -/
def laxFibreCore [NeZero n] (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F)
    (hy : y ≠ 0) (K : ChainConsts)
    (hW : ∀ s : ℕ, K.s0 ≤ s →
      F.κ ≤ F.W s ∧ Real.sqrt (2 * F.γ s * F.W s / F.κ) ≤ K.CW * (s : ℝ) ^ 2)
    {k : ℝ} (hk : Dk k ≠ 0) :
    LFibreCore (toLConsts F hF hy K) (Kf n) k ((bondOf S).Ik (S.V.act y) k)
      ((bondOf S).Sk (S.V.act y) k) where
  x := (bondOf S).xk (S.V.act y) k
  e := ek (S.V.act y) k
  P := (bondOf S).Pk k
  T := laxRow F hF 0 k
  Tu := fun s q => laxRow F hF (q : ℝ) k s
  P_adj := ((bondOf S).fibreData (bondOf_conserves S y hy) (S.V.trace_act y) k).P_adj
  P_univ := ((bondOf S).fibreData (bondOf_conserves S y hy) (S.V.trace_act y) k).P_univ
  P_inter := ((bondOf S).fibreData (bondOf_conserves S y hy) (S.V.trace_act y) k).P_inter
  P_union := ((bondOf S).fibreData (bondOf_conserves S y hy) (S.V.trace_act y) k).P_union
  I_eq := ((bondOf S).fibreData (bondOf_conserves S y hy) (S.V.trace_act y) k).I_eq
  S_eq := ((bondOf S).fibreData (bondOf_conserves S y hy) (S.V.trace_act y) k).S_eq
  T_norm := fun s hs => by
    haveI := nonempty_aux F hF.r4 hs
    rw [laxRow_of F hF 0 k hs]
    exact (laxGate F hF.r1 s hs 0).norm_Tf_le k
  TP_comm := fun s B hs hB => by
    haveI := nonempty_aux F hF.r4 hs
    rw [laxRow_of F hF 0 k hs]
    exact lax_Tf_Pk F hF.r1 hF.r2 hs 0 k hB
  window := fun s v hs hv => by
    have hs1 : 1 ≤ s := K.one_le_s0.trans hs
    haveI := nonempty_aux F hF.r4 hs1
    rw [laxRow_of F hF 0 k hs1]
    obtain ⟨hWκ, hsq⟩ := hW s hs
    have h := lax_window F hF.r1 hF.r2 hs1 hy (lax_kappa_pos F hF.κX_pos)
      (lax_gamma_nonneg F hy s) hWκ hk hv.le
    refine h.trans ?_
    show Real.sqrt (2 * F.γ s * F.W s / F.κ) * v ≤ K.CW * (s : ℝ) ^ 2 * v
    exact mul_le_mul_of_nonneg_right hsq hv.le
  Tu_norm := fun s q hs => by
    haveI := nonempty_aux F hF.r4 hs
    show ‖laxRow F hF (q : ℝ) k s‖ ≤ 1
    rw [laxRow_of F hF (q : ℝ) k hs]
    exact (laxGate F hF.r1 s hs (q : ℝ)).norm_Tf_le k
  TuP_comm := fun s q B hs hB => by
    haveI := nonempty_aux F hF.r4 hs
    show laxRow F hF (q : ℝ) k s * _ = _ * laxRow F hF (q : ℝ) k s
    rw [laxRow_of F hF (q : ℝ) k hs]
    exact lax_Tf_Pk F hF.r1 hF.r2 hs (q : ℝ) k hB
  overlap := fun s q hs hq => by
    haveI := nonempty_aux F hF.r4 hs
    show ⟪(bondOf S).xk (S.V.act y) k, laxRow F hF (q : ℝ) k s (ek (S.V.act y) k)⟫_ℂ = _
    rw [laxRow_of F hF (q : ℝ) k hs]
    exact (lax_overlap F hF.r1 hF.r2 hs hy (toLConsts F hF hy K) rfl rfl rfl
      (by exact_mod_cast hq) k).tsum_eq.symm

/-- The window part of the chain constants can be chosen: there are `s₀ ≥ 1` and `C_W > 0` with
the hypothesis of `laxFibreCore` (from (R1), (R8), `κ > 0` and `γ_s ≥ 0`). -/
theorem lax_window_chainConsts (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F)
    (hy : y ≠ 0) :
    ∃ s0 : ℕ, ∃ CW : ℝ, 1 ≤ s0 ∧ 0 < CW ∧ ∀ s : ℕ, s0 ≤ s →
      F.κ ≤ F.W s ∧ Real.sqrt (2 * F.γ s * F.W s / F.κ) ≤ CW * (s : ℝ) ^ 2 :=
  lax_window_consts F hF.r1 hF.r8 (lax_kappa_pos F hF.κX_pos) (lax_gamma_nonneg F hy)

/-- **Field `T_comm` for a Lax family** (prop:rows-commute in the fibre): the fibre rows
`T_s(k)`, `s ≥ 1`, commute, at every `k` (from (R3) and the fibred rows of `lax_rows`). -/
theorem laxRow_comm [NeZero n] (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (k : ℝ)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    laxRow F hF 0 k s * laxRow F hF 0 k t = laxRow F hF 0 k t * laxRow F hF 0 k s := by
  haveI := nonempty_aux F hF.r4 hs
  haveI := nonempty_aux F hF.r4 ht
  rw [laxRow_of F hF 0 k hs, laxRow_of F hF 0 k ht]
  obtain ⟨hfib, -, -⟩ := lax_rows F hF.r1 hF.r4 hF.r5 ht
  obtain ⟨h1, h2⟩ := hfib k
  have e1 : ((laxFam F hF.r1 hF.r4).G t).Trow = (laxGate F hF.r1 t ht 0).Trow :=
    laxFam_transport (fun _ _ _ _ G => G.Trow) F hF.r1 hF.r4 ht
  have e2 : ((laxFam F hF.r1 hF.r4).G t).TrowA = (laxGate F hF.r1 t ht 0).TrowA :=
    laxFam_transport (fun _ _ _ _ G => G.TrowA) F hF.r1 hF.r4 ht
  rw [e1] at h1
  rw [e2] at h2
  exact Tf_comm_of_fibred _ _ (lax_Trow_comm F hF.r1 hF.r3 hs ht) h1 h2

end Lax

end Kpz.LaxFamily

import Kpz.LaxFamily.PartOne
import Kpz.LaxFamily.Exists

/-!
# thm:wedge: the conclusions of Part I for the exterior-power chains

For a two-eigenvalue Lax family with the constants of the exterior-power chains,
`W_s = (s+a)²/4`, `κ = κ₀` and `γ_s = s(s+d)/((d+1)κ₀)` (so `σ = 1/2`, `Γ = 1/((d+1)κ₀)`), the
floor constant `b = (2/3)^{3/2}Γ√κ/σ²` of eq:lf-floor is `b_d/√κ₀` (`lfB_explicit`), and the
conclusions of Part I hold with it (`partOne_of_consts`). `PartOneConclusions S y b` collects
them: eq:endpoint, eq:lf-floor with the constant `b`, thm:spatial, cor:second-moment, thm:bond,
thm:freq-moments (v) and the bounds of thm:wall (i), for the chain with bond `h` and charge `π_V(y)`.

* `wedge_partOne`, `wedge_partOne_exists`: **thm:wedge** for every nonzero real charge, with
  `b = b_d/√κ_a`, `κ_a = a(d-a)/(d-1)` (from `wedgeLaxFamily`, `wedgeLaxFamilyExists`);
* `perm_partOne`: the permutation chain as a Lax family (`permLaxFamily`), with `b = b_d`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Kpz.LaxFamily

open Kpz.Fibre Kpz.LaxChain Kpz.Setting Kpz.Lax

/-- The main conclusions of Part I for the chain with bond `h` and charge `π_V(y)` of a setting
`S`, with floor constant `b`: eq:endpoint, eq:lf-floor (second inequality), thm:spatial,
cor:second-moment, thm:bond, thm:freq-moments (v) and the bounds of thm:wall (i). Every other
statement of thm:lax-family holds for every chain with a two-eigenvalue Lax family (the theorems
`lax_*` of `Kpz/LaxFamily/PartOne.lean`) or for every setting (`Kpz/LaxFamily/Symmetries.lean`). -/
def PartOneConclusions {N n : ℕ} (S : Setting N n) [NeZero n] (y : Fin N → ℝ) (b : ℝ) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ k v : ℝ, 0 < v → v ≤ Real.exp (-1) →
      ((bondOf S).Ik (S.V.act y) k (Icc (-v) v)).toReal
        ≤ C * v ^ ((2 : ℝ) / 3) * Real.exp (C * Phi (Real.log (1 / v)))) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ,
      b * |k| ^ ((3 : ℝ) / 2) - C * k ^ 2 ≤ m1 ((bondOf S).Sk (S.V.act y) k)) ∧
  (∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ, 0 < p → p < 2 →
      ∃ l u t₀ : ℝ, 0 < l ∧ l ≤ u ∧ ∀ t : ℝ, t₀ ≤ t →
        l * t ^ (2 * p / 3) * Real.exp (-B * Phi (Real.log t))
          ≤ ∑' x : ℤ, |(x : ℝ)| ^ p * (bondOf S).ct (S.V.act y) t x ∧
        ∑' x : ℤ, |(x : ℝ)| ^ p * (bondOf S).ct (S.V.act y) t x
          ≤ u * t ^ (2 * p / 3) * Real.exp (B * Phi (Real.log t))) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.exp 1 ≤ t →
      ∑' x : ℤ, (x : ℝ) ^ 2 * (bondOf S).ct (S.V.act y) t x
        ≤ C * t ^ ((4 : ℝ) / 3) * Real.exp (C * Phi (Real.log t))) ∧
  (∃ c₀ C t₀ : ℝ, 0 < c₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      c₀ * t ^ ((2 : ℝ) / 3) * Real.exp (-C * Phi (Real.log t))
        ≤ ∑' x : ℤ, |(x : ℝ)| * (bondOf S).ct (S.V.act y) t x ∧
      ∑' x : ℤ, |(x : ℝ)| * (bondOf S).ct (S.V.act y) t x
        ≤ C * t ^ ((2 : ℝ) / 3) * Real.exp (C * Phi (Real.log t))) ∧
  (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ p : ℝ, 0 < p → ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ᶠ k in nhdsWithin (0:ℝ) {0}ᶜ,
      l * Dk k ^ (min (3 * p / 2) 2) * (if p < 1 then Real.exp (-A * Phi (Transport.waveLog k)) else 1)
        ≤ Transport.freqMoment ((bondOf S).Sk (S.V.act y) k) p ∧
      Transport.freqMoment ((bondOf S).Sk (S.V.act y) k) p
        ≤ u * Dk k ^ (min (3 * p / 2) 2) * (if p ≤ 4/3 then Real.exp (B * Phi (Transport.waveLog k)) else 1)) ∧
  (∃ a C t₀ : ℝ, 0 < a ∧ ∀ t : ℝ, t₀ ≤ t →
    Kpz.CurrentBound.chi (S.V.act y) * (a * t ^ ((2 : ℝ) / 3) * Real.exp (-C * Phi (Real.log t)))
      ≤ deriv (Kpz.Experiment.polarization (bondOf S) (S.V.act y) t) 0 ∧
    deriv (Kpz.Experiment.polarization (bondOf S) (S.V.act y) t) 0
      ≤ Kpz.CurrentBound.chi (S.V.act y) * (C * t ^ ((2 : ℝ) / 3) * Real.exp (C * Phi (Real.log t))))

/-- `b = (2/3)^{3/2}Γ√κ/σ² = b_d/√κ₀` for `κ = κ₀`, `σ = 1/2` and `Γ = 1/((d+1)κ₀)` (proof of
thm:wedge). -/
lemma lfB_explicit (d : ℕ) {κ₀ : ℝ} (hκ : 0 < κ₀) :
    lfB κ₀ (1 / 2) (1 / (((d : ℝ) + 1) * κ₀)) = bd d / Real.sqrt κ₀ := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ κ₀ = r ^ 2 :=
    ⟨Real.sqrt κ₀, Real.sqrt_pos.2 hκ, (Real.sq_sqrt hκ.le).symm⟩
  have h32 : (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) = 2 / 3 * Real.sqrt (2 / 3) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  unfold lfB bd
  rw [h32, Real.sqrt_sq hr.le]
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  field_simp
  ring

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
  [NeZero n]

/-- **The conclusions of Part I for a Lax family with the constants of the exterior-power chains**
(proof of thm:wedge): if `W_s = (s+a)²/4`, `κ = κ₀ > 0` and `γ_s = s(s+d)/((d+1)κ₀)`, then (R8)
holds with `σ = 1/2`, `Γ = 1/((d+1)κ₀)`, and Part I holds with `b = b_d/√κ₀`. -/
theorem partOne_of_consts (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (hy : y ≠ 0)
    {d a : ℕ} {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hW : ∀ s, F.W s = ((s : ℝ) + a) ^ 2 / 4) (hκ : F.κ = κ₀)
    (hγ : ∀ s, F.γ s = (s : ℝ) * ((s : ℝ) + d) / (((d : ℝ) + 1) * κ₀)) :
    PartOneConclusions S y (bd d / Real.sqrt κ₀) := by
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h8 : ∀ s : ℕ, 1 ≤ s →
      |F.W s - (1 / 2) ^ 2 * (s : ℝ) ^ 2| ≤ ((a : ℝ) / 2 + (a : ℝ) ^ 2 / 4
        + d / (((d : ℝ) + 1) * κ₀)) * s ∧
      |F.γ s - 1 / (((d : ℝ) + 1) * κ₀) * (s : ℝ) ^ 2| ≤ ((a : ℝ) / 2 + (a : ℝ) ^ 2 / 4
        + d / (((d : ℝ) + 1) * κ₀)) * s := by
    intro s hs
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hq : (0 : ℝ) ≤ d / (((d : ℝ) + 1) * κ₀) := by positivity
    have hq' : (0 : ℝ) ≤ (a : ℝ) / 2 + (a : ℝ) ^ 2 / 4 := by positivity
    constructor
    · have e : F.W s - (1 / 2) ^ 2 * (s : ℝ) ^ 2 = (a : ℝ) * s / 2 + (a : ℝ) ^ 2 / 4 := by
        rw [hW]; ring
      rw [e, abs_of_nonneg (by positivity)]
      nlinarith [mul_nonneg ha' ha']
    · have e : F.γ s - 1 / (((d : ℝ) + 1) * κ₀) * (s : ℝ) ^ 2
          = d / (((d : ℝ) + 1) * κ₀) * s := by
        rw [hγ]; field_simp; ring
      rw [e, abs_of_nonneg (by positivity)]
      nlinarith
  have hb : lfB F.κ (1 / 2) (1 / (((d : ℝ) + 1) * κ₀)) = bd d / Real.sqrt κ₀ := by
    rw [hκ]; exact lfB_explicit d hκ₀
  refine ⟨lax_endpoint F hF hy, ?_, lax_spatial F hF hy, lax_second_moment F hF hy,
    lax_bond F hF hy, lax_freq_moment_regimes F hF hy, lax_wall_i F hF hy⟩
  rw [← hb]
  exact lax_floor F hF hy h8

/-- `κ_a = a(d-a)/(d-1) > 0` for `1 ≤ a ≤ d - 1`. -/
lemma kappa_wedge_pos {d a : ℕ} (ha : 1 ≤ a) (had : a + 1 ≤ d) :
    0 < (a : ℝ) * ((d : ℝ) - a) / ((d : ℝ) - 1) := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) + 1 ≤ d := by exact_mod_cast had
  have h3 : (0 : ℝ) < (d : ℝ) - a := by linarith
  have h4 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  positivity

/-- **thm:wedge**: for `1 ≤ a ≤ d - 1`, the chain with sites `∧^a ℂ^d`, bond `h^{(a)}` and a
nonzero real charge `π_V(y)` satisfies the conclusions
of Part I, with `m_1(k) ≥ (b_d/√κ_a)|k|^{3/2} - Ck²`, `κ_a = a(d-a)/(d-1)` (from `wedgeLaxFamily`
and `partOne_of_consts`). -/
theorem wedge_partOne (d a : ℕ) {N n : ℕ} (S : Setting N n) [NeZero n] (D : Rep S.𝔤 (Fin d))
    (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a + 1 ≤ d) (hD : IsDefiningRep D)
    (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (hh : S.h = wedgeBond w) (y : Fin N → ℝ)
    (hy : y ≠ 0) :
    PartOneConclusions S y (bd d / Real.sqrt ((a : ℝ) * ((d : ℝ) - a) / ((d : ℝ) - 1))) := by
  obtain ⟨ι, i1, i2, F, hF, -, -, -, hW, hκ, hγ⟩ :=
    wedgeLaxFamily d a N n S D w ha had hD hV hh y hy
  exact partOne_of_consts F hF hy (kappa_wedge_pos ha had) hW hκ hγ

/-- **thm:wedge with its setting**: for every `d` and `1 ≤ a ≤ d - 1` the setting of the chain
with sites `∧^a ℂ^d` and bond `h^{(a)}` exists, it has a nonzero real diagonal charge, every
nonzero real charge satisfies the conclusions of Part I with `b = b_d/√κ_a`, and `c_t`, `S_k`
and `I_k` are the same for every nonzero charge (so the constants do not depend on the charge). -/
theorem wedge_partOne_exists (d a : ℕ) (ha : 1 ≤ a) (had : a + 1 ≤ d) :
    ∃ (S : Setting (d ^ 2 - 1) (d.choose a)) (D : Rep S.𝔤 (Fin d))
      (w : Fin (d.choose a) ≃ WIdx d a) (_ : NeZero (d.choose a)),
      IsDefiningRep D ∧ (∀ b, S.V.T b = wedgeOf w (D.T b)) ∧ S.h = wedgeBond w ∧
      (∃ y : Fin (d ^ 2 - 1) → ℝ, y ≠ 0 ∧ ∀ x x', x ≠ x' → D.act y x x' = 0) ∧
      (∀ y : Fin (d ^ 2 - 1) → ℝ, y ≠ 0 →
        PartOneConclusions S y (bd d / Real.sqrt ((a : ℝ) * ((d : ℝ) - a) / ((d : ℝ) - 1)))) ∧
      ∀ y y' : Fin (d ^ 2 - 1) → ℝ, y ≠ 0 → y' ≠ 0 →
        (∀ (t : ℝ) (x : ℤ), (bondOf S).ct (S.V.act y) t x = (bondOf S).ct (S.V.act y') t x) ∧
        (∀ k : ℝ, (bondOf S).Sk (S.V.act y) k = (bondOf S).Sk (S.V.act y') k) ∧
        ∀ k : ℝ, (bondOf S).Ik (S.V.act y) k = (bondOf S).Ik (S.V.act y') k := by
  obtain ⟨S, D, w, hD, hV, hh, hex, -⟩ := wedgeLaxFamilyExists d a ha had
  have := neZero_of_setting S
  exact ⟨S, D, w, inferInstance, hD, hV, hh, hex,
    fun y hy => wedge_partOne d a S D w ha had hD hV hh y hy,
    fun y y' hy hy' => ⟨charge_indep S hy hy', Sk_charge_indep S hy hy', Ik_charge_indep S hy hy'⟩⟩

/-- **The permutation chain through thm:lax-family**: for the defining representation of `SU(d)`
with the swap bond and a nonzero real charge, the conclusions of Part I hold with
`b = b_d` (from `permLaxFamily` and `partOne_of_consts`, `κ = 1`). -/
theorem perm_partOne (d : ℕ) {N : ℕ} (S : Setting N d) [NeZero d] (hS : IsDefiningSU S)
    (hP : S.h = swapM) (y : Fin N → ℝ) (hy : y ≠ 0) :
    PartOneConclusions S y (bd d) := by
  obtain ⟨ι, i1, i2, F, hF, -, -, -, hW, hκ, hγ⟩ := permLaxFamily d N S hS hP y hy
  have h := partOne_of_consts F hF hy (d := d) (a := 1) (κ₀ := 1) one_pos
    (fun s => by rw [hW s]; push_cast; ring) hκ (fun s => by rw [hγ s, mul_one])
  rwa [Real.sqrt_one, div_one] at h

end Kpz.LaxFamily

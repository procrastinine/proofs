import Kpz.Singlet.AnchoredHidden
import Kpz.Singlet.CurrentTrace

/-!
# The energy current on the infinite chain (lem:energy-current (i), lem:anchored, eq:VE)

For the Temperley–Lieb chain `tlB d` on `ℤ`, with `e_x` the vector of the bond `(x, x+1)`
(`bondVec x`):

* `enV l = 𝓔_l = i[e_l, e_{l+1}]`, `ccV l = C_l = [e_{l-1}, [e_l, e_{l+1}]]`,
  `ebV l = ē_l = e_l - d⁻¹` and `gV l = g_l = 2ē_l - C_l`; in a frame containing their supports
  they are the open-chain operators of `Kpz.Singlet.Current` (`enV_frame`, `ccV_frame`,
  `ebV_frame`);
* **lem:energy-current (i) on the infinite chain**: `K𝓔_l = i(g_{l+1} - g_l)` (`Kfun_enV`);
* the anchored vectors `Ẽ = 𝖲^{-2}𝓔_0`, `ẽ = 𝖲^{-1}ē_0`, `C̃ = 𝖲^{-2}C_0` of `𝒦_f`
  (`enK`, `ebK`, `ccK`), which lie in `𝒦_f` by lem:energy-current (ii);
* **lem:anchored**: `K(k)Ẽ = i(e^{ik} - 1)(2e^{-ik}ẽ - C̃)` for every `k` (`isGen_enK`);
* **eq:VE**: `Ẽ ∈ Ran P` (`enK_mem_kerK0`) and `K'Ẽ = -(2ẽ - C̃)` (`Kd_enK`);
* the norms `‖Ẽ‖² = 2(1 - d⁻²)` and `‖2ẽ - C̃‖² = 8(1 - d⁻²)` (lem:energy-current (iii)).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Filter Topology Kpz.Setting Kpz.Rows Kpz.Fibre Matrix
open scoped InnerProductSpace

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d]

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Bond vectors and frames -/

/-- The vector of the bond `e_x` of the Temperley–Lieb chain. -/
def bondVec (x : ℤ) : Hs d := Setting.emb x 2 (tlB d).h

theorem bondVec_eq_bondF {b x : ℤ} {L : ℕ} (hx : b ≤ x ∧ x + 1 < b + L) :
    bondVec (d := d) x = Setting.emb b L ((tlB d).bondF b L x) := by
  unfold Bond.bondF
  rw [dite_eq_left hx, padL_apply, emb_toMat, show b + (((x - b).toNat : ℕ) : ℤ) = x by omega,
    EL_of_mem (HL_mono (Iv_subset (a := x) (k := 2) (a' := b) (k' := L) (by omega)
      (by push_cast; omega)) (Setting.emb_mem (d := d) x (tlB d).h))]
  rfl

theorem bondF_tlB_nat {b x : ℤ} {L m : ℕ} (hx : x = b + m) (hm : m + 1 < L) :
    (tlB d).bondF b L x = (bond m : Op d L) := by
  subst hx
  rw [bondF_tlB (b := b) (L := L) (x := b + m) (by omega), bond_of_lt hm]
  have e : (b + (m : ℤ) - b).toNat = m := by omega
  congr 1 <;> exact Fin.ext (by simp only [e])

theorem bondVec_frame {b x : ℤ} {L m : ℕ} (hx : x = b + m) (hm : m + 1 < L) :
    bondVec (d := d) x = Setting.emb b L (bond m : Op d L) := by
  rw [bondVec_eq_bondF (b := b) (L := L) (by omega), bondF_tlB_nat hx hm]

/-- The bond commutator in a frame containing the bond. -/
theorem adB_frame {b x : ℤ} {L m : ℕ} (hx : x = b + m) (hm : m + 1 < L) (Y : Op d L) :
    adB (tlB d) x (Setting.emb b L Y) = Setting.emb b L ⁅(bond m : Op d L), Y⁆ := by
  rw [adB_eq_Kb _ (Setting.emb_mem b Y) (b := b) (L := L) (x := x) (by omega)]
  unfold Bond.Kb
  rw [toMat_emb, bondF_tlB_nat hx hm, Ring.lie_def]

theorem Sh_bondVec (x n : ℤ) : Sh n (bondVec (d := d) x) = bondVec (x + n) := by
  unfold bondVec; rw [Sh_emb]

/-! ### The energy current and its companions -/

/-- `𝓔_l = i[e_l, e_{l+1}]`. -/
def enV (l : ℤ) : Hs d := Complex.I • adB (tlB d) l (bondVec (l + 1))

/-- `C_l = [e_{l-1}, [e_l, e_{l+1}]]`. -/
def ccV (l : ℤ) : Hs d := adB (tlB d) (l - 1) (adB (tlB d) l (bondVec (l + 1)))

/-- `ē_l = e_l - d⁻¹`. -/
def ebV (l : ℤ) : Hs d := bondVec l - (((1 / d : ℝ) : ℂ)) • Setting.one

/-- `g_l = 2ē_l - C_l` (lem:energy-current (i)). -/
def gV (l : ℤ) : Hs d := (2 : ℂ) • ebV l - ccV l

theorem enV_frame {b l : ℤ} {L m : ℕ} (hl : l = b + m) (hm : m + 2 < L) :
    enV (d := d) l = Setting.emb b L (Complex.I • (cm m : Op d L)) := by
  unfold enV
  rw [bondVec_frame (b := b) (L := L) (m := m + 1) (by push_cast; omega) (by omega),
    adB_frame hl (by omega), Setting.emb_smul]
  rfl

theorem ccV_frame {b l : ℤ} {L m : ℕ} (hl : l = b + m + 1) (hm : m + 3 < L) :
    ccV (d := d) l = Setting.emb b L (cc m : Op d L) := by
  unfold ccV
  rw [bondVec_frame (b := b) (L := L) (m := m + 2) (by push_cast; omega) (by omega),
    adB_frame (b := b) (L := L) (m := m + 1) (by push_cast; omega) (by omega),
    adB_frame (b := b) (L := L) (m := m) (by omega) (by omega)]
  rfl

theorem ebV_frame {b l : ℤ} {L m : ℕ} (hl : l = b + m) (hm : m + 1 < L) :
    ebV (d := d) l =
      Setting.emb b L ((bond m : Op d L) - (((1 / d : ℝ) : ℂ)) • (1 : Op d L)) := by
  unfold ebV
  rw [bondVec_frame hl hm, one_eq_emb b L, ← Setting.emb_smul, Setting.emb_sub]

theorem Sh_enV (l n : ℤ) : Sh n (enV (d := d) l) = enV (l + n) := by
  unfold enV
  rw [LinearIsometryEquiv.map_smul, ← adB_Sh, Sh_bondVec, show l + 1 + n = l + n + 1 by ring]

theorem Sh_ccV (l n : ℤ) : Sh n (ccV (d := d) l) = ccV (l + n) := by
  unfold ccV
  rw [← adB_Sh, ← adB_Sh, Sh_bondVec, show l + 1 + n = l + n + 1 by ring,
    show l - 1 + n = l + n - 1 by ring]

theorem Sh_ebV (l n : ℤ) : Sh n (ebV (d := d) l) = ebV (l + n) := by
  unfold ebV
  rw [LinearIsometryEquiv.map_sub, LinearIsometryEquiv.map_smul, Sh_bondVec, Sh_one]

/-- **lem:energy-current (i) on the infinite chain**: `K𝓔_l = i(g_{l+1} - g_l)` with
`g_l = 2ē_l - C_l`. -/
theorem Kfun_enV (l : ℤ) : (tlB d).Kfun (enV l) = Complex.I • (gV (l + 1) - gV l) := by
  have hmem : enV (d := d) l ∈ HL (Iv l 3) := by
    rw [enV_frame (b := l) (L := 3) (m := 0) (by simp) (by norm_num)]
    exact Setting.emb_mem _ _
  rw [Kfun_eq_sum_adB _ hmem]
  have hI : Finset.Ico (l - 1) (l + ((3 : ℕ) : ℤ) + 1) = {l - 1, l, l + 1, l + 2, l + 3} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    push_cast
    omega
  have hn : ∀ (x : ℤ) (s : Finset ℤ), (∀ y ∈ s, y ≠ x) → x ∉ s := fun x s h hx => h x hx rfl
  rw [hI,
    Finset.sum_insert (hn _ _ (by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega)),
    Finset.sum_insert (hn _ _ (by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega)),
    Finset.sum_insert (hn _ _ (by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega)),
    Finset.sum_insert (hn _ _ (by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega)),
    Finset.sum_singleton]
  rw [adB_eq_zero _ hmem (x := l + 3) (by simp only [Iv, Set.mem_ofPred_eq]; omega)
    (by simp only [Iv, Set.mem_ofPred_eq]; omega)]
  have hE := enV_frame (d := d) (b := l - 1) (L := 5) (m := 1) (l := l) (by push_cast; ring)
    (by norm_num)
  rw [hE, adB_frame (b := l - 1) (m := 0) (by simp) (by norm_num),
    adB_frame (b := l - 1) (m := 1) (by push_cast; ring) (by norm_num),
    adB_frame (b := l - 1) (m := 2) (by push_cast; ring) (by norm_num),
    adB_frame (b := l - 1) (m := 3) (by push_cast; ring) (by norm_num)]
  unfold gV
  rw [ebV_frame (b := l - 1) (L := 5) (m := 2) (by push_cast; ring) (by norm_num),
    ebV_frame (b := l - 1) (L := 5) (m := 1) (by push_cast; ring) (by norm_num),
    ccV_frame (b := l - 1) (L := 5) (m := 1) (by push_cast; ring) (by norm_num),
    ccV_frame (b := l - 1) (L := 5) (m := 0) (by push_cast; ring) (by norm_num)]
  simp only [← Setting.emb_smul, ← Setting.emb_sub, ← Setting.emb_add, add_zero]
  congr 1
  have h1 := lie_bond_add_cm (d := d) (L := 5) (l := 1) (by norm_num)
  have h2 := lie_bond_cm (d := d) (L := 5) 1
  have h0 : ⁅(bond 0 : Op d 5), (cm 1 : Op d 5)⁆ = cc 0 := rfl
  rw [add_lie] at h1
  simp only [lie_smul]
  rw [h0, h2]
  linear_combination (norm := module) Complex.I • h1

/-! ### The anchored vectors `Ẽ`, `ẽ`, `C̃` -/

lemma Ns_zero_eq (a : ℤ) {r : ℕ} (j : Fin r) (h : a + (j : ℕ) = 0) :
    {x : ℤ | x ≠ a + (j : ℕ)} = Ns 0 := by
  ext x; simp only [Set.mem_ofPred_eq, Ns, h]

lemma mem_Kf_of_ptr {a : ℤ} {r : ℕ} (Y : Op d r) (j : Fin r) (hj : a + (j : ℕ) = 0)
    (hr : a + r ≤ 1) (h : (Kpz.Lax.siteMU j).ptr Y = 0) : Setting.emb a r Y ∈ Kf d := by
  refine mem_Kf_of_EL (HL_mono (fun x hx => ?_) (Setting.emb_mem a Y)) ?_
  · simp only [Iv, Set.mem_ofPred_eq] at hx; simp only [Set.mem_Iic]; omega
  · rw [← Ns_zero_eq a j hj, ← emb_ptr, h, Kpz.Rows.emb_zero]

theorem enV_mem_Kf : enV (d := d) (-2) ∈ Kf d := by
  rw [enV_frame (b := -2) (L := 3) (m := 0) (by simp) (by norm_num)]
  exact mem_Kf_of_ptr _ (⟨2, by norm_num⟩ : Fin 3) (by norm_num) (by norm_num)
    (ptr_energyCurrent_right (l := 0) (by norm_num))

theorem ccV_mem_Kf : ccV (d := d) (-2) ∈ Kf d := by
  rw [ccV_frame (b := -3) (L := 4) (m := 0) (by norm_num) (by norm_num)]
  exact mem_Kf_of_ptr _ (⟨3, by norm_num⟩ : Fin 4) (by norm_num) (by norm_num)
    (ptr_cc_right (l := 0) (by norm_num))

theorem ebV_mem_Kf : ebV (d := d) (-1) ∈ Kf d := by
  rw [ebV_frame (b := -1) (L := 2) (m := 0) (by norm_num) (by norm_num)]
  exact mem_Kf_of_ptr _ (⟨1, by norm_num⟩ : Fin 2) (by norm_num) (by norm_num)
    (ptr_bond_sub_right (l := 0) (by norm_num))

/-- `Ẽ = 𝖲^{-2}𝓔_0 = 𝓔_{-2}` (lem:anchored). -/
def enK : Kf d := ⟨enV (-2), enV_mem_Kf⟩

/-- `ẽ = 𝖲^{-1}ē_0 = ē_{-1}` (lem:anchored). -/
def ebK : Kf d := ⟨ebV (-1), ebV_mem_Kf⟩

/-- `C̃ = 𝖲^{-2}C_0 = C_{-2}` (lem:anchored). -/
def ccK : Kf d := ⟨ccV (-2), ccV_mem_Kf⟩

lemma enV_mem_Loc (l : ℤ) : enV (d := d) l ∈ Loc d := by
  rw [enV_frame (b := l) (L := 3) (m := 0) (by simp) (by norm_num)]
  exact emb_mem_Loc _ _ _

lemma mem_Iv_three (Y : Op d 5) : Setting.emb (-3) 5 Y ∈ HL (Iv (-3) 5) := Setting.emb_mem _ _

lemma ph_mul_ph_neg (k : ℝ) : Fibre.ph k 1 * Fibre.ph k (-1) = 1 := by
  unfold Fibre.ph
  rw [← Complex.exp_add]
  push_cast
  ring_nf
  exact Complex.exp_zero

/-- The fibre of `K𝓔_{-2}`: `(K Ẽ)[k] = i((2 - 2e^{-ik}) ẽ + (1 - e^{ik}) C̃)`. -/
theorem fib_Kfun_enV (k : ℝ) :
    fib k ((tlB d).Kfun (enV (-2))) = Complex.I •
      ((2 - 2 * Fibre.ph k (-1)) • ebV (-1) + (1 - Fibre.ph k 1) • ccV (-2)) := by
  rw [Kfun_enV]
  unfold gV
  have e1 := ebV_frame (d := d) (b := -3) (L := 5) (m := 2) (l := -1) (by norm_num) (by norm_num)
  have e2 := ebV_frame (d := d) (b := -3) (L := 5) (m := 1) (l := -2) (by norm_num) (by norm_num)
  have e3 := ccV_frame (d := d) (b := -3) (L := 5) (m := 1) (l := -1) (by norm_num) (by norm_num)
  have e4 := ccV_frame (d := d) (b := -3) (L := 5) (m := 0) (l := -2) (by norm_num) (by norm_num)
  have m1 : ebV (d := d) (-1) ∈ HL (Iv (-3) 5) := by rw [e1]; exact mem_Iv_three _
  have m2 : ebV (d := d) (-2) ∈ HL (Iv (-3) 5) := by rw [e2]; exact mem_Iv_three _
  have m3 : ccV (d := d) (-1) ∈ HL (Iv (-3) 5) := by rw [e3]; exact mem_Iv_three _
  have m4 : ccV (d := d) (-2) ∈ HL (Iv (-3) 5) := by rw [e4]; exact mem_Iv_three _
  have hsub : ∀ {B B' : Hs d}, B ∈ HL (Iv (-3) 5) → B' ∈ HL (Iv (-3) 5) →
      fib k (B - B') = fib k B - fib k B' := by
    intro B B' hB hB'
    rw [sub_eq_add_neg, fib_add k hB (Submodule.neg_mem _ hB'), ← neg_one_smul ℂ B', fib_smul,
      neg_one_smul, ← sub_eq_add_neg]
  have h2 : ∀ {B : Hs d}, B ∈ HL (Iv (-3) 5) → (2 : ℂ) • B ∈ HL (Iv (-3) 5) :=
    fun hB => Submodule.smul_mem _ _ hB
  rw [show (-2 : ℤ) + 1 = -1 by norm_num, fib_smul,
    hsub (Submodule.sub_mem _ (h2 m1) m3) (Submodule.sub_mem _ (h2 m2) m4),
    hsub (h2 m1) m3, hsub (h2 m2) m4, fib_smul, fib_smul,
    show ebV (d := d) (-2) = Sh (-1) (ebV (-1)) by rw [Sh_ebV]; norm_num,
    show ccV (d := d) (-1) = Sh 1 (ccV (-2)) by rw [Sh_ccV]; norm_num, fib_Sh, fib_Sh,
    fib_of_Kf k ebV_mem_Kf, fib_of_Kf k ccV_mem_Kf]
  congr 1
  module

/-- **lem:anchored, the energy current**: `Ẽ ∈ D(K(k))` and
`K(k)Ẽ = i(e^{ik} - 1)(2e^{-ik}ẽ - C̃)` for every `k`. -/
theorem isGen_enK (k : ℝ) :
    IsGen (fun t => (tlB d).Uf t k) (enK (d := d))
      ((Complex.I * (Fibre.ph k 1 - 1)) • ((2 * Fibre.ph k (-1)) • ebK - ccK)) := by
  have h := isGen_fibK (tlB d) k (enV_mem_Loc (-2)) (Kf_le_H0 enV_mem_Kf)
  have e1 : fibK k (enV (d := d) (-2)) = enK := Subtype.ext (fib_of_Kf k enV_mem_Kf)
  have e2 : fibK k ((tlB d).Kfun (enV (d := d) (-2))) =
      (Complex.I * (Fibre.ph k 1 - 1)) • ((2 * Fibre.ph k (-1)) • ebK - ccK) := by
    apply Subtype.ext
    rw [coe_fibK, fib_Kfun_enV]
    simp only [Submodule.coe_smul, Submodule.coe_sub, enK, ebK, ccK]
    have hp := ph_mul_ph_neg k
    linear_combination (norm := module) (-2 * Complex.I) • (hp • ebV (d := d) (-1))
  rw [e1, e2] at h
  exact h

/-- **eq:VE**: `Ẽ ∈ Ran P`, i.e. `K(0)Ẽ = 0`. -/
theorem enK_mem_kerK0 : enK (d := d) ∈ kerK0 (tlB d) := by
  rw [mem_kerK0_iff]
  have h := isGen_enK (d := d) 0
  rwa [ph_zero_left, ph_zero_left, sub_self, mul_zero, zero_smul] at h

lemma ph_pi_one : Fibre.ph Real.pi 1 = -1 := by
  unfold Fibre.ph; push_cast; rw [mul_one]; exact Complex.exp_pi_mul_I

lemma ph_pi_neg_one : Fibre.ph Real.pi (-1) = -1 := by
  unfold Fibre.ph; push_cast
  rw [show (Real.pi : ℂ) * -1 * Complex.I = -(Real.pi * Complex.I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]; norm_num

lemma ph_half_pi_one : Fibre.ph (Real.pi / 2) 1 = Complex.I := by
  unfold Fibre.ph; push_cast; rw [mul_one]; exact Complex.exp_pi_div_two_mul_I

lemma ph_half_pi_neg_one : Fibre.ph (Real.pi / 2) (-1) = -Complex.I := by
  unfold Fibre.ph; push_cast
  rw [show (Real.pi / 2 : ℂ) * -1 * Complex.I = -(Real.pi / 2 * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- `K_+Ẽ = -iC̃` and `K_-Ẽ = -2iẽ`. -/
theorem Kp_Km_enK : Kp (tlB d) enK = -(Complex.I • ccK) ∧
    Km (tlB d) enK = -((2 * Complex.I) • ebK) := by
  have key : ∀ k : ℝ, (Fibre.ph k 1 - 1) • (Kp (tlB d) enK + Complex.I • ccK) +
      (Fibre.ph k (-1) - 1) • (Km (tlB d) enK + (2 * Complex.I) • ebK) = (0 : Kf d) := by
    intro k
    have h1 := (isGen_fib_iff (tlB d) k enK 0).1 ((mem_kerK0_iff _ _).1 enK_mem_kerK0)
    have h2 := (isGen_enK (d := d) k).unique h1
    rw [zero_add, Bk, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply] at h2
    have hp := ph_mul_ph_neg k
    linear_combination (norm := module) -h2 + (2 * Complex.I) • (hp • (ebK : Kf d))
  set X := Kp (tlB d) enK + Complex.I • ccK with hX
  set Y := Km (tlB d) enK + (2 * Complex.I) • ebK with hY
  have k1 := key Real.pi
  have k2 := key (Real.pi / 2)
  rw [ph_pi_one, ph_pi_neg_one] at k1
  rw [ph_half_pi_one, ph_half_pi_neg_one] at k2
  have hXY : X + Y = 0 := by
    have : X + Y = (-(1 / 2 : ℂ)) • ((-1 - 1 : ℂ) • X + (-1 - 1 : ℂ) • Y) := by module
    rw [this, k1, smul_zero]
  have hX0 : X = 0 := by
    have h : (2 * Complex.I) • X = 0 := by
      have : (2 * Complex.I) • X =
          ((Complex.I - 1) • X + (-Complex.I - 1) • Y) + (Complex.I + 1) • (X + Y) := by module
      rw [this, k2, hXY, smul_zero, add_zero]
    rcases smul_eq_zero.1 h with h | h
    · exact absurd h (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · exact h
  have hY0 : Y = 0 := by rw [hX0, zero_add] at hXY; exact hXY
  refine ⟨?_, ?_⟩
  · rw [hX, add_eq_zero_iff_eq_neg] at hX0; exact hX0
  · rw [hY, add_eq_zero_iff_eq_neg] at hY0; exact hY0

/-- **eq:VE**: `K'Ẽ = -(2ẽ - C̃)`. -/
theorem Kd_enK : Kd (tlB d) enK = -((2 : ℂ) • ebK - ccK) := by
  obtain ⟨h1, h2⟩ := Kp_Km_enK (d := d)
  rw [Kd, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, h1, h2]
  have hI : Complex.I * (2 * Complex.I) = -2 := by rw [mul_left_comm, Complex.I_mul_I]; ring
  rw [smul_sub, smul_neg, smul_neg, smul_smul, smul_smul, Complex.I_mul_I, hI]
  module

/-! ### Norms (lem:energy-current (iii)) -/

lemma norm_emb_sq {a : ℤ} {r : ℕ} (Y : Op d r) :
    ‖Setting.emb a r Y‖ ^ 2 = hs Y / (d : ℝ) ^ r := by
  rw [Setting.norm_emb, CurrentBound.nrmA, Real.sq_sqrt]
  · rfl
  · have := hs_eq_sum Y
    unfold hs at this
    rw [this]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)

/-- `‖Ẽ‖² = ‖𝓔_0‖² = 2(1 - d⁻²)`. -/
theorem norm_enK_sq : ‖enK (d := d)‖ ^ 2 = 2 * (1 - 1 / (d : ℝ) ^ 2) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  show ‖enV (d := d) (-2)‖ ^ 2 = _
  rw [enV_frame (b := -2) (L := 3) (m := 0) (by simp) (by norm_num), norm_emb_sq]
  have e : hs (Complex.I • (cm 0 : Op d 3)) = hs (cm 0 : Op d 3) := by
    unfold hs
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_smul]
    simp
  rw [e, hs_cm hd (by norm_num)]
  have : (d : ℝ) ^ 3 ≠ 0 := by positivity
  field_simp

/-- `‖2ẽ - C̃‖² = 8(1 - d⁻²)` (`ẽ ⊥ C̃`, lem:energy-current (iii)). -/
theorem norm_two_ebK_sub_ccK_sq :
    ‖(2 : ℂ) • ebK (d := d) - ccK‖ ^ 2 = 8 * (1 - 1 / (d : ℝ) ^ 2) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  show ‖(2 : ℂ) • ebV (d := d) (-1) - ccV (-2)‖ ^ 2 = _
  rw [ebV_frame (b := -3) (L := 4) (m := 2) (by norm_num) (by norm_num),
    ccV_frame (b := -3) (L := 4) (m := 0) (by norm_num) (by norm_num), ← Setting.emb_smul,
    ← Setting.emb_sub, norm_emb_sq, hs_two_bond_sub_cc hd (by norm_num) (by norm_num)]
  have : (d : ℝ) ^ 4 ≠ 0 := by positivity
  field_simp

end Kpz.Singlet

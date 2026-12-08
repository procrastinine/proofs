import Kpz.Noise.InfVolume

/-! Translation invariance and the Fourier series of the wave correlation (lem:noise-pd, its proof;
thm:noise-diffusion (ii)).

The rotations `j ↦ j + a` of the ring preserve the generator and the normalized trace, so
`τ(q_x e^{t𝓛} q_y) = τ(q_0 e^{t𝓛} q_{y-x})` (`ntrace_translate`). Hence the wave correlation
is the Fourier series of the ring correlations,
`F_L(k, t) = χ⁻¹ Σ_z e^{ikz} τ(q_0 e^{t𝓛} q_z)` for `k = 2πn/L` (`corrF_eq_sum`), the sum running
over the sites of the ring or, equivalently, over the window of integers `-L < 2z ≤ L`
(`corrF_eq_tsum`). -/

noncomputable section
open Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace Kpz.Noise

variable {d L : ℕ}

/-! ### Rotations of the ring -/

section Rot

variable [NeZero L]

omit [NeZero L] in
theorem rot_injective (a : Fin L) : Function.Injective fun j : Fin L => j + a :=
  add_left_injective a

theorem rot_next (a j : Fin L) :
    (fun j : Fin L => j + a) (next j) = next ((fun j : Fin L => j + a) j) := by
  simp only [next_eq]
  abel

theorem evolution_rot (J r t : ℝ) (a : Fin L) (Y : Op d L) :
    emb (fun j : Fin L => j + a) (evolution J r t Y) =
      evolution J r t (emb (fun j : Fin L => j + a) Y) := by
  rw [← evolS_univ, ← evolS_univ, emb_evolS (rot_injective a) J r (fun j _ => rot_next a j)]
  congr 1
  exact Finset.image_univ_of_surjective fun j => ⟨j - a, sub_add_cancel j a⟩

/-- **Translation invariance**: `τ(q_x e^{t𝓛} q_y) = τ(q_0 e^{t𝓛} q_{y-x})`. -/
theorem ntrace_translate [NeZero d] (J r t : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) (x y : Fin L) :
    ntrace (siteOp x q * evolution J r t (siteOp y q : Op d L)) =
      ntrace (siteOp (0 : Fin L) q * evolution J r t (siteOp (y - x) q : Op d L)) := by
  have he := rot_injective (L := L) x
  conv_rhs => rw [← ntrace_emb (d := d) he, emb_mul he, emb_siteOp he, evolution_rot,
    emb_siteOp he]
  simp only [zero_add, sub_add_cancel]

end Rot

/-! ### Linearity of the evolution -/

/-- The evolution `e^{t𝓛}` as a linear map. -/
def evolLin (J r t : ℝ) : Op d L →ₗ[ℂ] Op d L :=
  opEquiv.symm.toLinearMap ∘ₗ (semi J r t : Crd d L →L[ℂ] Crd d L).toLinearMap ∘ₗ
    opEquiv.toLinearMap

theorem evolLin_apply (J r t : ℝ) (X : Op d L) : evolLin J r t X = evolution J r t X := by
  rw [evolution_eq]
  rfl

/-! ### The Fourier series of the wave correlation -/

/-- The phase `e^{ikx}` at the wave number `k = 2πn/L` depends only on `x mod L`. -/
theorem exp_waveNumber_congr (L : ℕ) [NeZero L] (n : ℤ) {a b : ℤ} (h : a % L = b % L) :
    Complex.exp (Complex.I * waveNumber L n * a) = Complex.exp (Complex.I * waveNumber L n * b) := by
  obtain ⟨m, hm⟩ : (L : ℤ) ∣ a - b := Int.ModEq.dvd (show Int.ModEq L b a from h.symm)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have ha : (a : ℂ) = b + L * m := by
    have : a = b + L * m := by linarith
    exact_mod_cast this
  have e : Complex.I * waveNumber L n * a =
      Complex.I * waveNumber L n * b + ((n * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    unfold waveNumber
    rw [ha]
    push_cast
    field_simp
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem ip_sum_siteOp {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (a b : Fin L → ℂ)
    (Y : Fin L → Op d L) :
    ip (∑ x, a x • siteOp x q) (∑ y, b y • Y y) =
      ∑ x, ∑ y, conj (a x) * b y * ntrace (siteOp x q * Y y) := by
  unfold ip
  rw [conjTranspose_sum, Finset.sum_mul, ntrace_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_smul, siteOp_conjTranspose, hq, Finset.mul_sum, ntrace_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ntrace_smul, Complex.star_def]

theorem corrL_congr [NeZero L] (q : Matrix (Fin d) (Fin d) ℂ) (J r t : ℝ) {a b : ℤ}
    (h : site L a = site L b) : corrL L q J r t a = corrL L q J r t b := by
  unfold corrL
  rw [h]

/-- **The wave correlation is the Fourier series of the ring correlations**:
`F_L(k, t) = Σ_z e^{ikz} τ(q_0 e^{t𝓛} q_z) / χ` for `k = 2πn/L`. -/
theorem corrF_eq_sum [NeZero L] [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q)
    (hq0 : q ≠ 0) (J r t : ℝ) (n : ℤ) :
    corrF L q J r (waveNumber L n) t =
      ∑ z : Fin L, Complex.exp (Complex.I * waveNumber L n * (z.val : ℤ)) *
        corrL L q J r t (z.val : ℤ) := by
  set k := waveNumber L n with hk
  set c : ℂ := ((1 / √(L * susceptibility q) : ℝ) : ℂ) with hc
  set e : Fin L → ℂ := fun x => Complex.exp (Complex.I * k * (x.val : ℕ)) with he
  have hw : (wave L q k : Op d L) = ∑ x, (c * e x) • siteOp x q := by
    unfold wave
    rw [Finset.smul_sum]
    simp only [smul_smul, he, hc]
  have hev : evolution J r t (wave L q k : Op d L) =
      ∑ y, (c * e y) • evolution J r t (siteOp y q : Op d L) := by
    rw [← evolLin_apply, hw, map_sum]
    simp only [map_smul, evolLin_apply]
  unfold corrF
  rw [hev, hw, ip_sum_siteOp hq]
  have hcc : conj c = c := by rw [hc, Complex.conj_ofReal]
  have hphase : ∀ x z : Fin L, conj (e x) * e (z + x) =
      Complex.exp (Complex.I * k * (z.val : ℤ)) := by
    intro x z
    rw [he]
    simp only []
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have h1 : (starRingEnd ℂ) (Complex.I * k * ((x.val : ℕ) : ℂ)) + Complex.I * k *
        (((z + x).val : ℕ) : ℂ) = Complex.I * k * ((((z + x).val : ℤ) - (x.val : ℤ) : ℤ) : ℂ) := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
      push_cast
      ring
    rw [h1, hk]
    apply exp_waveNumber_congr
    rw [Fin.val_add]
    push_cast
    rw [Int.sub_emod, Int.emod_emod_of_dvd _ dvd_rfl, ← Int.sub_emod]
    congr 1
    ring
  have hinner : ∀ x : Fin L, ∑ y, conj (c * e x) * (c * e y) *
      ntrace (siteOp x q * evolution J r t (siteOp y q : Op d L)) =
      c * c * ∑ z : Fin L, Complex.exp (Complex.I * k * (z.val : ℤ)) *
        ntrace (siteOp (0 : Fin L) q * evolution J r t (siteOp z q : Op d L)) := by
    intro x
    rw [← Equiv.sum_comp (Equiv.addRight x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.coe_addRight]
    rw [ntrace_translate, add_sub_cancel_right, map_mul, hcc, ← hphase x z]
    ring
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold corrL
  rw [site_natCast_val]
  have hχ := susceptibility_pos hq hq0
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hcsq : (L : ℂ) * (c * c) = 1 / (susceptibility q : ℂ) := by
    rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    have hs : √(L * susceptibility q) * √(L * susceptibility q) = L * susceptibility q :=
      Real.mul_self_sqrt (by positivity)
    have hs0 : √(L * susceptibility q) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  rw [← mul_assoc, hcsq]
  ring

/-! ### The window of integers -/

/-- The window `{x ∈ ℤ : -L < 2x ≤ L}` of representatives of the sites of the ring. -/
def ringWindow (L : ℕ) : Finset ℤ :=
  (Finset.Icc (-(L : ℤ)) L).filter fun x => -(L : ℤ) < 2 * x ∧ 2 * x ≤ L

theorem mem_window {x : ℤ} : x ∈ ringWindow L ↔ -(L : ℤ) < 2 * x ∧ 2 * x ≤ L := by
  unfold ringWindow
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h => h.2, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩

theorem mem_window_of_le {x : ℤ} (h : 2 * |x| + 1 ≤ L) : x ∈ ringWindow L := by
  rw [mem_window]
  rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

theorem abs_le_of_mem_window {x : ℤ} (h : x ∈ ringWindow L) : 2 * |x| ≤ L := by
  rw [mem_window] at h
  rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- The representative in the window of a site of the ring. -/
def rep (z : Fin L) : ℤ := if 2 * (z.val : ℤ) ≤ L then z.val else (z.val : ℤ) - L

theorem rep_mem (z : Fin L) : rep z ∈ ringWindow L := by
  rw [mem_window]
  have hz := z.isLt
  unfold rep
  split_ifs with h <;> omega

theorem rep_emod (z : Fin L) : rep z % L = (z.val : ℤ) % L := by
  unfold rep
  split_ifs
  · rfl
  · rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ dvd_rfl]

theorem site_rep [NeZero L] (z : Fin L) : site L (rep z) = z := by
  rw [← site_natCast_val z, site_eq_iff, rep_emod, site_natCast_val]

theorem rep_site [NeZero L] {x : ℤ} (hx : x ∈ ringWindow L) : rep (site L x) = x := by
  rw [mem_window] at hx
  have hv := site_val (L := L) x
  have hL : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  unfold rep
  rcases le_or_gt 0 x with h0 | h0
  · have hm : x % L = x := Int.emod_eq_of_lt h0 (by omega)
    rw [hm] at hv
    rw [hv]
    split_ifs <;> omega
  · have hm : x % L = x + L := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm] at hv
    rw [hv]
    split_ifs <;> omega

/-- The wave correlation as a sum over the window of integers. -/
theorem corrF_eq_sum_window [NeZero L] [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q)
    (hq0 : q ≠ 0) (J r t : ℝ) (n : ℤ) :
    corrF L q J r (waveNumber L n) t =
      ∑ x ∈ ringWindow L, Complex.exp (Complex.I * waveNumber L n * x) * corrL L q J r t x := by
  rw [corrF_eq_sum hq hq0]
  refine Finset.sum_nbij' rep (site L) (fun z _ => rep_mem z) (fun _ _ => Finset.mem_univ _)
    (fun z _ => site_rep z) (fun x hx => rep_site hx) fun z _ => ?_
  rw [exp_waveNumber_congr L n (rep_emod z).symm,
    corrL_congr q J r t (by rw [site_rep, site_natCast_val])]

/-- The wave correlation as a series over `ℤ`, the terms outside the window being `0`. -/
theorem corrF_eq_tsum [NeZero L] [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q)
    (hq0 : q ≠ 0) (J r t : ℝ) (n : ℤ) :
    corrF L q J r (waveNumber L n) t =
      ∑' x : ℤ, if x ∈ ringWindow L then
        Complex.exp (Complex.I * waveNumber L n * x) * corrL L q J r t x else 0 := by
  rw [corrF_eq_sum_window hq hq0, tsum_eq_sum (s := ringWindow L) fun x hx => ite_eq_right hx]
  exact Finset.sum_congr rfl fun x hx => (ite_eq_left hx).symm

end Kpz.Noise

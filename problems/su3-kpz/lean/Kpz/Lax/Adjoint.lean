import Kpz.Lax.Ideal
import Kpz.Estimates

/-!
# lem:adjoint-scalar and the diagonal-block hypothesis of prop:block

With `N = s + 1` phases, `z = cz e k`, `n = |z|²`, `h_z = 2zz^* - n`, `κ = s! N_A/(d(d+1))`:

* `Ec_quart` — `E[n^{s-2} z_a z_e z̄_c z̄_b] = ([a=c][e=b] + [a=b][e=c]) κ`;
* `EcM_hqh` — `E[n^{s-2} h_z q h_z] = s! N_A c_d q` for traceless `q`, `c_d = (d-3)/(d+1)`;
* `Mc_adj` — lem:adjoint-scalar: `𝓜_S` acts as `c_d` on every `U(d)`-equivariant family
  `q ↦ Y(q)` (traceless `q`) acting trivially off `S`;
* `hH2_Fc` — the diagonal blocks (Step 2 of prop:block):
  `‖P_S 𝒯_S z - c_d z‖ ≤ (4J/√(s+1)) ‖z‖` for `z ∈ 𝒜_I ∩ Ran P_S`, `|S| ≤ J`, `2J < s`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open MeasureTheory Matrix Finset

namespace Kpz.Lax

open Kpz.CurrentBound

variable {d s r : ℕ} [NeZero d]

/-! ### Fourth moments -/

lemma prod_pow_bump (w : Fin d → ℂ) (α : Fin d → ℕ) (b : Fin d) :
    ∏ x, w x ^ (bump α b x) = w b * ∏ x, w x ^ α x := by
  simp only [bump, pow_add, Finset.prod_mul_distrib]
  rw [mul_comm]; congr 1
  rw [Finset.prod_eq_single b]
  · simp
  · intro x _ hx; simp [hx]
  · simp

lemma mono4 (z : Fin d → ℂ) (a e c b : Fin d) :
    ∏ x, z x ^ (bump (bump 0 a) e x) * star (z x) ^ (bump (bump 0 c) b x)
      = z a * z e * (star (z c) * star (z b)) := by
  rw [Finset.prod_mul_distrib]
  simp only [prod_pow_bump, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
  ring

lemma bump2_le (a e x : Fin d) : bump (bump 0 a) e x ≤ 2 := by
  simp only [bump, Pi.zero_apply]; split_ifs <;> omega

lemma bump2_eq_iff (a e c b : Fin d) :
    bump (bump 0 a) e = bump (bump 0 c) b ↔ (a = c ∧ e = b) ∨ (a = b ∧ e = c) := by
  constructor
  · intro h
    have key : ∀ x, ((if x = a then 1 else 0) + (if x = e then 1 else 0) : ℕ)
        = (if x = c then 1 else 0) + (if x = b then 1 else 0) := fun x => by
      have := congrFun h x; simpa [bump] using this
    by_cases hac : a = c
    · left; refine ⟨hac, ?_⟩
      have := key e; subst hac
      by_contra hne; simp [hne] at this
    · by_cases hab : a = b
      · right; refine ⟨hab, ?_⟩
        have := key e; subst hab
        by_contra hne; simp [hne] at this
      · exfalso; have := key a; simp [hac, hab] at this
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · funext x; simp only [bump, Pi.zero_apply, zero_add]; exact add_comm _ _

lemma Mom_two (hs : 2 ≤ s) (a e : Fin d) :
    Mom d (s - 2) (bump (bump 0 a) e) * ((d : ℝ) * ((d : ℝ) + 1))
      = (if a = e then 2 else 1) * Mom d s 0 := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hsum : ∑ x, bump (bump 0 a) e x = 2 := by
    simp [bump, Finset.sum_add_distrib]
  have hprod : ∏ x, ((bump (bump 0 a) e x).factorial : ℝ) = if a = e then 2 else 1 := by
    by_cases hae : a = e
    · subst hae
      rw [if_pos rfl, Finset.prod_eq_single a]
      · simp [bump]
      · intro x _ hx; simp [bump, hx]
      · simp
    · rw [if_neg hae]
      refine Finset.prod_eq_one fun x _ => ?_
      have : bump (bump 0 a) e x ≤ 1 := by
        simp only [bump, Pi.zero_apply, zero_add]
        split_ifs with h1 h2 <;> simp_all
      rw [Nat.factorial_eq_one.mpr this, Nat.cast_one]
  unfold Mom
  rw [hsum, hprod]
  simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.factorial_zero, Nat.cast_one,
    Finset.prod_const_one, add_zero, zero_add, one_mul]
  have e1 : s - 2 + 2 + d - 1 = s + d - 1 := by omega
  have e2 : 2 + d - 1 = (d - 1) + 1 + 1 := by omega
  rw [e1, e2, Nat.factorial_succ, Nat.factorial_succ]
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  have hf : (0 : ℝ) < ((d - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  push_cast
  rw [hd1]
  field_simp [hd0] <;> ring

/-- `E[n^{s-2} z_a z_e z̄_c z̄_b] = ([a=c][e=b] + [a=b][e=c]) s! N_A/(d(d+1))`. -/
theorem Ec_quart (hs : 2 ≤ s) (a e c b : Fin d) :
    Ec (s + 1) (fun x k => ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 2) *
      (cz (s + 1) x k a * cz (s + 1) x k e * (star (cz (s + 1) x k c) * star (cz (s + 1) x k b))))
      = ((if a = c ∧ e = b then 1 else 0) + (if a = b ∧ e = c then 1 else 0)) *
        ((cA d s : ℂ) / ((d : ℂ) * ((d : ℂ) + 1))) := by
  have h := Ec_mono (d := d) (N := s + 1) (Nat.succ_pos s) (s - 2) (bump (bump 0 a) e)
    (bump (bump 0 c) b) (fun x => by have := bump2_le a e x; omega)
    (fun x => by have := bump2_le c b x; omega)
  simp only [mono4] at h
  rw [h]
  have hM := Mom_two hs a e
  have hdd : ((d : ℝ) * ((d : ℝ) + 1)) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  have hMv : Mom d (s - 2) (bump (bump 0 a) e)
      = (if a = e then 2 else 1) * Mom d s 0 / ((d : ℝ) * ((d : ℝ) + 1)) := by
    exact (eq_div_iff hdd).mpr hM
  rw [cA_eq_Mom]
  by_cases h1 : a = c ∧ e = b <;> by_cases h2 : a = b ∧ e = c
  · have hae : a = e := h1.1.trans h2.2.symm
    rw [if_pos ((bump2_eq_iff a e c b).mpr (Or.inl h1)), hMv, if_pos hae, if_pos h1, if_pos h2]
    push_cast; ring
  · have hae : a ≠ e := fun hae => h2 ⟨hae.trans h1.2, hae.symm.trans h1.1⟩
    rw [if_pos ((bump2_eq_iff a e c b).mpr (Or.inl h1)), hMv, if_neg hae, if_pos h1, if_neg h2]
    push_cast; ring
  · have hae : a ≠ e := fun hae => h1 ⟨hae.trans h2.2, hae.symm.trans h2.1⟩
    rw [if_pos ((bump2_eq_iff a e c b).mpr (Or.inr h2)), hMv, if_neg hae, if_neg h1, if_pos h2]
    push_cast; ring
  · rw [if_neg (by rw [bump2_eq_iff]; tauto), if_neg h1, if_neg h2]
    simp

lemma niceK_quart (a e c b : Fin d) (n : ℕ) :
    NiceK (N := s + 1) (fun x k => ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ n *
      (cz (s + 1) x k a * cz (s + 1) x k e * (star (cz (s + 1) x k c) * star (cz (s + 1) x k b)))) :=
  fun k => ((nice_nr k).pow n).mul (((nice_cz k a).mul (nice_cz k e)).mul
    ((nice_star_cz k c).mul (nice_star_cz k b)))

/-- `E[n^{s-1} z_a z̄_c] = [a=c] s! N_A/d`. -/
theorem Ec_quad (hs : 2 ≤ s) (a c : Fin d) :
    Ec (s + 1) (fun x k => ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 1) *
      (cz (s + 1) x k a * star (cz (s + 1) x k c)))
      = if a = c then (cA d s : ℂ) / d else 0 := by
  have hpt : ∀ x k, ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 1) *
      (cz (s + 1) x k a * star (cz (s + 1) x k c))
      = ∑ f, ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 2) *
        (cz (s + 1) x k a * cz (s + 1) x k f * (star (cz (s + 1) x k c) * star (cz (s + 1) x k f))) := by
    intro x k
    have e1 : s - 1 = s - 2 + 1 := by omega
    have hn := nr_ofReal (cz (s + 1) x k)
    have : ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 1) * (cz (s + 1) x k a * star (cz (s + 1) x k c))
        = ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 2) * (cz (s + 1) x k a * star (cz (s + 1) x k c))
          * ∑ f, star (cz (s + 1) x k f) * cz (s + 1) x k f := by
      rw [← hn, e1, pow_succ]; ring
    rw [this, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f _; ring
  rw [Ec_congr hpt, Ec_sum _ (fun f _ => niceK_quart a f c f _)]
  rw [Finset.sum_congr rfl (fun f _ => Ec_quart hs a f c f)]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hd1 : (d : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  by_cases hac : a = c
  · subst hac
    rw [if_pos rfl]
    have hsum : ∀ f : Fin d, ((if a = a ∧ f = f then (1 : ℂ) else 0) + (if a = f ∧ f = a then 1 else 0))
        * ((cA d s : ℂ) / ((d : ℂ) * ((d : ℂ) + 1)))
        = ((cA d s : ℂ) / ((d : ℂ) * ((d : ℂ) + 1)))
          + (if a = f then ((cA d s : ℂ) / ((d : ℂ) * ((d : ℂ) + 1))) else 0) := by
      intro f; by_cases h : a = f
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl (fun f _ => hsum f), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
      nsmul_eq_mul]
    field_simp <;> ring
  · rw [if_neg hac]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [if_neg (fun h => hac h.1), if_neg (fun h => hac (h.1.trans h.2))]
    simp

/-! ### The ideal channel on the adjoint representation of one site -/

-- `c_d = (d-3)/(d+1)` is `Kpz.cd` (Kpz/Defs.lean).

lemma hz_q_hz (z : Fin d → ℂ) (q : Matrix (Fin d) (Fin d) ℂ) :
    hz z * q * hz z = (4 : ℂ) • (Pz z * q * Pz z) - ((2 : ℂ) * ((nr z : ℝ) : ℂ)) • (Pz z * q)
      - ((2 : ℂ) * ((nr z : ℝ) : ℂ)) • (q * Pz z) + (((nr z : ℝ) : ℂ) ^ 2) • q := by
  unfold hz
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_sub, smul_smul]
  module

lemma PqP_apply (z : Fin d → ℂ) (q : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    (Pz z * q * Pz z) a b = ∑ e, ∑ c, q c e * (z a * z e * (star (z c) * star (z b))) := by
  simp only [Pz, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro e _
  apply Finset.sum_congr rfl; intro c _
  ring

lemma niceM_P (n : ℕ) :
    NiceM (d := d) (N := s + 1)
      (fun x k => ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ n • Pz (cz (s + 1) x k)) :=
  NiceMat.toM fun k => NiceMat.smul ((nice_nr k).pow _) (niceMat_Pz k)

/-- `E[n^{s-1} P_z] = (s! N_A/d) 1`. -/
lemma EcM_P (hs : 2 ≤ s) :
    EcM (N := s + 1) (fun x k => ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 1) • Pz (cz (s + 1) x k))
      = ((cA d s : ℂ) / d) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext a c
  simp only [EcM, of_apply, Matrix.smul_apply, smul_eq_mul, Pz, vecMulVec_apply, Pi.star_apply]
  rw [Ec_quad hs, Matrix.one_apply]
  split_ifs <;> simp

/-- `E[n^{s-2} P_z q P_z] = κ (q + Tr q)`. -/
lemma EcM_PqP (hs : 2 ≤ s) (q : Matrix (Fin d) (Fin d) ℂ) :
    EcM (N := s + 1) (fun x k => ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 2) •
      (Pz (cz (s + 1) x k) * q * Pz (cz (s + 1) x k)))
      = ((cA d s : ℂ) / ((d : ℂ) * ((d : ℂ) + 1))) • (q + trace q • 1) := by
  ext a b
  simp only [EcM, of_apply, Matrix.smul_apply, smul_eq_mul, PqP_apply, Finset.mul_sum]
  have hpt : ∀ x k, ∑ e, ∑ c, ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 2) * (q c e *
      (cz (s + 1) x k a * cz (s + 1) x k e * (star (cz (s + 1) x k c) * star (cz (s + 1) x k b))))
      = ∑ e, ∑ c, q c e * (((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 2) *
      (cz (s + 1) x k a * cz (s + 1) x k e * (star (cz (s + 1) x k c) * star (cz (s + 1) x k b)))) := by
    intro x k
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro c _
    ring
  rw [Ec_congr hpt, Ec_sum _ (fun e _ => fun k => nice_sum _ fun c _ =>
    (niceK_quart a e c b _ k).const_mul _)]
  simp_rw [Ec_sum _ (fun c _ => fun k => (niceK_quart a _ c b _ k).const_mul _), Ec_const_mul,
    Ec_quart hs]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace,
    diag_apply]
  simp only [mul_add, add_mul, ite_and, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hab : a = b
  · subst hab; simp only [if_true]; rw [Finset.mul_sum]; ring_nf
    congr 1; apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_ite_eq]; simp
  · simp only [hab, if_false, Finset.sum_const_zero]; ring_nf

lemma hqh_pt (hs : 2 ≤ s) (z : Fin d → ℂ) (q : Matrix (Fin d) (Fin d) ℂ) :
    ((nr z : ℝ) : ℂ) ^ (s - 2) • (hz z * q * hz z)
      = (4 : ℂ) • (((nr z : ℝ) : ℂ) ^ (s - 2) • (Pz z * q * Pz z))
        - (2 : ℂ) • ((((nr z : ℝ) : ℂ) ^ (s - 1) • Pz z) * q)
        - (2 : ℂ) • (q * (((nr z : ℝ) : ℂ) ^ (s - 1) • Pz z))
        + ((nr z : ℝ) : ℂ) ^ s • q := by
  have hp1 : ((nr z : ℝ) : ℂ) ^ (s - 1) = ((nr z : ℝ) : ℂ) ^ (s - 2) * ((nr z : ℝ) : ℂ) := by
    rw [← pow_succ]; congr 1; omega
  have hp2 : ((nr z : ℝ) : ℂ) ^ s = ((nr z : ℝ) : ℂ) ^ (s - 2) * ((nr z : ℝ) : ℂ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [hz_q_hz, hp1, hp2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul]
  module

/-- `E[n^{s-2} h_z q h_z] = s! N_A c_d q` for traceless `q`. -/
theorem EcM_hqh (hs : 2 ≤ s) {q : Matrix (Fin d) (Fin d) ℂ} (hq : trace q = 0) :
    EcM (N := s + 1) (fun x k => ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 2) •
      (hz (cz (s + 1) x k) * q * hz (cz (s + 1) x k)))
      = ((cA d s * cd d : ℝ) : ℂ) • q := by
  have hNP1 := niceM_P (d := d) (s := s) (s - 1)
  have hNPqP : NiceM (d := d) (N := s + 1) (fun x k => ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 2) •
      (Pz (cz (s + 1) x k) * q * Pz (cz (s + 1) x k))) :=
    NiceMat.toM fun k => NiceMat.smul ((nice_nr k).pow _)
      (((niceMat_Pz k).mul (niceMat_const q)).mul (niceMat_Pz k))
  have hNPq : NiceM (d := d) (N := s + 1) (fun x k =>
      (((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 1) • Pz (cz (s + 1) x k)) * q) :=
    NiceMat.toM fun k => (NiceMat.smul ((nice_nr k).pow _) (niceMat_Pz k)).mul (niceMat_const q)
  have hNqP : NiceM (d := d) (N := s + 1) (fun x k =>
      q * (((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 1) • Pz (cz (s + 1) x k))) :=
    NiceMat.toM fun k => (niceMat_const q).mul (NiceMat.smul ((nice_nr k).pow _) (niceMat_Pz k))
  have hNq : NiceM (d := d) (N := s + 1) (fun x k => ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ s • q) :=
    NiceMat.toM fun k => NiceMat.smul ((nice_nr k).pow _) (niceMat_const q)
  have hsm : ∀ (c : ℂ) {F : (Fin d → ℝ) → (Fin d → Fin (s + 1)) → Matrix (Fin d) (Fin d) ℂ},
      NiceM F → NiceM (fun x k => c • F x k) := by
    intro c F hF i j k
    simp only [Matrix.smul_apply, smul_eq_mul]; exact (hF i j k).const_mul c
  have hadd : ∀ {F G : (Fin d → ℝ) → (Fin d → Fin (s + 1)) → Matrix (Fin d) (Fin d) ℂ},
      NiceM F → NiceM G → EcM (fun x k => F x k + G x k) = EcM F + EcM G := by
    intro F G hF hG
    ext i j; simp only [EcM, of_apply, Matrix.add_apply]; exact Ec_add (hF i j) (hG i j)
  have hsubN : ∀ {F G : (Fin d → ℝ) → (Fin d → Fin (s + 1)) → Matrix (Fin d) (Fin d) ℂ},
      NiceM F → NiceM G → NiceM (fun x k => F x k - G x k) := by
    intro F G hF hG i j k
    simp only [Matrix.sub_apply]; exact (hF i j k).sub (hG i j k)
  rw [EcM_congr (fun x k => hqh_pt hs (cz (s + 1) x k) q)]
  rw [hadd (hsubN (hsubN (hsm 4 hNPqP) (hsm 2 hNPq)) (hsm 2 hNqP)) hNq,
    EcM_sub (hsubN (hsm 4 hNPqP) (hsm 2 hNPq)) (hsm 2 hNqP), EcM_sub (hsm 4 hNPqP) (hsm 2 hNPq),
    EcM_smul, EcM_smul, EcM_smul]
  have h1 := EcM_lin (LinearMap.mulRight ℂ q) hNP1
  have h2 := EcM_lin (LinearMap.mulLeft ℂ q) hNP1
  simp only [LinearMap.mulRight_apply, LinearMap.mulLeft_apply] at h1 h2
  have h3 : EcM (d := d) (N := s + 1) (fun x k => ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ s • q)
      = (cA d s : ℂ) • q := by
    ext i j
    simp only [EcM, of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Ec_mul_const, Ec_nr_pow]
  rw [h1, h2, h3, EcM_PqP hs, EcM_P hs, hq, zero_smul, add_zero, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hd1 : (d : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  unfold cd
  push_cast
  simp only [smul_smul, ← sub_smul, ← add_smul]
  congr 1
  field_simp <;> ring

/-! ### `𝓜_S` on equivariant families (lem:adjoint-scalar) -/

lemma tpS_conjTranspose (S : Finset (Fin r)) (g : Matrix (Fin d) (Fin d) ℂ) :
    (tpS S g : Matrix (Cfg d r) (Cfg d r) ℂ)ᴴ = tpS S gᴴ := by
  unfold tpS; rw [tpv_conjTranspose]
  refine congrArg tpv (funext fun i => ?_)
  split_ifs <;> simp

lemma tpS_comm_compl (S : Finset (Fin r)) (g h : Matrix (Fin d) (Fin d) ℂ) :
    (tpS S g : Matrix (Cfg d r) (Cfg d r) ℂ) * tpS Sᶜ h = tpS Sᶜ h * tpS S g := by
  unfold tpS; rw [tpv_mul, tpv_mul]
  refine congrArg tpv (funext fun i => ?_)
  by_cases hi : i ∈ S <;> simp [hi]

lemma tpS_unitary (S : Finset (Fin r)) {g : Matrix (Fin d) (Fin d) ℂ} (hg : gᴴ * g = 1) :
    (tpS S g : Matrix (Cfg d r) (Cfg d r) ℂ)ᴴ * tpS S g = 1 := by
  rw [tpS_conjTranspose]; unfold tpS; rw [tpv_mul, ← tpv_one]
  refine congrArg tpv (funext fun i => ?_)
  split_ifs <;> simp [hg]

/-- If `Y` acts trivially off `S`, conjugation by `g^{⊗S}` equals conjugation by `g^{⊗r}`. -/
lemma conj_tpS_eq (S : Finset (Fin r)) {Y : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hY : ∀ j ∉ S, (siteMU j).Comm Y) {g : Matrix (Fin d) (Fin d) ℂ} (hg : gᴴ * g = 1) :
    (tpS S g)ᴴ * Y * tpS S g = (tp g)ᴴ * Y * tp g := by
  have hC : Y * tpS Sᶜ g = tpS Sᶜ g * Y := by
    unfold tpS
    exact comm_tpv Sᶜ (fun j hj => hY j (Finset.mem_compl.mp hj)) _
      (fun i hi => if_neg hi)
  have e1 : (tpS S g)ᴴ * Y * tpS S g * tpS Sᶜ g = tpS Sᶜ g * ((tpS S g)ᴴ * Y * tpS S g) := by
    rw [tpS_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [tpS_comm_compl S g g, ← Matrix.mul_assoc Y, hC, Matrix.mul_assoc,
      ← Matrix.mul_assoc (tpS S gᴴ), tpS_comm_compl S gᴴ g, Matrix.mul_assoc]
  rw [tp_eq_tpS_mul S g, conjTranspose_mul]
  symm
  calc (tpS Sᶜ g)ᴴ * (tpS S g)ᴴ * Y * (tpS S g * tpS Sᶜ g)
      = (tpS Sᶜ g)ᴴ * ((tpS S g)ᴴ * Y * tpS S g * tpS Sᶜ g) := by simp only [Matrix.mul_assoc]
    _ = (tpS Sᶜ g)ᴴ * (tpS Sᶜ g * ((tpS S g)ᴴ * Y * tpS S g)) := by rw [e1]
    _ = _ := by rw [← Matrix.mul_assoc, tpS_unitary Sᶜ hg, Matrix.one_mul]

/-- The integrand of `𝓜_S` on an equivariant family acting trivially off `S`. -/
lemma Mc_pt_eqv (hs : 2 ≤ s) (S : Finset (Fin r)) (hS : 2 * S.card < s)
    (Yq : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Cfg d r) (Cfg d r) ℂ)
    (heq : ∀ g : Matrix (Fin d) (Fin d) ℂ, g * gᴴ = 1 → ∀ q, Yq (g * q * gᴴ) = tp g * Yq q * tp gᴴ)
    (hloc : ∀ q, ∀ j ∉ S, (siteMU j).Comm (Yq q)) (z : Fin d → ℂ)
    (q : Matrix (Fin d) (Fin d) ℂ) :
    ((nr z : ℝ) : ℂ) ^ (s - 2 * S.card) • ((tpS S (hz z))ᴴ * Yq q * tpS S (hz z))
      = Yq (((nr z : ℝ) : ℂ) ^ (s - 2) • (hz z * q * hz z)) := by
  rw [Mc_pt S hS z, conj_tpS_eq S (hloc q) (gz_unitary z)]
  have hg := heq (gz z)ᴴ (by rw [conjTranspose_conjTranspose]; exact gz_unitary z) q
  rw [conjTranspose_conjTranspose, ← tp_conjTranspose] at hg
  rw [← hg, gz_conjTranspose, map_smul]
  by_cases h : nr z = 0
  · rw [hz_zero z h, h]
    have : s ≠ 0 := by omega
    simp [this]
  · have e : hz z * q * hz z = (((nr z : ℝ) : ℂ) ^ 2) • (gz z * q * gz z) := by
      rw [hz_eq z h]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1; ring
    rw [e, map_smul, smul_smul, ← pow_add, show s - 2 + 2 = s by omega]

/-- **lem:adjoint-scalar**: `𝓜_S` acts as `c_d = (d-3)/(d+1)` on the image of
traceless `q` under any `U(d)`-equivariant linear `q ↦ Y(q)` acting trivially off `S`. -/
theorem Mc_adj (hs : 2 ≤ s) (S : Finset (Fin r)) (hS : 2 * S.card < s)
    (Yq : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Cfg d r) (Cfg d r) ℂ)
    (heq : ∀ g : Matrix (Fin d) (Fin d) ℂ, g * gᴴ = 1 → ∀ q, Yq (g * q * gᴴ) = tp g * Yq q * tp gᴴ)
    (hloc : ∀ q, ∀ j ∉ S, (siteMU j).Comm (Yq q)) {q : Matrix (Fin d) (Fin d) ℂ}
    (hq : trace q = 0) :
    Mc (s := s) S (Yq q) = ((cd d : ℝ) : ℂ) • Yq q := by
  unfold Mc
  rw [EcM_congr (fun x k => Mc_pt_eqv hs S hS Yq heq hloc (cz (s + 1) x k) q)]
  have hN : NiceM (d := d) (N := s + 1) (fun x k => ((nr (cz (s + 1) x k) : ℝ) : ℂ) ^ (s - 2) •
      (hz (cz (s + 1) x k) * q * hz (cz (s + 1) x k))) :=
    NiceMat.toM fun k => NiceMat.smul ((nice_nr k).pow _)
      (((niceMat_hz k).mul (niceMat_const q)).mul (niceMat_hz k))
  rw [EcM_lin Yq hN, EcM_hqh hs hq, map_smul, smul_smul]
  congr 1
  have : (cA d s : ℂ) ≠ 0 := by exact_mod_cast cA_pos.ne'
  push_cast
  field_simp

/-! ### The diagonal blocks (Step 2 of prop:block) -/

lemma siteMU_comm_of {j : Fin r} {Y : Matrix (Cfg d r) (Cfg d r) ℂ}
    (h : ((Fc d s r).U j).Comm (siteHom (SymIdx d s) (Cfg d r) Y)) : (siteMU j).Comm Y := by
  intro a b
  have := h a b
  rw [Fc_U_E, ← map_mul, ← map_mul] at this
  rw [siteMU_E]
  exact siteHom_injective this

lemma ptrA_add (x y : Matrix (Big d s r) (Big d s r) ℂ) : ptrA (x + y) = ptrA x + ptrA y :=
  map_add (ptrAL (α := SymIdx d s) (β := Cfg d r)) x y

lemma ptrA_smul (a : ℂ) (x : Matrix (Big d s r) (Big d s r) ℂ) : ptrA (a • x) = a • ptrA x :=
  map_smul (ptrAL (α := SymIdx d s) (β := Cfg d r)) a x

lemma ptrA_zero : ptrA (0 : Matrix (Big d s r) (Big d s r) ℂ) = 0 :=
  map_zero (ptrAL (α := SymIdx d s) (β := Cfg d r))

lemma Yq_eqv {Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Big d s r) (Big d s r) ℂ}
    (hΦ : IsEqv d s r Φ) (S : Finset (Fin r)) (g : Matrix (Fin d) (Fin d) ℂ) (hg : g * gᴴ = 1)
    (q : Matrix (Fin d) (Fin d) ℂ) :
    ptrA ((Fc d s r).PS S (Φ (g * q * gᴴ))) = tp g * ptrA ((Fc d s r).PS S (Φ q)) * tp gᴴ := by
  rw [hΦ.2 g hg q, PS_conj hg]
  have hW : (Fc d s r).PS S (Φ q)
      = siteHom (SymIdx d s) (Cfg d r) (ptrA ((Fc d s r).PS S (Φ q))) :=
    VComm_eq_siteHom ((Fc d s r).VComm_PSl S (lI r) (hΦ.1 q))
  conv_lhs => rw [hW]
  unfold Gs
  rw [← map_mul, ← map_mul, ptrA_siteHom]

lemma Mc_add (S : Finset (Fin r)) (Y₁ Y₂ : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Mc (s := s) S (Y₁ + Y₂) = Mc (s := s) S Y₁ + Mc (s := s) S Y₂ := by
  unfold Mc
  rw [← smul_add]; congr 1
  ext i j
  simp only [EcM, of_apply, Matrix.add_apply]
  rw [← Ec_add (niceM_Mint S Y₁ i j) (niceM_Mint S Y₂ i j)]
  congr 1; funext x k
  simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.add_apply]

lemma Mc_smul (S : Finset (Fin r)) (a : ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Mc (s := s) S (a • Y) = a • Mc (s := s) S Y := by
  unfold Mc
  rw [smul_comm a]
  refine congrArg _ ?_
  rw [← EcM_smul]
  refine congrArg EcM (funext fun x => funext fun k => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]

lemma Mc_PS_Ac (hs : 2 ≤ s) (S : Finset (Fin r)) (hS : 2 * S.card < s)
    {z : Matrix (Big d s r) (Big d s r) ℂ} (hz : z ∈ Ac d s r) :
    Mc (s := s) S (ptrA ((Fc d s r).PS S z)) = ((cd d : ℝ) : ℂ) • ptrA ((Fc d s r).PS S z) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Φ, hΦ, q, hq, rfl⟩ := hx
    refine Mc_adj hs S hS (ptrAL ∘ₗ (Fc d s r).PS S ∘ₗ Φ) (fun g hg q => Yq_eqv hΦ S g hg q)
      (fun q j hj => ?_) hq
    show (siteMU j).Comm (ptrA ((Fc d s r).PS S (Φ q)))
    have hW : (Fc d s r).PS S (Φ q)
        = siteHom (SymIdx d s) (Cfg d r) (ptrA ((Fc d s r).PS S (Φ q))) :=
      VComm_eq_siteHom ((Fc d s r).VComm_PSl S (lI r) (hΦ.1 q))
    have hU := (Fc d s r).UComm_PS hj (Φ q)
    rw [hW] at hU
    exact siteMU_comm_of hU
  | zero =>
    rw [map_zero, ptrA_zero, smul_zero]
    have := Mc_smul (d := d) (s := s) S 0 (0 : Matrix (Cfg d r) (Cfg d r) ℂ)
    rwa [zero_smul, zero_smul] at this
  | add x y _ _ hx hy =>
    rw [map_add, ptrA_add, Mc_add, hx, hy, smul_add]
  | smul a x _ hx =>
    rw [map_smul, ptrA_smul, Mc_smul, hx, smul_comm]

/-- **Step 2 of prop:block** for the concrete frame (the hypothesis `hH2` of
`Frame.block_abstract`): for `z ∈ 𝒜_I` with `P_S z = z`, `|S| ≤ J`, `2J < s`,
`‖P_S 𝒯_S z - c_d z‖ ≤ (4J/√(s+1)) ‖z‖`. -/
theorem hH2_Fc (hs : 2 ≤ s) (J : ℕ) (hJ : 2 * J < s) (S : Finset (Fin r)) (hSJ : S.card ≤ J)
    {z : Matrix (Big d s r) (Big d s r) ℂ} (hz : z ∈ Ac d s r) (hPz : (Fc d s r).PS S z = z) :
    hn ((Fc d s r).PS S ((Fc d s r).chan S z) - ((cd d : ℝ) : ℂ) • z)
      ≤ 4 * J / Real.sqrt ((s : ℝ) + 1) * hn z := by
  have hS : 2 * S.card < s := by omega
  have hM := Mc_PS_Ac hs S hS hz
  rw [hPz] at hM
  obtain ⟨Y, rfl⟩ : ∃ Y, z = siteHom (SymIdx d s) (Cfg d r) Y :=
    ⟨_, VComm_eq_siteHom (Ac_VComm hz)⟩
  rw [ptrA_siteHom] at hM
  have e1 : (Fc d s r).PS S ((Fc d s r).chan S (siteHom (SymIdx d s) (Cfg d r) Y))
        - ((cd d : ℝ) : ℂ) • siteHom (SymIdx d s) (Cfg d r) Y
      = (Fc d s r).PS S ((Fc d s r).chan S (siteHom (SymIdx d s) (Cfg d r) Y)
        - ((cd d : ℝ) : ℂ) • siteHom (SymIdx d s) (Cfg d r) Y) := by
    rw [map_sub, map_smul, hPz]
  rw [e1]
  refine ((Fc d s r).hn_PS_le S _).trans ?_
  rw [chan_site, show ((cd d : ℝ) : ℂ) • siteHom (SymIdx d s) (Cfg d r) Y
      = siteHom (SymIdx d s) (Cfg d r) (((cd d : ℝ) : ℂ) • Y) from (map_smul _ _ _).symm,
    ← map_sub, hn_siteHom, hn_siteHom, ← hM]
  have hc := coh_channel (d := d) (s := s) S hS Y
  have hq : (0 : ℝ) ≤ Real.sqrt (Fintype.card (SymIdx d s)) := Real.sqrt_nonneg _
  have hY := hn_nonneg Y
  have hJ' : (S.card : ℝ) ≤ J := by exact_mod_cast hSJ
  calc Real.sqrt (Fintype.card (SymIdx d s)) * hn (Tc (s := s) S Y - Mc (s := s) S Y)
      ≤ Real.sqrt (Fintype.card (SymIdx d s)) * (4 * S.card / Real.sqrt ((s : ℝ) + 1) * hn Y) :=
        mul_le_mul_of_nonneg_left hc hq
    _ ≤ Real.sqrt (Fintype.card (SymIdx d s)) * (4 * J / Real.sqrt ((s : ℝ) + 1) * hn Y) := by
        gcongr
    _ = 4 * J / Real.sqrt ((s : ℝ) + 1) * (Real.sqrt (Fintype.card (SymIdx d s)) * hn Y) := by
        ring

import Kpz.Lax.Gauss

/-!
# The ideal reflection channel and lem:coherent-channel

With `N = s + 1` phases, `z = cz e k`, `h_z = 2zz^* - |z|² = |z|² g_z` and `ℓ = |S|`:

* `Mc S Y = (s! N_A)^{-1} E[|z|^{2(s-2ℓ)} (h_z^{⊗S})^* Y h_z^{⊗S}]`, which equals
  `(s! N_A)^{-1} E[|z|^{2s} (g_z^{⊗S})^* Y g_z^{⊗S}]` (`Mc_pt`) — the channel `𝓜_S` of
  eq:finite-channel, with `dξ` replaced by the coherent measure of `Kpz/Lax/Gauss.lean`.
* `coh_channel` — lem:coherent-channel: `‖𝒯_S Y - 𝓜_S Y‖ ≤ (4ℓ/√(s+1)) ‖Y‖` (Hilbert–Schmidt),
  for `2ℓ < s`, sites of `S` not necessarily adjacent.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open MeasureTheory Matrix Finset

namespace Kpz.Lax

open Kpz.CurrentBound

variable {d s r : ℕ} [NeZero d]

/-! ### Matrix-valued nice functions -/

section NiceMat

variable {N : ℕ}

/-- All entries nice. -/
def NiceMat {m m' : Type*} (G : (Fin d → ℝ) → Matrix m m' ℂ) : Prop :=
  ∀ i j, Nice (fun e => G e i j)

variable {m m' m'' : Type*} [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m']

lemma NiceMat.mul {A : (Fin d → ℝ) → Matrix m m' ℂ} {B : (Fin d → ℝ) → Matrix m' m'' ℂ}
    (hA : NiceMat A) (hB : NiceMat B) : NiceMat (fun e => A e * B e) := fun i j => by
  simp only [Matrix.mul_apply]; exact nice_sum _ (fun k _ => (hA i k).mul (hB k j))

lemma NiceMat.add {A B : (Fin d → ℝ) → Matrix m m' ℂ} (hA : NiceMat A) (hB : NiceMat B) :
    NiceMat (fun e => A e + B e) := fun i j => (hA i j).add (hB i j)

lemma NiceMat.sub {A B : (Fin d → ℝ) → Matrix m m' ℂ} (hA : NiceMat A) (hB : NiceMat B) :
    NiceMat (fun e => A e - B e) := fun i j => (hA i j).sub (hB i j)

lemma niceMat_const (A : Matrix m m' ℂ) : NiceMat (d := d) (fun _ => A) := fun i j => nice_const _

lemma NiceMat.smul {f : (Fin d → ℝ) → ℂ} {A : (Fin d → ℝ) → Matrix m m' ℂ} (hf : Nice f)
    (hA : NiceMat A) : NiceMat (fun e => f e • A e) := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul]; exact hf.mul (hA i j)

lemma NiceMat.conjTranspose {A : (Fin d → ℝ) → Matrix m m' ℂ} (hA : NiceMat A) :
    NiceMat (fun e => (A e)ᴴ) := fun i j => by
  simp only [conjTranspose_apply]; exact (hA j i).star

lemma NiceMat.trace {A : (Fin d → ℝ) → Matrix m m ℂ} (hA : NiceMat A) :
    Nice (fun e => Matrix.trace (A e)) := by
  simp only [Matrix.trace, diag_apply]; exact nice_sum _ (fun i _ => hA i i)

lemma NiceMat.tpS {r : ℕ} (S : Finset (Fin r)) {g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℂ}
    (hg : NiceMat g) : NiceMat (fun e => tpS S (g e)) := fun w w' => by
  unfold Kpz.CurrentBound.tpS tpv
  refine nice_prod _ (fun i _ => ?_)
  by_cases hi : i ∈ S
  · simp only [hi, if_true]; exact hg _ _
  · simp only [hi, if_false]; exact nice_const _

lemma NiceMat.toM {F : (Fin d → ℝ) → (Fin d → Fin N) → Matrix m m' ℂ}
    (h : ∀ k, NiceMat (fun e => F e k)) : NiceM F := fun i j k => h k i j

end NiceMat

lemma EcM_congr {N : ℕ} {m m' : Type*} {F G : (Fin d → ℝ) → (Fin d → Fin N) → Matrix m m' ℂ}
    (h : ∀ e k, F e k = G e k) : EcM F = EcM G := by
  have : F = G := funext fun e => funext fun k => h e k
  rw [this]

lemma EcM_sub {N : ℕ} {m m' : Type*} {F G : (Fin d → ℝ) → (Fin d → Fin N) → Matrix m m' ℂ}
    (hF : NiceM F) (hG : NiceM G) : EcM (fun e k => F e k - G e k) = EcM F - EcM G := by
  ext i j; simp only [EcM, of_apply, Matrix.sub_apply]; exact Ec_sub (hF i j) (hG i j)

lemma EcM_smul {N : ℕ} {m m' : Type*} (c : ℂ) (F : (Fin d → ℝ) → (Fin d → Fin N) → Matrix m m' ℂ) :
    EcM (fun e k => c • F e k) = c • EcM F := by
  ext i j; simp only [EcM, of_apply, Matrix.smul_apply, smul_eq_mul]; exact Ec_const_mul c _

lemma Ec_trace {N : ℕ} {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ)
    {G : (Fin d → ℝ) → (Fin d → Fin N) → Matrix m m ℂ} (hG : NiceM G) :
    trace (A * EcM G) = Ec N (fun e k => trace (A * G e k)) := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, EcM, of_apply]
  rw [Ec_sum _ (fun i _ => fun k => nice_sum _ (fun j _ => (nice_const _).mul (hG j i k)))]
  apply Finset.sum_congr rfl; intro i _
  rw [Ec_sum _ (fun j _ => fun k => (nice_const _).mul (hG j i k))]
  apply Finset.sum_congr rfl; intro j _
  rw [Ec_const_mul]

/-! ### Coherent data -/

/-- `h_z = 2zz^* - |z|² 1`. -/
def hz (z : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ := (2 : ℂ) • Pz z - ((nr z : ℝ) : ℂ) • 1

lemma hz_eq (z : Fin d → ℂ) (h : nr z ≠ 0) : hz z = ((nr z : ℝ) : ℂ) • gz z := by
  have h' : ((nr z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
  unfold hz gz
  rw [smul_sub, smul_smul, mul_div_cancel₀ _ h', smul_one_eq_diagonal]

lemma hz_zero (z : Fin d → ℂ) (h : nr z = 0) : hz z = 0 := by
  unfold hz; rw [Pz_zero_of_nr z h, h]; simp

lemma niceMat_Pz {N : ℕ} (k : Fin d → Fin N) : NiceMat (fun e => Pz (cz N e k)) := fun a b => by
  simp only [Pz, vecMulVec_apply, Pi.star_apply]; exact (nice_cz k a).mul (nice_star_cz k b)

lemma niceMat_hz {N : ℕ} (k : Fin d → Fin N) : NiceMat (fun e => hz (cz N e k)) := by
  unfold hz
  exact ((niceMat_Pz k).smul (nice_const 2)).sub ((niceMat_const 1).smul (nice_nr k))

lemma niceMat_Kz {N : ℕ} {β : Type*} [Fintype β] [DecidableEq β] (k : Fin d → Fin N) :
    NiceMat (fun e => Kz (β := β) (cohv (s := s) (cz N e k))) := fun x c => by
  simp only [Kz]
  split_ifs
  · exact nice_cohv k x.1
  · exact nice_const 0

/-- The constant `s! N_A`. -/
def cA (d s : ℕ) : ℝ := ((s.factorial * Fintype.card (SymIdx d s) : ℕ) : ℝ)

lemma cA_pos : 0 < cA d s := by
  unfold cA
  have : 0 < Fintype.card (SymIdx d s) := Fintype.card_pos
  exact_mod_cast Nat.mul_pos (Nat.factorial_pos s) this

/-- `E[|z|^{2s}] = s! N_A`. -/
lemma Ec_nr_pow : Ec (d := d) (s + 1) (fun e k => ((nr (cz (s + 1) e k) : ℝ) : ℂ) ^ s) = (cA d s : ℂ) := by
  have hpt : ∀ e k, ((nr (cz (s + 1) e k) : ℝ) : ℂ) ^ s
      = ∑ a : SymIdx d s, cohv (cz (s + 1) e k) a * star (cohv (cz (s + 1) e k) a) := by
    intro e k
    rw [← star_cohv_cohv, dotProduct]
    apply Finset.sum_congr rfl; intro a _; rw [Pi.star_apply, mul_comm]
  rw [Ec_congr hpt, Ec_sum _ (fun a _ => fun k => (nice_cohv k a).mul (nice_cohv k a).star)]
  simp_rw [Ec_cohv (Nat.lt_succ_self s), if_true, mul_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cA]; push_cast; ring

/-- `s! N_A = (s+d-1)!/(d-1)!`. -/
lemma cA_eq_Mom : cA d s = Mom d s 0 := by
  have h1 := Ec_nr_pow (d := d) (s := s)
  have h2 := Ec_mono (d := d) (N := s + 1) (Nat.succ_pos s) s 0 0 (fun _ => Nat.succ_pos s)
    (fun _ => Nat.succ_pos s)
  simp only [Pi.zero_apply, pow_zero, mul_one, Finset.prod_const_one, if_true] at h2
  rw [h1] at h2
  exact_mod_cast h2

/-! ### The channel `𝓜_S` -/

/-- `𝓜_S Y = (s! N_A)^{-1} E[|z|^{2(s-2ℓ)} (h_z^{⊗S})^* Y h_z^{⊗S}]`. -/
def Mc (S : Finset (Fin r)) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : Matrix (Cfg d r) (Cfg d r) ℂ :=
  ((cA d s : ℂ))⁻¹ • EcM (N := s + 1) (fun e k =>
    ((nr (cz (s + 1) e k) : ℝ) : ℂ) ^ (s - 2 * S.card) •
      ((tpS S (hz (cz (s + 1) e k)))ᴴ * Y * tpS S (hz (cz (s + 1) e k))))

lemma niceM_Mint (S : Finset (Fin r)) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    NiceM (N := s + 1) (fun e k => ((nr (cz (s + 1) e k) : ℝ) : ℂ) ^ (s - 2 * S.card) •
      ((tpS S (hz (cz (s + 1) e k)))ᴴ * Y * tpS S (hz (cz (s + 1) e k)))) :=
  NiceMat.toM fun k => NiceMat.smul ((nice_nr k).pow _)
    ((((niceMat_hz k).tpS S).conjTranspose.mul (niceMat_const Y)).mul ((niceMat_hz k).tpS S))

lemma tpS_smul (S : Finset (Fin r)) (c : ℂ) (g : Matrix (Fin d) (Fin d) ℂ) :
    tpS S (c • g) = c ^ S.card • tpS S g := by
  ext w w'
  simp only [tpS, tpv, Matrix.smul_apply, smul_eq_mul]
  have : ∀ i, (if i ∈ S then c • g else 1) (w i) (w' i)
      = (if i ∈ S then c else 1) * (if i ∈ S then g else 1) (w i) (w' i) := by
    intro i; by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [this]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- `|z|^{2(s-2ℓ)} (h^{⊗S})^* Y h^{⊗S} = |z|^{2s} (g^{⊗S})^* Y g^{⊗S}` for `2ℓ < s`. -/
lemma Mc_pt (S : Finset (Fin r)) (hs : 2 * S.card < s) (z : Fin d → ℂ)
    (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ((nr z : ℝ) : ℂ) ^ (s - 2 * S.card) • ((tpS S (hz z))ᴴ * Y * tpS S (hz z))
      = ((nr z : ℝ) : ℂ) ^ s • ((tpS S (gz z))ᴴ * Y * tpS S (gz z)) := by
  by_cases h : nr z = 0
  · rw [h]; push_cast
    rw [zero_pow (by omega), zero_pow (by omega), zero_smul, zero_smul]
  · rw [hz_eq z h, tpS_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, smul_smul, star_pow, Complex.star_def, Complex.conj_ofReal,
      ← pow_add, ← pow_add]
    congr 2; omega

/-! ### The comparison -/

lemma lI_filter_toFinset (S : Finset (Fin r)) : ((lI r).filter (· ∈ S)).toFinset = S := by
  ext j; simp [mem_lI]

lemma lI_filter_length (S : Finset (Fin r)) : ((lI r).filter (· ∈ S)).length = S.card := by
  rw [← List.toFinset_card_of_nodup ((lI_nodup r).filter _), lI_filter_toFinset]

lemma Tl_eq (z : Fin d → ℂ) (S : Finset (Fin r)) :
    Tl z ((lI r).filter (· ∈ S)) = Complex.I ^ S.card • tpS S (gz z) := by
  unfold Tl
  rw [lI_filter_length, tpS_list _ _ ((lI_nodup r).filter _), lI_filter_toFinset]

/-- `V_z = U_S (z^s ⊗ ·)`. -/
def Vz (S : Finset (Fin r)) (z : Fin d → ℂ) : Matrix (Big d s r) (Cfg d r) ℂ :=
  UG S * Kz (cohv z)

/-- `W_z = z^s ⊗ i^ℓ g_z^{⊗S}`. -/
def Wz (S : Finset (Fin r)) (z : Fin d → ℂ) : Matrix (Big d s r) (Cfg d r) ℂ :=
  Kz (cohv (s := s) z) * Tl z ((lI r).filter (· ∈ S))

lemma Wz_conj (S : Finset (Fin r)) (z : Fin d → ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (Wz (s := s) S z)ᴴ * siteHom (SymIdx d s) (Cfg d r) Y * Wz (s := s) S z
      = ((nr z : ℝ) : ℂ) ^ s • ((tpS S (gz z))ᴴ * Y * tpS S (gz z)) := by
  unfold Wz
  rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (siteHom (SymIdx d s) (Cfg d r) Y),
    siteHom_mul_Kz, Matrix.mul_assoc, ← Matrix.mul_assoc (Kz _)ᴴ, Kz_conj_mul, star_cohv_cohv,
    Tl_eq, Matrix.smul_mul, Matrix.one_mul, conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  congr 1
  have : star (Complex.I ^ S.card) * Complex.I ^ S.card = 1 := by
    rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg,
      one_pow]
  linear_combination ((nr z : ℝ) : ℂ) ^ s * this

/-- `V_z^*(1 ⊗ Y)V_z`. -/
def VXV (S : Finset (Fin r)) (z : Fin d → ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    Matrix (Cfg d r) (Cfg d r) ℂ :=
  (Vz (s := s) S z)ᴴ * siteHom (SymIdx d s) (Cfg d r) Y * Vz (s := s) S z

lemma Vz_conj (S : Finset (Fin r)) (z : Fin d → ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    VXV (s := s) S z Y
      = kmk (cohv z) ((UG (s := s) S)ᴴ * siteHom (SymIdx d s) (Cfg d r) Y * UG S) := by
  unfold VXV Vz kmk
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma niceM_V (S : Finset (Fin r)) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    NiceM (N := s + 1) (fun e k => VXV (s := s) S (cz (s + 1) e k) Y) := by
  refine NiceMat.toM fun k => ?_
  unfold VXV Vz
  have hV : NiceMat (fun e => UG (s := s) S * Kz (β := Cfg d r) (cohv (s := s) (cz (s + 1) e k))) :=
    (niceMat_const _).mul (niceMat_Kz k)
  exact (hV.conjTranspose.mul (niceMat_const _)).mul hV

/-- eq:coherent for the channel: `s! N_A 𝒯_S Y = E[V_z^*(1 ⊗ Y)V_z]`. -/
lemma Tc_coh (S : Finset (Fin r)) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (cA d s : ℂ) • Tc (s := s) S Y = EcM (N := s + 1) (fun e k =>
      VXV (s := s) S (cz (s + 1) e k) Y) := by
  rw [EcM_congr (fun e k => Vz_conj S _ Y), cA]
  unfold Tc
  exact ptrA_coh (Nat.lt_succ_self s) _

lemma trace_Tc (S : Finset (Fin r)) (Z : Matrix (Cfg d r) (Cfg d r) ℂ) :
    trace (Tc (s := s) S Z) = trace Z := by
  unfold Tc
  have hu : UG (d := d) (s := s) (r := r) S * (UG (d := d) (s := s) (r := r) S)ᴴ = 1 :=
    mul_eq_one_comm.mp ((Fc d s r).Ul_unitary _)
  rw [trace_ptrA, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    hu, Matrix.mul_one, siteHom_apply,
    trace_kronecker, trace_one]
  have : (Fintype.card (SymIdx d s) : ℂ) ≠ 0 := by
    have := cA_pos (d := d) (s := s)
    unfold cA at this
    have h2 : 0 < Fintype.card (SymIdx d s) := by
      by_contra hc; push_neg at hc
      have : Fintype.card (SymIdx d s) = 0 := by omega
      simp [this] at *
    exact_mod_cast h2.ne'
  rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]

lemma vn_cohv_sq (z : Fin d → ℂ) : vn (cohv (s := s) z) ^ 2 = nr z ^ s := by
  rw [vn_sq_dot, star_cohv_cohv]; norm_cast

/-- lem:coherent-channel: `‖𝒯_S Y - 𝓜_S Y‖ ≤ (4ℓ/√(s+1)) ‖Y‖`. -/
theorem coh_channel (S : Finset (Fin r)) (hs : 2 * S.card < s) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    hn (Tc (s := s) S Y - Mc (s := s) S Y) ≤ 4 * S.card / Real.sqrt ((s : ℝ) + 1) * hn Y := by
  have hs1 : 1 ≤ s := by omega
  set c := cA d s with hc
  have hcpos : 0 < c := cA_pos
  set F := Tc (s := s) S Y - Mc (s := s) S Y with hF
  set a : ℝ := 2 / Real.sqrt ((s : ℝ) + 1) with ha
  have ha0 : 0 ≤ a := by positivity
  set ℓ : ℝ := (S.card : ℝ) with hℓ
  set X := siteHom (SymIdx d s) (Cfg d r) Y with hX
  -- the integrands
  set Vi := fun e k => VXV (s := s) S (cz (s + 1) e k) Y with hVi
  set Mi := fun e k => ((nr (cz (s + 1) e k) : ℝ) : ℂ) ^ (s - 2 * S.card) •
      ((tpS S (hz (cz (s + 1) e k)))ᴴ * Y * tpS S (hz (cz (s + 1) e k))) with hMi
  have hViN : NiceM Vi := niceM_V S Y
  have hMiN : NiceM Mi := niceM_Mint S Y
  -- `c F = E[V^*XV - M]`
  have hcF : (c : ℂ) • F = EcM (N := s + 1) (fun e k => Vi e k - Mi e k) := by
    rw [EcM_sub hViN hMiN, hF, smul_sub, Tc_coh S Y]
    congr 1
    unfold Mc
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hcpos.ne'), one_smul]
  have hφN : NiceK (N := s + 1) (fun e k => trace (Fᴴ * (Vi e k - Mi e k))) := fun k =>
    ((niceMat_const Fᴴ).mul (fun i j => (hViN i j k).sub (hMiN i j k))).trace
  have htr : (c : ℂ) * trace (Fᴴ * F)
      = Ec (s + 1) (fun e k => trace (Fᴴ * (Vi e k - Mi e k))) := by
    rw [← Ec_trace (G := fun e k => Vi e k - Mi e k) Fᴴ (fun i j k => (hViN i j k).sub (hMiN i j k)),
      ← hcF, Matrix.mul_smul,
      trace_smul, smul_eq_mul]
  -- pointwise bound
  set f1 : (Fin d → ℝ) → (Fin d → Fin (s + 1)) → ℝ := fun e k => nr (cz (s + 1) e k) ^ s with hf1
  set f2 : (Fin d → ℝ) → (Fin d → Fin (s + 1)) → ℝ :=
    fun e k => hr (X * Vz (s := s) S (cz (s + 1) e k)) ^ 2 with hf2
  have hpt : ∀ t > 0, ∀ e k, ‖trace (Fᴴ * (Vi e k - Mi e k))‖
      ≤ (ℓ * a * hn F) * (t / 2 + hn Y) * f1 e k + (ℓ * a * hn F) / (2 * t) * f2 e k := by
    intro t ht e k
    set z := cz (s + 1) e k
    have hM : Mi e k = (Wz (s := s) S z)ᴴ * X * Wz S z := by
      simp only [hMi, hX]; rw [Mc_pt S hs, Wz_conj]
    have hk0 : 0 ≤ ℓ * (a * Real.sqrt (nr z ^ s)) := by positivity
    have hD : ∀ ψ, vn ((Vz (s := s) S z - Wz S z) *ᵥ ψ) ≤ ℓ * (a * Real.sqrt (nr z ^ s)) * vn ψ := by
      intro ψ
      have := coh_tele z hs1 ((lI r).filter (· ∈ S)) ψ
      rw [lI_filter_length] at this
      exact this
    have hb := trace_diff_bound (Vz (s := s) S z) (Wz S z) X F hk0 hD
    rw [hM]
    refine hb.trans ?_
    -- `hr(X^* W) = |z|^s ‖Y‖`
    have hW : hr (Xᴴ * Wz (s := s) S z) = Real.sqrt (nr z ^ s) * hn Y := by
      have e1 : Xᴴ * Wz (s := s) S z = Kz (cohv (s := s) z) * (Yᴴ * Tl z ((lI r).filter (· ∈ S))) := by
        rw [hX, conjTranspose_siteHom]; unfold Wz
        rw [← Matrix.mul_assoc, siteHom_mul_Kz, Matrix.mul_assoc]
      have hTu := Tl_unitary z ((lI r).filter (· ∈ S))
      have e2 : hr (Yᴴ * Tl z ((lI r).filter (· ∈ S))) = hn Y := by
        rw [← hr_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
          hr_mul_isometry (by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hTu),
          hr_eq_hn]
      have hsq : hr (Xᴴ * Wz (s := s) S z) ^ 2 = (Real.sqrt (nr z ^ s) * hn Y) ^ 2 := by
        rw [e1, hr_Kz_mul, e2, vn_cohv_sq, mul_pow, Real.sq_sqrt (by have := nr_nonneg z; positivity)]
      have := hn_nonneg Y
      exact (pow_left_inj₀ (hr_nonneg _) (by positivity) two_ne_zero).mp hsq
    rw [hW]
    -- AM-GM
    have hn0 : 0 ≤ nr z ^ s := by have := nr_nonneg z; positivity
    have hq := Real.sq_sqrt hn0
    set q := Real.sqrt (nr z ^ s)
    set b := hr (X * Vz (s := s) S z)
    have hb0 : 0 ≤ b := hr_nonneg _
    have hamgm : q * b ≤ (t * q ^ 2 + b ^ 2 / t) / 2 := by
      have h1 : 0 ≤ (t * q - b) ^ 2 / t := by positivity
      have h2 : (t * q - b) ^ 2 / t = t * q ^ 2 - 2 * (q * b) + b ^ 2 / t := by
        field_simp <;> ring
      linarith
    have hK : 0 ≤ ℓ * a * hn F := by have := hn_nonneg F; positivity
    have hf1e : f1 e k = q ^ 2 := by rw [hq]
    have hf2e : f2 e k = b ^ 2 := rfl
    rw [hf1e, hf2e]
    calc ℓ * (a * q) * hn F * (b + q * hn Y)
        = (ℓ * a * hn F) * (q * b) + (ℓ * a * hn F) * q ^ 2 * hn Y := by ring
      _ ≤ (ℓ * a * hn F) * ((t * q ^ 2 + b ^ 2 / t) / 2) + (ℓ * a * hn F) * q ^ 2 * hn Y := by
          gcongr
      _ = _ := by field_simp <;> ring
  -- integrate
  have hf1N : NiceK (N := s + 1) (fun e k => ((nr (cz (s + 1) e k) : ℝ) : ℂ) ^ s) :=
    fun k => (nice_nr (d := d) (N := s + 1) k).pow s
  have hf2N : NiceK (N := s + 1) (fun e k =>
      trace ((X * Vz (s := s) S (cz (s + 1) e k))ᴴ * (X * Vz (s := s) S (cz (s + 1) e k)))) := by
    intro k
    have hV : NiceMat (fun e => X * Vz (s := s) S (cz (s + 1) e k)) := by
      unfold Vz
      exact (niceMat_const _).mul ((niceMat_const _).mul (niceMat_Kz k))
    exact (hV.conjTranspose.mul hV).trace
  have hf1i : ∀ k, Integrable (fun e => f1 e k) (mue d) := by
    intro k
    have := hf1N.integrable_re k
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at this
    exact this
  have hf2i : ∀ k, Integrable (fun e => f2 e k) (mue d) := by
    intro k
    have := hf2N.integrable_re k
    simp only [hf2, hr_sq]
    exact this
  have hEf1 : EcR (s + 1) f1 = c := by
    have := Ec_re hf1N
    rw [Ec_nr_pow] at this
    simp only [Complex.ofReal_re, ← Complex.ofReal_pow] at this
    rw [hf1]; exact this.symm
  have hEf2 : EcR (s + 1) f2 = c * hn Y ^ 2 := by
    have h1 := Ec_re hf2N
    have h2 : Ec (s + 1) (fun e k =>
        trace ((X * Vz (s := s) S (cz (s + 1) e k))ᴴ * (X * Vz (s := s) S (cz (s + 1) e k))))
        = (c : ℂ) * trace (Yᴴ * Y) := by
      have e1 : ∀ e k, trace ((X * Vz (s := s) S (cz (s + 1) e k))ᴴ * (X * Vz (s := s) S (cz (s + 1) e k)))
          = trace (1 * VXV (s := s) S (cz (s + 1) e k) (Yᴴ * Y)) := by
        intro e k
        rw [Matrix.one_mul, VXV, conjTranspose_mul, hX, conjTranspose_siteHom, map_mul]
        simp only [Matrix.mul_assoc]
      rw [Ec_congr e1, ← Ec_trace 1 (niceM_V S (Yᴴ * Y)), ← Tc_coh, Matrix.one_mul, trace_smul,
        trace_Tc, smul_eq_mul]
    rw [h2] at h1
    rw [hf2]
    simp only [hr_sq]
    rw [← h1, Complex.re_ofReal_mul, ← hn_sq]
  -- conclusion
  have hmain : ∀ t > 0, c * ‖trace (Fᴴ * F)‖
      ≤ (ℓ * a * hn F) * (t / 2 + hn Y) * c + (ℓ * a * hn F) / (2 * t) * (c * hn Y ^ 2) := by
    intro t ht
    have e1 : c * ‖trace (Fᴴ * F)‖ = ‖(c : ℂ) * trace (Fᴴ * F)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos]
    rw [e1, htr]
    refine (norm_Ec_le _).trans ?_
    have hb := EcR_mono (fun k => hφN.integrable_norm k)
      (fun k => ((hf1i k).const_mul ((ℓ * a * hn F) * (t / 2 + hn Y))).add
        ((hf2i k).const_mul ((ℓ * a * hn F) / (2 * t)))) (hpt t ht)
    refine hb.trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [EcR_add (f := fun e k => (ℓ * a * hn F) * (t / 2 + hn Y) * f1 e k)
      (g := fun e k => (ℓ * a * hn F) / (2 * t) * f2 e k)
      (fun k => (hf1i k).const_mul _) (fun k => (hf2i k).const_mul _), EcR_const_mul,
      EcR_const_mul, hEf1, hEf2]
  have hF2 : hn F ^ 2 ≤ ‖trace (Fᴴ * F)‖ := by
    rw [hn_sq]; exact Complex.re_le_norm _
  by_cases hY0 : hn Y = 0
  · have hY : Y = 0 := by
      have : hsEquiv Y = 0 := norm_eq_zero.mp hY0
      exact hsEquiv.injective (by rw [this, map_zero])
    have : F = 0 := by
      rw [hF, hY]
      have h1 : Tc (s := s) S (0 : Matrix (Cfg d r) (Cfg d r) ℂ) = 0 := by
        unfold Tc
        rw [map_zero, Matrix.mul_zero, Matrix.zero_mul]
        ext i j
        simp [ptrA]
      have h2 : Mc (s := s) S (0 : Matrix (Cfg d r) (Cfg d r) ℂ) = 0 := by
        unfold Mc
        simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero]
        ext i j
        simp only [EcM, Ec, Matrix.of_apply, Matrix.zero_apply, integral_zero,
          Finset.sum_const_zero, mul_zero, Matrix.smul_apply, smul_zero]
      rw [h1, h2, sub_zero]
    have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    have hn0 : hn (0 : Matrix (Cfg d r) (Cfg d r) ℂ) = 0 := by simp [hn]
    rw [this, hn0]
    have := hn_nonneg Y
    positivity
  · have hYp : 0 < hn Y := lt_of_le_of_ne (hn_nonneg Y) (Ne.symm hY0)
    have h := hmain (hn Y) hYp
    have h' : ‖trace (Fᴴ * F)‖ ≤ 2 * ℓ * a * hn F * hn Y := by
      have e2 : (ℓ * a * hn F) * (hn Y / 2 + hn Y) * c + (ℓ * a * hn F) / (2 * hn Y) * (c * hn Y ^ 2)
          = c * (2 * ℓ * a * hn F * hn Y) := by
        field_simp <;> ring
      rw [e2] at h
      exact le_of_mul_le_mul_left h hcpos
    have hfin : hn F ^ 2 ≤ (2 * ℓ * a * hn Y) * hn F := hF2.trans (h'.trans_eq (by ring))
    by_cases hF0 : hn F = 0
    · rw [hF0]
      exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (Real.sqrt_nonneg _)) (hn_nonneg Y)
    · have hFp : 0 < hn F := lt_of_le_of_ne (hn_nonneg F) (Ne.symm hF0)
      have : hn F ≤ 2 * ℓ * a * hn Y := by
        have h2 : hn F * hn F ≤ (2 * ℓ * a * hn Y) * hn F := by rw [← sq]; exact hfin
        exact le_of_mul_le_mul_right h2 hFp
      calc hn F ≤ 2 * ℓ * a * hn Y := this
        _ = 4 * S.card / Real.sqrt ((s : ℝ) + 1) * hn Y := by rw [ha, hℓ]; ring

end Kpz.Lax

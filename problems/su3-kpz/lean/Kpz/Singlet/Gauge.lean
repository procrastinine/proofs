import Kpz.Singlet.Upper

/-! The gauge transformation to the Temperley--Lieb picture (lem:alternating).

For a unitary `J` and a Hermitian one-site charge `X` with `Xᵀ J = - J X`, a product of one-site
unitaries `u_0 ⊗ u_1 ⊗ ⋯` maps the bond terms `|s⟩⟨s|` of the singlet-projector chain to the
Temperley--Lieb generators and the charge density `X_x` to the staggered diagonal density
`(-1)^x q̂_x`, where `q` are the eigenvalues of `X`. The unitaries are defined recursively along
the chain, `u_{x+1} = (J u_xᴴ)ᵀ`, starting from a unitary that diagonalizes `X`; no symmetry of
`J` is needed on the open chain. Consequently the variance of the transferred charge of
`Kpz.Singlet.Defs` is the variance `tlVar` of the Temperley--Lieb picture (`transferVariance_eq`). -/

noncomputable section
open Matrix

namespace Kpz.Singlet

variable {d L : ℕ}

/-! ### One-site operators -/

theorem update_eq_iff_agree (w w' : Config d L) (j : Fin L) :
    w' = Function.update w j (w' j) ↔ ∀ m, m ≠ j → w m = w' m := by
  constructor
  · intro h m hm
    have := congrFun h m
    rw [Function.update_of_ne hm] at this
    exact this.symm
  · intro h
    funext m
    by_cases hm : m = j
    · subst hm; simp
    · rw [Function.update_of_ne hm]; exact (h m hm).symm

theorem siteOp_apply (j : Fin L) (o : Matrix (Fin d) (Fin d) ℂ) (w w' : Config d L) :
    siteOp j o w w' = if ∀ m, m ≠ j → w m = w' m then o (w j) (w' j) else 0 := by
  unfold siteOp
  exact if_congr (update_eq_iff_agree w w' j) rfl rfl

theorem siteOp_apply_eq_sum (j : Fin L) (o : Matrix (Fin d) (Fin d) ℂ) (w v : Config d L) :
    siteOp j o w v = ∑ a, if v = Function.update w j a then o (w j) a else 0 := by
  unfold siteOp
  by_cases h : v = Function.update w j (v j)
  · rw [ite_eq_left h, Finset.sum_eq_single (v j)]
    · rw [ite_eq_left h]
    · intro b _ hb
      rw [ite_eq_right]
      intro h'
      apply hb
      rw [h']; simp
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [ite_eq_right]
    intro h'
    apply h
    rw [h']; simp

theorem siteOp_apply_eq_sum' (j : Fin L) (o : Matrix (Fin d) (Fin d) ℂ) (v w' : Config d L) :
    siteOp j o v w' = ∑ a, if v = Function.update w' j a then o a (w' j) else 0 := by
  rw [siteOp_apply]
  by_cases h : ∀ m, m ≠ j → v m = w' m
  · have h' : v = Function.update w' j (v j) :=
      (update_eq_iff_agree w' v j).2 fun m hm => (h m hm).symm
    rw [ite_eq_left h, Finset.sum_eq_single (v j)]
    · rw [ite_eq_left h']
    · intro b _ hb
      rw [ite_eq_right]
      intro h''
      apply hb
      rw [h'']; simp
    · intro h''; exact absurd (Finset.mem_univ _) h''
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [ite_eq_right]
    intro h'
    apply h
    intro m hm
    rw [h', Function.update_of_ne hm]

/-- Action of a one-site operator on the rows of a matrix. -/
theorem siteOp_mul_apply (j : Fin L) (o : Matrix (Fin d) (Fin d) ℂ) (A : Op d L)
    (w w' : Config d L) :
    (siteOp j o * A : Op d L) w w' = ∑ a, o (w j) a * A (Function.update w j a) w' := by
  rw [Matrix.mul_apply]
  simp_rw [siteOp_apply_eq_sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Action of a one-site operator on the columns of a matrix. -/
theorem mul_siteOp_apply (j : Fin L) (o : Matrix (Fin d) (Fin d) ℂ) (A : Op d L)
    (w w' : Config d L) :
    (A * siteOp j o : Op d L) w w' = ∑ a, A w (Function.update w' j a) * o a (w' j) := by
  rw [Matrix.mul_apply]
  simp_rw [siteOp_apply_eq_sum' j o _ w', Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem siteOp_mul (j : Fin L) (a b : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp j (a * b) : Op d L) = siteOp j a * siteOp j b := by
  ext w w'
  rw [siteOp_mul_apply, siteOp_apply]
  simp_rw [siteOp_apply]
  by_cases h : ∀ m, m ≠ j → w m = w' m
  · rw [ite_eq_left h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ite_eq_left (fun m hm => by rw [Function.update_of_ne hm]; exact h m hm),
      Function.update_self]
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro c _
    rw [ite_eq_right (fun h' => h fun m hm => by
      have := h' m hm
      rwa [Function.update_of_ne hm] at this), mul_zero]

theorem siteOp_one (j : Fin L) : (siteOp j 1 : Op d L) = 1 := by
  ext w w'
  rw [siteOp_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : w = w'
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases h1 : ∀ m, m ≠ j → w m = w' m
    · rw [ite_eq_left h1, ite_eq_right]
      intro h2
      apply h
      funext m
      by_cases hm : m = j
      · subst hm; exact h2
      · exact h1 m hm
    · rw [ite_eq_right h1]

theorem siteOp_conjTranspose (j : Fin L) (o : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp j o : Op d L)ᴴ = siteOp j oᴴ := by
  ext w w'
  rw [conjTranspose_apply, siteOp_apply, siteOp_apply]
  by_cases h : ∀ m, m ≠ j → w m = w' m
  · rw [ite_eq_left h, ite_eq_left (fun m hm => (h m hm).symm)]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h fun m hm => (h' m hm).symm), star_zero]

theorem siteOp_smul (j : Fin L) (c : ℂ) (o : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp j (c • o) : Op d L) = c • siteOp j o := by
  ext w w'
  rw [Matrix.smul_apply, siteOp_apply, siteOp_apply]
  split_ifs <;> simp

/-- A one-site operator at the site `k` commutes with every operator that acts as the identity
on the site `k`. -/
theorem siteOp_commute_of_local (k : Fin L) (u : Matrix (Fin d) (Fin d) ℂ) (A : Op d L)
    (h0 : ∀ w w', w k ≠ w' k → A w w' = 0)
    (hinv : ∀ w w' a, w k = w' k →
      A (Function.update w k a) (Function.update w' k a) = A w w') :
    Commute (siteOp k u) A := by
  show siteOp k u * A = A * siteOp k u
  ext w w'
  rw [siteOp_mul_apply, mul_siteOp_apply]
  have e1 : ∑ a, u (w k) a * A (Function.update w k a) w' =
      u (w k) (w' k) * A (Function.update w k (w' k)) w' :=
    Finset.sum_eq_single _ (fun a _ ha => by
      rw [h0 (Function.update w k a) w' (by rw [Function.update_self]; exact ha), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)
  have e2 : ∑ a, A w (Function.update w' k a) * u a (w' k) =
      A w (Function.update w' k (w k)) * u (w k) (w' k) :=
    Finset.sum_eq_single _ (fun a _ ha => by
      rw [h0 w (Function.update w' k a) (by rw [Function.update_self]; exact fun e => ha e.symm),
        zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)
  have e3 := hinv (Function.update w k (w' k)) w' (w k) (Function.update_self _ _ _)
  rw [Function.update_idem, Function.update_eq_self] at e3
  rw [e1, e2, e3, mul_comm]

theorem siteOp_commute_siteOp {k x : Fin L} (hkx : k ≠ x) (u o : Matrix (Fin d) (Fin d) ℂ) :
    Commute (siteOp k u : Op d L) (siteOp x o) := by
  refine siteOp_commute_of_local k u _ (fun w w' h => ?_) (fun w w' a h => ?_)
  · rw [siteOp_apply, ite_eq_right]
    intro h'; exact h (h' k hkx)
  · rw [siteOp_apply, siteOp_apply, Function.update_of_ne hkx.symm, Function.update_of_ne hkx.symm]
    refine if_congr ⟨fun h' m hm => ?_, fun h' m hm => ?_⟩ rfl rfl
    · by_cases hmk : m = k
      · subst hmk; exact h
      · have := h' m hm
        rwa [Function.update_of_ne hmk, Function.update_of_ne hmk] at this
    · by_cases hmk : m = k
      · subst hmk; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hmk, Function.update_of_ne hmk]; exact h' m hm

/-! ### Rank-one bond operators -/

/-- The operator `|S⟩⟨T|` on the sites `i`, `j`, for two-site vectors with coefficient matrices
`S`, `T`. -/
def ketbra (S T : Matrix (Fin d) (Fin d) ℂ) (i j : Fin L) : Op d L :=
  fun w w' => if AgreeOff w w' i j then S (w i) (w j) * star (T (w' i) (w' j)) else 0

theorem singletBond_eq_ketbra (J : Matrix (Fin d) (Fin d) ℂ) (i j : Fin L) :
    (singletBond J i j : Op d L) = ketbra Jᴴ Jᴴ i j := by
  ext w w'
  unfold singletBond ketbra AgreeOff
  split_ifs <;> rfl

theorem tl_eq_ketbra (i j : Fin L) : (tl i j : Op d L) = ketbra 1 1 i j := by
  rw [tl_eq_singletBond, singletBond_eq_ketbra, conjTranspose_one]

theorem agreeOff_update_left {w w' : Config d L} {i j k : Fin L} (hk : k = i ∨ k = j) (a : Fin d) :
    AgreeOff (Function.update w k a) w' i j ↔ AgreeOff w w' i j := by
  have hne : ∀ m, m ≠ i → m ≠ j → m ≠ k := fun m hi hj e => by
    rcases hk with rfl | rfl
    · exact hi e
    · exact hj e
  exact ⟨fun h m hi hj => by
      have := h m hi hj
      rwa [Function.update_of_ne (hne m hi hj)] at this,
    fun h m hi hj => by rw [Function.update_of_ne (hne m hi hj)]; exact h m hi hj⟩

theorem agreeOff_update_right {w w' : Config d L} {i j k : Fin L} (hk : k = i ∨ k = j)
    (a : Fin d) : AgreeOff w (Function.update w' k a) i j ↔ AgreeOff w w' i j := by
  have hne : ∀ m, m ≠ i → m ≠ j → m ≠ k := fun m hi hj e => by
    rcases hk with rfl | rfl
    · exact hi e
    · exact hj e
  exact ⟨fun h m hi hj => by
      have := h m hi hj
      rwa [Function.update_of_ne (hne m hi hj)] at this,
    fun h m hi hj => by rw [Function.update_of_ne (hne m hi hj)]; exact h m hi hj⟩

theorem siteOp_left_mul_ketbra {i j : Fin L} (hij : i ≠ j) (u S T : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp i u * ketbra S T i j : Op d L) = ketbra (u * S) T i j := by
  ext w w'
  rw [siteOp_mul_apply]
  simp only [ketbra, agreeOff_update_left (Or.inl rfl)]
  by_cases h : AgreeOff w w' i j
  · simp only [h, ↓reduceIte]
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Function.update_self, Function.update_of_ne hij.symm]; ring
  · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]

theorem siteOp_right_mul_ketbra {i j : Fin L} (hij : i ≠ j) (u S T : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp j u * ketbra S T i j : Op d L) = ketbra (S * uᵀ) T i j := by
  ext w w'
  rw [siteOp_mul_apply]
  simp only [ketbra, agreeOff_update_left (Or.inr rfl)]
  by_cases h : AgreeOff w w' i j
  · simp only [h, ↓reduceIte]
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Function.update_self, Function.update_of_ne hij, transpose_apply]; ring
  · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]

theorem ketbra_mul_siteOp_left {i j : Fin L} (hij : i ≠ j) (u S T : Matrix (Fin d) (Fin d) ℂ) :
    (ketbra S T i j * siteOp i uᴴ : Op d L) = ketbra S (u * T) i j := by
  ext w w'
  rw [mul_siteOp_apply]
  simp only [ketbra, agreeOff_update_right (Or.inl rfl)]
  by_cases h : AgreeOff w w' i j
  · simp only [h, ↓reduceIte]
    rw [Matrix.mul_apply, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Function.update_self, Function.update_of_ne hij.symm, conjTranspose_apply, star_mul']
    ring
  · simp only [h, ↓reduceIte, zero_mul, Finset.sum_const_zero]

theorem ketbra_mul_siteOp_right {i j : Fin L} (hij : i ≠ j) (u S T : Matrix (Fin d) (Fin d) ℂ) :
    (ketbra S T i j * siteOp j uᴴ : Op d L) = ketbra S (T * uᵀ) i j := by
  ext w w'
  rw [mul_siteOp_apply]
  simp only [ketbra, agreeOff_update_right (Or.inr rfl)]
  by_cases h : AgreeOff w w' i j
  · simp only [h, ↓reduceIte]
    rw [Matrix.mul_apply, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Function.update_self, Function.update_of_ne hij, conjTranspose_apply, transpose_apply,
      star_mul']
    ring
  · simp only [h, ↓reduceIte, zero_mul, Finset.sum_const_zero]

theorem siteOp_commute_ketbra {i j k : Fin L} (hki : k ≠ i) (hkj : k ≠ j)
    (u S T : Matrix (Fin d) (Fin d) ℂ) : Commute (siteOp k u : Op d L) (ketbra S T i j) := by
  refine siteOp_commute_of_local k u _ (fun w w' h => ?_) (fun w w' a h => ?_)
  · unfold ketbra
    rw [ite_eq_right]
    intro h'; exact h (h' k hki hkj)
  · unfold ketbra
    rw [Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm,
      Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm]
    refine if_congr ⟨fun h' m hi hj => ?_, fun h' m hi hj => ?_⟩ rfl rfl
    · by_cases hmk : m = k
      · subst hmk; exact h
      · have := h' m hi hj
        rwa [Function.update_of_ne hmk, Function.update_of_ne hmk] at this
    · by_cases hmk : m = k
      · subst hmk; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hmk, Function.update_of_ne hmk]; exact h' m hi hj

/-! ### The gauge transformation -/

section Gauge

variable (J W : Matrix (Fin d) (Fin d) ℂ)

/-- The one-site unitaries of the gauge transformation: `u_0 = Wᴴ`, `u_{x+1} = (J u_xᴴ)ᵀ`. -/
def gaugeU : ℕ → Matrix (Fin d) (Fin d) ℂ
  | 0 => Wᴴ
  | k + 1 => (J * (gaugeU k)ᴴ)ᵀ

/-- The unitary `u_k` acting on the site `k`. -/
def gaugeS (k : ℕ) : Op d L := if h : k < L then siteOp ⟨k, h⟩ (gaugeU J W k) else 1

/-- The product `u_0 ⊗ ⋯ ⊗ u_{k-1}` acting on the first `k` sites. -/
def gaugeG : ℕ → Op d L
  | 0 => 1
  | k + 1 => gaugeG k * gaugeS J W k

variable {J W}

theorem conj_transpose_aux (M X : Matrix (Fin d) (Fin d) ℂ) :
    Mᵀ * X * (Mᵀ)ᴴ = (Mᴴ * Xᵀ * M)ᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_conjTranspose,
    conjTranspose_transpose, Matrix.mul_assoc]

theorem gaugeU_unitary (hJ : J * Jᴴ = 1) (hW : Wᴴ * W = 1) :
    ∀ k, gaugeU J W k * (gaugeU J W k)ᴴ = 1
  | 0 => by
    show Wᴴ * Wᴴᴴ = 1
    rw [conjTranspose_conjTranspose, hW]
  | k + 1 => by
    have ih := gaugeU_unitary hJ hW k
    have hJ' : Jᴴ * J = 1 := mul_eq_one_comm.1 hJ
    show (J * (gaugeU J W k)ᴴ)ᵀ * ((J * (gaugeU J W k)ᴴ)ᵀ)ᴴ = 1
    have e := conj_transpose_aux (J * (gaugeU J W k)ᴴ) 1
    rw [Matrix.mul_one, transpose_one, Matrix.mul_one] at e
    rw [e, conjTranspose_mul, conjTranspose_conjTranspose,
      show gaugeU J W k * Jᴴ * (J * (gaugeU J W k)ᴴ) =
        gaugeU J W k * (Jᴴ * J) * (gaugeU J W k)ᴴ by simp only [Matrix.mul_assoc],
      hJ', Matrix.mul_one, ih, transpose_one]

/-- The gauge condition: `(u_k ⊗ u_{k+1}) |s⟩` is the Temperley--Lieb vector `Σ_a |aa⟩`. -/
theorem gaugeU_bond (hJ : J * Jᴴ = 1) (hW : Wᴴ * W = 1) (k : ℕ) :
    gaugeU J W k * Jᴴ * (gaugeU J W (k + 1))ᵀ = 1 := by
  have hJ' : Jᴴ * J = 1 := mul_eq_one_comm.1 hJ
  show gaugeU J W k * Jᴴ * ((J * (gaugeU J W k)ᴴ)ᵀ)ᵀ = 1
  rw [transpose_transpose,
    show gaugeU J W k * Jᴴ * (J * (gaugeU J W k)ᴴ) =
      gaugeU J W k * (Jᴴ * J) * (gaugeU J W k)ᴴ by simp only [Matrix.mul_assoc],
    hJ', Matrix.mul_one, gaugeU_unitary hJ hW k]

/-- The charge density in the gauge: `u_k X u_kᴴ = (-1)^k q̂` (lem:alternating). -/
theorem gaugeU_charge (hJ : J * Jᴴ = 1) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : Xᵀ * J = -(J * X)) {D : Fin d → ℂ} (hD : Wᴴ * X * W = diagonal D) :
    ∀ k, gaugeU J W k * X * (gaugeU J W k)ᴴ = (-1 : ℂ) ^ k • diagonal D
  | 0 => by
    show Wᴴ * X * Wᴴᴴ = _
    rw [conjTranspose_conjTranspose, hD]; simp
  | k + 1 => by
    have ih := gaugeU_charge hJ hX hD k
    have hJ' : Jᴴ * J = 1 := mul_eq_one_comm.1 hJ
    show (J * (gaugeU J W k)ᴴ)ᵀ * X * ((J * (gaugeU J W k)ᴴ)ᵀ)ᴴ = _
    have e2 : gaugeU J W k * Jᴴ * Xᵀ * (J * (gaugeU J W k)ᴴ) =
        -(gaugeU J W k * X * (gaugeU J W k)ᴴ) := by
      calc gaugeU J W k * Jᴴ * Xᵀ * (J * (gaugeU J W k)ᴴ)
          = gaugeU J W k * Jᴴ * (Xᵀ * J) * (gaugeU J W k)ᴴ := by simp only [Matrix.mul_assoc]
        _ = -(gaugeU J W k * (Jᴴ * J) * X * (gaugeU J W k)ᴴ) := by
            rw [hX]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = _ := by rw [hJ', Matrix.mul_one]
    rw [conj_transpose_aux, conjTranspose_mul, conjTranspose_conjTranspose, e2, ih,
      transpose_neg, transpose_smul, diagonal_transpose, pow_succ]
    simp

theorem gaugeS_unitary (hJ : J * Jᴴ = 1) (hW : Wᴴ * W = 1) (k : ℕ) :
    (gaugeS J W k : Op d L) * (gaugeS J W k)ᴴ = 1 := by
  unfold gaugeS
  split_ifs with h
  · rw [siteOp_conjTranspose, ← siteOp_mul, gaugeU_unitary hJ hW, siteOp_one]
  · simp

theorem gaugeG_unitary (hJ : J * Jᴴ = 1) (hW : Wᴴ * W = 1) :
    ∀ k, (gaugeG J W k : Op d L) * (gaugeG J W k)ᴴ = 1
  | 0 => by simp [gaugeG]
  | k + 1 => by
    show gaugeG J W k * gaugeS J W k * (gaugeG J W k * gaugeS J W k)ᴴ = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (gaugeS J W k),
      gaugeS_unitary hJ hW, Matrix.one_mul, gaugeG_unitary hJ hW k]

theorem gaugeG_succ_conj (k : ℕ) (A : Op d L) :
    gaugeG J W (k + 1) * A * (gaugeG J W (k + 1))ᴴ =
      gaugeG J W k * (gaugeS J W k * A * (gaugeS J W k)ᴴ) * (gaugeG J W k)ᴴ := by
  show gaugeG J W k * gaugeS J W k * A * (gaugeG J W k * gaugeS J W k)ᴴ = _
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem gaugeS_conj_of_commute (hJ : J * Jᴴ = 1) (hW : Wᴴ * W = 1) {k : ℕ} {A : Op d L}
    (h : Commute (gaugeS J W k) A) : gaugeS J W k * A * (gaugeS J W k)ᴴ = A := by
  rw [h.eq, Matrix.mul_assoc, gaugeS_unitary hJ hW, Matrix.mul_one]

theorem gaugeG_conj_of_commute (hJ : J * Jᴴ = 1) (hW : Wᴴ * W = 1) {A : Op d L} :
    ∀ k, (∀ j, j < k → Commute (gaugeS J W j) A) →
      gaugeG J W k * A * (gaugeG J W k)ᴴ = A
  | 0, _ => by simp [gaugeG]
  | k + 1, hA => by
    rw [gaugeG_succ_conj, gaugeS_conj_of_commute hJ hW (hA k (Nat.lt_succ_self k)),
      gaugeG_conj_of_commute hJ hW k fun j hj => hA j (Nat.lt_succ_of_lt hj)]

theorem gaugeG_conj_stable (hJ : J * Jᴴ = 1) (hW : Wᴴ * W = 1) {A : Op d L} {m : ℕ}
    (hA : ∀ j, m ≤ j → Commute (gaugeS J W j) A) (k : ℕ) (hk : m ≤ k) :
    gaugeG J W k * A * (gaugeG J W k)ᴴ = gaugeG J W m * A * (gaugeG J W m)ᴴ := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [gaugeG_succ_conj, gaugeS_conj_of_commute hJ hW (hA k hk), ih]

theorem gaugeS_commute_ketbra {i j : Fin L} {k : ℕ} (hi : k ≠ i.val) (hj : k ≠ j.val)
    (S T : Matrix (Fin d) (Fin d) ℂ) : Commute (gaugeS J W k : Op d L) (ketbra S T i j) := by
  unfold gaugeS
  split_ifs with h
  · exact siteOp_commute_ketbra (fun e => hi (congrArg Fin.val e)) (fun e => hj (congrArg Fin.val e))
      _ S T
  · exact Commute.one_left _

theorem gaugeS_commute_siteOp {x : Fin L} {k : ℕ} (hk : k ≠ x.val)
    (o : Matrix (Fin d) (Fin d) ℂ) : Commute (gaugeS J W k : Op d L) (siteOp x o) := by
  unfold gaugeS
  split_ifs with h
  · exact siteOp_commute_siteOp (fun e => hk (congrArg Fin.val e)) _ o
  · exact Commute.one_left _

/-- The bond term of the singlet-projector chain is mapped to the Temperley--Lieb generator. -/
theorem gaugeG_conj_bond (hJ : J * Jᴴ = 1) (hW : Wᴴ * W = 1) {x : ℕ} (h : x + 1 < L) {k : ℕ}
    (hk : x + 2 ≤ k) :
    gaugeG J W k * singletBond J ⟨x, by omega⟩ ⟨x + 1, h⟩ * (gaugeG J W k)ᴴ =
      (tl ⟨x, by omega⟩ ⟨x + 1, h⟩ : Op d L) := by
  have hx : x < L := by omega
  have hne : (⟨x, hx⟩ : Fin L) ≠ ⟨x + 1, h⟩ := by fin_omega
  rw [singletBond_eq_ketbra, gaugeG_conj_stable hJ hW (m := x + 2)
    (fun j hj => gaugeS_commute_ketbra (by simp; omega) (by simp; omega) _ _) k hk,
    gaugeG_succ_conj, gaugeG_succ_conj]
  have e1 : (gaugeS J W (x + 1) : Op d L) = siteOp ⟨x + 1, h⟩ (gaugeU J W (x + 1)) := dite_eq_left h
  have e2 : (gaugeS J W x : Op d L) = siteOp ⟨x, hx⟩ (gaugeU J W x) := dite_eq_left hx
  rw [e1, e2, siteOp_conjTranspose, siteOp_conjTranspose, siteOp_right_mul_ketbra hne,
    ketbra_mul_siteOp_right hne, siteOp_left_mul_ketbra hne, ketbra_mul_siteOp_left hne,
    ← Matrix.mul_assoc, gaugeU_bond hJ hW, ← tl_eq_ketbra]
  exact gaugeG_conj_of_commute hJ hW x fun j hj => by
    rw [tl_eq_ketbra]
    exact gaugeS_commute_ketbra (by simp; omega) (by simp; omega) _ _

/-- A one-site operator is conjugated by the unitary of its site. -/
theorem gaugeG_conj_siteOp (hJ : J * Jᴴ = 1) (hW : Wᴴ * W = 1) {x : ℕ} (h : x < L)
    (o : Matrix (Fin d) (Fin d) ℂ) {k : ℕ} (hk : x + 1 ≤ k) :
    gaugeG J W k * siteOp ⟨x, h⟩ o * (gaugeG J W k)ᴴ =
      (siteOp ⟨x, h⟩ (gaugeU J W x * o * (gaugeU J W x)ᴴ) : Op d L) := by
  rw [gaugeG_conj_stable hJ hW (m := x + 1)
    (fun j hj => gaugeS_commute_siteOp (by simp; omega) _) k hk, gaugeG_succ_conj]
  have e2 : (gaugeS J W x : Op d L) = siteOp ⟨x, h⟩ (gaugeU J W x) := dite_eq_left h
  rw [e2, siteOp_conjTranspose, ← siteOp_mul, ← siteOp_mul]
  exact gaugeG_conj_of_commute hJ hW x fun j hj => gaugeS_commute_siteOp (by simp; omega) _

theorem gauge_hamiltonian (hJ : J * Jᴴ = 1) (hW : Wᴴ * W = 1) :
    gaugeG J W L * hamiltonian J L * (gaugeG J W L)ᴴ = tlH d L := by
  unfold hamiltonian tlH
  rw [Finset.mul_sum, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun l => (bond l : Op d L)) L]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val + 1 < L
  · rw [dite_eq_left h, bond_of_lt h]
    exact gaugeG_conj_bond hJ hW h (by omega)
  · rw [dite_eq_right h, bond_of_ge (by omega)]; simp

theorem gauge_charge (hJ : J * Jᴴ = 1) (hW : Wᴴ * W = 1) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : Xᵀ * J = -(J * X)) {q : Fin d → ℝ}
    (hD : Wᴴ * X * W = diagonal fun a => (q a : ℂ)) (n : ℕ) :
    gaugeG J W L * (∑ i : Fin L, if i.val < n then siteOp i X else 0) * (gaugeG J W L)ᴴ =
      (stagCharge q n : Op d L) := by
  unfold stagCharge
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val < n
  · rw [ite_eq_left h, ite_eq_left h]
    have := gaugeG_conj_siteOp hJ hW i.isLt X (k := L) (by omega)
    rw [gaugeU_charge hJ hX hD, siteOp_smul] at this
    exact this
  · rw [ite_eq_right h, ite_eq_right h]; simp

end Gauge

/-- Conjugation by a unitary matrix commutes with the exponential. -/
theorem conj_expI_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ} (hG1 : G * Gᴴ = 1)
    (hG2 : Gᴴ * G = 1) (H : Matrix ι ι ℂ) (s : ℝ) : expI (G * H * Gᴴ) s = G * expI H s * Gᴴ := by
  unfold expI
  have : NormedSpace.exp (G * (s • (Complex.I • H)) * Gᴴ) =
      G * NormedSpace.exp (s • (Complex.I • H)) * Gᴴ :=
    Matrix.exp_units_conj (⟨G, Gᴴ, hG1, hG2⟩ : (Matrix ι ι ℂ)ˣ) (s • (Complex.I • H))
  rw [← this]
  congr 1
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Conjugation by a unitary intertwines the Heisenberg evolutions. -/
theorem conj_evo {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ} (hG1 : G * Gᴴ = 1)
    (hG2 : Gᴴ * G = 1) (H : Matrix ι ι ℂ) (t : ℝ) (A : Matrix ι ι ℂ) :
    G * evo H t A * Gᴴ = evo (G * H * Gᴴ) t (G * A * Gᴴ) := by
  unfold evo
  rw [conj_expI_unitary hG1 hG2, conj_expI_unitary hG1 hG2]
  calc G * (expI H t * A * expI H (-t)) * Gᴴ
      = G * expI H t * 1 * A * 1 * expI H (-t) * Gᴴ := by
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = G * expI H t * Gᴴ * (G * A * Gᴴ) * (G * expI H (-t) * Gᴴ) := by
        rw [← hG2]; simp only [Matrix.mul_assoc]

/-- A Hermitian matrix is diagonal in an orthonormal basis, with real eigenvalues. -/
theorem exists_diagonalization {X : Matrix (Fin d) (Fin d) ℂ} (hXh : Xᴴ = X) :
    ∃ (W : Matrix (Fin d) (Fin d) ℂ) (q : Fin d → ℝ),
      Wᴴ * W = 1 ∧ X = W * (diagonal fun a => (q a : ℂ)) * Wᴴ := by
  have hH : X.IsHermitian := hXh
  refine ⟨(hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ), hH.eigenvalues, ?_, ?_⟩
  · have := mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose] at this
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this

/-- The variance of the transferred charge in the gauge of the Temperley--Lieb picture. -/
theorem transferVariance_gauge {J X W : Matrix (Fin d) (Fin d) ℂ} {q : Fin d → ℝ}
    (hJ1 : J * Jᴴ = 1) (hW1 : Wᴴ * W = 1) (hX : Xᵀ * J = -(J * X))
    (hD : Wᴴ * X * W = diagonal fun a => (q a : ℂ)) (n : ℕ) (t : ℝ) :
    transferVariance J X n t = tlVar q n t := by
  set G : Op d (2 * n) := gaugeG J W (2 * n) with hG
  have hG1 : G * Gᴴ = 1 := gaugeG_unitary hJ1 hW1 _
  have hG2 : Gᴴ * G = 1 := mul_eq_one_comm.1 hG1
  have hHam : G * hamiltonian J (2 * n) * Gᴴ = tlH d (2 * n) := gauge_hamiltonian hJ1 hW1
  have hQ : G * leftCharge X n * Gᴴ = stagCharge q n := gauge_charge hJ1 hW1 hX hD n
  have hev : G * evo (hamiltonian J (2 * n)) t (leftCharge X n) * Gᴴ =
      evo (tlH d (2 * n)) t (stagCharge q n) := by
    rw [conj_evo hG1 hG2, hHam, hQ]
  have hQh : (stagCharge q n : Op d (2 * n))ᴴ = stagCharge q n := by
    rw [stagCharge_eq_diagonal q (by omega), diagonal_conjTranspose]
    exact congrArg _ (funext fun w => Complex.conj_ofReal _)
  have key : ∀ M M' : Op d (2 * n), M' = -(G * M * Gᴴ) → trace (M * M) = trace (M' * M') := by
    intro M M' hMM'
    have hprod : M' * M' = G * (M * M) * Gᴴ := by
      rw [hMM', neg_mul_neg]
      calc G * M * Gᴴ * (G * M * Gᴴ) = G * M * (Gᴴ * G) * M * Gᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hG2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.mul_assoc G, trace_mul_comm G, Matrix.mul_assoc (M * M), hG2, Matrix.mul_one]
  have hM'h : (evo (tlH d (2 * n)) t (stagCharge q n) - stagCharge q n : Op d (2 * n))ᴴ =
      evo (tlH d (2 * n)) t (stagCharge q n) - stagCharge q n := by
    rw [conjTranspose_sub, evo_conjTranspose tlH_conjTranspose, hQh]
  have hMM' : evo (tlH d (2 * n)) t (stagCharge q n) - stagCharge q n =
      -(G * (leftCharge X n - evo (hamiltonian J (2 * n)) t (leftCharge X n)) * Gᴴ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hQ, hev]; abel
  have h1 : transferVariance J X n t =
      (trace ((leftCharge X n - evo (hamiltonian J (2 * n)) t (leftCharge X n)) *
        (leftCharge X n - evo (hamiltonian J (2 * n)) t (leftCharge X n)))).re /
          (d : ℝ) ^ (2 * n) := rfl
  rw [h1, key _ _ hMM', tlVar, hs_of_hermitian hM'h]

/-- The spectrum of a Noether charge of the singlet-projector chain: it sums to zero, and `χ` is the mean of
its squares. -/
theorem exists_charge_spectrum {J X : Matrix (Fin d) (Fin d) ℂ} (hJ : J ∈ unitaryGroup (Fin d) ℂ)
    (hXh : Xᴴ = X) (hX : Xᵀ * J = -(J * X)) :
    ∃ (W : Matrix (Fin d) (Fin d) ℂ) (q : Fin d → ℝ), Wᴴ * W = 1 ∧
      (Wᴴ * X * W = diagonal fun a => (q a : ℂ)) ∧ ∑ a, q a = 0 ∧ Branch.chi q = susceptibility X := by
  have hJ1 : J * Jᴴ = 1 := by
    have := mem_unitaryGroup_iff.1 hJ
    rwa [star_eq_conjTranspose] at this
  have hJ2 : Jᴴ * J = 1 := mul_eq_one_comm.1 hJ1
  obtain ⟨W, q, hW1, hspec⟩ := exists_diagonalization hXh
  have hD : Wᴴ * X * W = diagonal fun a => (q a : ℂ) := by
    conv_lhs => rw [hspec]
    calc Wᴴ * (W * (diagonal fun a => (q a : ℂ)) * Wᴴ) * W
        = (Wᴴ * W) * (diagonal fun a => (q a : ℂ)) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW1, Matrix.one_mul, Matrix.mul_one]
  have htr : trace X = 0 := by
    have h1 : Xᵀ = -(J * X * Jᴴ) := by
      calc Xᵀ = Xᵀ * (J * Jᴴ) := by rw [hJ1, Matrix.mul_one]
        _ = (Xᵀ * J) * Jᴴ := by rw [Matrix.mul_assoc]
        _ = -(J * X * Jᴴ) := by rw [hX, Matrix.neg_mul]
    have h2 : trace Xᵀ = -trace X := by
      rw [h1, trace_neg, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hJ2, Matrix.mul_one]
    rw [trace_transpose] at h2
    linear_combination (1 / 2 : ℂ) * h2
  have htrq : trace X = ((∑ a, q a : ℝ) : ℂ) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hW1, Matrix.mul_one, trace_diagonal]
    push_cast; rfl
  have hsumq : ∑ a, q a = 0 := by
    have := htrq.symm.trans htr
    exact_mod_cast this
  have hchi : Branch.chi q = susceptibility X := by
    unfold Branch.chi susceptibility
    congr 1
    have hXX : X * X = W * (diagonal fun a => ((q a ^ 2 : ℝ) : ℂ)) * Wᴴ := by
      conv_lhs => rw [hspec]
      calc W * (diagonal fun a => (q a : ℂ)) * Wᴴ * (W * (diagonal fun a => (q a : ℂ)) * Wᴴ)
          = W * ((diagonal fun a => (q a : ℂ)) * (Wᴴ * W) * (diagonal fun a => (q a : ℂ))) * Wᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hW1, Matrix.mul_one, diagonal_mul_diagonal]
            congr 3
            funext a
            push_cast; ring
    rw [hXX, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hW1, Matrix.mul_one,
      trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact ⟨W, q, hW1, hD, hsumq, hchi⟩

/-- **lem:alternating**. For a unitary `J` and a Hermitian `X` with `Xᵀ J = - J X`,
the eigenvalues `q` of `X` sum to zero, `χ = Σ_a q_a² / d`, and the variance of the transferred
charge of the singlet-projector chain equals the variance of the transferred staggered charge of
the Temperley--Lieb chain, on every open chain and at every time. -/
theorem transferVariance_eq {J X : Matrix (Fin d) (Fin d) ℂ} (hJ : J ∈ unitaryGroup (Fin d) ℂ)
    (hXh : Xᴴ = X) (hX : Xᵀ * J = -(J * X)) :
    ∃ q : Fin d → ℝ, ∑ a, q a = 0 ∧ Branch.chi q = susceptibility X ∧
      ∀ n t, transferVariance J X n t = tlVar q n t := by
  have hJ1 : J * Jᴴ = 1 := by
    have := mem_unitaryGroup_iff.1 hJ
    rwa [star_eq_conjTranspose] at this
  obtain ⟨W, q, hW1, hD, hsumq, hchi⟩ := exists_charge_spectrum hJ hXh hX
  exact ⟨q, hsumq, hchi, fun n t => transferVariance_gauge hJ1 hW1 hX hD n t⟩

end Kpz.Singlet

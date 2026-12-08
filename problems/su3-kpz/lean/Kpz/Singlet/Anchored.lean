import Kpz.Singlet.BondComm
import Kpz.Singlet.UGen

/-!
# The anchored generator (lem:anchored)

For a Hermitian nearest-neighbour bond `η` the fibre `U_t(k) = Uf t k` of the dynamics is a
strongly continuous unitary group on `𝒦_f` (`Kpz.Setting.Bond.uGroup_Uf`); its generator is the
fibre `K(k)` of the Liouvillian, `Kfib η k = genP (Uf · k)` (`Kpz.Singlet.genP`). This file
proves lem:anchored for every bond:

* the bounded operators `K_+ B = 𝖲^{-1}(1 - E_{(-∞,0]})[h_{01}, B]` and
  `K_- B = 𝖲 E_{(-∞,-1]}[h_{-1,0}, B]` on `𝒦_f` (`Kp`, `Km`), with `‖K_±‖ ≤ 2M`;
* for a local `B ∈ 𝒦_f`, `KB = K_0 B + 𝖲 K_+ B + 𝖲^{-1} K_- B` with `K_0 B ∈ 𝒦_f`
  (`Kfun_decomp`), hence `(KB)[k] = (KB)[0] + (e^{ik}-1)K_+B + (e^{-ik}-1)K_-B` (`fib_Kfun_sub`);
* the local vectors of `𝒦_f` are analytic vectors of `K(k)`: `U_t(k) B = Σ_n (it)^n K(k)^n B/n!`
  for `|t| < 1/(4M)` (`hasSum_Uf`), and they form a core (`IsGen.exists_approx`);
* **lem:anchored**: `K(k) = K(0) + (e^{ik}-1)K_+ + (e^{-ik}-1)K_-` with the same domain
  (`isGen_fib_iff`), every `K(k)` is self-adjoint (`isSelfAdjoint_Kfib`), and `K(k)` is a version
  of the fibre of `K`: `K(k) B[k] = (KB)[k]` for every local `B ∈ ℋ_0` (`isGen_fibK`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Filter Topology Kpz.Setting Kpz.Rows Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d] (η : Bond d)

/-! ### Symmetry and partial traces of the bond commutator -/

lemma Kb_symm (b : ℤ) (L : ℕ) (x : ℤ) (v v' : Hs d) :
    ⟪η.Kb b L x v, v'⟫_ℂ = ⟪v, η.Kb b L x v'⟫_ℂ := by
  unfold Bond.Kb
  rw [inner_emb_left, inner_emb, ← inner_conj_symm v, inner_emb_left, inner_emb]
  show Kpz.Rows.Finite.pairK _ _ = star (Kpz.Rows.Finite.pairK _ _)
  rw [← Kpz.Rows.Finite.pairK_swap]
  unfold Kpz.Rows.Finite.pairK
  apply congrArg (fun z : ℂ => ((d : ℂ) ^ L)⁻¹ * z)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    η.bondF_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (η.bondF b L x), Matrix.mul_assoc]

/-- The bond commutator is symmetric (`h` is Hermitian). -/
theorem adB_symm (x : ℤ) (v v' : Hs d) : ⟪adB η x v, v'⟫_ℂ = ⟪v, adB η x v'⟫_ℂ := by
  have h1 : Tendsto (fun n => ⟪adSeq η x v n, v'⟫_ℂ) atTop (𝓝 ⟪adB η x v, v'⟫_ℂ) :=
    (tendsto_adSeq' η x v).inner tendsto_const_nhds
  have h2 : Tendsto (fun n => ⟪v, adSeq η x v' n⟫_ℂ) atTop (𝓝 ⟪v, adB η x v'⟫_ℂ) :=
    tendsto_const_nhds.inner (tendsto_adSeq' η x v')
  have e : (fun n => ⟪adSeq η x v n, v'⟫_ℂ) = fun n => ⟪v, adSeq η x v' n⟫_ℂ := by
    funext n; exact Kb_symm η _ _ _ _ _
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2

/-- The conditional expectation onto sites away from the bond kills a bond commutator (the
partial trace over the two sites of a commutator with an operator on them vanishes). -/
theorem EL_adB_eq_zero {Λ : Set ℤ} {x : ℤ} (h1 : x ∉ Λ) (h2 : x + 1 ∉ Λ) (v : Hs d) :
    EL Λ (adB η x v) = 0 := by
  refine ext_inner_right ℂ fun z => ?_
  rw [inner_zero_left, inner_EL_symm, adB_symm, adB_eq_zero η (EL_mem Λ z) h1 h2, inner_zero_right]

/-- The partial trace over a site away from the bond commutes with the bond commutator. -/
theorem EL_Ns_adB {x y : ℤ} (h1 : y ≠ x) (h2 : y ≠ x + 1) (v : Hs d) :
    EL (Ns y) (adB η x v) = adB η x (EL (Ns y) v) := by
  have hl : Tendsto (fun n => EL (Ns y) (adSeq η x v n)) atTop (𝓝 (EL (Ns y) (adB η x v))) :=
    ((EL (Ns y)).continuous.tendsto _).comp (tendsto_adSeq' η x v)
  have e : (fun n => EL (Ns y) (adSeq η x v n)) = adSeq η x (EL (Ns y) v) := by
    funext n; unfold adSeq; exact η.EL_Kb_comm _ _ x y h1 h2 v
  rw [e] at hl
  exact tendsto_nhds_unique hl (tendsto_adSeq' η x _)

lemma adB_mem_H0 (x : ℤ) (v : Hs d) : adB η x v ∈ H0 := by
  rw [mem_H0]
  have h := tau_eq_inner (adB η x v)
  unfold tau at h
  rw [h, ← adB_symm, adB_eq_zero η (one_mem_HL ∅) (by simp) (by simp), inner_zero_left]

lemma EL_Ns_zero_of_Kf {b : Hs d} (hb : b ∈ Kf d) : EL (Ns 0) b = 0 := by
  refine ext_coef fun w => ?_
  by_cases hw : SuppIn (Ns 0) w
  · rw [EL, cproj_apply_pos _ hw]
    refine hb w fun ha => ha.1 ?_
    by_contra h0
    exact hw (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h0)) rfl
  · rw [EL, cproj_apply_neg _ hw]; rfl

lemma mem_Kf_of_EL {v : Hs d} (h1 : v ∈ HL (Set.Iic 0)) (h2 : EL (Ns 0) v = 0) : v ∈ Kf d := by
  refine mem_Kf_of h1 fun w hw h0 => hw ?_
  have hs : SuppIn (Ns 0) w := by
    intro x hx hx0
    rw [hx0] at hx
    exact (Finsupp.mem_support_iff.1 hx) h0
  have := congrArg (fun u : Hs d => (u : Word d → ℂ) w) h2
  simp only at this
  rw [EL, cproj_apply_pos _ hs] at this
  exact this

lemma Ns_inter_Iic (j : ℤ) : Ns (j + 1) ∩ Set.Iic (j + 1) = Set.Iic j := by
  ext x; simp only [Ns, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iic]; omega

lemma Iic_inter_Iic {i j : ℤ} (h : i ≤ j) : Set.Iic j ∩ Set.Iic i = Set.Iic i := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]; omega

/-! ### The operators `K_±` -/

/-- `𝖲 K_+ B = (1 - E_{(-∞,0]})[h_{01}, B]`. -/
def KpH : Hs d →L[ℂ] Hs d := adB η 0 - EL (Set.Iic 0) ∘L adB η 0

/-- `𝖲^{-1} K_- B = E_{(-∞,-1]}[h_{-1,0}, B]`. -/
def KmH : Hs d →L[ℂ] Hs d := EL (Set.Iic (-1)) ∘L adB η (-1)

lemma KpH_apply (v : Hs d) : KpH η v = adB η 0 v - EL (Set.Iic 0) (adB η 0 v) := rfl

lemma KmH_apply (v : Hs d) : KmH η v = EL (Set.Iic (-1)) (adB η (-1) v) := rfl

lemma Sh_KpH_mem {b : Hs d} (hb : b ∈ Kf d) : Sh (-1) (KpH η b) ∈ Kf d := by
  intro w hw
  rw [Sh_apply, neg_neg, KpH_apply]
  have hY : adB η 0 b ∈ HL (Set.Iic 1) := by
    refine HL_mono (fun x hx => ?_) (adB_mem η (Kf_le_Iic hb) 0)
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    omega
  have hnr : ¬ Rm 1 (shW 1 w) := by rw [rm_shW, sub_self]; exact hw
  show (adB η 0 b : Word d → ℂ) (shW 1 w) - (EL (Set.Iic 0) (adB η 0 b) : Word d → ℂ) (shW 1 w) = 0
  by_cases hs : SuppIn (Set.Iic 1) (shW 1 w)
  · have hs0 : SuppIn (Set.Iic 0) (shW 1 w) := by
      intro x hx
      have h1 := hs hx
      simp only [Set.mem_Iic] at h1 ⊢
      by_contra h2
      have hx1 : x = 1 := by omega
      subst hx1
      exact hnr ⟨Finsupp.mem_support_iff.1 hx, hs⟩
    rw [EL, cproj_apply_pos _ hs0, sub_self]
  · rw [hY _ hs, sub_eq_zero]
    have hs0 : ¬ SuppIn (Set.Iic 0) (shW 1 w) := fun h => hs fun x hx => by
      have := h hx; simp only [Set.mem_Iic] at this ⊢; omega
    rw [EL, cproj_apply_neg _ hs0]

lemma Sh_KmH_mem {b : Hs d} (hb : b ∈ Kf d) : Sh 1 (KmH η b) ∈ Kf d := by
  intro w hw
  rw [Sh_apply, KmH_apply]
  have hnr : ¬ Rm (-1) (shW (-1) w) := by rw [rm_shW, sub_neg_eq_add, neg_add_cancel]; exact hw
  by_cases hs : SuppIn (Set.Iic (-1)) (shW (-1) w)
  · rw [EL, cproj_apply_pos _ hs]
    have hs2 : SuppIn (Set.Iic (-2)) (shW (-1) w) := by
      intro x hx
      have h1 := hs hx
      simp only [Set.mem_Iic] at h1 ⊢
      by_contra h2
      have hx1 : x = -1 := by omega
      subst hx1
      exact hnr ⟨Finsupp.mem_support_iff.1 hx, hs⟩
    have h0 := EL_adB_eq_zero η (Λ := Set.Iic (-2)) (x := -1) (by simp) (by simp) b
    have := congrArg (fun u : Hs d => (u : Word d → ℂ) (shW (-1) w)) h0
    simp only at this
    rw [EL, cproj_apply_pos _ hs2] at this
    exact this
  · rw [EL, cproj_apply_neg _ hs]

/-- **`K_+`** on `𝒦_f`. -/
def Kp : Kf d →L[ℂ] Kf d :=
  ((ShL (-1) ∘L KpH η) ∘L (Kf d).subtypeL).codRestrict (Kf d) fun b => Sh_KpH_mem η b.2

/-- **`K_-`** on `𝒦_f`. -/
def Km : Kf d →L[ℂ] Kf d :=
  ((ShL 1 ∘L KmH η) ∘L (Kf d).subtypeL).codRestrict (Kf d) fun b => Sh_KmH_mem η b.2

lemma Kp_apply (b : Kf d) : ((Kp η b : Kf d) : Hs d) = Sh (-1) (KpH η b) := rfl

lemma Km_apply (b : Kf d) : ((Km η b : Kf d) : Hs d) = Sh 1 (KmH η b) := rfl

lemma Sh_Kp (b : Kf d) : Sh 1 ((Kp η b : Kf d) : Hs d) = KpH η b := by
  rw [Kp_apply, Sh_Sh_neg]

lemma Sh_Km (b : Kf d) : Sh (-1) ((Km η b : Kf d) : Hs d) = KmH η b := by
  rw [Km_apply, Sh_neg_Sh]

/-- `‖K_+‖ ≤ 2M`. -/
theorem norm_Kp_le : ‖Kp η‖ ≤ 2 * η.M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [η.M_pos]) fun b => ?_
  rw [← Submodule.norm_coe, Kp_apply, LinearIsometryEquiv.norm_map, KpH_apply]
  exact (norm_sub_EL_le_norm _ _).trans (norm_adB_le η 0 _)

/-- `‖K_-‖ ≤ 2M`. -/
theorem norm_Km_le : ‖Km η‖ ≤ 2 * η.M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [η.M_pos]) fun b => ?_
  rw [← Submodule.norm_coe, Km_apply, LinearIsometryEquiv.norm_map, KmH_apply]
  exact (norm_EL_le _ _).trans (norm_adB_le η (-1) _)

/-! ### The decomposition of `K B` for a local `B ∈ 𝒦_f` -/

lemma EL_mem_of_mem {Λ : Set ℤ} {v : Hs d} (hv : v ∈ HL Λ) (Λ' : Set ℤ) : EL Λ' v ∈ HL Λ := by
  rw [← EL_of_mem hv, EL_EL_inter]
  exact HL_mono Set.inter_subset_right (EL_mem _ _)

lemma Ns_zero_inter_Iic : Ns 0 ∩ Set.Iic (0 : ℤ) = Set.Iic (-1) := by
  ext x; simp only [Ns, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iic]; omega

lemma Ns_zero_inter_Iic' : Ns 0 ∩ Set.Iic (-1 : ℤ) = Set.Iic (-1) := by
  ext x; simp only [Ns, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iic]; omega

lemma Kf_mem_window {b : Hs d} (hb : b ∈ Kf d) {N : ℕ} (hN : b ∈ HL (Iv (-(N : ℤ)) (2 * N + 1))) :
    b ∈ HL (Iv (-(N : ℤ)) (N + 1)) := by
  refine HL_mono (fun x hx => ?_) (HL_inter hN (Kf_le_Iic hb))
  simp only [Iv, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iic] at hx ⊢
  push_cast at hx ⊢; omega

/-- **The decomposition of `K B`** (proof of lem:anchored): for a local `B ∈ 𝒦_f`,
`K_0 B := K B - 𝖲 K_+ B - 𝖲^{-1} K_- B ∈ 𝒦_f`. -/
theorem Kfun_decomp_mem {b : Hs d} (hb : b ∈ Kf d) (hloc : b ∈ Loc d) :
    η.Kfun b - KpH η b - KmH η b ∈ Kf d := by
  obtain ⟨N, hN⟩ := hloc
  have hbI := Kf_le_Iic hb
  have hK := Kfun_eq_sum_adB η hN
  set s := Finset.Ico (-(N : ℤ) - 1) (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) + 1) with hs
  have h0s : (0 : ℤ) ∈ s := by rw [hs, Finset.mem_Ico]; push_cast; omega
  have h1s : (-1 : ℤ) ∈ s.erase 0 := by
    refine Finset.mem_erase.2 ⟨by norm_num, ?_⟩
    rw [hs, Finset.mem_Ico]; push_cast; omega
  set R := ∑ x ∈ s.erase 0, adB η x b with hR
  have hKR : η.Kfun b = adB η 0 b + R := by
    rw [hK, hR]; exact (Finset.add_sum_erase s (fun x => adB η x b) h0s).symm
  have hRmem : R ∈ HL (Set.Iic 0) := by
    refine Submodule.sum_mem _ fun x hx => ?_
    rcases le_or_gt x (-1) with h | h
    · refine HL_mono (fun y hy => ?_) (adB_mem η hbI x)
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      omega
    · have hx0 : x ≠ 0 := (Finset.mem_erase.1 hx).1
      rw [adB_eq_zero η hbI (x := x) (by simp only [Set.mem_Iic]; omega)
        (by simp only [Set.mem_Iic]; omega)]
      exact Submodule.zero_mem _
  have hRE : EL (Ns 0) R = EL (Ns 0) (adB η (-1) b) := by
    rw [hR, map_sum, Finset.sum_eq_single (-1 : ℤ)]
    · intro x hx hx1
      have hx0 : x ≠ 0 := (Finset.mem_erase.1 hx).1
      rw [EL_Ns_adB η (Ne.symm hx0) (by omega), EL_Ns_zero_of_Kf hb, map_zero]
    · intro h; exact absurd h1s h
  have hY1 : adB η (-1) b ∈ HL (Set.Iic 0) := by
    refine HL_mono (fun y hy => ?_) (adB_mem η hbI (-1))
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
    omega
  have e : η.Kfun b - KpH η b - KmH η b =
      R + EL (Set.Iic 0) (adB η 0 b) - EL (Set.Iic (-1)) (adB η (-1) b) := by
    rw [hKR, KpH_apply, KmH_apply]; abel
  rw [e]
  refine mem_Kf_of_EL ?_ ?_
  · refine Submodule.sub_mem _ (Submodule.add_mem _ hRmem (EL_mem _ _)) ?_
    exact HL_mono (fun y hy => by simp only [Set.mem_Iic] at hy ⊢; omega) (EL_mem _ _)
  · rw [map_sub, map_add, hRE, ← EL_of_mem hY1, EL_EL_inter, Ns_zero_inter_Iic, EL_EL_inter,
      Ns_zero_inter_Iic, EL_EL_inter, Ns_zero_inter_Iic',
      EL_adB_eq_zero η (Λ := Set.Iic (-1)) (x := 0) (by simp) (by simp), add_zero, EL_of_mem hY1,
      sub_self]

/-- `(KB)[k] = K_0 B + e^{ik} K_+ B + e^{-ik} K_- B` for a local `B ∈ 𝒦_f`. -/
theorem fib_Kfun_Kf {b : Hs d} (hb : b ∈ Kf d) (hloc : b ∈ Loc d) (k : ℝ) :
    fib k (η.Kfun b) = (η.Kfun b - KpH η b - KmH η b) +
      Fibre.ph k 1 • ((Kp η ⟨b, hb⟩ : Kf d) : Hs d) +
        Fibre.ph k (-1) • ((Km η ⟨b, hb⟩ : Kf d) : Hs d) := by
  obtain ⟨N, hN⟩ := hloc
  have hb' := Kf_mem_window hb hN
  set W := Iv (-(N : ℤ) - 1) (N + 3) with hW
  have hsub : Iv (-(N : ℤ)) (N + 1) ⊆ W := Iv_subset (by omega) (by push_cast; omega)
  have hKW : η.Kfun b ∈ HL W := by
    have := η.Kfun_mem hb'
    exact HL_mono (Iv_subset (by omega) (by push_cast; omega)) this
  have hbond : ∀ x : ℤ, x = -1 ∨ x = 0 → adB η x b ∈ HL W := by
    intro x hx
    refine HL_mono (fun y hy => ?_) (adB_mem η hb' x)
    simp only [hW, Iv, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_setOf_eq] at hy ⊢
    push_cast at hy ⊢; omega
  have hpW : KpH η b ∈ HL W := by
    rw [KpH_apply]
    exact Submodule.sub_mem _ (hbond 0 (Or.inr rfl)) (EL_mem_of_mem (hbond 0 (Or.inr rfl)) _)
  have hmW : KmH η b ∈ HL W := by
    rw [KmH_apply]; exact EL_mem_of_mem (hbond (-1) (Or.inl rfl)) _
  have hZW : η.Kfun b - KpH η b - KmH η b ∈ HL W :=
    Submodule.sub_mem _ (Submodule.sub_mem _ hKW hpW) hmW
  have e : η.Kfun b = (η.Kfun b - KpH η b - KmH η b) + KpH η b + KmH η b := by abel
  conv_lhs => rw [e]
  rw [fib_add k (Submodule.add_mem _ hZW hpW) hmW, fib_add k hZW hpW,
    fib_of_Kf k (Kfun_decomp_mem η hb ⟨N, hN⟩), ← Sh_Kp η ⟨b, hb⟩, ← Sh_Km η ⟨b, hb⟩,
    fib_Sh, fib_Sh, fib_of_Kf k (Kp η ⟨b, hb⟩).2, fib_of_Kf k (Km η ⟨b, hb⟩).2]

lemma ph_zero_left (n : ℤ) : Fibre.ph 0 n = 1 := by
  unfold Fibre.ph; simp

/-- `(KB)[k] - (KB)[0] = (e^{ik} - 1) K_+ B + (e^{-ik} - 1) K_- B` for a local `B ∈ 𝒦_f`. -/
theorem fib_Kfun_sub {b : Hs d} (hb : b ∈ Kf d) (hloc : b ∈ Loc d) (k : ℝ) :
    fib k (η.Kfun b) = fib 0 (η.Kfun b) +
      (Fibre.ph k 1 - 1) • ((Kp η ⟨b, hb⟩ : Kf d) : Hs d) +
        (Fibre.ph k (-1) - 1) • ((Km η ⟨b, hb⟩ : Kf d) : Hs d) := by
  rw [fib_Kfun_Kf η hb hloc k, fib_Kfun_Kf η hb hloc 0, ph_zero_left, ph_zero_left, sub_smul,
    sub_smul, one_smul, one_smul]
  abel

/-! ### Fibres of `K B` for local `B ∈ ℋ_0` -/

lemma Kfun_mem_H0 {v : Hs d} (hv : v ∈ Loc d) : η.Kfun v ∈ H0 := by
  obtain ⟨N, hN⟩ := hv
  rw [Kfun_eq_sum_adB η hN]
  exact Submodule.sum_mem _ fun x _ => adB_mem_H0 η x v

lemma hasFib_loc (k : ℝ) {v : Hs d} (hv : v ∈ Loc d) (h0 : v ∈ H0) : HasFib k v (fib k v) := by
  obtain ⟨N, hN⟩ := hv; exact hasFib_local k hN h0

lemma Kfun_sum {ι : Type*} (s : Finset ι) {v : ι → Hs d} (hv : ∀ i ∈ s, v i ∈ Loc d) :
    η.Kfun (∑ i ∈ s, v i) = ∑ i ∈ s, η.Kfun (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using η.Kfun_smul (Submodule.zero_mem (Loc d)) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      η.Kfun_add (hv a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ fun i hi => hv i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hv i (Finset.mem_insert_of_mem hi)]

/-- `(KB)[k] = Σ_j e^{ikj} (K B^{(j)})[k]` for a local `B ∈ ℋ_0`. -/
theorem fib_Kfun_eq_sum {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (h0 : B ∈ H0) (k : ℝ) :
    fib k (η.Kfun B) = ∑ j ∈ Finset.Ico a (a + n), Fibre.ph k j • fib k (η.Kfun (comp j B)) := by
  have hcl : ∀ j, comp j B ∈ Loc d := fun j => mem_Loc_of_mem (comp_mem_HL hB j)
  have e : η.Kfun B = ∑ j ∈ Finset.Ico a (a + n), Sh j (η.Kfun (comp j B)) := by
    conv_lhs => rw [local_decomp hB h0]
    rw [Kfun_sum η _ fun j _ => mem_Loc_of_mem (Sh_mem_HL (comp_mem_HL hB j) j)]
    exact Finset.sum_congr rfl fun j _ => η.Kfun_Sh_loc (hcl j) j
  have h1 : HasFib k (η.Kfun B) (∑ j ∈ Finset.Ico a (a + n),
      Fibre.ph k j • fib k (η.Kfun (comp j B))) := by
    rw [e]
    exact HasFib.sum _ fun j _ => (hasFib_loc k (η.Kfun_mem_Loc (hcl j))
      (Kfun_mem_H0 η (hcl j))).shift j
  exact (hasFib_loc k (η.Kfun_mem_Loc (mem_Loc_of_mem hB)) (Kfun_mem_H0 η (mem_Loc_of_mem hB))).unique h1

/-- `(KB)[k] = (K B[k])[k]` for a local `B ∈ ℋ_0`. -/
theorem fib_Kfun_fib {B : Hs d} (hB : B ∈ Loc d) (h0 : B ∈ H0) (k : ℝ) :
    fib k (η.Kfun B) = fib k (η.Kfun (fib k B)) := by
  obtain ⟨N, hN⟩ := hB
  have hcl : ∀ j, comp j B ∈ Loc d := fun j => mem_Loc_of_mem (comp_mem_HL hN j)
  rw [fib_Kfun_eq_sum η hN h0 k, fib_eq_sum k hN,
    Kfun_sum η _ fun j _ => Submodule.smul_mem _ _ (hcl j)]
  have hf : fib k B ∈ Loc d := mem_Loc_of_mem (fib_mem_HL k hN)
  have h1 : HasFib k (∑ j ∈ Finset.Ico (-(N : ℤ)) (-(N : ℤ) + (2 * N + 1 : ℕ)),
      η.Kfun (Fibre.ph k j • comp j B)) (∑ j ∈ Finset.Ico (-(N : ℤ)) (-(N : ℤ) + (2 * N + 1 : ℕ)),
        Fibre.ph k j • fib k (η.Kfun (comp j B))) := by
    refine HasFib.sum _ fun j _ => ?_
    rw [η.Kfun_smul (hcl j)]
    exact (hasFib_loc k (η.Kfun_mem_Loc (hcl j)) (Kfun_mem_H0 η (hcl j))).smul _
  have hl : ∑ j ∈ Finset.Ico (-(N : ℤ)) (-(N : ℤ) + (2 * N + 1 : ℕ)),
      η.Kfun (Fibre.ph k j • comp j B) ∈ Loc d :=
    Submodule.sum_mem _ fun j _ => η.Kfun_mem_Loc (Submodule.smul_mem _ _ (hcl j))
  have h0' : ∑ j ∈ Finset.Ico (-(N : ℤ)) (-(N : ℤ) + (2 * N + 1 : ℕ)),
      η.Kfun (Fibre.ph k j • comp j B) ∈ H0 :=
    Submodule.sum_mem _ fun j _ => Kfun_mem_H0 η (Submodule.smul_mem _ _ (hcl j))
  exact h1.unique (hasFib_loc k hl h0')

/-! ### `K(k)` on the local vectors of `𝒦_f` and the series of `U_t(k)` -/

variable (d) in
/-- The local vectors of `𝒦_f`. -/
def D0 : Submodule ℂ (Kf d) := (Loc d).comap (Kf d).subtype

lemma dense_D0 : Dense ((D0 d : Submodule ℂ (Kf d)) : Set (Kf d)) :=
  Dense.mono (fun a (ha : a ∈ {a : Kf d | (a : Hs d) ∈ L0 d}) =>
    (show a ∈ D0 d from (Submodule.mem_inf.1 ha).1)) dense_local_Kf

/-- A local vector of `𝒦_f` as a local vector. -/
def locOf (x : D0 d) : Loc d := ⟨((x : Kf d) : Hs d), x.2⟩

lemma fib_Kfun_mem_Loc {v : Hs d} (hv : v ∈ Loc d) (k : ℝ) : fib k (η.Kfun v) ∈ Loc d := by
  obtain ⟨N, hN⟩ := η.Kfun_mem_Loc hv; exact mem_Loc_of_mem (fib_mem_HL k hN)

lemma fib_add_loc (k : ℝ) {v v' : Hs d} (hv : v ∈ Loc d) (h0 : v ∈ H0) (hv' : v' ∈ Loc d)
    (h0' : v' ∈ H0) : fib k (v + v') = fib k v + fib k v' :=
  (hasFib_loc k (Submodule.add_mem _ hv hv') (Submodule.add_mem _ h0 h0')).unique
    ((hasFib_loc k hv h0).add (hasFib_loc k hv' h0'))

/-- **`K(k)` on the local vectors of `𝒦_f`**: `B ↦ (KB)[k]`. -/
def Tk (k : ℝ) : D0 d →ₗ[ℂ] D0 d where
  toFun x := ⟨fibK k (η.Kfun ((x : Kf d) : Hs d)), fib_Kfun_mem_Loc η x.2 k⟩
  map_add' x y := by
    apply Subtype.ext; apply Subtype.ext
    show fib k (η.Kfun (((x : Kf d) : Hs d) + ((y : Kf d) : Hs d))) =
      fib k (η.Kfun ((x : Kf d) : Hs d)) + fib k (η.Kfun ((y : Kf d) : Hs d))
    have hx : ((x : Kf d) : Hs d) ∈ Loc d := x.2
    have hy : ((y : Kf d) : Hs d) ∈ Loc d := y.2
    rw [η.Kfun_add hx hy]
    exact fib_add_loc k (η.Kfun_mem_Loc x.2) (Kfun_mem_H0 η x.2) (η.Kfun_mem_Loc y.2)
      (Kfun_mem_H0 η y.2)
  map_smul' c x := by
    apply Subtype.ext; apply Subtype.ext
    show fib k (η.Kfun (c • ((x : Kf d) : Hs d))) = c • fib k (η.Kfun ((x : Kf d) : Hs d))
    have hx : ((x : Kf d) : Hs d) ∈ Loc d := x.2
    rw [η.Kfun_smul hx, fib_smul]

lemma Tk_coe (k : ℝ) (x : D0 d) :
    (((Tk η k x : D0 d) : Kf d) : Hs d) = fib k (η.Kfun ((x : Kf d) : Hs d)) := rfl

lemma Kloc_pow_mem_H0 (v : Loc d) (hv : (v : Hs d) ∈ H0) (n : ℕ) :
    (((η.Kloc ^ n) v : Loc d) : Hs d) ∈ H0 := by
  cases n with
  | zero => simpa using hv
  | succ n =>
    rw [Kpz.Setting.pow_succ_apply, η.Kloc_coe]
    exact Kfun_mem_H0 η ((η.Kloc ^ n) v).2

/-- `K(k)^n B = (K^n B)[k]`. -/
theorem Tk_pow_coe (k : ℝ) (x : D0 d) (n : ℕ) :
    ((((Tk η k ^ n) x : D0 d) : Kf d) : Hs d) = fib k (((η.Kloc ^ n) (locOf x) : Loc d) : Hs d) := by
  have hx0 : ((x : Kf d) : Hs d) ∈ H0 := Kf_le_H0 (x : Kf d).2
  induction n with
  | zero => simp only [pow_zero, Module.End.one_apply]; exact (fib_of_Kf k (x : Kf d).2).symm
  | succ n ih =>
    rw [Kpz.Setting.pow_succ_apply, Tk_coe, ih, Kpz.Setting.pow_succ_apply, η.Kloc_coe,
      ← fib_Kfun_fib η ((η.Kloc ^ n) (locOf x)).2 (Kloc_pow_mem_H0 η (locOf x) hx0 n)]

lemma sqrt_window_le (r n : ℕ) : Real.sqrt ((r + 2 * n : ℕ) : ℝ) ≤ ((r : ℝ) + 1) * 2 ^ n := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : (n : ℝ) + 1 ≤ 2 ^ n := by
    have := Nat.lt_two_pow_self (n := n)
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  rw [mul_pow]
  have hA : ((n : ℝ) + 1) ^ 2 ≤ (2 ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have hB : 2 * (n : ℝ) + 1 ≤ (2 ^ n) ^ 2 := by nlinarith
  have hC : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by nlinarith
  calc (r : ℝ) + 2 * n ≤ ((r : ℝ) + 1) * (2 * n + 1) := by nlinarith
    _ ≤ ((r : ℝ) + 1) ^ 2 * (2 ^ n) ^ 2 := mul_le_mul hC hB (by positivity) (by positivity)

/-- The norms of the powers: `‖K(k)^n B‖ ≤ (r+1) 2^n ‖K^n B‖` and `‖J_{ρ,k} K^n B‖` likewise. -/
lemma norm_Tk_pow_le (k : ℝ) (x : D0 d) {N : ℕ}
    (hN : ((x : Kf d) : Hs d) ∈ HL (Iv (-(N : ℤ)) (2 * N + 1))) (n : ℕ) :
    ‖(((Tk η k ^ n) x : D0 d) : Kf d)‖ ≤
      (((2 * N + 1 : ℕ) : ℝ) + 1) * 2 ^ n * ‖(((η.Kloc ^ n) (locOf x) : Loc d) : Hs d)‖ ∧
    ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ‖Jz k ρ (((η.Kloc ^ n) (locOf x) : Loc d) : Hs d)‖ ≤
      (((2 * N + 1 : ℕ) : ℝ) + 1) * 2 ^ n * ‖(((η.Kloc ^ n) (locOf x) : Loc d) : Hs d)‖ := by
  have hx0 : ((x : Kf d) : Hs d) ∈ H0 := Kf_le_H0 (x : Kf d).2
  have hw := (η.Kloc_pow_eq (-(N : ℤ) - n) (2 * N + 1 + 2 * n) n (-(N : ℤ)) (2 * N + 1)
    (locOf x) hN le_rfl (by push_cast; omega)).2
  have hs := sqrt_window_le (2 * N + 1) n
  have hH := Kloc_pow_mem_H0 η (locOf x) hx0 n
  constructor
  · rw [← Submodule.norm_coe, Tk_pow_coe]
    exact (norm_fib_le k hw hH).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  · intro ρ h0 h1
    exact (norm_Jz_local_le' k h0 h1 hw hH).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

lemma summable_Tk_bound (x : D0 d) {N : ℕ}
    (hN : ((x : Kf d) : Hs d) ∈ HL (Iv (-(N : ℤ)) (2 * N + 1))) {t : ℝ}
    (ht : |t| < 1 / (4 * η.M)) :
    Summable fun n : ℕ => |t| ^ n / (n.factorial : ℝ) *
      ((((2 * N + 1 : ℕ) : ℝ) + 1) * 2 ^ n * ‖(((η.Kloc ^ n) (locOf x) : Loc d) : Hs d)‖) := by
  have hM := η.M_pos
  refine summable_of_pow_bound' (r := 2 * N + 1) (C := (((2 * N + 1 : ℕ) : ℝ) + 1) *
    ‖((x : Kf d) : Hs d)‖) (K := 4 * η.M) (by positivity) (fun n => by positivity) (fun n => ?_) ht
  have h := η.norm_Kloc_pow_le (locOf x) hN n
  have e : (4 * η.M) ^ n = 2 ^ n * (2 * η.M) ^ n := by rw [← mul_pow]; ring
  rw [e]
  have hp : (0 : ℝ) ≤ (((2 * N + 1 : ℕ) : ℝ) + 1) * 2 ^ n := by positivity
  have hl : ((locOf x : Loc d) : Hs d) = ((x : Kf d) : Hs d) := rfl
  rw [hl] at h
  calc (((2 * N + 1 : ℕ) : ℝ) + 1) * 2 ^ n * ‖(((η.Kloc ^ n) (locOf x) : Loc d) : Hs d)‖
      ≤ (((2 * N + 1 : ℕ) : ℝ) + 1) * 2 ^ n * ((2 * η.M) ^ n *
          (((2 * N + 1 + n).factorial / (2 * N + 1).factorial : ℝ)) * ‖((x : Kf d) : Hs d)‖) :=
        mul_le_mul_of_nonneg_left h hp
    _ = _ := by ring

/-- **The local vectors of `𝒦_f` are analytic vectors of `K(k)`**:
`U_t(k) B = Σ_n (it)^n K(k)^n B/n!` for `|t| < 1/(4M)`. -/
theorem hasSum_Uf (k : ℝ) (x : D0 d) {t : ℝ} (ht : |t| < 1 / (4 * η.M)) :
    HasSum (fun n : ℕ => ec t n • (((Tk η k ^ n) x : D0 d) : Kf d)) (η.Uf t k (x : Kf d)) := by
  obtain ⟨N, hN⟩ := (show ((x : Kf d) : Hs d) ∈ Loc d from x.2)
  set v := locOf x with hv
  have hx0 : ((x : Kf d) : Hs d) ∈ H0 := Kf_le_H0 (x : Kf d).2
  set m : ℕ → ℝ := fun n => |t| ^ n / (n.factorial : ℝ) *
    ((((2 * N + 1 : ℕ) : ℝ) + 1) * 2 ^ n * ‖(((η.Kloc ^ n) v : Loc d) : Hs d)‖) with hm
  have hmS : Summable m := summable_Tk_bound η x hN ht
  have hwin : ∀ n : ℕ, (((η.Kloc ^ n) v : Loc d) : Hs d) ∈
      HL (Iv (-(N : ℤ) - n) (2 * N + 1 + 2 * n)) := fun n =>
    (η.Kloc_pow_eq (-(N : ℤ) - n) (2 * N + 1 + 2 * n) n (-(N : ℤ)) (2 * N + 1)
      v hN le_rfl (by push_cast; omega)).2
  have hD : ∀ n : ℕ, HasFib k (ec t n • (((η.Kloc ^ n) v : Loc d) : Hs d))
      (ec t n • fib k (((η.Kloc ^ n) v : Loc d) : Hs d)) := fun n =>
    (hasFib_local k (hwin n) (Kloc_pow_mem_H0 η v hx0 n)).smul _
  have hb : ∀ n ρ, 0 < ρ → ρ < 1 →
      ‖Jz k ρ (ec t n • (((η.Kloc ^ n) v : Loc d) : Hs d))‖ ≤ m n := by
    intro n ρ h0 h1
    rw [map_smul, norm_smul, norm_ec, hm]
    exact mul_le_mul_of_nonneg_left ((norm_Tk_pow_le η k x hN n).2 ρ h0.le h1) (by positivity)
  have hsum := η.U_hasSum v ht
  obtain ⟨hF, -⟩ := HasFib.tsum hD hmS hb hsum
  have hF2 : HasFib k (η.U t ((x : Kf d) : Hs d)) ((η.Uf t k (x : Kf d) : Kf d) : Hs d) :=
    η.hasFib_U_apply (hasFib_self k (x : Kf d).2) t
  have heq := hF2.unique hF
  have hcS : Summable fun n : ℕ => ec t n • fib k (((η.Kloc ^ n) v : Loc d) : Hs d) := by
    refine Summable.of_norm_bounded hmS fun n => ?_
    rw [norm_smul, norm_ec, hm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := (norm_Tk_pow_le η k x hN n).1
    rwa [← Submodule.norm_coe, Tk_pow_coe] at this
  have hS : HasSum (fun n : ℕ => ec t n • fib k (((η.Kloc ^ n) v : Loc d) : Hs d))
      ((η.Uf t k (x : Kf d) : Kf d) : Hs d) := by rw [heq]; exact hcS.hasSum
  rw [← Topology.IsInducing.hasSum_iff (g := (Kf d).subtype) Topology.IsInducing.subtypeVal]
  convert hS using 1
  · funext n
    show ec t n • ((((Tk η k ^ n) x : D0 d) : Kf d) : Hs d) = _
    rw [Tk_pow_coe]
  · rfl

/-- `K(k) B = (KB)[k]` for a local `B ∈ 𝒦_f`: the derivative of `U_t(k) B` at `0`. -/
theorem isGen_Tk (k : ℝ) (x : D0 d) :
    IsGen (fun t => η.Uf t k) (x : Kf d) ((Tk η k x : D0 d) : Kf d) := by
  obtain ⟨N, hN⟩ := (show ((x : Kf d) : Hs d) ∈ Loc d from x.2)
  have hM := η.M_pos
  have hs : 0 < 1 / (8 * η.M) := by positivity
  have hs4 : |1 / (8 * η.M)| < 1 / (4 * η.M) := by
    rw [abs_of_pos hs]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hsum := summable_Tk_bound η x hN hs4
  rw [abs_of_pos hs] at hsum
  have h := isGen_of_series (V := fun t => η.Uf t k) (x := (x : Kf d))
    (c := fun n => (((Tk η k ^ n) x : D0 d) : Kf d)) hs ?_ ?_
  · simpa only [pow_one] using h
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
    exact mul_le_mul_of_nonneg_left (norm_Tk_pow_le η k x hN n).1 (by positivity)
  · intro t ht
    exact hasSum_Uf η k x (ht.trans (by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith))

/-! ### lem:anchored -/

/-- **The fibre `K(k)` of the Liouvillian**: the generator of the fibre dynamics `U_t(k)`
(`U_t(k) = e^{itK(k)}`, sec:fibers). -/
def Kfib (k : ℝ) : Kf d →ₗ.[ℂ] Kf d := genP (fun t => η.Uf t k)

lemma dense_genDom_Uf (k : ℝ) :
    Dense ((genDom (fun t => η.Uf t k) : Submodule ℂ (Kf d)) : Set (Kf d)) :=
  Dense.mono (fun x (hx : x ∈ D0 d) => ⟨_, isGen_Tk η k ⟨x, hx⟩⟩) dense_D0

lemma dense_dom_Uf (k : ℝ) : Dense {x : Kf d | ∃ y, IsGen (fun t => η.Uf t k) x y} :=
  dense_genDom_Uf η k

/-- **lem:anchored: `K(k)` is self-adjoint** for every `k`. -/
theorem isSelfAdjoint_Kfib (k : ℝ) : IsSelfAdjoint (Kfib η k) :=
  isSelfAdjoint_genP (η.uGroup_Uf k) (dense_genDom_Uf η k)

/-- `K(k) - K(0) = (e^{ik} - 1) K_+ + (e^{-ik} - 1) K_-`. -/
def Bk (k : ℝ) : Kf d →L[ℂ] Kf d :=
  (Fibre.ph k 1 - 1) • Kp η + (Fibre.ph k (-1) - 1) • Km η

lemma Tk_eq (k : ℝ) (x : D0 d) :
    ((Tk η k x : D0 d) : Kf d) = ((Tk η 0 x : D0 d) : Kf d) + Bk η k (x : Kf d) := by
  apply Subtype.ext
  rw [Tk_coe, Submodule.coe_add, Tk_coe, fib_Kfun_sub η (x : Kf d).2 x.2 k, Bk]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Submodule.coe_add,
    Submodule.coe_smul]
  rw [add_assoc]

lemma exists_approx_Uf (k : ℝ) {u w : Kf d} (h : IsGen (fun t => η.Uf t k) u w) :
    ∃ x : ℕ → D0 d, Tendsto (fun n => (x n : Kf d)) atTop (𝓝 u) ∧
      Tendsto (fun n => ((Tk η k (x n) : D0 d) : Kf d)) atTop (𝓝 w) :=
  IsGen.exists_approx (η.uGroup_Uf k) (D0 d) dense_D0 (Tk η k)
    (by have := η.M_pos; positivity) (fun x t ht => hasSum_Uf η k x ht) (isGen_Tk η k) h

/-- **lem:anchored**: `K(k) = K(0) + (e^{ik}-1)K_+ + (e^{-ik}-1)K_-`, with
`D(K(k)) = D(K(0))`. -/
theorem isGen_fib_iff (k : ℝ) (x y : Kf d) :
    IsGen (fun t => η.Uf t 0) x y ↔ IsGen (fun t => η.Uf t k) x (y + Bk η k x) := by
  constructor
  · intro h
    obtain ⟨z, hz1, hz2⟩ := exists_approx_Uf η 0 h
    refine IsGen.of_tendsto (η.uGroup_Uf k) (dense_dom_Uf η k) (fun n => isGen_Tk η k (z n)) hz1 ?_
    simp_rw [Tk_eq η k]
    exact hz2.add (((Bk η k).continuous.tendsto x).comp hz1)
  · intro h
    obtain ⟨z, hz1, hz2⟩ := exists_approx_Uf η k h
    refine IsGen.of_tendsto (η.uGroup_Uf 0) (dense_dom_Uf η 0) (fun n => isGen_Tk η 0 (z n)) hz1 ?_
    have h3 : Tendsto (fun n => ((Tk η k (z n) : D0 d) : Kf d) - Bk η k (z n : Kf d)) atTop
        (𝓝 (y + Bk η k x - Bk η k x)) := hz2.sub (((Bk η k).continuous.tendsto x).comp hz1)
    rw [add_sub_cancel_right] at h3
    refine h3.congr fun n => ?_
    rw [Tk_eq η k, add_sub_cancel_right]

/-- **lem:anchored: `K(k)` is a version of the fibre of `K`**: for a local `B ∈ ℋ_0`,
`B[k] ∈ D(K(k))` and `K(k) B[k] = (KB)[k]`. -/
theorem isGen_fibK (k : ℝ) {B : Hs d} (hB : B ∈ Loc d) (h0 : B ∈ H0) :
    IsGen (fun t => η.Uf t k) (fibK k B) (fibK k (η.Kfun B)) := by
  obtain ⟨N, hN⟩ := hB
  set s := Finset.Ico (-(N : ℤ)) (-(N : ℤ) + (2 * N + 1 : ℕ))
  have hcD : ∀ j, (⟨comp j B, comp_mem j B⟩ : Kf d) ∈ D0 d := fun j =>
    show comp j B ∈ Loc d from mem_Loc_of_mem (comp_mem_HL hN j)
  have hg := IsGen.sum (V := fun t => η.Uf t k) s (x := fun j => Fibre.ph k j •
      (⟨comp j B, comp_mem j B⟩ : Kf d))
    (y := fun j => Fibre.ph k j • ((Tk η k ⟨_, hcD j⟩ : D0 d) : Kf d))
    fun j _ => (isGen_Tk η k ⟨_, hcD j⟩).smul _
  have e1 : fibK k B = ∑ j ∈ s, Fibre.ph k j • (⟨comp j B, comp_mem j B⟩ : Kf d) := by
    apply Subtype.ext
    rw [coe_fibK, fib_eq_sum k hN, Submodule.coe_sum]
    rfl
  have e2 : fibK k (η.Kfun B) = ∑ j ∈ s, Fibre.ph k j • ((Tk η k ⟨_, hcD j⟩ : D0 d) : Kf d) := by
    apply Subtype.ext
    rw [coe_fibK, fib_Kfun_eq_sum η hN h0 k, Submodule.coe_sum]
    rfl
  rw [e1, e2]; exact hg

/-! ### `K' = i(K_+ - K_-)` and the kernel of `K(0)` -/

lemma suppIn_shW_Iic {m : ℤ} {w : Word d} (hw : SuppIn (Set.Iic m) w) (n : ℤ) :
    SuppIn (Set.Iic (m + n)) (shW n w) := by
  intro x hx
  have hx' : x - n ∈ (w.support : Set ℤ) := by
    rw [Finset.mem_coe, Finsupp.mem_support_iff, ← shW_apply]
    exact Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hx)
  have := hw hx'
  simp only [Set.mem_Iic] at this ⊢; omega

lemma Sh_mem_Iic {m : ℤ} {v : Hs d} (hv : v ∈ HL (Set.Iic m)) (n : ℤ) :
    Sh n v ∈ HL (Set.Iic (m + n)) := by
  intro w hw
  rw [Sh_apply]
  apply hv
  intro hs
  apply hw
  have := suppIn_shW_Iic hs n
  rwa [shW_add, add_neg_cancel, shW_zero] at this

lemma inner_Sh_neg (n : ℤ) (u v : Hs d) : ⟪Sh (-n) u, v⟫_ℂ = ⟪u, Sh n v⟫_ℂ := by
  rw [← (Sh n).inner_map_map, Sh_Sh_neg]

lemma EL_Iic_Sh_one_Kf {y : Hs d} (hy : y ∈ Kf d) : EL (Set.Iic 0) (Sh 1 y) = 0 := by
  refine ext_coef fun w => ?_
  by_cases hs : SuppIn (Set.Iic 0) w
  · rw [EL, cproj_apply_pos _ hs, Sh_apply]
    refine hy _ fun ha => ha.1 ?_
    have := suppIn_shW_Iic hs (-1)
    by_contra h0
    have h1 := this (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h0))
    simp at h1
  · rw [EL, cproj_apply_neg _ hs]; rfl

lemma inner_Kp_coe (x y : Kf d) :
    ⟪((Kp η x : Kf d) : Hs d), (y : Hs d)⟫_ℂ = ⟪(x : Hs d), ((Km η y : Kf d) : Hs d)⟫_ℂ := by
  have hmem : Sh (-1) (x : Hs d) ∈ HL (Set.Iic (-1)) := by
    simpa using Sh_mem_Iic (Kf_le_Iic x.2) (-1)
  rw [Kp_apply, Km_apply, inner_Sh_neg, KpH_apply, KmH_apply, inner_sub_left,
    inner_EL_symm _ (adB η 0 _), EL_Iic_Sh_one_Kf y.2, inner_zero_right, sub_zero, adB_symm,
    ← inner_Sh_neg, ← inner_EL_symm, EL_of_mem hmem, inner_Sh_neg, ← adB_Sh,
    show (-1 : ℤ) + 1 = 0 by norm_num]

/-- **`K_+^* = K_-`**. -/
theorem inner_Kp (x y : Kf d) : ⟪Kp η x, y⟫_ℂ = ⟪x, Km η y⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_inner]; exact inner_Kp_coe η x y

/-- **`K' = i(K_+ - K_-)`**, the derivative of `K(k)` at `k = 0`. -/
def Kd : Kf d →L[ℂ] Kf d := Complex.I • (Kp η - Km η)

lemma Kd_coe (x : Kf d) : ((Kd η x : Kf d) : Hs d) =
    Complex.I • (((Kp η x : Kf d) : Hs d) - ((Km η x : Kf d) : Hs d)) := rfl

/-- `K'` is self-adjoint. -/
theorem isSelfAdjoint_Kd : IsSelfAdjoint (Kd η) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  show ⟪Kd η x, y⟫_ℂ = ⟪x, Kd η y⟫_ℂ
  have h2 : ⟪((Km η x : Kf d) : Hs d), (y : Hs d)⟫_ℂ = ⟪(x : Hs d), ((Kp η y : Kf d) : Hs d)⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_Kp_coe, inner_conj_symm]
  rw [Submodule.coe_inner, Submodule.coe_inner, Kd_coe, Kd_coe, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, inner_Kp_coe, h2, Complex.conj_I]
  ring

lemma norm_exp_I_sub_le (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I‖ ≤ 3 * x ^ 2 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  rcases le_or_gt |x| 1 with h | h
  · have := Complex.norm_exp_sub_one_sub_id_le (x := (x : ℂ) * Complex.I) (by rw [hn]; exact h)
    rw [hn, sq_abs] at this
    nlinarith [sq_nonneg x]
  · have h1 : ‖Complex.exp (x * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp_ofReal_mul_I]
    calc ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I‖
        ≤ ‖Complex.exp (x * Complex.I)‖ + ‖(1 : ℂ)‖ + ‖(x : ℂ) * Complex.I‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = 2 + |x| := by rw [h1, hn, norm_one]; ring
      _ ≤ 3 * x ^ 2 := by
          have : |x| ^ 2 = x ^ 2 := sq_abs x
          nlinarith [abs_nonneg x]

/-- `‖K(k) - K(0) - k K'‖ ≤ 12 M k²`. -/
theorem norm_Bk_sub_le (k : ℝ) (x : Kf d) :
    ‖Bk η k x - (k : ℂ) • Kd η x‖ ≤ 12 * η.M * k ^ 2 * ‖x‖ := by
  have e : Bk η k - (k : ℂ) • Kd η =
      (Complex.exp (k * Complex.I) - 1 - k * Complex.I) • Kp η +
        (Complex.exp ((-k : ℝ) * Complex.I) - 1 - (-k : ℝ) * Complex.I) • Km η := by
    have a1 : (k : ℂ) * ((1 : ℤ) : ℂ) * Complex.I = k * Complex.I := by push_cast; ring
    have a2 : (k : ℂ) * ((-1 : ℤ) : ℂ) * Complex.I = ((-k : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [Bk, Kd, Fibre.ph]
    rw [a1, a2]
    push_cast
    module
  have e2 : Bk η k x - (k : ℂ) • Kd η x = (Bk η k - (k : ℂ) • Kd η) x := rfl
  rw [e2, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 := norm_exp_I_sub_le k
  have h2 := norm_exp_I_sub_le (-k)
  have h3 : ‖Kp η x‖ ≤ 2 * η.M * ‖x‖ := ((Kp η).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_Kp_le η) (norm_nonneg _))
  have h4 : ‖Km η x‖ ≤ 2 * η.M * ‖x‖ := ((Km η).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_Km_le η) (norm_nonneg _))
  rw [neg_sq] at h2
  have hM := η.M_pos
  calc _ ≤ 3 * k ^ 2 * (2 * η.M * ‖x‖) + 3 * k ^ 2 * (2 * η.M * ‖x‖) :=
        add_le_add (mul_le_mul h1 h3 (norm_nonneg _) (by positivity))
          (mul_le_mul h2 h4 (norm_nonneg _) (by positivity))
    _ = 12 * η.M * k ^ 2 * ‖x‖ := by ring

/-- The kernel of `K(0)`: the vectors fixed by the fibre dynamics at `k = 0`. -/
def kerK0 : Submodule ℂ (Kf d) where
  carrier := {x | ∀ t, η.Uf t 0 x = x}
  add_mem' hx hy t := by rw [map_add, hx t, hy t]
  zero_mem' t := map_zero _
  smul_mem' c x hx t := by rw [map_smul, hx t]

lemma mem_kerK0_iff (x : Kf d) : x ∈ kerK0 η ↔ IsGen (fun t => η.Uf t 0) x 0 :=
  (isGen_zero_iff (η.uGroup_Uf 0) x).symm

lemma isClosed_kerK0 : IsClosed ((kerK0 η : Submodule ℂ (Kf d)) : Set (Kf d)) := by
  have : ((kerK0 η : Submodule ℂ (Kf d)) : Set (Kf d)) = ⋂ t : ℝ, {x | η.Uf t 0 x = x} := by
    ext x; simp [kerK0]
  rw [this]
  exact isClosed_iInter fun t => isClosed_eq (η.Uf t 0).continuous continuous_id

instance : (kerK0 η).HasOrthogonalProjection := by
  have : IsClosed ((kerK0 η : Submodule ℂ (Kf d)) : Set (Kf d)) := isClosed_kerK0 η
  have : CompleteSpace (kerK0 η) := IsClosed.completeSpace_coe (s := ((kerK0 η : Submodule ℂ (Kf d)) : Set (Kf d)))
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- `P = 1_{\{0\}}(K(0))`, the orthogonal projection onto the kernel of `K(0)`. -/
def PE : Kf d →L[ℂ] Kf d := (kerK0 η).starProjection

/-- **The Euler velocity operator** `V_E = P K' P` (sec:hidden). -/
def VE : Kf d →L[ℂ] Kf d := PE η ∘L Kd η ∘L PE η

end Kpz.Singlet

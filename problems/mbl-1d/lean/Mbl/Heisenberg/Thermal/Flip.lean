module

public import Mbl.Heisenberg.Thermal.Passivity
public import Mbl.Memory.ZeroVelocity

/-!
# A local spin transition in a longitudinal field

The operator X flips the spin only if its Pauli Z value is the specified
sign. The field term at that site therefore changes the energy by a
known amount, up to a bounded commutator with the two incident bonds.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset Mbl.Memory Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator

variable {Λ : Finset ℤ} {i : ℤ} {σ : ℝ} {A T : Op Λ}

lemma flip_anticommute (hi : i ∈ Λ) :
    Z Λ i * siteX (⟨i,hi⟩ : ↥Λ) = -(siteX (⟨i,hi⟩ : ↥Λ) * Z Λ i) := by
  let k : ↥Λ := ⟨i,hi⟩
  rw [Z,dite_eq_left hi]
  change siteZ k * siteX k = -(siteX k * siteZ k)
  ext x y
  rw [siteZ,realDiag,Matrix.neg_apply,diagonal_mul,mul_diagonal]
  by_cases h : flip k x = y
  · subst y
    cases he : x k <;> simp [spin,siteX,he]
  · simp [siteX,h]

lemma spin_flip (hi : i ∈ Λ) (hσ : σ^2 = 1) :
    ∃ X : Op Λ, Supported {i} X ∧ ‖X‖ ≤ 2 ∧
      star X * X = (1 + σ • Z Λ i) + (1 + σ • Z Λ i) ∧
      Z Λ i * X - X * Z Λ i = (-2*σ) • X := by
  let F := siteX (⟨i,hi⟩ : ↥Λ)
  let T := (1 : Op Λ) + σ • Z Λ i
  have hF : F ∈ unitary (Op Λ) := by
    rw [Unitary.mem_iff,(siteX_hermitian _).isSelfAdjoint.star_eq,siteX_sq]
    exact ⟨rfl,rfl⟩
  have hf : Supported {i} F :=
    (ProductSystem.onSites_siteX (⟨i,hi⟩ : ↥Λ)).mono (by simp)
  have ht : Supported {i} T := by
    rw [show T = 1 + (σ:ℂ) • Z Λ i by rw [Complex.coe_smul]]
    exact (Supported.one _).add ((Z_supported _ _).smul _)
  have hT : star T = T := by
    rw [show T = 1 + σ • Z Λ i from rfl,star_add,star_one,star_smul,star_trivial,
      (Z_selfAdjoint _ _).star_eq]
  have hr : T * Z Λ i = σ • T := by
    unfold T
    rw [add_mul,one_mul,smul_mul_assoc,Z_sq hi,smul_add,smul_smul,← sq,hσ,one_smul,add_comm]
  have hl : Z Λ i * T = σ • T := by
    rw [← hr]
    unfold T
    rw [mul_add,mul_one,mul_smul_comm,add_mul,one_mul,smul_mul_assoc]
  refine ⟨F*T,hf.mul ht,?_,?_,?_⟩
  · rw [CStarRing.norm_mem_unitary_mul _ hF]
    refine (norm_add_le _ _).trans ?_
    have he : |σ| = 1 := by
      rw [← Real.sqrt_sq_eq_abs,hσ,Real.sqrt_one]
    rw [norm_smul,norm_one,Real.norm_eq_abs,he,one_mul]
    linarith [Z_norm_le Λ i]
  · rw [star_mul,hT,mul_assoc,← mul_assoc (star F),hF.1,one_mul]
    change T * T = T + T
    rw [show T * T = T * (1 + σ • Z Λ i) from rfl,mul_add,mul_one,mul_smul_comm,
      hr,smul_smul,← sq,hσ,one_smul]
  · have ha : Z Λ i * F = -(F * Z Λ i) := flip_anticommute hi
    rw [← mul_assoc,ha,neg_mul,mul_assoc,hl,mul_assoc,hr,mul_smul_comm,
      neg_mul,neg_smul,show 2*σ = σ+σ by ring,add_smul]
    abel

private lemma exchange_sum_bound (ha : Supported {i} A) (hA : ‖A‖ ≤ 2) :
    ‖∑ j ∈ Λ, (exchange Λ j * A - A * exchange Λ j)‖ ≤ 8 := by
  let S := Λ ∩ {i-1,i}
  have he (j : ℤ) (hj : j ∈ Λ) (hj' : j ∉ S) :
      exchange Λ j * A - A * exchange Λ j = 0 := by
    have h : Disjoint {j,j+1} ({i} : Finset ℤ) := by
      refine Finset.disjoint_left.mpr fun k hk hk' => hj' (mem_inter.mpr ⟨hj,?_⟩)
      simp only [mem_insert,mem_singleton] at hk hk' ⊢
      omega
    exact sub_eq_zero.mpr ((exchange_supported _ _).commute ha h).eq
  rw [← sum_subset (show S ⊆ Λ from inter_subset_left) he]
  have hc : S.card ≤ 2 := by
    refine (card_le_card (show S ⊆ {i-1,i} from inter_subset_right)).trans ?_
    simp
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 4 ?_).trans ?_)
  · intro j _
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    linarith [mul_le_of_le_one_left (norm_nonneg A) (exchange_norm_le Λ j)]
  · rw [nsmul_eq_mul]
    linarith [show (S.card:ℝ) ≤ 2 by exact_mod_cast hc]

lemma spin_flip_commutator (hi : i ∈ Λ) (ha : Supported {i} A) (hA : ‖A‖ ≤ 2)
    (hc : Z Λ i * A - A * Z Λ i = (-2*σ) • A) (W : ℝ) (ω : ℤ → ℝ) :
    ∃ R : Op Λ, ‖R‖ ≤ 8 ∧ H Λ W ω * A - A * H Λ W ω = R - (σ * W * ω i) • A := by
  refine ⟨_,exchange_sum_bound ha hA,?_⟩
  have he (j : ℤ) :
      (exchange Λ j + ((W * ω j / 2 : ℝ) : ℂ) • Z Λ j) * A -
        A * (exchange Λ j + ((W * ω j / 2 : ℝ) : ℂ) • Z Λ j) =
      exchange Λ j * A - A * exchange Λ j +
        (W * ω j / 2) • (Z Λ j * A - A * Z Λ j) := by
    rw [Complex.coe_smul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub]
    abel
  rw [H,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
  simp_rw [he]
  rw [sum_add_distrib,Finset.sum_eq_single_of_mem (f := fun j =>
    (W * ω j / 2) • (Z Λ j * A - A * Z Λ j)) i hi,hc,smul_smul,
    show W * ω i / 2 * (-2 * σ) = -(σ * W * ω i) by ring,neg_smul,sub_eq_add_neg]
  intro j _ hj
  rw [((Z_supported Λ j).commute ha (by simpa using hj)).eq,sub_self,smul_zero]

theorem field_bias (hi : i ∈ Λ) (hσ : σ^2 = 1) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) :
    β * (σ * W * ω i) * (1 + σ * (gibbs (H Λ W ω) β (Z Λ i)).re) ≤
      2 + 8 * |β| := by
  obtain ⟨X,hX,hN,hp,hc⟩ := spin_flip hi hσ
  obtain ⟨R,hR,he⟩ := spin_flip_commutator hi hX hN hc W ω
  have hG := H_selfAdjoint Λ W ω
  have hh := (passivity_bound hG β X).trans (pow_le_pow_left₀ (norm_nonneg _) hN 2)
  have hr : |(gibbs (H Λ W ω) β (star X * R)).re| ≤ 2 * 8 := by
    refine (Complex.abs_re_le_norm _).trans ((gibbs_norm_le hG _ _).trans
      ((norm_mul_le _ _).trans ?_))
    rw [norm_star]
    exact mul_le_mul hN hR (norm_nonneg _) (by norm_num)
  have hu : β * (gibbs (H Λ W ω) β (star X * R)).re ≤ |β| * (2 * 8) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr (abs_nonneg β))
  rw [he,mul_sub,mul_smul_comm,hp,gibbs_sub,gibbs_smul_real,gibbs_add,
    gibbs_add,gibbs_smul_real,gibbs_one hG] at hh
  simp only [Complex.sub_re,Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.one_re] at hh
  linarith

/-- The field values are allowed to depend on temperature but never on volume. -/
theorem large_field_sign {W β : ℝ} (hW : W ≠ 0) (hb : β ≠ 0) (hi : i ∈ Λ)
    (hσ : σ^2 = 1) :
    let x := σ * (5+16*|β|) / (β*W)
    σ * (gibbs (H Λ W (fun _ => x)) β (Z Λ i)).re ≤ -(1/2) := by
  let x := σ * (5+16*|β|) / (β*W)
  have he : β * (σ * W * x) = 5+16*|β| := by
    unfold x
    field_simp
    exact hσ
  have h := field_bias hi hσ W (fun _ => x) β
  rw [he] at h
  dsimp only
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 5+16*|β|)
  linarith

end Mbl.Heisenberg.Thermal

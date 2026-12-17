import Kpz.Yangian.MixedCommutant

/-!
# Unitary interchanges for generic separations

The equation for the adjoints implies that the squared modulus of
a solution belongs to the commutant of the source rows. Where this
commutant is scalar a nonzero solution can be normalized directly.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Filter Topology
open scoped Matrix.Norms.Operator

variable {N : ℕ} {G : LieAlg N} {V : Rep G γ}

omit [DecidableEq α] in
lemma square_commutes {M U W : Mat α} (h : M * U = W * M) (h' : M * Uᴴ = Wᴴ * M) :
    U * (Mᴴ * M) = Mᴴ * M * U := by
  have g := congrArg Matrix.conjTranspose h'
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_conjTranspose] at g
  rw [← mul_assoc,g,mul_assoc,← h,mul_assoc]

lemma normalize [Nonempty α] {X : Mat α} (hne : X ≠ 0)
    {z : ℂ} (h : Xᴴ * X = z • 1) :
    ∃ c : ℂ, c • X ∈ Matrix.unitaryGroup α ℂ := by
  have hp := re_ntr_conjTranspose_mul_self_pos X hne
  rw [h,ntr_smul,ntr_one,mul_one] at hp
  have he := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,conjTranspose_conjTranspose,h,conjTranspose_smul,conjTranspose_one] at he
  have hc := congrArg ntr he
  rw [ntr_smul,ntr_smul,ntr_one,mul_one,mul_one,Complex.star_def] at hc
  have hz := Complex.conj_eq_iff_re.mp hc.symm
  let r := Real.sqrt z.re
  have hr : (r:ℂ)^2 = z := by
    rw [← Complex.ofReal_pow,show r^2 = z.re from Real.sq_sqrt hp.le,hz]
  have hn : z ≠ 0 := by rintro rfl; exact lt_irrefl _ hp
  refine ⟨(r:ℂ)⁻¹,Matrix.mem_unitaryGroup_iff.mpr (mul_eq_one_comm.mp ?_)⟩
  change ((r:ℂ)⁻¹ • X)ᴴ * ((r:ℂ)⁻¹ • X) = 1
  rw [conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,
    mul_smul_comm,smul_smul,← sq,inv_pow,hr,h,smul_smul,inv_mul_cancel₀ hn,one_smul]

namespace Row

variable (A : Row V α) (B : Row V β) {t : ℝ}

lemma modulus (X : A.Joint B) (hx : A.system B t X = 0) :
    A.commutant B t (A.adj B X * X) = 0 := by
  have he : A.M B (A.adj B X * X) = (A.M B X)ᴴ * A.M B X := by
    rw [M,M,Subalgebra.coe_mul,map_mul,conjTranspose_auxHom]
    rfl
  apply Prod.ext
  · funext x
    have h := A.value_A B X t x
    have h' := A.dual_A B X t x
    rw [hx,Prod.fst_zero,Coeff.nil_A,eq_comm,sub_eq_zero] at h
    rw [hx,Prod.snd_zero,Coeff.nil_A,eq_comm,sub_eq_zero] at h'
    change adM _ (A.M B (A.adj B X * X)) = 0
    rw [he]
    exact ad_eq_zero (square_commutes h h')
  funext x
  have h := A.value_B B X t x
  have h' := A.dual_B B X t x
  rw [hx,Prod.fst_zero,Coeff.nil_B,eq_comm,sub_eq_zero] at h
  rw [hx,Prod.snd_zero,Coeff.nil_B,eq_comm,sub_eq_zero] at h'
  change adM _ (A.M B (A.adj B X * X)) = 0
  rw [he]
  exact ad_eq_zero (square_commutes h h')

def Interchange (u : ℝ) (M : PairM α β) : Prop :=
  (∀ a, Commute M (A.T₂ B a)) ∧
    ∀ x, firstTwo α β γ M * (A.first x * B.second (x+u)) =
      B.second (x+u) * A.first x * firstTwo α β γ M

lemma interchange (X : A.Joint B) (ht : t ≠ 0) (hx : A.system B t X = 0) :
    A.Interchange B t⁻¹ X.val := by
  refine ⟨A.fixed B X,fun x => ?_⟩
  have h := A.value_A B X t x
  rw [hx,Prod.fst_zero,Coeff.nil_A,eq_comm,sub_eq_zero,farB_shift B ht,
    mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc] at h
  exact (smul_right_injective _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht))) h

def Admits (u : ℝ) : Prop :=
  ∃ M : Matrix.unitaryGroup (α × β) ℂ, A.Interchange B u M.val

variable [Nonempty α] [Nonempty β] [Nonempty γ] {A B} {R : ℝ → PairM γ γ}

theorem CommonExchange.generic (h : A.CommonExchange B R) (ha : A.Rigid) (hb : B.Rigid) :
    ∀ᶠ u : ℝ in cofinite, A.Admits B u := by
  have hi : Tendsto (fun u : ℝ => u⁻¹) cofinite cofinite :=
    (show Function.Injective (fun u : ℝ => u⁻¹) from inv_injective).tendsto_cofinite
  have hn : ∀ᶠ u : ℝ in cofinite, u ≠ 0 := by
    apply mem_cofinite.mpr
    simp
  filter_upwards [hn,hi.eventually (A.generic_commutant B)] with u hu hs
  obtain ⟨X,hx,hne⟩ := h.kernel ha hb u⁻¹
  obtain ⟨z,hz⟩ := hs _ (A.modulus B X hx)
  obtain ⟨c,hc⟩ := normalize (X:=X.val) (z:=z) (fun he => hne (Subtype.ext he)) hz
  have hm := A.interchange B (c • X) (inv_ne_zero hu) (by rw [map_smul,hx,smul_zero])
  rw [inv_inv] at hm
  exact ⟨⟨c • X.val,hc⟩,hm⟩

end Row
end Kpz.Yangian.Mixed

module

public import Squeezing.FieldGroundReflection
public import Squeezing.WardHistory

@[expose] public section

/-!
# A derivative criterion on qubit lattices

A cut is specified by an assignment of crossing bonds, a permutation
of the bond indices, and the two halves. The identification of spin
configurations with a pair of half configurations can include the bit
reversal of the reflected copy. We prove the norm identities of both
the coefficient fields and the spin tensors from these finite data.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity HybridGibbs ChainOperators Parity Exchange
open scoped InnerProductSpace Topology

variable {N n : ℕ}

/-- Product states across a cut, with complex conjugation on the right. -/
def tensorKet (e : Config N ≃ Config n × Config n) (x y : Space n) : Space N :=
  WithLp.toLp 2 (fun i => x (e i).1 * star (y (e i).2))

def qubitHalves (e : Config N ≃ Config n × Config n) : Halves (Space N) (Space n) where
  pair := tensorKet e
  product := by
    intro x y u v
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum]
    have h := e.sum_comp (fun ij => (u ij.1 * star (v ij.2)) * star (x ij.1 * star (y ij.2)))
    rw [Fintype.sum_prod_type] at h
    refine h.trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change u i * star (v j) * star (x i * star (y j)) = u i * star (x i) * (y j * star (v j))
    rw [star_mul, star_star]
    ring
  dimension := by
    simp only [Space, finrank_euclideanSpace, Fintype.card_congr e, Fintype.card_prod, sq]

variable {I : Type*} [Fintype I] [DecidableEq I]

def crossing (cut : Fin N → I) (i : I) (a : BondCoefficients N) : BondCoefficients N :=
  WithLp.toLp 2 (fun j => if cut j = i then a j else 0)

theorem crossing_sum (cut : Fin N → I) (a : BondCoefficients N) :
    ∑ i, crossing cut i a = a := by
  apply PiLp.ext
  intro j
  change (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ i, crossing cut i a) = a j
  rw [map_sum]
  change (∑ i, if cut j = i then a j else 0) = a j
  simp

theorem crossing_square (cut : Fin N → I) (a : BondCoefficients N) :
    ∑ i, ‖crossing cut i a‖^2 = ‖a‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, crossing]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (cut j)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- Keep the first side and copy it to the other side with a minus sign. -/
def copyFirst (r : Equiv.Perm (Fin N)) (side : Fin N → Bool) (a : BondCoefficients N) :
    BondCoefficients N := WithLp.toLp 2 (fun j => if side j then a j else -a (r j))

def copySecond (r : Equiv.Perm (Fin N)) (side : Fin N → Bool) (a : BondCoefficients N) :
    BondCoefficients N := WithLp.toLp 2 (fun j => if side j then -a (r j) else a j)

omit [Fintype I] [DecidableEq I] in
theorem copied_norm (r : Equiv.Perm (Fin N)) (side : Fin N → Bool) (a : BondCoefficients N) :
    reflected (copyFirst r side a) (copySecond r side a) = ‖a‖^2 := by
  rw [reflected, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  have h : (∑ i, (‖copyFirst r side a i‖^2 + ‖copySecond r side a i‖^2)) =
      ∑ i, (‖a i‖^2 + ‖a (r i)‖^2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [copyFirst, copySecond]
    split <;> simp [add_comm]
  rw [h, Finset.sum_add_distrib, Equiv.sum_comp r (fun i => ‖a i‖^2)]
  ring

/-- The zero correction describes direct deletion of crossing fields.
Other choices allow a decaying tail into the bulk. -/
def bondCuts (cut : Fin N → I) (r : I → Equiv.Perm (Fin N)) (side : I → Fin N → Bool)
    {δ : ℝ} (D : BondCoefficients N →L[ℝ] BondCoefficients N) (hd : ‖D‖ ≤ δ) :
    Cuts I (BondCoefficients N) δ where
  erase := crossing cut
  left := fun i a => copyFirst (r i) (side i) (a - (crossing cut i a + D (crossing cut i a)))
  right := fun i a => copySecond (r i) (side i) (a - (crossing cut i a + D (crossing cut i a)))
  correction := D
  small := hd
  partition := crossing_sum cut
  square := crossing_square cut
  equation := fun i _ => copied_norm (r i) (side i) _

/-- Explicit susceptibility coefficient from a first derivative D and
a second derivative C times the erased mass plus ε. -/
def historyCost (N M : ℕ) (δ τ D C ε Δ : ℝ) : ℝ :=
  transferCost N M δ τ D (C/2) (ε/2 + τ*Real.sqrt N*(2+δ)*D) Δ

/-- Spin squeezing from local insertion estimates at a reflection plane.
The gap, planar order, energy cost and the first two derivative bounds
on the history contraction are separate hypotheses. -/
theorem history_squeezing [Nonempty I] {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {H : Op N} {E₀ E h a b K Δ δ τ D C ε : ℝ} {v ψ : Space N}
    (p : Equiv.Perm (Fin N)) (e : I → Config N ≃ Config n × Config n)
    (cut : Fin N → I) (r : I → Equiv.Perm (Fin N)) (side : I → Fin N → Bool)
    (A : BondCoefficients N →L[ℝ] BondCoefficients N) (hA : ‖A‖ ≤ δ)
    (hc : Commute H (jz N)) (hp : ∀ w, allX N (H w) = H (allX N w))
    (g₀ : Ground H E₀ v) (g : Ground (field H (jx N) h) E ψ)
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (hscale : 1 ≤ h*(N : ℝ)^2)
    (hsmall : b*K ≤ 2*a)
    (horder : a*(N : ℝ)^2 ≤ ‖jx N v‖^2)
    (hcost : expval (comm (jx N) (comm H (jx N))) v ≤ K*N)
    (hΔ : 0 < Δ) (gap : Gap (field H (jx N) h) E ψ Δ)
    (hd : 0 < loss δ) (hτ : 0 < τ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hist : HistoryFamily (fun i => qubitHalves (e i)) W (bondCuts cut r side A hA)
      (field H (jx N) h) (bondSource p) E τ D C ε) :
    let m := fraction a b
    let χ := historyCost N (Fintype.card I) δ τ D C ε Δ
    m*N ≤ expval (jx N) ψ ∧
    expval (jz N) ψ = 0 ∧ 4*‖jz N ψ‖^4 ≤ χ*N*h*expval (jx N) ψ ∧
    Conjecture.squeezeWitness ψ (Real.sqrt (χ*h/(4*m^3))) := by
  have hs : ∀ w, allX N (field H (jx N) h w) = field H (jx N) h (allX N w) := by
    intro w
    simp only [field, sub_apply, smul_apply, map_sub, map_smul, hp, allX_jx]
  have hz := bond_sources p g hΔ gap hs
  have ht := hist.transfer hz g hτ.le hD
  have hδ := (norm_nonneg _).trans hA
  exact reflection_squeezing p (bondCuts cut r side A hA) hc hp g₀ g hN ha hb hscale hsmall
    horder hcost hΔ gap hd hτ hD (by positivity) (by positivity) ht

/-- With a gap of order at least N⁻², polynomially small first-order
errors suffice. The second-order cost C may, for instance, be proportional
to the square of a logarithm of the volume. -/
theorem historyCost_bound {M : ℕ} {δ τ D C ε Δ : ℝ}
    (hN : 0 < N) (hM : M ≤ N) (hd₀ : 0 ≤ δ) (hd : δ ≤ 1/10)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (h₁ : D * (N:ℝ)^4 ≤ 1) (h₂ : ε * N ≤ 1) (hgap : 1 ≤ Δ * (N:ℝ)^2) :
    historyCost N M δ τ D C ε Δ ≤ (C/2 + 8)/τ := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hN
  have hm : (M:ℝ) ≤ N := by exact_mod_cast hM
  have hn' : 0 < (N:ℝ) := by linarith
  have hΔ : 0 < Δ := pos_of_mul_pos_left (zero_lt_one.trans_le hgap) (sq_nonneg _)
  have hl : 1/2 ≤ loss δ := by
    unfold loss
    nlinarith
  have hl' : 0 < loss δ := by linarith
  have hsqrt : Real.sqrt N ≤ N := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  have hm₁ : (M:ℝ) * (ε/2) ≤ 1/2 := by
    linarith only [h₂,mul_le_mul_of_nonneg_right hm hε]
  have hsize : D*(N:ℝ)^2 ≤ 1 := by
    refine le_trans ?_ h₁
    gcongr
    norm_num
  have hm₂ : (M:ℝ) * (τ*Real.sqrt N*(2+δ)*D) ≤ 3 := calc
    _ ≤ (N:ℝ) * (1*N*3*D) := by gcongr; linarith
    _ ≤ _ := by linarith only [hsize]
  have hm₃ : (M:ℝ) * (4*D*Real.sqrt N/Δ) ≤ 4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hΔ).mpr
    calc
      _ ≤ (N:ℝ) * (4*D*N) := by gcongr
      _ ≤ _ := by
        apply (mul_le_mul_iff_of_pos_right (sq_pos_of_ne_zero hn'.ne')).mp
        linarith only [h₁, hgap]
  unfold historyCost transferCost
  rw [← mul_div_assoc, ← add_div, div_right_comm _ τ (loss δ), div_right_comm _ τ 2]
  apply div_le_div_of_nonneg_right _ hτ.le
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (div_le_iff₀ hl').mpr
  have h₃ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (C/2+8)*2)
  linarith only [hm₁,hm₂,hm₃,h₃]

end Squeezing.FieldGround

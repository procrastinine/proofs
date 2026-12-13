module

public import Squeezing.GraphEnergySharpShift

@[expose] public section

/-!
# Measuring a spatial profile of one spin component

Each local Pauli factor either preserves the simultaneous eigenvalues or
changes the sign of one of them. Two factors can therefore induce a shift
whose square is at most twice the sum of the two squared coefficients.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {A B C : Single} {m v : Fin N → ℝ} {w : Space N}

theorem row_symmetric (ha : Axis A) (v : Fin N → ℝ) :
    (row A v).toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (ha.row_star _)

theorem site_symmetric (ha : Axis A) (i : Fin N) :
    (site A i).toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (ha.site_star _)

theorem reverse_anti (h : Anticommute A B) : Anticommute B A := by
  intro n i
  rw [h i,neg_neg]

theorem axis_cases (ha : Axis A) (hb : Axis B) : A = B ∨ Anticommute A B := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr xy_anti
  · exact Or.inr (reverse_anti zx_anti)
  · exact Or.inr (reverse_anti xy_anti)
  · exact Or.inl rfl
  · exact Or.inr yz_anti
  · exact Or.inr zx_anti
  · exact Or.inr (reverse_anti yz_anti)
  · exact Or.inl rfl

theorem site_anti (h : Anticommute A B) (i : Fin N) :
    site A i * site B i = -(site B i * site A i) := by
  rw [site,site,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
    GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,h i,smul_neg,smul_neg,neg_neg]

structure Configuration (A : Single) (m : Fin N → ℝ) (w : Space N) : Prop where
  eigen : ∀ i, site A i w = (m i:ℂ) • w
  bound : ∀ i, |m i| ≤ 1/2

def value (v m : Fin N → ℝ) := ∑ i, v i * m i

theorem Configuration.level (h : Configuration A m w) (v : Fin N → ℝ) :
    row A v w = (value v m:ℂ) • w := by
  simp only [row,sum_apply,smul_apply,h.eigen,smul_smul,value,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.sum_smul]

theorem Configuration.change (h : Configuration A m w)
    (ha : Axis A) (hb : Axis B) (i : Fin N) :
    ∃ t : Fin N → ℝ, Configuration A t (site B i w) ∧
      ∀ v : Fin N → ℝ, (value v m - value v t)^2 ≤ v i ^ 2 := by
  rcases axis_cases ha hb with rfl|hc
  · refine ⟨m,⟨fun j => ?_,h.bound⟩,fun v => by simpa using sq_nonneg (v i)⟩
    rw [←mul_apply_eq_comp,(parallel A j i).eq,mul_apply_eq_comp,h.eigen,map_smul]
  let t (j : Fin N) := if j=i then -m j else m j
  refine ⟨t,⟨fun j => ?_,fun j => ?_⟩,?_⟩
  · by_cases he : j=i
    · subst j
      rw [←mul_apply_eq_comp,site_anti hc,neg_apply,mul_apply_eq_comp,h.eigen,map_smul]
      simp only [t,ite_true,Complex.ofReal_neg,neg_smul]
    rw [←mul_apply_eq_comp,(sites_commute A B he).eq,mul_apply_eq_comp,h.eigen,map_smul]
    simp only [t,ite_eq_right he]
  · simp only [t]
    split <;> simpa only [abs_neg] using h.bound j
  intro v
  rw [value,value,←Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp only [t,ite_true]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (h.bound i) 2
    rw [sq_abs] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (v i))]
  · intro j _ hji
    simp only [t,ite_eq_right hji,sub_self]
  simp

/-- Bounds on the cost of measuring the spatial profile v. -/
structure Localized {ι : Type*} [Fintype ι] (P : ι → Op N) (v : Fin N → ℝ) : Prop
    extends Measurement P where
  single : ∀ {B}, Axis B → ∀ i, ‖channel P (site B i) - site B i‖ ≤ 4*v i ^ 2
  pair : ∀ {B C}, Axis B → Axis C → ∀ i j,
    ‖channel P (site B i * site C j) - site B i * site C j‖ ≤ 4*(v i ^ 2 + v j ^ 2)

theorem localization (ha : Axis A) (v : Fin N → ℝ) :
    ∃ r : Readout (row A v), Localized r.P v := by
  obtain ⟨b,e,he⟩ := Axial.joint_basis (spin_dimension N) (site A) (site_symmetric ha) (parallel A)
  let m (k) (i) := e i k
  have hh (k) : Configuration A (m k) (b k) := by
    refine ⟨fun i => he i k,fun i => ?_⟩
    change |e i k| ≤ 1/2
    rw [←level_expval _ _ _ (b.norm_eq_one k) (he i k)]
    exact (QuarticThermal.Distance.norm_bound _ _ (b.norm_eq_one k)).trans (ha.site_norm i)
  let r : Readout (row A v) := ⟨b,fun k => value v (m k),fun k => (hh k).level v,
    row_symmetric ha v⟩
  refine ⟨r,r.complete,?_,?_⟩
  · intro B hb i
    refine le_trans (r.shift (L:=v i^2) (sq_nonneg _) ?_) ?_
    · intro k
      obtain ⟨t,ht,hs⟩ := (hh k).change ha hb i
      exact ⟨_,ht.level v,hs v⟩
    linarith only [mul_le_mul_of_nonneg_right (hb.site_norm i) (sq_nonneg (v i))]
  intro B C hb hc i j
  refine le_trans (r.shift (L:=2*(v i ^ 2 + v j ^ 2)) (by positivity) ?_) ?_
  · intro k
    obtain ⟨t,ht,hs⟩ := (hh k).change ha hc j
    obtain ⟨u,hu,hw⟩ := ht.change ha hb i
    refine ⟨_,hu.level v,?_⟩
    change (value v (m k) - value v u)^2 ≤ _
    linarith only [hs v,hw v,sq_nonneg (value v (m k) - 2*value v t + value v u)]
  have hn := (norm_mul_le _ _).trans
    (mul_le_mul (hb.site_norm i) (hc.site_norm j) (norm_nonneg _) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right hn (add_nonneg (sq_nonneg (v i)) (sq_nonneg (v j)))]

end Squeezing.GraphEnergy.Sharp

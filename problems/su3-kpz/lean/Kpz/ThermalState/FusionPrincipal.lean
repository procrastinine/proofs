import Kpz.ThermalState.FusionPartial

/-!
# Principal term at all translates of each fundamental source
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


structure SameOrder (k : ℕ) (f g : ScalarField) : Prop where
  left : Fraction k f
  right : Fraction k g
  remainder : Fraction (k+1) (f-g)

namespace SameOrder

variable {k l : ℕ} {f g v w : ScalarField}

lemma linear (e : Bool) (x : ℂ) : SameOrder 1 (reciprocal e x) (reciprocal e 0) :=
  ⟨.inv _ _,.inv _ _,.inv_diff _ _ _⟩

lemma mul (hf : SameOrder k f g) (hw : SameOrder l v w) : SameOrder (k+l) (f*v) (g*w) := by
  have h₀ := hf.remainder.mul hw.left
  have h₁ := hf.right.mul hw.remainder
  rw [Nat.succ_add] at h₀
  rw [←Nat.add_assoc] at h₁
  exact ⟨hf.left.mul hw.left,hf.right.mul hw.right,
    (h₀.add h₁).congr (Large.of_forall fun n z => by simp;ring)⟩

end SameOrder

def pair (x : ℂ) := reciprocal true x * reciprocal false (-x)

lemma pair_order (x : ℂ) : SameOrder 2 (pair x) (pair 0) := by
  simpa [pair] using (SameOrder.linear true x).mul (SameOrder.linear false (-x))

def principal (d : ℕ) : ScalarField := (d:ℂ)⁻¹ • (pair 0 * pair 0)

/-- Polynomial dependence on the width has been taken out. -/
def reduced (d : ℕ) (f : ScalarField) : ScalarField := fun n z => f n z / size d n

lemma pole_shift (u : ℤ) :
    Large fun n z => poleProduct ((n:ℤ)+1+u) z ≠ 0 ∧
      (poleProduct ((n:ℤ)+1+u) z)⁻¹ = pair (tip*u) n z := by
  refine ((factor_bound true (tip*u)).and (factor_bound false (-(tip*u)))).mono
    fun n z ⟨ht,hf⟩ => ?_
  have he : poleProduct ((n:ℤ)+1+u) z =
      (lineFactor true n z + tip*u) * (lineFactor false n z + -(tip*u)) := by
    unfold poleProduct lineFactor
    simp
    ring
  rw [he]
  exact ⟨mul_ne_zero ht.1 hf.1,mul_inv _ _⟩

lemma reduced_seed (a : Jet.Plane d) :
    Large fun n z =>
      reduced d (view (seed d) a) n z =
        ((d:ℂ)⁻¹ • (pair (tip*a.val) * pair (tip*((a.val:ℂ)+2)))) n z := by
  refine ((pole_shift a.val).and (pole_shift ((a.val:ℤ)+2))).mono fun n z ht => ?_
  have hk : axis n a-1 = (n:ℤ)+1+a.val := by unfold axis;omega
  have hl : axis n a+1 = (n:ℤ)+1+((a.val:ℤ)+2) := by unfold axis;omega
  obtain ⟨⟨he,hh⟩,⟨hf,hg⟩⟩ := ht
  rw [←hk] at he hh
  rw [←hl] at hf hg
  push_cast at hh hg
  have hn : (size d n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (size_pos _ _).ne'
  simp only [reduced,view_seed a n he hf,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  rw [mul_assoc (size d n:ℂ),mul_right_comm, mul_inv_cancel₀ hn,one_mul]
  rw [←hh,←hg]

theorem seed_principal (a : Jet.Plane d) :
    Fraction 5 (reduced d (view (seed d) a) - principal d) := by
  have h := (pair_order (tip*a.val)).mul (pair_order (tip*((a.val:ℂ)+2)))
  refine (h.remainder.smul (d:ℂ)⁻¹).congr ((reduced_seed a).mono fun n z he => ?_)
  simp only [smul_sub,Pi.sub_apply,he,principal]

lemma principal_fraction (d : ℕ) : Fraction 4 (principal d) :=
  ((pair_order 0).right.mul (pair_order 0).right).smul _

theorem Orbit.expand {f : ScalarField} {c : ℂ} (h : Orbit d f c) :
    Fraction 5 (reduced d f - c • principal d) := by
  induction h with
  | zero => exact (Fraction.zero 5).congr (Large.of_forall fun _ _ => by simp [reduced])
  | seed a => simpa using seed_principal a
  | add _ _ hi hj =>
    exact (hi.add hj).congr (Large.of_forall fun n z => by simp [reduced];ring)
  | smul _ c hi =>
    exact (hi.smul c).congr (Large.of_forall fun n z => by simp [reduced];ring)
  | @shift f c _ v hi =>
    have he := ((principal_fraction d).diff 0 v).smul c
    exact ((hi.shift 0 v).add he).congr (Large.of_forall fun n z => by
      simp [reduced,translate];ring)

lemma Orbit.difference {f : ScalarField} {c : ℂ} (h : Orbit d f c) (a : Jet.Plane d) :
    Fraction 5 (reduced d f - c • reduced d (view (Fusion.seed d) a)) := by
  exact (h.expand.sub ((seed_principal a).smul c)).congr
    (Large.of_forall fun n z => by simp;ring)

end Kpz.ThermalState.Fusion

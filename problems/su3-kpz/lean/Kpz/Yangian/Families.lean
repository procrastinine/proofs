import Kpz.Yangian.Sutherland
import Kpz.Yangian.Symmetry
import Kpz.LaxFamily.Exists

/-!
# Permutation and exterior-power spin chains

For the defining spin and every exterior power the physical coefficient
is one. A comparison with these bonds determines all invariant solutions
on the same site, including solutions with zero coefficient.
-/

noncomputable section

open Matrix Kpz.LaxFamily Kpz.Lax

namespace Kpz.Yangian

variable {N d n a : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {h k : Two d} {y v : Fin N → ℝ} {σ τ : ℝ}

lemma Invariant.scale (hi : Invariant V h) (c : ℂ) : Invariant V (c • h) := by
  intro a
  rw [smul_mul_assoc, mul_smul_comm, hi a]

lemma Test.affine {q : One d} (ht : Test V h τ q) (c : ℝ) (z : ℂ) :
    Test V ((c : ℂ) • h + z • 1) (c*τ) q := by
  unfold Test at *
  rw [ad_apply h] at ht
  rw [ad_apply, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, one_mul, mul_one, add_sub_add_right_eq_sub, ← smul_sub, ht, smul_smul,
    Complex.ofReal_mul]

/-- A known bond with nonzero coefficient determines all the solutions.
The second coefficient may vanish. -/
theorem Test.classify (hi : Invariant V h) (hy : y ≠ 0)
    (hτ : τ ≠ 0) (ht : Test V h τ (V.act y)) (hk : Invariant V k) (hv : v ≠ 0) :
    Test V k σ (V.act v) ↔ ∃ z : ℂ, k = ((σ/τ : ℝ) : ℂ) • h + z • 1 := by
  constructor
  · intro hu
    have hc : ∀ w, Test V (((σ/τ : ℝ) : ℂ) • h) σ (V.act w) := by
      intro w
      simpa only [zero_smul, add_zero, div_mul_cancel₀ _ hτ] using
        (ht.all hi hy w).affine (σ/τ) 0
    suffices ∃ z : ℂ, k - ((σ/τ : ℝ) : ℂ) • h = z • 1 by
      obtain ⟨z,hz⟩ := this
      exact ⟨z, by rw [add_comm]; exact sub_eq_iff_eq_add.mp hz⟩
    apply ht.joint_commutant hi hy hτ (hk.sub (hi.scale _))
    intro a
    have ha := hu.all hk hv (Pi.single a 1)
    have hb := hc (Pi.single a 1)
    rw [V.act_single] at ha hb
    unfold Test at ha hb
    rw [ad_apply] at ha hb ⊢
    rw [sub_mul, mul_sub]
    rw [← sub_eq_zero] at ha hb
    exact by linear_combination (norm := abel) ha - hb
  · rintro ⟨z,rfl⟩
    simpa only [div_mul_cancel₀ _ hτ] using (ht.all hi hy v).affine (σ/τ) z

/-- For the defining representation the exchange interaction has coefficient one. -/
theorem defining_test {S : Kpz.LaxFamily.Setting N d} (hS : IsDefiningSU S) (hh : S.h = swapM)
    (v : Fin N → ℝ) : Test S.V S.h 1 (S.V.act v) := by
  by_cases hv : v = 0
  · simp [hv, Test, S.V.act_zero]
  obtain ⟨ι, fi, di, F, hf, _, hκ, _⟩ := permLaxFamily d N S hS hh v hv
  simpa only [hκ, div_self (by norm_num : (2 : ℝ) ≠ 0)] using test_of_family hf v

/-- The coefficient is independent of the exterior power. -/
theorem exterior_test {S : Kpz.LaxFamily.Setting N n} (D : Rep S.𝔤 (Fin d))
    (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a + 1 ≤ d) (hD : IsDefiningRep D)
    (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (hh : S.h = wedgeBond w)
    (v : Fin N → ℝ) : Test S.V S.h 1 (S.V.act v) := by
  by_cases hv : v = 0
  · simp [hv, Test, S.V.act_zero]
  obtain ⟨ι, fi, di, F, hf, _, hκ, _⟩ := wedgeLaxFamily d a N n S D w ha had hD hV hh v hv
  simpa only [hκ, div_self (by norm_num : (2 : ℝ) ≠ 0)] using test_of_family hf v

theorem defining_classification {S : Kpz.LaxFamily.Setting N d} (hS : IsDefiningSU S)
    (hh : S.h = swapM) (hk : Invariant S.V k) (hv : v ≠ 0) :
    Test S.V k σ (S.V.act v) ↔ ∃ z : ℂ, k = (σ : ℂ) • swapM + z • 1 := by
  simpa only [hh, div_one] using (defining_test hS hh v).classify
    S.h_inv hv one_ne_zero hk hv (σ := σ)

theorem exterior_classification {S : Kpz.LaxFamily.Setting N n} (D : Rep S.𝔤 (Fin d))
    (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a + 1 ≤ d) (hD : IsDefiningRep D)
    (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (hh : S.h = wedgeBond w)
    {b : Two n} (hk : Invariant S.V b) (hv : v ≠ 0) :
    Test S.V b σ (S.V.act v) ↔ ∃ z : ℂ, b = (σ : ℂ) • wedgeBond w + z • 1 := by
  simpa only [hh, div_one] using (exterior_test D w ha had hD hV hh v).classify
    S.h_inv hv one_ne_zero hk hv (σ := σ)

/-- The endpoint equation for every spin direction on every interval. -/
def Endpoint (S : Kpz.LaxFamily.Setting N d) : Prop :=
  letI := neZero_of_setting S
  ∀ (v : Fin N → ℝ) (n : ℕ),
    Complex.I • ((bondOf S).HZ 0 (n+1) * ordered S.V (S.V.act v) (n+1)
      - ordered S.V (S.V.act v) (n+1) * (bondOf S).HZ 0 (n+1)) =
    loc 0 (S.V.act v) - loc (Fin.last n) (S.V.act v)

theorem endpoint_of_test (S : Kpz.LaxFamily.Setting N d)
    (ht : ∀ v, Test S.V S.h 1 (S.V.act v)) : Endpoint S := by
  let := neZero_of_setting S
  intro v n
  simpa only [Complex.ofReal_one, one_smul] using
    (ht v).interval (η := bondOf S) rfl S.h_inv n

theorem permutation_exists (hd : 2 ≤ d) :
    ∃ S : Kpz.LaxFamily.Setting (d ^ 2 - 1) d, IsDefiningSU S ∧ S.h = swapM ∧
      (∀ v, Test S.V S.h 1 (S.V.act v)) ∧ Endpoint S := by
  obtain ⟨S, hS, hh, _⟩ := permLaxFamilyExists d hd
  exact ⟨S, hS, hh, defining_test hS hh, endpoint_of_test S (defining_test hS hh)⟩

theorem exterior_exists (ha : 1 ≤ a) (had : a + 1 ≤ d) :
    ∃ (S : Kpz.LaxFamily.Setting (d ^ 2 - 1) (d.choose a)) (D : Rep S.𝔤 (Fin d))
        (w : Fin (d.choose a) ≃ WIdx d a),
      IsDefiningRep D ∧ (∀ b, S.V.T b = wedgeOf w (D.T b)) ∧ S.h = wedgeBond w ∧
      (∀ v, Test S.V S.h 1 (S.V.act v)) ∧ Endpoint S := by
  obtain ⟨S, D, w, hD, hV, hh, _⟩ := wedgeLaxFamilyExists d a ha had
  have ht := exterior_test D w ha had hD hV hh
  exact ⟨S, D, w, hD, hV, hh, ht, endpoint_of_test S ht⟩

end Kpz.Yangian

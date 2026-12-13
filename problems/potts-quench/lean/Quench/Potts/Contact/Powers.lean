module

public import Quench.Potts.Contact.Sign
public import Quench.Potts.Marks.Moment
public import Quench.Potts.Rectangles.TiltPowers

/-!
# A common exterior power for four nearby rectangles
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

variable {ι : Type*} {l : Filter ι} {n f g p q j : ι → ℕ}

def Ratio (l : Filter ι) (m n : ι → ℕ) (a : ℝ) :=
  Tendsto (fun i => (m i:ℝ) / n i) l (𝓝 a)

theorem Ratio.compare (hf : Ratio l f n a) (hg : Ratio l g n b) (hab : a < b) :
    ∀ᶠ i in l, f i < g i := by
  filter_upwards [Tendsto.eventually_lt hf hg hab] with i hi
  by_contra! h
  exact hi.not_ge (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _))

theorem Ratio.subtract (hf : Ratio l f n a) (hg : Ratio l g n b) (h : b < a) :
    Ratio l (fun i => f i - g i) n (a-b) := by
  unfold Ratio at *
  refine (hf.sub hg).congr' ?_
  filter_upwards [Ratio.compare hg hf h] with i hi
  rw [Nat.cast_sub hi.le,sub_div]

theorem Ratio.scale (hf : Ratio l f n a) (hg : Ratio l g n b) (hb : 0 < b)
    (hn : Tendsto n l atTop) : Ratio l f g (a/b) := by
  unfold Ratio at *
  refine (hf.div hg hb.ne').congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact div_div_div_cancel_right₀ (by positivity : (n i:ℝ) ≠ 0) _ _

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {t : ℝ} {P : Bulk t} (D : Calibrated C P)

include D in
theorem powers (hn : Tendsto n l atTop) (hf : Ratio l f n a) (ha : 0 < a)
    (hd : 0 < d) : ∀ᶠ i in l, ∀ S : RowSpectrum C (n i), ∀ v,
      |S.base P v ^ (f i) - exp (-a * ((n i:ℝ) * (S.line v).rate P))| ≤ d := by
  filter_upwards [D.tilt_powers hn ha hf (w := 0) (by norm_num) hd] with i hi
  intro S v
  simpa [RowSpectrum.base,obliquePoint,RowLine.tiltedRate] using hi (S.line v)

theorem test_shift {F G U V J : ℕ} (h₁ : V ≤ F) (h₂ : V ≤ G) (h₃ : V ≤ U)
    (hj : J ≤ V) (hx : 0 ≤ x)
    (h : 0 ≤ test b (x^(F-V)) (x^(G-V)) (x^(U-V)) 1) :
    0 ≤ test b (x^(F-J)) (x^(G-J)) (x^(U-J)) (x^(V-J)) := by
  rw [show F-J = F-V+(V-J) by omega,show G-J = G-V+(V-J) by omega,
    show U-J = U-V+(V-J) by omega,pow_add,pow_add,pow_add]
  apply le_trans (mul_nonneg h (pow_nonneg hx (V-J)))
  exact le_of_eq (by unfold test; ring)

theorem test_sum {α : Type*} [Fintype α] {W F G U V : α → ℝ} (hw : ∀ i, 0 ≤ W i)
    (h : ∀ i, 0 ≤ test b (F i) (G i) (U i) (V i)) :
    0 ≤ test b (∑ i, W i*F i) (∑ i, W i*G i) (∑ i, W i*U i) (∑ i, W i*V i) := by
  have ht := sum_nonneg (s := univ) fun i _ => mul_nonneg (hw i) (h i)
  refine ht.trans (le_of_eq ?_)
  unfold test
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Quench.Potts.Contact
end

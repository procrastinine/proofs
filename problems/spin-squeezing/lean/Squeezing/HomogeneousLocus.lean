module

public import Squeezing.HomogeneousSurvival
public import Squeezing.HomogeneousReadout

@[expose] public section

/-!
# A single limit Hamiltonian certifies the spin experiment at generic couplings
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

variable {N : ℕ} {T H : Op N} {s : Set ℝ}
  {A G : ℝ → Op N} {ι : Type*} [Fintype ι]
  {b : OrthonormalBasis ι ℂ (Space N)} {E q : ι → ℝ}

def target (N : ℕ) := (jz N)^2 - (((N:ℝ)/4:ℝ):ℂ) • (1 : Op N)

theorem Joint.target_value (h : Joint H b E q) (i : ι) :
    target N (b i) = (centeredSquare N q i:ℂ) • b i := by
  rw [target,sq,sub_apply,mul_apply_eq_comp,smul_apply,one_apply_eq_self,h.charge,map_smul,h.charge,
    smul_smul,centeredSquare,Complex.ofReal_sub,Complex.ofReal_pow,sq,sub_smul]

theorem Joint.affine (h : Joint H b E q) (c r : ℝ) :
    Joint ((c:ℂ) • H+(r:ℂ) • (1 : Op N)) b (fun i => c*E i+r) q := by
  refine ⟨fun i => ?_,h.charge⟩
  rw [add_apply,smul_apply,smul_apply,one_apply_eq_self,h.energy,smul_smul,
    Complex.ofReal_add,Complex.ofReal_mul,add_smul]

theorem relative_pull {f : ι → ℝ} {c r : ℝ}
    (h : RelativeSpans (fun i => c*E i+r) f) : RelativeSpans E f := by
  intro n hn he
  apply h n hn
  unfold dot at he ⊢
  calc
    _ = c*(∑ i, (n i:ℝ)*E i) + (∑ i, (n i:ℝ))*r := by
      rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [←Int.cast_sum,hn,Int.cast_zero,he]; ring

def SpinHamiltonian (H : Op N) := H.toLinearMap.IsSymmetric ∧ Commute H (jz N)

def AffineImage (H T : Op N) :=
  ∃ c r : ℝ, T = (c:ℂ) • H + (r:ℂ) • (1 : Op N)

/-- The analytic curve may be a pointwise rescaling and shifting of the
physical family. We do not require continuous choices of energy eigenvectors. -/
theorem generic_affine (hs : IsPreconnected s) (ha : AnalyticOnNhd ℝ A s)
    (ht : T ∈ closure (A '' s)) (ht' : SpinHamiltonian T) (hw : Twists T)
    (hg : ∀ x ∈ s, SpinHamiltonian (G x)) (hr : ∀ x ∈ s, AffineImage (G x) (A x)) :
    ∀ᶠ x in cocountable, x ∈ s → Twists (G x) := by
  obtain ⟨b,E,q,j⟩ := joint_exists ht'.1 ht'.2
  filter_upwards [Relations.survival hs ha ht j.energy j.target_value] with x hx
  intro hx'
  obtain ⟨d,e,r,h⟩ := joint_exists (hg x hx').1 (hg x hx').2
  obtain ⟨c,z,hz⟩ := hr x hx'
  apply h.twists
  apply relative_pull (c:=c) (r:=z)
  have hj := h.affine c z
  rw [← hz] at hj
  exact (hx hx' d _ _ hj.energy h.target_value).relative (j.twists_iff.mp hw)

theorem generic (hs : IsPreconnected s) (ha : AnalyticOnNhd ℝ A s)
    (ht : T ∈ closure (A '' s)) (ht' : SpinHamiltonian T) (hw : Twists T)
    (hg : ∀ x ∈ s, SpinHamiltonian (A x)) :
    ∀ᶠ x in cocountable, x ∈ s → Twists (A x) :=
  generic_affine hs ha ht ht' hw hg fun _ _ => ⟨1,0,by
    ext1 v
    rw [add_apply,smul_apply,smul_apply,Complex.ofReal_one,Complex.ofReal_zero,
      zero_smul,one_smul,add_zero]⟩

variable {n : ℕ → ℕ} {K P : ∀ k, ℝ → Op (n k+2)} {R : ∀ k, Op (n k+2)}

def LateGain {n : ℕ → ℕ} (H : ∀ k, Op (n k+2)) : Prop :=
  ∀ L : ℕ → ℝ, ∃ t q : ℕ → ℝ, (∀ k, max (L k) 0 < t k) ∧
    SharpReadout H t q ((3:ℝ)^(2/3:ℝ)/2)

theorem generic_family (hn : Tendsto n atTop atTop) (hs : IsPreconnected s)
    (ha : ∀ k, AnalyticOnNhd ℝ (P k) s) (ht : ∀ k, R k ∈ closure (P k '' s))
    (ht' : ∀ k, SpinHamiltonian (R k)) (hw : ∀ k, Twists (R k))
    (hg : ∀ k x, x ∈ s → SpinHamiltonian (K k x))
    (hr : ∀ k x, x ∈ s → AffineImage (K k x) (P k x)) :
    ∀ᶠ x in cocountable, x ∈ s → LateGain (fun k => K k x) := by
  have hh : ∀ᶠ x in cocountable, ∀ k, x ∈ s → Twists (K k x) :=
    generic_forall fun k => generic_affine hs (ha k) (ht k) (ht' k) (hw k) (hg k) (hr k)
  filter_upwards [hh] with x hx
  exact fun hx' => optimum hn (fun k => hx k hx')

end Squeezing.Homogeneous

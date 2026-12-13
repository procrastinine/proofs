module

public import Monitored.Directed

/-!
# A finite directed resolvent with explicit constants
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]
variable (A : E → Bool → I) (w : E → ℝ)

abbrev Fn (I : Type*) := Bits I → ℝ

def generator : Module.End ℝ (Fn I) where
  toFun := directed A w
  map_add' f g := by
    ext x
    simp only [directed,jump,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  map_smul' c f := by
    ext x
    simp only [directed,jump,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem coercive (g : Fn I) (h : pairing g g ≤ 0) : g = 0 := by
  have he : (∑ x, g x * g x) = 0 :=
    le_antisymm (((div_le_iff₀ (by positivity : (0:ℝ) < 2^Fintype.card I)).mp h).trans_eq (zero_mul _))
      (sum_nonneg fun _ _ => mul_self_nonneg _)
  have ha := (sum_eq_zero_iff_of_nonneg (fun x _ => mul_self_nonneg (g x))).mp he
  ext x
  simpa using ha x (mem_univ x)

theorem solve (h : Balanced A w) (hw : ∀ e, 0 ≤ w e)
    {t : ℝ} (ht : 0 ≤ t) (f : Fn I) : ∃! g, Solves (directed A w) f g t := by
  let K : Module.End ℝ (Fn I) := LinearMap.id + t • generator A w
  have hk : Function.Injective K := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro g hg
    have hs : Solves (directed A w) 0 g t := fun x => (congrFun hg x).symm
    have hu := hs.identity
    rw [directed_energy A w h] at hu
    have hr : 0 ≤ paid A (fun e => w e / 2) g :=
      sum_nonneg fun e _ => mul_nonneg (div_nonneg (hw e) (by norm_num)) (price_nonneg _ _ _)
    have hz : pairing (0 : Fn I) g = 0 := by simp [pairing]
    exact coercive g (by linarith only [hu,hz,mul_nonneg ht hr])
  have hb : Function.Bijective K := ⟨hk,LinearMap.injective_iff_surjective.mp hk⟩
  obtain ⟨g,hg,hu⟩ := hb.existsUnique f
  exact ⟨g, fun x => (congrFun hg x).symm, fun y hy => hu y (funext fun x => (hy x).symm)⟩

omit [Fintype I] in
theorem incidence_div (v : ℝ) (i : I) :
    incidence (ends A) (fun e => w e / v) i = incidence (ends A) w i / v := by
  simp only [incidence,← mul_div_assoc,← sum_div]

variable [DecidableEq E]

def proposals (hw : ∀ e, 0 ≤ w e) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ i, incidence (ends A) w i ≤ B) : Bonds E where
  p e := w e / (4+4*B)
  nonneg e := div_nonneg (hw _) (by positivity)
  le_one e := by
    have he := single_le_sum (s := univ)
      (f := fun j => flag (A e false ∈ ends A j) * w j)
      (fun j _ => mul_nonneg (flag_nonneg _) (hw j)) (mem_univ e)
    rw [flag_true (inEnds A _ _),one_mul] at he
    have hl : w e ≤ B := he.trans (hu _)
    exact (div_le_one (by positivity)).mpr (by linarith)

def speed (m : ℕ) (b B : ℝ) := slow m * b / (16*(4+4*B))

theorem speed_pos (m : ℕ) {b B : ℝ} (hb : 0 < b) (hB : 0 ≤ B) :
    0 < speed m b B := by
  unfold speed
  exact div_pos (mul_pos (slow_pos _) hb) (by positivity)

/-- Give each tested edge its own weight. The energy may also include
arbitrary other dissipative terms. -/
theorem resolvent {α : Type*} [Fintype α] [DecidableEq α]
    (h : ∀ e, A e false ≠ A e true) (hw : ∀ e, 0 ≤ w e) (J : Finset I)
    {b B : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hu : ∀ i, incidence (ends A) w i ≤ B)
    (hl : ∀ i ∈ J, b ≤ incidence (ends A) w i)
    (hn : Fintype.card α * 2 = Fintype.card I)
    {f : Fn I} (hf : YesNo f) {m : ℕ} (hT : Tests A α f m)
    {L : Fn I → Fn I} (hd : ∀ y, paid A (fun e => w e / 2) y ≤ pairing (L y) y)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (c : ℝ)
    (g : Fn I) (hg : Solves L (f - fun _ => c) g t) :
    pairing (f - fun _ => c) g ≤
      12 * independentR J (f - fun _ => c) (speed m b B * t) := by
  let P := proposals A w hw hB hu
  have h' : 0 < 4+4*B := by positivity
  have hU (i : I) : incidence (ends A) P.p i ≤ 1/4 := by
    rw [show incidence (ends A) P.p i = _ from incidence_div A w (4+4*B) i]
    exact (div_le_iff₀ h').mpr (by linarith [hu i])
  have hL (i : I) (hi : i ∈ J) : b/(4+4*B) ≤ incidence (ends A) P.p i := by
    rw [show incidence (ends A) P.p i = _ from incidence_div A w (4+4*B) i]
    exact div_le_div_of_nonneg_right (hl i hi) h'.le
  have hp (e : E) : P.p e ≤ w e / 2 :=
    div_le_div_of_nonneg_left (hw _) (by norm_num) (by linarith : 2 ≤ 4+4*B)
  rw [show speed m b B * t = slow m*t/4*(b/(4+4*B))/4 by unfold speed; field_simp; ring]
  exact compare_resolvent A h P J hU (div_nonneg hb h'.le) hL hp hn hf hT hd ht ht' c g hg

/-- Directed jumps with arbitrary support and balanced rates. The unique solution
to the full resolvent equation has a correlation controlled by that of independent
bit refreshes. Constants are uniform in the number of coordinates. -/
theorem directed_resolvent {α : Type*} [Fintype α] [DecidableEq α]
    (h : ∀ e, A e false ≠ A e true) (hw : ∀ e, 0 ≤ w e) (hd : Balanced A w)
    (J : Finset I) {b B : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hu : ∀ i, incidence (ends A) w i ≤ B)
    (hl : ∀ i ∈ J, b ≤ incidence (ends A) w i)
    (hn : Fintype.card α * 2 = Fintype.card I)
    {f : Fn I} (hf : YesNo f) {m : ℕ} (hT : Tests A α f m)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (c : ℝ) :
    ∃! g, Solves (directed A w) (f - fun _ => c) g t ∧
      pairing (f - fun _ => c) g ≤
        12 * independentR J (f - fun _ => c) (speed m b B * t) := by
  obtain ⟨g,hg,huq⟩ := solve A w hd hw ht (f - fun _ => c)
  exact ⟨g,⟨hg,resolvent A w h hw J hb hB hu hl hn hf hT
    (fun y => (directed_energy A w hd y).symm.le) ht ht' c g hg⟩,
    fun y hy => huq y hy.1⟩

end Monitored.Exclusion

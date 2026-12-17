import Kpz.ThermalRegister.CurrentEntry

/-!
# Two orders of commutator estimates

The generators `L` are scaled so that every additional commutator costs
a factor `ε`. A register density needs only bounds on the derivatives
with respect to these generators. A polynomial in the generators can
also act as a derivative on any such density. The product rules below
quantify both assertions in operator norm.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}

structure Regular (L : ι → Mat α) (ε : ℝ) (X : Mat α) (a : ℝ) : Prop where
  norm : ‖X‖ ≤ a
  first : ∀ i, ‖adM (L i) X‖ ≤ ε * a

structure Smooth (L : ι → Mat α) (ε : ℝ) (X : Mat α) (a : ℝ) : Prop
    extends Regular L ε X a where
  next : ∀ i, Regular L ε (adM (L i) X) (ε * a)

structure Symbol (L : ι → Mat α) (ε : ℝ) (X : Mat α) (a : ℝ) : Prop
    extends Smooth L ε X a where
  acts : ∀ {Z : Mat α} {B : ℝ}, Regular L ε Z B → ‖adM X Z‖ ≤ ε * a * B
  acts' : ∀ {Z : Mat α} {B : ℝ}, Smooth L ε Z B → Regular L ε (adM X Z) (ε * a * B)

lemma Smooth.of_bounds (h : ‖X‖ ≤ a) (h₁ : ∀ i, ‖adM (L i) X‖ ≤ ε * a)
    (h₂ : ∀ i j, ‖adM (L i) (adM (L j) X)‖ ≤ ε^2 * a) : Smooth L ε X a :=
  ⟨⟨h,h₁⟩,fun i => ⟨h₁ i,fun j => by rw [← mul_assoc,← sq]; exact h₂ j i⟩⟩

lemma Regular.nonneg (hx : Regular L ε X a) : 0 ≤ a := (norm_nonneg _).trans hx.norm

lemma Regular.mono (hx : Regular L ε X a) (he : 0 ≤ ε) (h : a ≤ b) : Regular L ε X b :=
  ⟨hx.norm.trans h, fun i => (hx.first i).trans (mul_le_mul_of_nonneg_left h he)⟩

lemma Regular.add (hx : Regular L ε X a) (hy : Regular L ε Y b) : Regular L ε (X+Y) (a+b) :=
  ⟨(norm_add_le _ _).trans (add_le_add hx.norm hy.norm), fun i => by
    rw [map_add,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hx.first i) (hy.first i))⟩

lemma Regular.smul (hx : Regular L ε X a) (z : ℂ) : Regular L ε (z • X) (‖z‖ * a) := by
  constructor
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left hx.norm (norm_nonneg _)
  intro i
  rw [map_smul,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hx.first i) (norm_nonneg _)

lemma Regular.mul (hx : Regular L ε X a) (hy : Regular L ε Y b) :
    Regular L ε (X*Y) (2*a*b) := by
  have ha := hx.nonneg
  have hb := hy.nonneg
  constructor
  · exact (norm_mul_le _ _).trans (mul_le_mul (hx.norm.trans (by linarith))
      hy.norm (norm_nonneg _) (by positivity))
  intro i
  rw [ad_mul]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul (hx.first i) hy.norm (norm_nonneg _) ((norm_nonneg _).trans (hx.first i))))
    ((norm_mul_le _ _).trans (mul_le_mul hx.norm (hy.first i) (norm_nonneg _) ha))).trans_eq ?_)
  ring

lemma Smooth.mono (hx : Smooth L ε X a) (he : 0 ≤ ε) (h : a ≤ b) : Smooth L ε X b :=
  ⟨hx.toRegular.mono he h, fun i => (hx.next i).mono he (mul_le_mul_of_nonneg_left h he)⟩

lemma Smooth.add (hx : Smooth L ε X a) (hy : Smooth L ε Y b) : Smooth L ε (X+Y) (a+b) :=
  ⟨hx.toRegular.add hy.toRegular, fun i => by rw [map_add,mul_add]; exact (hx.next i).add (hy.next i)⟩

lemma Smooth.smul (hx : Smooth L ε X a) (z : ℂ) : Smooth L ε (z • X) (‖z‖ * a) :=
  ⟨hx.toRegular.smul z, fun i => by rw [map_smul,mul_left_comm]; exact (hx.next i).smul z⟩

lemma Smooth.mul (hx : Smooth L ε X a) (hy : Smooth L ε Y b) (he : 0 ≤ ε) :
    Smooth L ε (X*Y) (4*a*b) := by
  have ha := hx.nonneg
  have hb := hy.nonneg
  refine ⟨(hx.toRegular.mul hy.toRegular).mono he (by gcongr; norm_num), fun i => ?_⟩
  rw [ad_mul, show ε * (4*a*b) = 2*(ε*a)*b + 2*a*(ε*b) by ring]
  exact ((hx.next i).mul hy.toRegular).add (hx.toRegular.mul (hy.next i))

lemma Symbol.mono (hx : Symbol L ε X a) (he : 0 ≤ ε) (h : a ≤ b) : Symbol L ε X b :=
  ⟨hx.toSmooth.mono he h, fun hz => (hx.acts hz).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h he) hz.nonneg), fun hz => (hx.acts' hz).mono he
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h he) hz.nonneg)⟩

lemma Symbol.generator (he : 0 ≤ ε) (ha : 1 ≤ a) (i : ι) (h : Smooth L ε (L i) a) :
    Symbol L ε (L i) a := by
  refine ⟨h, fun {Z B} hz => (hz.first i).trans ?_,fun {Z B} hz => (hz.next i).mono he ?_⟩ <;>
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he ha) hz.nonneg

lemma Symbol.add (hx : Symbol L ε X a) (hy : Symbol L ε Y b) : Symbol L ε (X+Y) (a+b) := by
  have h (Z : Mat α) : adM (X+Y) Z = adM X Z + adM Y Z := by
    simp only [ad_apply,add_mul,mul_add]; abel
  refine ⟨hx.toSmooth.add hy.toSmooth, fun {Z B} hz => ?_, fun {Z B} hz => ?_⟩
  · rw [h,mul_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hx.acts hz) (hy.acts hz))
  · rw [h,mul_add,add_mul]
    exact (hx.acts' hz).add (hy.acts' hz)

lemma Symbol.smul (hx : Symbol L ε X a) (z : ℂ) : Symbol L ε (z • X) (‖z‖ * a) := by
  have h (Z : Mat α) : adM (z • X) Z = z • adM X Z := by
    simp only [ad_apply,smul_mul_assoc,mul_smul_comm,smul_sub]
  refine ⟨hx.toSmooth.smul z, fun {Z B} hz => ?_, fun {Z B} hz => ?_⟩
  · rw [h,norm_smul,mul_left_comm ε, mul_assoc ‖z‖]
    exact mul_le_mul_of_nonneg_left (hx.acts hz) (norm_nonneg _)
  · rw [h,mul_left_comm ε, mul_assoc ‖z‖]
    exact (hx.acts' hz).smul z

lemma Symbol.mul (hx : Symbol L ε X a) (hy : Symbol L ε Y b) (he : 0 ≤ ε) :
    Symbol L ε (X*Y) (4*a*b) := by
  have h (Z : Mat α) : adM (X*Y) Z = X*adM Y Z + adM X Z * Y := by
    simp only [ad_apply]; noncomm_ring
  refine ⟨hx.toSmooth.mul hy.toSmooth he, fun {Z B} hz => ?_, fun {Z B} hz => ?_⟩
  · rw [h]
    have ha := hx.nonneg
    have hb := hy.nonneg
    have hB := hz.nonneg
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul hx.norm (hy.acts hz) (norm_nonneg _) ha))
      ((norm_mul_le _ _).trans (mul_le_mul (hx.acts hz) hy.norm
        (norm_nonneg _) (by positivity)))).trans ?_)
    nlinarith [show 0 ≤ ε*a*b*B by positivity]
  · rw [h, show ε * (4*a*b)*B = 2*a*(ε*b*B) + 2*(ε*a*B)*b by ring]
    exact (hx.toRegular.mul (hy.acts' hz)).add ((hx.acts' hz).mul hy.toRegular)

lemma Symbol.one [Nonempty α] (he : 0 ≤ ε) : Symbol L ε (1 : Mat α) 1 := by
  have h (Z : Mat α) : adM (1 : Mat α) Z = 0 := ad_eq_zero (by simp)
  have f (i : ι) : adM (L i) 1 = 0 := ad_eq_zero (by simp)
  refine ⟨Smooth.of_bounds (by simp) (fun i => by rw [f,norm_zero]; positivity)
    (fun i j => by rw [f,map_zero,norm_zero]; positivity), fun {Z B} hz => ?_,
    fun {Z B} hz => ?_⟩
  · have := hz.nonneg
    rw [h,norm_zero]; positivity
  · have := hz.nonneg
    rw [h]
    exact ⟨by rw [norm_zero]; positivity, fun i => by rw [map_zero,norm_zero]; positivity⟩

lemma Symbol.sub (hx : Symbol L ε X a) (hy : Symbol L ε Y b) : Symbol L ε (X-Y) (a+b) := by
  simpa only [neg_one_smul,norm_neg,norm_one,one_mul,sub_eq_add_neg] using hx.add (hy.smul (-1))

lemma Symbol.sum [Nonempty α] (he : 0 ≤ ε) {κ : Type} (S : Finset κ)
    {X : κ → Mat α} {f : κ → ℝ} (h : ∀ j ∈ S, Symbol L ε (X j) (f j)) :
    Symbol L ε (∑ j ∈ S, X j) (∑ j ∈ S, f j) := by
  induction S using Finset.cons_induction with
  | empty => simpa using (Symbol.one (L:=L) he).smul 0
  | cons j S hj ih =>
    rw [Finset.sum_cons,Finset.sum_cons]
    exact (h j (mem_cons_self ..)).add (ih fun k hk => h k (mem_cons_of_mem hk))

end Kpz.ThermalRegister.Response


module

public import Squeezing.WaveQuantumPicture
public import Squeezing.WaveLocalizationForcing

@[expose] public section

/-!
# Normalized spin dynamics with axial on-site anisotropy
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open Complex (I)
variable {ι : Type*} [Fintype ι] {T : Type*} [Ring T] [Algebra ℂ T]

inductive Axis
  | x | y | z
  deriving DecidableEq

instance : Fintype Axis := ⟨{.x,.y,.z},by intro a; cases a <;> simp⟩

open Axis

def first : Axis → Axis
  | x => y
  | y => z
  | z => x

def second : Axis → Axis
  | x => z
  | y => x
  | z => y

abbrev Spins (ι T : Type*) := ι → Axis → T
abbrev Bonds (ι : Type*) := Axis → ι → ι → ℝ

def xxz (J U : ι → ι → ℝ) : Bonds ι
  | x => J
  | y => J
  | z => U

def Symmetric (G : Bonds ι) : Prop := ∀ a i j, G a i j = G a j i

structure Triple (s : ℝ) (A : Spins ι T) : Prop where
  positive : 0 < s
  local_comm : ∀ i a, bracket (A i (first a)) (A i (second a)) = (I/(s:ℂ)) • A i a
  separate : ∀ i j, i ≠ j → ∀ a b, bracket (A i a) (A j b) = 0

def component (g : ι → ι → ℝ) (v : ι → T) :=
  ∑ i, ∑ j, (g i j:ℂ) • (v i*v j)

def layer (G : Bonds ι) (A : Spins ι T) (a : Axis) := component (G a) (fun i => A i a)

/-- The skew generator iH uses spins normalized by s. -/
def generator (s : ℝ) (G : Bonds ι) (A : Spins ι T) :=
  (-(s:ℂ)*I/2) • (layer G A x + layer G A y + layer G A z)

def jordan (u v : T) := (1/2:ℂ) • (u*v+v*u)

def force (G : Bonds ι) (A : Spins ι T) (a b : Axis) (i : ι) :=
  ∑ j, (G b i j:ℂ) • jordan (A i a) (A j b)

def velocity (G : Bonds ι) (A : Spins ι T) (i : ι) (a : Axis) :=
  force G A (first a) (second a) i - force G A (second a) (first a) i

omit [Algebra ℂ T] in
theorem bracket_sum {κ : Type*} (t : Finset κ) (f : κ → T) (v : T) :
    bracket (∑ i ∈ t, f i) v = ∑ i ∈ t, bracket (f i) v := by
  simp only [bracket,sum_mul,mul_sum,sum_sub_distrib]

theorem bracket_linear (a b : T) (z : ℂ) :
    bracket (z • a) b = z • bracket a b := by
  rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]

omit [Algebra ℂ T] in
theorem bracket_product (a b c : T) :
    bracket (a*b) c = bracket a c*b + a*bracket b c := by
  simp only [bracket,mul_sub,sub_mul,mul_assoc]
  abel

theorem component_rule {g : ι → ι → ℝ} (h : ∀ i j, g i j = g j i)
    (v : ι → T) (u w : T) (k : ι) [DecidableEq ι]
    (hc : ∀ i, bracket (v i) u = if i = k then w else 0) :
    bracket (component g v) u = ∑ j, (g k j:ℂ) • (w*v j + v j*w) := by
  simp only [component,bracket_sum,bracket_linear,bracket_product,hc,smul_add,sum_add_distrib]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [ite_mul]
  apply sum_congr rfl
  intro i _
  simp [mul_ite,h i k]

theorem cyclic (G : Bonds ι) (A : Spins ι T) (a : Axis) :
    layer G A x + layer G A y + layer G A z =
    layer G A a + layer G A (first a) + layer G A (second a) := by
  cases a <;> simp only [first,second] <;> abel

variable {s : ℝ} {A : Spins ι T} {G : Bonds ι}

theorem Triple.same (h : Triple s A) (hg : Symmetric G) (a : Axis) (k : ι) :
    bracket (layer G A a) (A k a) = 0 := by
  classical
  have he : ∀ i, bracket (A i a) (A k a) = if i = k then (0:T) else 0 := by
    intro i
    by_cases hi : i = k
    · subst i
      simp [bracket]
    simpa using h.separate _ _ hi a a
  simpa [layer] using component_rule (hg a) (fun i => A i a) (A k a) 0 k he

theorem Triple.force (h : Triple s A) (hg : Symmetric G) (a b c : Axis)
    (k : ι) (δ : ℂ)
    (hw : bracket (A k b) (A k c) = (δ*(I/(s:ℂ))) • A k a) :
    (-(s:ℂ)*I/2) • bracket (layer G A b) (A k c) = δ • Spin.force G A a b k := by
  classical
  have he : ∀ i, bracket (A i b) (A k c) =
      if i = k then (δ*(I/(s:ℂ))) • A k a else 0 := by
    intro i
    by_cases hi : i = k
    · subst i
      simpa using hw
    simpa [hi] using h.separate _ _ hi b c
  rw [layer,component_rule (hg b) (fun i => A i b) (A k c) _ k he,
    Spin.force,smul_sum,smul_sum]
  apply sum_congr rfl
  intro j _
  have hs : (s:ℂ) ≠ 0 := by exact_mod_cast h.positive.ne'
  have hh : -(s:ℂ)*I/2*(G b k j : ℂ)*(δ*(I/(s:ℂ))) =
      δ*(G b k j : ℂ)*(1/2) := by
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [jordan,smul_mul_assoc,mul_smul_comm,←smul_add,smul_smul,smul_smul,
    smul_smul,smul_smul,hh]


theorem Triple.velocity (h : Triple s A) (hg : Symmetric G) (i : ι) (a : Axis) :
    bracket (generator s G A) (A i a) = Spin.velocity G A i a := by
  have hp : bracket (A i (second a)) (A i a) = (I/(s:ℂ)) • A i (first a) := by
    simpa only [show first (first a) = second a by cases a <;> rfl,
      show second (first a) = a by cases a <;> rfl] using h.local_comm i (first a)
  have hm : bracket (A i a) (A i (first a)) = (I/(s:ℂ)) • A i (second a) := by
    simpa only [show first (second a) = a by cases a <;> rfl,
      show second (second a) = first a by cases a <;> rfl] using h.local_comm i (second a)
  have hp' := h.force hg (first a) (second a) a i 1 (by rw [one_mul,hp])
  have hm' := h.force hg (second a) (first a) a i (-1) (by
    rw [show bracket (A i (first a)) (A i a) = -bracket (A i a) (A i (first a)) by
      rw [bracket,bracket,neg_sub],hm,neg_one_mul,neg_smul])
  rw [generator,cyclic _ _ a,bracket_linear]
  have he (u v w : T) : bracket (u+v) w = bracket u w + bracket v w := by
    simp only [bracket,add_mul,mul_add]
    abel
  rw [he,he,h.same hg,zero_add,smul_add,hm',hp',one_smul,neg_one_smul,Spin.velocity]
  abel

end Spin
end Squeezing.WaveQuantum

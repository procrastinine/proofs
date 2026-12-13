module

public import Quench.Thermal.Towers.Trial

/-!
# Passing Fourier tests through a positive spectrum

The sign from centering at π is the same for the positive and negative
frequencies. The sum and the difference of their responses are the
cosine and sine tests. Absolute convergence follows from decay on
the larger index alone.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

def plus (K : ℝ → ℝ) (a : ℝ) (i : ℕ) := (-1:ℝ)^i * K (i+a)
def minus (K : ℝ → ℝ) (a : ℝ) (i : ℕ) := (-1:ℝ)^i * K (-(i+a))
def read (K : ℝ → ℝ) (a d : ℝ) (i : ℕ) := minus K a i + d * plus K a i

def powWeight (v : ℝ) (i : ℕ) := J i ^ (-v)

structure Samples (o : Offsets) (ν μ : Matrix) (v : ℝ) : Prop where
  lower : Positive ν
  upper : Positive μ
  exponent : v ∈ Ioo 0 o.B
  lowerSum : FiniteTest ν (radial v)
  upperSum : FiniteTest μ (radial v)

def response (o : Offsets) (ν μ : Matrix) (d e : ℝ) (K U : ℝ → ℝ) :=
  pair ν (read K o.α d) (read U o.α e) + pair μ (read K o.β d) (read U o.β e)

variable {o : Offsets} {ν μ : Matrix} {K U H : ℝ → ℝ} {a v C : ℝ} {f g : ℕ → ℝ}

theorem Offsets.low (o : Offsets) : o.Family o.α := Or.inl rfl
theorem Offsets.high (o : Offsets) : o.Family o.β := Or.inr rfl

theorem Positive.radial_moment (hν : Positive ν) (hv : 0 ≤ v)
    (hs : FiniteTest ν (radial v)) : Moment ν (powWeight v) := by
  unfold Moment
  rw [← ordered_self]
  exact hν.ordered hs (power_J (-v)) (power_J (-v)) le_rfl (by linarith)

theorem Offsets.Decay.plus (h : o.Decay v K C) (ha : o.Family a) (i : ℕ) :
    |plus K a i| ≤ C * powWeight v i := by
  rw [Quench.Tower.plus,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact h _ _ (ha.plus i)

theorem Offsets.Decay.minus (h : o.Decay v K C) (ha : o.Family a) (i : ℕ) :
    |minus K a i| ≤ C * powWeight v i := by
  rw [Quench.Tower.minus,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact h _ _ (ha.minus i)

theorem Offsets.Decay.read (h : o.Decay v K C) (ha : o.Family a) (d : ℝ) (i : ℕ) :
    |read K a d i| ≤ (C + |d| * C) * powWeight v i := by
  rw [Quench.Tower.read,add_mul,mul_assoc]
  exact (abs_add_le _ _).trans <| add_le_add (h.minus ha i)
    (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (h.plus ha i) (abs_nonneg _))

theorem Offsets.Valid.plus (h : o.Valid v K) (ha : o.Family a) : Bound (powWeight v) (plus K a) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h.plus ha⟩

theorem Offsets.Valid.minus (h : o.Valid v K) (ha : o.Family a) :
    Bound (powWeight v) (minus K a) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h.minus ha⟩

theorem Offsets.Valid.read (h : o.Valid v K) (ha : o.Family a) (d : ℝ) :
    Bound (powWeight v) (read K a d) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C+|d| * C,by positivity,h.read ha d⟩

theorem read_add (K U : ℝ → ℝ) (a d i) :
    read (fun z => K z + U z) a d i = read K a d i + read U a d i := by
  simp only [read,minus,plus];ring

theorem read_scale (K : ℝ → ℝ) (c a d i) :
    read (fun z => c * K z) a d i = c * read K a d i := by
  simp only [read,minus,plus];ring

theorem read_limit {F : ℕ → ℝ → ℝ}
    (hl : ∀ i z, o.Frequency i z → Tendsto (fun n => F n z) atTop (𝓝 (K z)))
    (ha : o.Family a) (d : ℝ) (i : ℕ) :
    Tendsto (fun n => read (F n) a d i) atTop (𝓝 (read K a d i)) :=
  ((hl _ _ (ha.minus i)).const_mul ((-1:ℝ)^i)).add
    (((hl _ _ (ha.plus i)).const_mul ((-1:ℝ)^i)).const_mul d)

theorem Positive.pair_add (hν : Positive ν) (hw : Moment ν (powWeight v))
    (hK : o.Valid v K) (hU : o.Valid v U) (ha : o.Family a) (d : ℝ)
    (hg : Bound (powWeight v) g) :
    pair ν (read (fun z => K z + U z) a d) g =
      pair ν (read K a d) g + pair ν (read U a d) g := by
  have h1 := hν.test hw (hK.read ha d) hg
  have h2 := hν.test hw (hU.read ha d) hg
  refine (total_congr _ ?_).trans (h1.total_add h2)
  exact fun i j => by simp only [tensor,read_add,add_mul]

theorem pair_scale (ν : Matrix) (K : ℝ → ℝ) (a d c : ℝ) (g : ℕ → ℝ) :
    pair ν (read (fun z => c * K z) a d) g = c * pair ν (read K a d) g := by
  rw [pair,pair,← total_const_mul]
  exact total_congr _ fun i j => by rw [tensor,tensor,read_scale,mul_assoc]

theorem Positive.read_limit (hν : Positive ν) (hw : Moment ν (powWeight v))
    {F : ℕ → ℝ → ℝ} (hb : ∀ n, o.Decay v (F n) C)
    (hl : ∀ i z, o.Frequency i z → Tendsto (fun n => F n z) atTop (𝓝 (K z)))
    (ha : o.Family a) (d : ℝ) (hg : Bound (powWeight v) g) :
    Tendsto (fun n => pair ν (read (F n) a d) g) atTop (𝓝 (pair ν (read K a d) g)) := by
  obtain ⟨D,_,hd⟩ := hg
  refine hν.dominated (hw.finite.const_mul ((C + |d| * C)*D)) (fun n i j => ?_)
    (fun i j => (Quench.Tower.read_limit hl ha d i).mul_const _)
  rw [tensor,abs_mul,tensor,mul_mul_mul_comm (C+|d| * C) D]
  have hh := (hb n).read ha d i
  exact mul_le_mul hh (hd j) (abs_nonneg _) ((abs_nonneg _).trans hh)

end Quench.Tower
end

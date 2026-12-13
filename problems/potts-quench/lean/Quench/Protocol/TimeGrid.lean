module

public import Quench.Protocol.SampledTests

/-!
# Uniform clocks sample every neighborhood of the time cube

In each coordinate choose one positive tick time among equally
spaced right endpoints. A neighborhood touching a face still
contains a product of short one-sided intervals. Counting mesh
points in this product gives a lower bound on the sampled mass
that is independent of the mesh once it is fine enough.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {n k : ℕ} {T x d r : ℝ}

def ticks (T : ℝ) (k : ℕ) (a : Fin n → Fin (k+1)) : Angles n :=
  fun j => node T k ((a j).val+1)

def timeCube (T : ℝ) (n : ℕ) := Icc (0 : Angles n) (fun _ => T)

def timeGrid (T : ℝ) (n : ℕ) (N : ι → ℕ) : Menu ι (Angles n) where
  index i := Fin n → Fin (N i+1)
  point i := ticks T (N i)
  weight i _ := (((N i:ℝ)+1)^n)⁻¹
  nonnegative _ _ := by positivity
  mass i := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)

theorem ticks_pos (hT : 0 < T) (a : Fin n → Fin (k+1)) (j : Fin n) :
    0 < ticks T k a j :=
  mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (width_pos hT _)

theorem ticks_mem (hT : 0 < T) (a : Fin n → Fin (k+1)) :
    ticks T k a ∈ timeCube T n :=
  ⟨fun j => (ticks_pos hT a j).le,fun j => (node_mem hT (a j).isLt).2⟩

theorem timeGrid_supported (hT : 0 < T) (n : ℕ) (N : ι → ℕ) :
    (timeGrid T n N).Supported (timeCube T n) := fun _ a => ticks_mem hT a

theorem floor_nodes (hT : 0 < T) (k : ℕ) (hd : 0 ≤ d) :
    node T k ⌊d / width T k⌋₊ ≤ d ∧ d < node T k (⌊d / width T k⌋₊+1) := by
  have hw := width_pos hT k
  refine ⟨(le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hd hw.le)),?_⟩
  simp only [node,Nat.cast_add,Nat.cast_one]
  exact (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)

theorem node_add (T : ℝ) (k i j : ℕ) : node T k (i+j) = node T k i + node T k j := by
  simp [node,add_mul]

theorem tick_block (hT : 0 < T) (k : ℕ) (hd : 0 ≤ d) (hr : 0 ≤ r) (h : d+r ≤ T) :
    ∃ f : Fin ⌊r / width T k⌋₊ → Fin (k+1), Function.Injective f ∧
      ∀ i, node T k ((f i).val+1) ∈ Ioc d (d+r) := by
  let p := ⌊d / width T k⌋₊
  let q := ⌊r / width T k⌋₊
  have h₁ := floor_nodes hT k hd
  have h₂ := floor_nodes hT k hr
  have hu : node T k (p+q) ≤ d+r := by
    rw [node_add]; exact add_le_add h₁.1 h₂.1
  have hb : p+q ≤ k+1 := by
    have hp : node T k (p+q) ≤ node T k (k+1) :=
      (hu.trans h).trans_eq (node_last T k).symm
    exact_mod_cast (mul_le_mul_iff_left₀ (width_pos hT k)).mp hp
  refine ⟨fun i => ⟨p+i.val,lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) hb⟩,?_,?_⟩
  · intro i j hij
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))
  intro i
  exact ⟨h₁.2.trans_le (node_mono hT k (by dsimp; omega)),
    (node_mono hT k (by dsimp; omega)).trans hu⟩

theorem nearby_ticks (hT : 0 < T) (k : ℕ) (hx : x ∈ Icc 0 T) (hr : 0 ≤ r) (hr' : r ≤ T) :
    ∃ f : Fin ⌊r / width T k⌋₊ → Fin (k+1), Function.Injective f ∧
      ∀ i, dist (node T k ((f i).val+1)) x ≤ r := by
  let d := min x (T-r)
  have h₁ : 0 ≤ d := le_min hx.1 (sub_nonneg.mpr hr')
  have h₂ : d + r ≤ T := (le_sub_iff_add_le).mp (min_le_right _ _)
  have h₃ : x - r ≤ d := le_min (sub_le_self _ hr) (sub_le_sub_right hx.2 r)
  obtain ⟨f,hf,hh⟩ := tick_block hT k h₁ hr h₂
  refine ⟨f,hf,fun i => ?_⟩
  rw [Real.dist_eq,abs_le]
  have ht := hh i
  constructor <;> linarith [ht.1,ht.2,show d ≤ x from min_le_left _ _]

theorem cube_ticks (hT : 0 < T) (k : ℕ) {x : Angles n} (hx : x ∈ timeCube T n)
    (hr : 0 ≤ r) (hr' : r ≤ T) :
    ∃ f : (Fin n → Fin ⌊r / width T k⌋₊) → (Fin n → Fin (k+1)), Function.Injective f ∧
      ∀ i, dist (ticks T k (f i)) x ≤ r := by
  choose g hg hh using fun j => nearby_ticks hT k (show x j ∈ Icc 0 T from ⟨hx.1 j,hx.2 j⟩) hr hr'
  exact ⟨fun a j => g j (a j),fun _ _ he => funext fun j => hg j (congrFun he j),
    fun a => (dist_pi_le_iff hr).mpr fun j => hh j (a j)⟩

theorem tick_fraction (hT : 0 < T) (hr : 0 < r) (hw : width T k ≤ r/2) :
    r/(2*T) ≤ (⌊r / width T k⌋₊:ℝ) / ((k:ℝ)+1) := by
  have hh := (floor_nodes hT k hr.le).2
  rw [node_add,show node T k 1 = width T k by simp [node]] at hh
  have hu : r/2 ≤ node T k ⌊r / width T k⌋₊ := by linarith
  rw [show r/(2*T) = (r/2)/T by ring,div_le_iff₀ hT]
  convert hu using 1
  unfold node
  rw [width]
  ring

theorem timeGrid_samples (hT : 0 < T) (hn : Tendsto N l atTop) (n : ℕ) :
    (timeGrid T n N).Samples l (timeCube T n) := by
  intro x hx V hV
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hV
  let r := min (ε/2) T
  have hr : 0 < r := lt_min (half_pos hε) hT
  have he : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨(r/(2*T))^n,by positivity,?_⟩
  filter_upwards [((width_limit T).comp hn).eventually_lt_const (half_pos hr)] with i hi
  obtain ⟨f,hf,hh⟩ := cube_ticks hT (N i) hx hr.le (min_le_right _ _)
  let s := Finset.univ.image f
  refine ⟨s,?_,?_⟩
  · change _ ≤ ∑ _j ∈ Finset.univ.image f, (((N i:ℝ)+1)^n)⁻¹
    rw [Finset.sum_const,Finset.card_image_of_injective _ hf,Finset.card_univ,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
      ← div_eq_mul_inv,← div_pow]
    exact pow_le_pow_left₀ (by positivity) (tick_fraction hT hr hi.le) _
  change ∀ j ∈ s, ticks T (N i) j ∈ V
  intro j hj
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
  exact hb (Metric.mem_ball.mpr ((hh a).trans_lt he))

end Quench.Protocol
end

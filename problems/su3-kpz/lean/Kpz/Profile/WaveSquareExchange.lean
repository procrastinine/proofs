module

public import Kpz.Profile.WaveSquareEdge

/-!
# Reversing the square

On exchanging the incoming edges, take inverses and reverse the sign
of each argument. The factorization reverses in the same way, and
the observable changes by the reciprocal spectral substitution.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

variable {n : ℕ} {A : Table n}

def reflected (B : Edge n) (z : ℂ) := (value B (-conj z))ᴴ

lemma continuous_reflected : Continuous (Function.uncurry (reflected (n := n))) :=
  ((value_continuous (n := n)).comp
    (continuous_fst.prodMk (Complex.continuous_conj.comp continuous_snd).neg)).matrix_conjTranspose

def reversed (e o : Bool) (A : Table n) := reflected (edge (!e) o A)

lemma continuous_reversed (e o : Bool) :
    Continuous (Function.uncurry (reversed (n := n) e o)) := by
  have he : Continuous (fun p : Table n × ℂ => (edge (!e) o p.1,p.2)) :=
    ((edge_continuous (!e) o).comp continuous_fst).prodMk continuous_snd
  have hc := (continuous_reflected (n := n)).comp he
  exact hc

def exchange := pack (n := n) reversed continuous_reversed

lemma continuous_exchange : Continuous (exchange (n := n)) :=
  continuous_pack _ _

lemma exchange_read (A : Table n) (e o) (z : ℂ) :
    (exchange A).read e o z = (A.read (!e) o (-conj z))ᴴ := rfl

lemma exchange_edge (e : Bool) :
    edge (n := n) e false ∘ exchange =
      bundle reflected continuous_reflected ∘ edge (!e) false := rfl

namespace Factorization

lemma interchanged (h : A.Factorization) (e o : Bool) :
    Special ((Table.exchange A).read e o) := by
  refine ⟨fun z => ?_,fun z => ?_,fun z => ?_⟩
  · have hd := h.dual (!e) o (differentiableAt_id.neg (x := z) (𝕜 := ℂ))
    simpa only [Hol,exchange_read,Pi.neg_apply,id_eq,map_neg] using hd
  · rw [exchange_read,exchange_read,conjTranspose_conjTranspose,starRingEnd_self_apply,
      ← map_neg]
    exact mul_eq_one_comm.mp (h.reflect _ _ _)
  rw [exchange_read,det_conjTranspose,h.det,star_one]

private lemma switch {w : ℂ} (hw : w ≠ -1) :
    -conj (localize 1 w) ≠ -1 ∧ localize 1 (-conj (localize 1 w)) = -conj w := by
  have hu : 1 + conj w ≠ 0 := by
    have h₀ : 1+w ≠ 0 := by simpa [add_comm,add_eq_zero_iff_eq_neg] using hw
    simpa using (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr h₀
  simp only [localize,Complex.ofReal_one,one_mul,map_div₀,map_add,map_one]
  constructor
  · intro he
    field_simp at he
    apply one_ne_zero (α := ℂ)
    linear_combination he
  have hp : 1 + -(conj w / (1 + conj w)) = 1/(1+conj w) := by
    field_simp
    ring
  rw [hp]
  field_simp

theorem exchange (h : A.Factorization) :
    (Table.exchange A).Factorization := by
  refine assemble h.interchanged (fun e o => by simp [exchange_read,h.origin]) ?_
  intro w hw
  obtain ⟨hn,he⟩ := switch hw
  have hb := h.balance _ hn
  rw [Balanced,he] at hb
  have ht := congrArg Matrix.conjTranspose hb
  simp only [conjTranspose_mul] at ht
  exact ht

lemma exchange_loop (h : A.Factorization) {a : ℂ} (ha : a ≠ 0) :
    loop 1 a (Table.exchange A) = loop 1 a⁻¹ A := by
  rw [h.other one_pos (inv_ne_zero ha)]
  simp [loop,Table.ratio,R,P,S,Q,exchange_read,near,far,add_comm,sub_eq_add_neg]

lemma star_loop (h : A.Factorization) (q : ℝ) (a : ℂ) :
    (loop q (conj a) A)ᴴ = (loop q a A)⁻¹ := by
  rw [h.back]
  simp [loop,Table.ratio,Table.back,reverse,near,far]

lemma star_pair (h : A.Factorization) (q : ℝ) (a b : ℂ) :
    conj (normalized ((loop q b A)⁻¹ * loop q a A)) =
      normalized ((loop q (conj a) A)⁻¹ * loop q (conj b) A) := by
  have hb := congrArg Matrix.conjTranspose (h.star_loop q b)
  rw [conjTranspose_conjTranspose] at hb
  rw [← h.star_loop q (conj a),starRingEnd_self_apply,hb,← conjTranspose_mul]
  simp only [normalized,map_mul,map_inv₀,map_natCast,trace_conjTranspose,Complex.star_def]

end Factorization

end Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

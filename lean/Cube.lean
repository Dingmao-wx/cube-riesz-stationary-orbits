import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card

/-!
# Critical points of the Riesz potential of the cube

The main statements are classification, count, morse and inverseSquare.
The exponent q in the normalized field is 1 + p / 2.
-/

open Set Filter Topology
namespace Cube
noncomputable section
set_option maxHeartbeats 800000


/-! ## A one-variable criterion for a unique simple zero -/

section

def wt (q d : ℝ) := d ^ (-q)

lemma wt_pos {d : ℝ} (q : ℝ) (hd : 0 < d) : 0 < wt q d :=
  Real.rpow_pos_of_pos hd _

lemma wt_deriv {d : ℝ → ℝ} {x v : ℝ} (q : ℝ) (h : HasDerivAt d v x) (hd : 0 < d x) :
    HasDerivAt (fun t => wt q (d t)) (-q * v * wt q (d x) / d x) x := by
  unfold wt
  convert h.rpow_const (p := -q) (Or.inl hd.ne') using 1
  rw [Real.rpow_sub_one hd.ne']
  ring

lemma mv {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t) :
    ∃ c ∈ Ioo a b, deriv f c * (b-a) = f b - f a := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt)
  exact ⟨c,hc,(eq_div_iff (sub_pos.mpr hab).ne').mp he⟩

lemma posNear {f : ℝ → ℝ} {v b : ℝ} (hb : 0 < b) (hf : f 0 = 0)
    (hd : HasDerivAt f v 0) (hv : 0 < v) : ∃ c ∈ Ioo (0:ℝ) b, 0 < f c := by
  have h := hd.tendsto_slope_zero.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) from nhdsGT_le_nhdsNE _)
  obtain ⟨c, hc, hc', hs⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin).and
    ((eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds |>.and
      (h.eventually (lt_mem_nhds hv)))).exists
  change 0 < c at hc
  change 0 < c⁻¹ • (f (0 + c) - f 0) at hs
  rw [smul_eq_mul, zero_add, hf, sub_zero] at hs
  exact ⟨c, ⟨hc, hc'⟩, pos_of_mul_pos_right hs (inv_nonneg.mpr hc.le)⟩

def SingleRoot (f : ℝ → ℝ) : Prop :=
  ∃ r ∈ Ioo (0:ℝ) 1, f r = 0 ∧ deriv f r < 0 ∧
    ∀ t ∈ Ioo (0:ℝ) 1, f t = 0 → t = r

lemma oneRoot {f g R : ℝ → ℝ} {v : ℝ}
    (h0 : f 0 = 0) (h1 : f 1 < 0) (d0 : HasDerivAt f v 0) (hv : 0 < v)
    (df : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f t)
    (gp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < g t)
    (dg : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ g t)
    (r0 : R 0 = 1)
    (dr : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ R t)
    (hr : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, x < y →
      0 < deriv R x → 0 < deriv R y)
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, deriv (fun z => f z / g z) t < 0 ↔ 1 < R t) :
    SingleRoot f := by
  let H := fun z => f z / g z
  have dh : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ H t :=
    fun t ht => (df t (Ioo_subset_Icc_self ht)).div (dg t ht) (gp t ht).ne'
  have later : ∀ r ∈ Ioo (0:ℝ) 1, f r = 0 → ∀ y ∈ Ioo (0:ℝ) 1, r ≤ y →
      deriv H y < 0 := by
    intro r hr' fr y hy ry
    obtain ⟨c, hc, fc⟩ := posNear hr'.1 h0 d0 hv
    obtain ⟨d, hd, ed⟩ := mv hc.2 (f := H) (fun t ht =>
      dh t ⟨hc.1.trans_le ht.1,ht.2.trans_lt hr'.2⟩)
    have hd' : d ∈ Ioo (0:ℝ) 1 := ⟨hc.1.trans hd.1, hd.2.trans hr'.2⟩
    have rd : 1 < R d := by
      apply (hs d hd').mp
      have hp : 0 < H c := div_pos fc (gp c ⟨hc.1,hc.2.trans hr'.2⟩)
      have hz : H r = 0 := by simp [H,fr]
      exact neg_of_mul_neg_left (ed.trans_lt (by linarith)) (sub_pos.mpr hc.2).le
    obtain ⟨e, he, ee⟩ := mv hd'.1 (f := R) (fun t ht =>
      dr t ⟨ht.1, ht.2.trans hd'.2.le⟩)
    have re : 0 < deriv R e := pos_of_mul_pos_left (ee.symm ▸ (show 0 < R d - R 0 by linarith) : 0 < deriv R e * (d - 0)) (sub_nonneg.mpr hd'.1.le)
    obtain ⟨z,hz,ez⟩ := mv (hd.2.trans_le ry) (f := R) (fun t ht =>
      dr t ⟨hd'.1.le.trans ht.1, ht.2.trans hy.2.le⟩)
    have rz := hr e ⟨he.1,he.2.trans hd'.2⟩ z
      ⟨hd'.1.trans hz.1,hz.2.trans hy.2⟩ (he.2.trans hz.1) re
    apply (hs y hy).mpr
    exact rd.trans (sub_pos.mp (ez ▸ mul_pos rz (sub_pos.mpr (hd.2.trans_le ry)) :
      0 < R y - R d))
  have noTwo : ∀ a ∈ Ioo (0:ℝ) 1, f a = 0 → ∀ b ∈ Ioo (0:ℝ) 1, f b = 0 → ¬ a < b := by
    intro a ha fa b hb fb ab
    obtain ⟨c,hc,ec⟩ := mv ab (f := H) (fun t ht =>
      dh t ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩)
    have hn := mul_neg_of_neg_of_pos
      (later a ha fa c ⟨ha.1.trans hc.1,hc.2.trans hb.2⟩ hc.1.le) (sub_pos.mpr ab)
    rw [ec] at hn
    simp [H,fa,fb] at hn
  obtain ⟨c,hc,fc⟩ := posNear zero_lt_one h0 d0 hv
  obtain ⟨r,hr',fr⟩ := intermediate_value_Icc' hc.2.le
    (f := f) (fun t ht => (df t ⟨hc.1.le.trans ht.1,ht.2⟩).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc (f 1) (f c) from ⟨h1.le,fc.le⟩)
  have hrr : r ∈ Ioo (0:ℝ) 1 :=
    ⟨hc.1.trans_le hr'.1, lt_of_le_of_ne hr'.2 (by intro h; rw [h] at fr; linarith)⟩
  refine ⟨r,hrr,fr,?_,fun t ht ft => le_antisymm
    (le_of_not_gt (noTwo r hrr fr t ht ft)) (le_of_not_gt (noTwo t ht ft r hrr fr))⟩
  have hn := later r hrr fr r hrr le_rfl
  have hd := (df r (Ioo_subset_Icc_self hrr)).hasDerivAt.div (dg r hrr).hasDerivAt (gp r hrr).ne'
  change deriv (fun z => f z / g z) r < 0 at hn
  rw [hd.deriv, fr, zero_mul, sub_zero] at hn
  exact neg_of_mul_neg_left (neg_of_div_neg_left hn (sq_nonneg _)) (gp r hrr).le

end

/-! ## The radial polynomial certificate -/

section

def level (k q X : ℝ) :=
  -2*k*q^2*(1-X)*(3-k*X)^2 +
  q*(81-54*k + 45*k*X + (6*k^3-21*k^2)*X^2 - k^3*X^3) +
  162-36*k+(108*k-48*k^2)*X+(18*k^2-4*k^3)*X^2

lemma level_inc {k q x y : ℝ} (hk : k = 1 ∨ k = 2) (hq : 3 < 2*q)
    (hx : 0 < x) (hy : y < 1) (hxy : x < y) : level k q x < level k q y := by
  have qp : 0 < q := by linarith
  have yp : 0 < y := hx.trans hxy
  have x1 : x < 1 := hxy.trans hy
  have h2 : x^2 + x*y + y^2 < 3 := by
    nlinarith [mul_pos hx (sub_pos.mpr x1), mul_pos yp (sub_pos.mpr hy),
      mul_pos hx (sub_pos.mpr hy)]
  let A := 2*k*((3-k*y)^2 + k*(1-x)*(6-k*x-k*y))
  let B := 45*k + (6*k^3-21*k^2)*(x+y) - k^3*(x^2+x*y+y^2)
  let C := (108*k-48*k^2)+(18*k^2-4*k^3)*(x+y)
  have ha : 4 ≤ A := by
    unfold A
    rcases hk with rfl|rfl
    · nlinarith [mul_pos (sub_pos.mpr x1) (show 0 < 6-x-y by linarith),sq_nonneg (1-y)]
    · nlinarith [mul_pos (sub_pos.mpr x1) (show 0 < 6-2*x-2*y by linarith),sq_nonneg (1-y)]
  have hb : -6 ≤ B := by
    unfold B
    rcases hk with rfl|rfl <;> linarith
  have hc : 0 < C := by
    unfold C
    rcases hk with rfl|rfl <;> linarith
  have h : 0 < q*(q*A+B)+C := by
    have ha' : 0 < q*A+B := by nlinarith
    positivity
  apply sub_pos.mp
  convert mul_pos (sub_pos.mpr hxy) h using 1
  unfold level A B C
  ring

def a (k t : ℝ) := 3+k*t^2
def m (k t : ℝ) := a k t - 2*k*t
def n (k t : ℝ) := a k t + 2*k*t
def U (k q t : ℝ) := a k t*m k t - 2*k*q*t*(1-t)*(3-k*t^2)
def W (k q t : ℝ) := a k t*n k t + 2*k*q*t*(1+t)*(3-k*t^2)
def dU (k q t : ℝ) :=
  2*k*t*m k t+a k t*(2*k*t-2*k) -
    2*k*q*((1-2*t)*(3-k*t^2)-2*k*t^2*(1-t))
def dW (k q t : ℝ) :=
  2*k*t*n k t+a k t*(2*k*t+2*k) +
    2*k*q*((1+2*t)*(3-k*t^2)-2*k*t^2*(1+t))

lemma polynomial_certificate (k q t : ℝ) :
    (dU k q t*W k q t - U k q t*dW k q t)*m k t*n k t +
    (q+1)*U k q t*W k q t*((2*k*t+2*k)*m k t-(2*k*t-2*k)*n k t) =
    8*k^2*q*t^2*(3-k*t^2)*level k q (t^2) := by
  unfold dU dW U W m n a level
  ring

end

/-! ## Strict increase of the symmetric secant slope -/

section

lemma wt_next (q : ℝ) {z : ℝ} (hz : 0 < z) : wt (q+1) z = wt q z / z := by
  unfold wt
  rw [show -(q+1) = -q-1 by ring, Real.rpow_sub_one hz.ne']

def G (q b u : ℝ) := wt q (b-2*u) - wt q (b+2*u)
def J (q b u : ℝ) := 2*q*(wt (q+1) (b-2*u) + wt (q+1) (b+2*u))

lemma dG {q b u : ℝ} (hu : 0 ≤ u) (hb : 2*u < b) :
    HasDerivAt (G q b) (J q b u) u := by
  have hm : 0 < b-2*u := by linarith
  have hp : 0 < b+2*u := by linarith
  have i := (hasDerivAt_id' u).const_mul 2
  convert (wt_deriv q (i.const_sub b) hm).sub (wt_deriv q (i.const_add b) hp) using 1
  unfold J
  rw [wt_next _ hm, wt_next _ hp]
  ring

lemma dJ {q b u : ℝ} (hu : 0 ≤ u) (hb : 2*u < b) :
    HasDerivAt (J q b) (4*q*(q+1)*G (q+1+1) b u) u := by
  have hm : 0 < b-2*u := by linarith
  have hp : 0 < b+2*u := by linarith
  have i := (hasDerivAt_id' u).const_mul 2
  convert ((wt_deriv (q+1) (i.const_sub b) hm).add
    (wt_deriv (q+1) (i.const_add b) hp)).const_mul (2*q) using 1
  unfold G
  rw [wt_next _ hm, wt_next _ hp]
  ring

lemma J_inc {q b u v : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (huv : u < v)
    (hb : 2*v < b) : J q b u < J q b v := by
  obtain ⟨c,hc,ec⟩ := mv huv (f := J q b) (fun t ht =>
    (dJ (hu.trans ht.1) (by linarith [ht.2])).differentiableAt)
  have cp := hu.trans_lt hc.1
  have cb : 2*c < b := by linarith [hc.2]
  have gp : 0 < G (q+1+1) b c := by
    unfold G wt
    apply sub_pos.mpr
    apply Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)
  rw [(dJ cp.le cb).deriv] at ec
  apply sub_pos.mp
  rw [← ec]
  have := sub_pos.mpr huv
  positivity

lemma secant {q b u : ℝ} (hq : 0 < q) (hu : 0 < u) (hb : 2*u < b) :
    u * J q b 0 < G q b u ∧ G q b u < u * J q b u := by
  obtain ⟨c,hc,ec⟩ := mv hu (f := G q b) (fun t ht =>
    (dG ht.1 (by linarith [ht.2])).differentiableAt)
  have cb : 2*c < b := by linarith [hc.2]
  rw [(dG hc.1.le cb).deriv, show G q b 0 = 0 by simp [G], sub_zero, sub_zero, mul_comm] at ec
  rw [← ec]
  exact ⟨mul_lt_mul_of_pos_left (J_inc hq le_rfl hc.1 cb) hu,
    mul_lt_mul_of_pos_left (J_inc hq hc.1.le hc.2 hb) hu⟩

lemma secant_inc {q b u v : ℝ} (hq : 0 < q) (hu : 0 < u) (huv : u < v)
    (hb : 2*v < b) : v * G q b u < u * G q b v := by
  obtain ⟨c,hc,ec⟩ := mv huv (f := G q b) (fun t ht =>
    (dG (hu.le.trans ht.1) (by linarith [ht.2])).differentiableAt)
  have cb : 2*c < b := by linarith [hc.2]
  rw [(dG (hu.trans hc.1).le cb).deriv] at ec
  have he := (secant hq hu (show 2*u < b by linarith)).2.trans
    (mul_lt_mul_of_pos_left (J_inc hq hu.le hc.1 cb) hu)
  linarith only [mul_lt_mul_of_pos_left he (sub_pos.mpr huv), congrArg (u * ·) ec]

end

/-! ## The eight sources, their potential and its partial derivatives -/

section

def D (x y z : ℝ) := (1-x)^2 + (1-y)^2 + (1-z)^2
def w (q x y z : ℝ) := wt q (D x y z)
def side (q x y z : ℝ) := w q x y z + w q x (-y) z + w q x y (-z) + w q x (-y) (-z)
def V (p x y z : ℝ) := side (p/2) x y z + side (p/2) (-x) y z
def F (q x y z : ℝ) := (1-x)*side q x y z - (1+x)*side q (-x) y z
def Regular (x y z : ℝ) := ¬ (|x| = 1 ∧ |y| = 1 ∧ |z| = 1)
def Eqm (q x y z : ℝ) := Regular x y z ∧ F q x y z = 0 ∧ F q y x z = 0 ∧ F q z x y = 0

lemma D_pos {x y z : ℝ} (h : Regular x y z) : 0 < D x y z := by
  unfold D
  by_contra! h'
  have a : (1-x)^2 = 0 := by nlinarith [sq_nonneg (1-y),sq_nonneg (1-z)]
  have b : (1-y)^2 = 0 := by nlinarith [sq_nonneg (1-x),sq_nonneg (1-z)]
  have c : (1-z)^2 = 0 := by nlinarith [sq_nonneg (1-x),sq_nonneg (1-y)]
  have hx := sq_eq_zero_iff.mp a
  have hy := sq_eq_zero_iff.mp b
  have hz := sq_eq_zero_iff.mp c
  exact h (by rw [show x=1 by linarith,show y=1 by linarith,show z=1 by linarith]; simp)

lemma side_pos {x y z : ℝ} (q : ℝ) (h : Regular x y z) : 0 < side q x y z := by
  unfold side w
  refine add_pos (add_pos (add_pos (wt_pos _ (D_pos h)) (wt_pos _ (D_pos ?_)))
    (wt_pos _ (D_pos ?_))) (wt_pos _ (D_pos ?_)) <;> simpa only [Regular,abs_neg] using h

lemma syz (q x y z : ℝ) : side q x y z = side q x z y := by
  have e : ∀ a b, w q x a b = w q x b a := by
    intro a b
    unfold w D
    rw [add_right_comm]
  unfold side
  rw [e y z,e (-y) z,e y (-z),e (-y) (-z)]
  ring

lemma fyz (q x y z : ℝ) : F q x y z = F q x z y := by
  unfold F
  rw [syz q x y z, syz q (-x) y z]

lemma fneg (q x y z : ℝ) : F q (-x) y z = -F q x y z := by
  unfold F
  rw [neg_neg]
  ring

lemma fneg2 (q x y z : ℝ) : F q x (-y) z = F q x y z := by
  unfold F side
  rw [neg_neg]
  ring

@[simp] lemma fzero (q y z : ℝ) : F q 0 y z = 0 := by simp [F]

lemma swap12 (q x y z : ℝ) : Eqm q x y z ↔ Eqm q y x z := by
  unfold Eqm Regular
  rw [fyz q z x y]
  tauto

lemma swap23 (q x y z : ℝ) : Eqm q x y z ↔ Eqm q x z y := by
  unfold Eqm Regular
  rw [fyz q x y z]
  tauto

lemma flip1 (q x y z : ℝ) : Eqm q (-x) y z ↔ Eqm q x y z := by
  simp only [Eqm,Regular,abs_neg,fneg,fneg2,neg_eq_zero]

lemma eq_abs (q x y z : ℝ) : Eqm q x y z ↔ Eqm q |x| |y| |z| := by
  have one : ∀ a b c, Eqm q a b c ↔ Eqm q |a| b c := by
    intro a b c
    rcases le_total 0 a with ha|ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha,flip1]
  rw [one x y z,swap12 q |x| y z, one y |x| z,swap12 q |y| |x| z,
    swap23 q |x| |y| z,swap12 q |x| z |y|,one z |x| |y|,
    swap12 q |z| |x| |y|,swap23 q |x| |z| |y|]

lemma interior1 {q x y z : ℝ} (h : Eqm q x y z) : x < 1 := by
  by_contra! hx
  have a := side_pos q h.1
  have b := side_pos q (show Regular (-x) y z by simpa only [Regular,abs_neg] using h.1)
  have f := h.2.1
  unfold F at f
  linarith only [f,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) a.le,
    mul_pos (show 0 < 1+x by linarith) b]

lemma V12 (p x y z : ℝ) : V p x y z = V p y x z := by
  have e : ∀ a b c, w (p/2) a b c = w (p/2) b a c := by
    intro a b c
    unfold w D
    rw [add_comm ((1-a)^2)]
  unfold V side
  rw [e x y z,e x (-y) z,e x y (-z),e x (-y) (-z),
      e (-x) y z,e (-x) (-y) z,e (-x) y (-z),e (-x) (-y) (-z)]
  ring

lemma V23 (p x y z : ℝ) : V p x y z = V p x z y := by
  unfold V
  rw [syz _ x y z,syz _ (-x) y z]

lemma dw {x y z : ℝ} (p : ℝ) (h : Regular x y z) :
    HasDerivAt (fun t => w (p/2) t y z) (p*(1-x)*w (p/2+1) x y z) x := by
  have dd : HasDerivAt (fun t => D t y z) (-2*(1-x)) x := by
    convert (((((hasDerivAt_id' x).const_sub 1).pow 2).add_const ((1-y)^2)).add_const
      ((1-z)^2)) using 1
    ring
  convert wt_deriv (p/2) dd (D_pos h) using 1
  unfold w wt
  rw [show -(p/2+1) = -(p/2)-1 by ring, Real.rpow_sub_one (D_pos h).ne']
  ring

lemma dside {x y z : ℝ} (p : ℝ) (h : Regular x y z) :
    HasDerivAt (fun t => side (p/2) t y z) (p*(1-x)*side (p/2+1) x y z) x := by
  have b := dw p (show Regular x (-y) z by simpa only [Regular,abs_neg] using h)
  have c := dw p (show Regular x y (-z) by simpa only [Regular,abs_neg] using h)
  have d := dw p (show Regular x (-y) (-z) by simpa only [Regular,abs_neg] using h)
  convert (((dw p h).add b).add c).add d using 1
  unfold side
  ring

lemma partialV {x y z : ℝ} (p : ℝ) (h : Regular x y z) :
    HasDerivAt (fun t => V p t y z) (p*F (p/2+1) x y z) x := by
  have hm := dside p (show Regular (-x) y z by simpa only [Regular,abs_neg] using h)
  convert (dside p h).add (hm.comp x (hasDerivAt_id' x).neg) using 1
  unfold F
  ring

def Stationary (p x y z : ℝ) :=
  Regular x y z ∧ deriv (fun t => V p t y z) x = 0 ∧
    deriv (fun t => V p x t z) y = 0 ∧ deriv (fun t => V p x y t) z = 0

lemma equilibrium {p : ℝ} (hp : 1 < p) (x y z : ℝ) :
    Stationary p x y z ↔ Eqm (p/2+1) x y z := by
  unfold Stationary Eqm
  apply and_congr_right
  intro h
  have h2 : Regular y x z := by unfold Regular at *; tauto
  have h3 : Regular z x y := by unfold Regular at *; tauto
  have pn : p ≠ 0 := by linarith
  rw [show (fun t => V p x t z) = (fun t => V p t x z) from funext (fun t => V12 p x t z),
      show (fun t => V p x y t) = (fun t => V p t x y) from funext
        (fun t => (V23 p x y t).trans (V12 p x t y)),
      (partialV p h).deriv, (partialV p h2).deriv, (partialV p h3).deriv]
  simp [pn]

end

/-! ## Face and edge rays -/

section

def ray (k q t : ℝ) :=
  (1-t)*wt q (m k t) - (1+t)*wt q (n k t) - 2*(k-1)*t*wt q (a k t)

def scale (k q t : ℝ) := t*wt q (a k t)
def ratio (k q t : ℝ) :=
  U k q t*wt (q+1) (m k t) / (W k q t*wt (q+1) (n k t))

lemma factors {k q t : ℝ} (hk : k = 1 ∨ k = 2) (hq : 3 < 2*q)
    (ht : t ∈ Icc (0:ℝ) 1) :
    0 < a k t ∧ 0 < m k t ∧ 0 < n k t ∧ 0 < 3-k*t^2 ∧ 0 < W k q t := by
  have kp : 0 < k := by rcases hk with rfl|rfl <;> norm_num
  have qp : 0 < q := by linarith
  have t0 := ht.1
  have ap : 0 < a k t := by unfold a; positivity
  have np : 0 < n k t := by unfold n; positivity
  have mp : 0 < m k t := by
    unfold m a
    rcases hk with rfl|rfl <;> nlinarith [sq_nonneg (t-1)]
  have dp : 0 < 3-k*t^2 := by
    rcases hk with rfl|rfl <;> nlinarith [ht.2]
  exact ⟨ap,mp,np,dp,by unfold W; positivity⟩

lemma da (k t : ℝ) : HasDerivAt (a k) (2*k*t) t := by
  unfold a
  convert (((hasDerivAt_id' t).pow 2).const_mul k).const_add 3 using 1
  norm_num
  ring

lemma dm (k t : ℝ) : HasDerivAt (m k) (2*k*t-2*k) t := by
  simpa only [mul_one] using (da k t).sub ((hasDerivAt_id' t).const_mul (2*k))

lemma dn (k t : ℝ) : HasDerivAt (n k) (2*k*t+2*k) t := by
  simpa only [mul_one] using (da k t).add ((hasDerivAt_id' t).const_mul (2*k))

lemma derU (k q t : ℝ) : HasDerivAt (U k q) (dU k q t) t := by
  have i := hasDerivAt_id' t
  convert ((da k t).mul (dm k t)).sub
    (((i.const_mul (2*k*q)).mul (i.const_sub 1)).mul (((i.pow 2).const_mul k).const_sub 3)) using 1
  unfold dU
  ring

lemma derW (k q t : ℝ) : HasDerivAt (W k q) (dW k q t) t := by
  have i := hasDerivAt_id' t
  convert ((da k t).mul (dn k t)).add
    (((i.const_mul (2*k*q)).mul (i.const_add 1)).mul (((i.pow 2).const_mul k).const_sub 3)) using 1
  unfold dW
  ring

lemma ratio_formula {k q t : ℝ} (hk : k = 1 ∨ k = 2) (hq : 3 < 2*q)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (ratio k q)
      (wt (q+1) (m k t) * wt (q+1) (n k t) * (8*k^2*q*t^2*(3-k*t^2)*level k q (t^2)) /
       (m k t * n k t * (W k q t * wt (q+1) (n k t))^2)) t := by
  obtain ⟨_,mp,np,_,wp⟩ := factors hk hq ht
  have bp := wt_pos (q+1) np
  have hd := ((derU k q t).mul (wt_deriv (q+1) (dm k t) mp)).div
    ((derW k q t).mul (wt_deriv (q+1) (dn k t) np)) (mul_pos wp bp).ne'
  convert hd using 1
  rw [← polynomial_certificate]
  field_simp
  ring

lemma ratio_sign {k q t : ℝ} (hk : k = 1 ∨ k = 2) (hq : 3 < 2*q)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < deriv (ratio k q) t ↔ 0 < level k q (t^2) := by
  have hc := Ioo_subset_Icc_self ht
  obtain ⟨_,mp,np,dp,wp⟩ := factors hk hq hc
  have bp := wt_pos (q+1) np
  have ap := wt_pos (q+1) mp
  have kp : 0 < k := by rcases hk with rfl|rfl <;> norm_num
  have qp : 0 < q := by linarith
  have tp := ht.1
  rw [(ratio_formula hk hq hc).deriv, div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_left (by positivity), mul_pos_iff_of_pos_left (by positivity)]


def dray (k q t : ℝ) :=
  (-wt q (m k t) + (1-t)*(-q*(2*k*t-2*k)*wt q (m k t)/m k t)) -
  (wt q (n k t) + (1+t)*(-q*(2*k*t+2*k)*wt q (n k t)/n k t)) -
  (2*(k-1)*wt q (a k t) + 2*(k-1)*t*(-q*(2*k*t)*wt q (a k t)/a k t))

def dscale (k q t : ℝ) := wt q (a k t) + t*(-q*(2*k*t)*wt q (a k t)/a k t)

lemma ray_derivs {k q t : ℝ} (hk : k = 1 ∨ k = 2) (hq : 3 < 2*q)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (ray k q) (dray k q t) t ∧ HasDerivAt (scale k q) (dscale k q t) t := by
  obtain ⟨ap,mp,np,_,_⟩ := factors hk hq ht
  have i := hasDerivAt_id' t
  have A := wt_deriv q (da k t) ap
  constructor
  · convert (((i.const_sub 1).mul (wt_deriv q (dm k t) mp)).sub
      ((i.const_add 1).mul (wt_deriv q (dn k t) np))).sub
      ((i.const_mul (2*(k-1))).mul A) using 1
    unfold dray
    ring
  · convert i.mul A using 1
    unfold dscale
    ring

lemma wt_succ (q : ℝ) {z : ℝ} (hz : 0 < z) : wt (q+1) z = wt q z / z := by
  unfold wt
  rw [show -(q+1) = -q-1 by ring, Real.rpow_sub_one hz.ne']

lemma quotient_id {k q t : ℝ} (hk : k = 1 ∨ k = 2) (hq : 3 < 2*q)
    (ht : t ∈ Icc (0:ℝ) 1) :
    dray k q t * scale k q t - ray k q t * dscale k q t =
    wt q (a k t) / a k t *
      (W k q t * wt (q+1) (n k t) - U k q t * wt (q+1) (m k t)) := by
  obtain ⟨ap,mp,np,_,_⟩ := factors hk hq ht
  rw [wt_succ _ mp, wt_succ _ np]
  unfold dray scale ray dscale W U
  field_simp
  unfold m n a
  ring

lemma ray_unique {k q : ℝ} (hk : k = 1 ∨ k = 2) (hq : 3 < 2*q) : SingleRoot (ray k q) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have gp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < scale k q t := fun _ ht =>
    mul_pos ht.1 (wt_pos q (factors hk hq (Ioo_subset_Icc_self ht)).1)
  apply oneRoot (g := scale k q) (R := ratio k q) _ _ (ray_derivs hk hq h0).1 _
    (fun _ ht => (ray_derivs hk hq ht).1.differentiableAt) gp
    (fun _ ht => (ray_derivs hk hq (Ioo_subset_Icc_self ht)).2.differentiableAt) _
    (fun _ ht => (ratio_formula hk hq ht).differentiableAt)
  · intro x hx y hy hxy hr
    rw [ratio_sign hk hq hx] at hr
    rw [ratio_sign hk hq hy]
    exact hr.trans (level_inc hk hq (sq_pos_of_pos hx.1)
      (by nlinarith [hy.1,hy.2]) (by nlinarith [hx.1,hy.1]))
  · intro t ht
    have hc := Ioo_subset_Icc_self ht
    obtain ⟨ap,_,np,_,wp⟩ := factors hk hq hc
    obtain ⟨df,dg⟩ := ray_derivs hk hq hc
    have pa := div_pos (wt_pos q ap) ap
    have hsign : ∀ y : ℝ, wt q (a k t) / a k t * y < 0 ↔ y < 0 :=
      fun _ => ⟨fun hh => neg_of_mul_neg_right hh pa.le, mul_neg_of_pos_of_neg pa⟩
    rw [(df.div dg (gp t ht).ne').deriv, quotient_id hk hq hc,
      div_lt_iff₀ (sq_pos_of_pos (gp t ht)), zero_mul,
      hsign, sub_neg]
    unfold ratio
    rw [lt_div_iff₀ (mul_pos wp (wt_pos (q+1) np)), one_mul]
  · simp [ray,m,n]
  · obtain ⟨ap,_,np,_,_⟩ := factors hk hq h1
    have kl : 0 ≤ k - 1 := by rcases hk with rfl|rfl <;> norm_num
    have b := wt_pos q np
    have c := wt_pos q ap
    unfold ray
    linarith [mul_nonneg kl c.le]
  · have b := wt_pos q (show (0:ℝ) < 3 by norm_num)
    have kp : 0 < k := by rcases hk with rfl|rfl <;> norm_num
    unfold dray m n a
    convert mul_pos (mul_pos kp b) (show 0 < 4*q/3-2 by linarith) using 1
    norm_num
    ring
  · have b := wt_pos (q+1) (show (0:ℝ) < 3 by norm_num)
    unfold ratio W U m n a
    norm_num
    field_simp

end

/-! ## Exclusion of the body diagonal -/

section

def nearD (t : ℝ) := 3*(1-t)^2
def farD (t : ℝ) := 3*(1+t)^2
def leftD (t : ℝ) := 3+3*t^2-2*t
def rightD (t : ℝ) := 3+3*t^2+2*t

def diag (q t : ℝ) :=
  (1-t)*wt q (nearD t) + (1-3*t)*wt q (leftD t) -
  (1+3*t)*wt q (rightD t) - (1+t)*wt q (farD t)
def total (q t : ℝ) :=
  wt q (nearD t) + 3*wt q (leftD t) + 3*wt q (rightD t) + wt q (farD t)
def ddiag (q t : ℝ) :=
  (2*q-1)*total q t - 16*q*(wt (q+1) (leftD t) + wt (q+1) (rightD t))

lemma diag_pos_dist {t : ℝ} (h : t < 1) (h' : 0 ≤ t) :
    0 < nearD t ∧ 0 < farD t ∧ 0 < leftD t ∧ 0 < rightD t := by
  unfold nearD farD leftD rightD
  have h1 := sub_pos.mpr h
  exact ⟨by positivity,by positivity,by nlinarith [sq_nonneg (1-t)],by positivity⟩

lemma diag_diff {q t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    HasDerivAt (diag q) (ddiag q t) t := by
  obtain ⟨hA,hD,hB,hC⟩ := diag_pos_dist ht' ht
  have i := hasDerivAt_id' t
  have d := ((i.pow 2).const_mul 3).const_add 3
  have A := (i.const_sub 1).mul (wt_deriv q (((i.const_sub 1).pow 2).const_mul 3) hA)
  have B := ((i.const_mul 3).const_sub 1).mul (wt_deriv q (d.sub (i.const_mul 2)) hB)
  have C := ((i.const_mul 3).const_add 1).mul (wt_deriv q (d.add (i.const_mul 2)) hC)
  have D := (i.const_add 1).mul (wt_deriv q (((i.const_add 1).pow 2).const_mul 3) hD)
  convert (((A.add B).sub C).sub D) using 1
  unfold ddiag total
  rw [wt_next _ hB, wt_next _ hC]
  unfold nearD farD leftD rightD at *
  have ht1 : 0 < 1-t := sub_pos.mpr ht'
  have ht2 : 0 < 1+t := by positivity
  field_simp
  ring

lemma diag_bound {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (ht' : t < 1) :
    8*q*t*(wt (q+1) (leftD t) + wt (q+1) (rightD t)) <
      diag q t + t*total q t := by
  obtain ⟨hA,hD,hB,hC⟩ := diag_pos_dist ht' ht.le
  have eq1 : leftD t - 2*(2*t) = nearD t := by unfold leftD nearD; ring
  have eq2 : leftD t + 2*(2*t) = rightD t := by unfold leftD rightD; ring
  have eq3 : rightD t - 2*(2*t) = leftD t := by unfold leftD rightD; ring
  have eq4 : rightD t + 2*(2*t) = farD t := by unfold rightD farD; ring
  have a1 := (secant hq (show 0 < 2*t by positivity)
    (show 2*(2*t) < leftD t by linarith)).1
  have a2 := (secant hq (show 0 < 2*t by positivity)
    (show 2*(2*t) < rightD t by linarith)).1
  simp only [J,G,mul_zero,add_zero,sub_zero,eq1,eq2,eq3,eq4] at a1 a2
  unfold diag total
  linarith only [a1,a2]

lemma diagonal_positive {q t : ℝ} (hq : 3 < 2*q) (ht : 0 < t) (ht' : t < 1) :
    0 < diag q t := by
  let g := fun u => u^2 * diag q u
  have dg : ∀ u ∈ Icc (0:ℝ) t, HasDerivAt g (2*u*diag q u + u^2*ddiag q u) u := by
    intro u hu
    convert ((hasDerivAt_id' u).pow 2).mul (diag_diff (q := q) hu.1 (hu.2.trans_lt ht')) using 1
    ring
  obtain ⟨c,hc,ec⟩ := mv ht (f := g) (fun u hu => (dg u hu).differentiableAt)
  have c1 := hc.2.trans ht'
  obtain ⟨hA,hD,hB,hC⟩ := diag_pos_dist c1 hc.1.le
  have sp : 0 < total q c := by
    have A := wt_pos q hA
    have B := wt_pos q hB
    have C := wt_pos q hC
    have D := wt_pos q hD
    unfold total
    positivity
  have dpos : 0 < 2*c*diag q c + c^2*ddiag q c := by
    have cp := hc.1
    have h := diag_bound (show 0 < q by linarith) cp c1
    unfold ddiag
    linarith only [mul_lt_mul_of_pos_left h cp,
      mul_pos (mul_pos (sq_pos_of_pos cp) sp) (show 0 < 2*q-3 by linarith)]
  rw [(dg c (Ioo_subset_Icc_self hc)).deriv, sub_zero] at ec
  simp [g] at ec
  exact pos_of_mul_pos_right (show 0 < t^2*diag q t by rw [← ec]; exact mul_pos dpos ht)
    (sq_nonneg _)

end

/-! ## Exclusion of unequal nonzero coordinates -/

section

def base (x y z : ℝ) := 3+x^2+y^2+z^2-2*z
def mass (q x y z : ℝ) := side q x y z + side q (-x) y z
def pairG (q x y z t : ℝ) := G q (base x y z) t + G q (base x y (-z)) t

lemma base_gt {x y z : ℝ} (h : Regular x y z) : 2*(x+y) < base x y z := by
  have := D_pos h
  unfold base
  unfold D at this
  linarith

lemma wpp (q x y z : ℝ) : w q x y z = wt q (base x y z - 2*(x+y)) := by
  unfold w D base
  congr 1
  ring
lemma wmm (q x y z : ℝ) : w q (-x) (-y) z = wt q (base x y z + 2*(x+y)) := by
  unfold w D base
  congr 1
  ring
lemma wpm (q x y z : ℝ) : w q x (-y) z = wt q (base x y z - 2*(x-y)) := by
  unfold w D base
  congr 1
  ring
lemma wmp (q x y z : ℝ) : w q (-x) y z = wt q (base x y z + 2*(x-y)) := by
  unfold w D base
  congr 1
  ring

lemma pair_split (q x y z : ℝ) :
    F q x y z = pairG q x y z (x+y) + pairG q x y z (x-y) - x*mass q x y z := by
  unfold pairG G mass F side
  rw [wmm q x y z,wmm q x y (-z),wpm q x y z,wpm q x y (-z),wmp q x y z,wmp q x y (-z),
      wpp q x y z,wpp q x y (-z)]
  ring

lemma w12 (q x y z : ℝ) : w q x y z = w q y x z := by
  unfold w D
  rw [add_comm ((1-x)^2)]

lemma mass12 (q x y z : ℝ) : mass q x y z = mass q y x z := by
  unfold mass side
  rw [w12 q x y z,w12 q x (-y) z,w12 q x y (-z),w12 q x (-y) (-z),
    w12 q (-x) y z,w12 q (-x) (-y) z,w12 q (-x) y (-z),w12 q (-x) (-y) (-z)]
  ring

lemma pair_split2 (q x y z : ℝ) :
    F q y x z = pairG q x y z (x+y) - pairG q x y z (x-y) - y*mass q x y z := by
  rw [pair_split q y x z,mass12 q y x z]
  have eb : ∀ c, base y x c = base x y c := by intro c; unfold base; ring
  have eg : ∀ b, G q b (y-x) = -G q b (x-y) := by
    intro b
    unfold G
    rw [show b-2*(y-x)=b+2*(x-y) by ring, show b+2*(y-x)=b-2*(x-y) by ring]
    ring
  unfold pairG
  rw [eb z,eb (-z),add_comm y x,eg,eg]
  ring

lemma impossible {q x y z : ℝ} (hq : 0 < q) (hy : 0 < y) (hyx : y < x)
    (h : Eqm q x y z) : False := by
  have h' : Regular x y (-z) := by simpa only [Regular,abs_neg] using h.1
  have k := secant_inc hq (sub_pos.mpr hyx) (by linarith : x-y < x+y) (base_gt h.1)
  have l := secant_inc hq (sub_pos.mpr hyx) (by linarith : x-y < x+y) (base_gt h')
  have f := h.2.1
  have g := h.2.2.1
  rw [pair_split] at f
  rw [pair_split2] at g
  unfold pairG at f g
  linarith only [k,l,congrArg (y * ·) f,congrArg (x * ·) g]

lemma equal_coords {q x y z : ℝ} (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (h : Eqm q x y z) : x = y := by
  exact le_antisymm (le_of_not_gt (fun hh => impossible hq hy hh h))
    (le_of_not_gt (fun hh => impossible hq hx hh ((swap12 _ _ _ _).mp h)))

end

/-! ## Classification up to signed permutations -/

section

lemma face_ray (q t : ℝ) : F q t 0 0 = 4 * ray 1 q t := by
  have h : D t 0 0 = m 1 t := by unfold D m a; ring
  have h' : D (-t) 0 0 = n 1 t := by unfold D n a; ring
  unfold F side w ray
  simp only [neg_zero,h,h']
  ring

lemma edge_ray (q t : ℝ) : F q t t 0 = 2 * ray 2 q t := by
  have h : D t t 0 = m 2 t := by unfold D m a; ring
  have h' : D (-t) (-t) 0 = n 2 t := by unfold D n a; ring
  have g : D t (-t) 0 = a 2 t := by unfold D a; ring
  have g' : D (-t) t 0 = a 2 t := by unfold D a; ring
  unfold F side w ray
  simp only [neg_zero,h,h',g,g']
  ring

lemma body_ray (q t : ℝ) : F q t t t = diag q t := by
  have h : D t t t = nearD t := by unfold D nearD; ring
  have h' : D (-t) (-t) (-t) = farD t := by unfold D farD; ring
  have g : D t (-t) t = leftD t := by unfold D leftD; ring
  have g' : D (-t) t t = leftD t := by unfold D leftD; ring
  have g'' : D t t (-t) = leftD t := by unfold D leftD; ring
  have k : D t (-t) (-t) = rightD t := by unfold D rightD; ring
  have k' : D (-t) t (-t) = rightD t := by unfold D rightD; ring
  have k'' : D (-t) (-t) t = rightD t := by unfold D rightD; ring
  unfold F side w diag
  rw [h,h',g,g',g'',k,k',k'']
  ring

def Shape (u v x y z : ℝ) : Prop :=
  (x=0 ∧ y=0 ∧ z=0) ∨
  (x=u ∧ y=0 ∧ z=0) ∨ (x=0 ∧ y=u ∧ z=0) ∨ (x=0 ∧ y=0 ∧ z=u) ∨
  (x=v ∧ y=v ∧ z=0) ∨ (x=v ∧ y=0 ∧ z=v) ∨ (x=0 ∧ y=v ∧ z=v)

def Radius (k q r : ℝ) : Prop :=
  r ∈ Ioo (0:ℝ) 1 ∧ ray k q r = 0 ∧ deriv (ray k q) r < 0 ∧
    ∀ t ∈ Ioo (0:ℝ) 1, ray k q t = 0 → t = r

lemma axis_eq {q t u : ℝ} (hu : Radius 1 q u) (ht : 0 < t) (h : Eqm q t 0 0) : t = u := by
  apply hu.2.2.2 t ⟨ht,interior1 h⟩
  have e := h.2.1
  rw [face_ray] at e
  linarith

lemma plane_eq {q t s v : ℝ} (hq : 0 < q) (hv : Radius 2 q v) (ht : 0 < t) (hs : 0 < s)
    (h : Eqm q t s 0) : t = v ∧ s = v := by
  obtain rfl := equal_coords hq ht hs h
  suffices t = v from ⟨this,this⟩
  apply hv.2.2.2 t ⟨ht,interior1 h⟩
  have e := h.2.1
  rw [edge_ray] at e
  linarith

lemma shapes {q x y z u v : ℝ} (hq : 3 < 2*q) (hu : Radius 1 q u) (hv : Radius 2 q v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Eqm q x y z ↔ Shape u v x y z := by
  have qp : 0 < q := by linarith
  constructor
  · intro h
    have xy := (swap12 _ _ _ _).mp h
    have xz := (swap23 _ _ _ _).mp h
    have yz := (swap23 _ _ _ _).mp xy
    have zx := (swap12 _ _ _ _).mp xz
    rcases hx.eq_or_lt with h1|h1
    · subst x
      rcases hy.eq_or_lt with h2|h2
      · subst y
        rcases hz.eq_or_lt with h3|h3
        · exact .inl ⟨rfl,rfl,h3.symm⟩
        · exact .inr (.inr (.inr (.inl ⟨rfl,rfl,axis_eq hu h3 zx⟩)))
      · rcases hz.eq_or_lt with h3|h3
        · subst z
          exact .inr (.inr (.inl ⟨rfl,axis_eq hu h2 xy,rfl⟩))
        · obtain ⟨e,f⟩ := plane_eq qp hv h2 h3 yz
          exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl,e,f⟩)))))
    · rcases hy.eq_or_lt with h2|h2
      · subst y
        rcases hz.eq_or_lt with h3|h3
        · subst z
          exact .inr (.inl ⟨axis_eq hu h1 h,rfl,rfl⟩)
        · obtain ⟨e,f⟩ := plane_eq qp hv h1 h3 xz
          exact .inr (.inr (.inr (.inr (.inr (.inl ⟨e,rfl,f⟩)))))
      · rcases hz.eq_or_lt with h3|h3
        · subst z
          obtain ⟨e,f⟩ := plane_eq qp hv h1 h2 h
          exact .inr (.inr (.inr (.inr (.inl ⟨e,f,rfl⟩))))
        · have e := equal_coords qp h1 h2 h
          have f := equal_coords qp h1 h3 xz
          subst y
          subst z
          have g := h.2.1
          rw [body_ray] at g
          exact False.elim ((diagonal_positive hq h1 (interior1 h)).ne' g)
  · have ef : Eqm q u 0 0 := by simp [Eqm,Regular,face_ray,hu.2.1]
    have ee : Eqm q v v 0 := by simp [Eqm,Regular,edge_ray,hv.2.1]
    have ef' := (swap12 _ _ _ _).mp ef
    have ee' := (swap23 _ _ _ _).mp ee
    rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · simp [Eqm,Regular]
    · exact ef
    · exact ef'
    · exact (swap23 _ _ _ _).mp ef'
    · exact ee
    · exact ee'
    · exact (swap12 _ _ _ _).mp ee'

theorem classification {p : ℝ} (hp : 1 < p) :
    ∃ u v : ℝ, Radius 1 (p/2+1) u ∧ Radius 2 (p/2+1) v ∧
      ∀ x y z : ℝ, Stationary p x y z ↔ Shape u v |x| |y| |z| := by
  have hq : 3 < 2*(p/2+1) := by linarith
  obtain ⟨u,hu⟩ := ray_unique (k := 1) (.inl rfl) hq
  obtain ⟨v,hv⟩ := ray_unique (k := 2) (.inr rfl) hq
  refine ⟨u,v,hu,hv,fun x y z => ?_⟩
  rw [equilibrium hp,eq_abs]
  exact shapes hq hu hv (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)

end

/-! ## The cardinality of the stationary set -/

section

open scoped Classical
abbrev Point := ℝ × ℝ × ℝ
def signs (x : ℝ) : Finset ℝ := {x,-x}
def cell (x y z : ℝ) : Finset Point := signs x ×ˢ (signs y ×ˢ signs z)
def faces (u : ℝ) := cell u 0 0 ∪ cell 0 u 0 ∪ cell 0 0 u
def edges (v : ℝ) := cell v v 0 ∪ cell v 0 v ∪ cell 0 v v
def points (u v : ℝ) := cell 0 0 0 ∪ faces u ∪ edges v

lemma cell_mem (x y z u v w : ℝ) :
    (x,y,z) ∈ cell u v w ↔ |x| = |u| ∧ |y| = |v| ∧ |z| = |w| := by
  simp only [cell,Finset.mem_product,signs,Finset.mem_insert,Finset.mem_singleton,abs_eq_abs]

lemma cell_sep {x y z r s t : ℝ} (h : |x| ≠ |r| ∨ |y| ≠ |s| ∨ |z| ≠ |t|) :
    Disjoint (cell x y z) (cell r s t) := by
  rw [Finset.disjoint_left]
  rintro ⟨a,b,c⟩ h1 h2
  rw [cell_mem] at h1 h2
  rcases h with hx|hy|hz
  · exact hx (h1.1.symm.trans h2.1)
  · exact hy (h1.2.1.symm.trans h2.2.1)
  · exact hz (h1.2.2.symm.trans h2.2.2)

lemma signs_zero : (signs 0).card = 1 := by simp [signs]
lemma signs_pos {x : ℝ} (hx : 0 < x) : (signs x).card = 2 := by
  have hn : x ≠ -x := by linarith
  simp [signs,hn]

lemma cells_count {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (cell 0 0 0).card = 1 ∧ (faces u).card = 6 ∧ (edges v).card = 12 ∧
    (points u v).card = 19 := by
  have z : (cell 0 0 0).card = 1 := by simp [cell,signs_zero]
  have f : (faces u).card = 6 := by
    unfold faces
    rw [Finset.card_union_of_disjoint,Finset.card_union_of_disjoint]
    · simp [cell,signs_zero,signs_pos hu]
    all_goals try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    all_goals repeat' apply And.intro
    all_goals apply cell_sep
    all_goals simp [hu.ne',hu.ne]
  have e : (edges v).card = 12 := by
    unfold edges
    rw [Finset.card_union_of_disjoint,Finset.card_union_of_disjoint]
    · simp [cell,signs_zero,signs_pos hv]
    all_goals try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    all_goals repeat' apply And.intro
    all_goals apply cell_sep
    all_goals simp [hv.ne',hv.ne]
  refine ⟨z,f,e,?_⟩
  unfold points
  rw [Finset.card_union_of_disjoint,Finset.card_union_of_disjoint,z,f,e]
  all_goals simp only [faces,edges,Finset.disjoint_union_left,Finset.disjoint_union_right]
  all_goals repeat' apply And.intro
  all_goals apply cell_sep
  all_goals simp [abs_of_pos hu,abs_of_pos hv,hu.ne',hu.ne,hv.ne',hv.ne]

def criticalSet (p : ℝ) : Set Point := {x | Stationary p x.1 x.2.1 x.2.2}

theorem count {p : ℝ} (hp : 1 < p) :
    (criticalSet p).ncard = 19 ∧
    ∃ u v : ℝ, Radius 1 (p/2+1) u ∧ Radius 2 (p/2+1) v ∧
    criticalSet p = (points u v : Set Point) ∧
    (cell 0 0 0).card = 1 ∧ (faces u).card = 6 ∧ (edges v).card = 12 := by
  obtain ⟨u,v,hu,hv,h⟩ := classification hp
  have eq : criticalSet p = (points u v : Set Point) := by
    ext ⟨x,y,z⟩
    change Stationary p x y z ↔ (x,y,z) ∈ points u v
    rw [h]
    simp only [Shape,points,faces,edges,Finset.mem_union,cell_mem,abs_zero,
      abs_of_pos hu.1.1,abs_of_pos hv.1.1,or_assoc]
  obtain ⟨z,f,e,t⟩ := cells_count hu.1.1 hv.1.1
  exact ⟨by rw [eq]; simpa using t,u,v,hu,hv,eq,z,f,e⟩

end

/-! ## First variations of the normalized gradient -/

section

variable {X Y Z : ℝ → ℝ}

lemma diffW (q : ℝ) (h : Regular (X 0) (Y 0) (Z 0))
    (dx : DifferentiableAt ℝ X 0) (dy : DifferentiableAt ℝ Y 0)
    (dz : DifferentiableAt ℝ Z 0) :
    DifferentiableAt ℝ (fun s => w q (X s) (Y s) (Z s)) 0 := by
  have d : DifferentiableAt ℝ (fun s => D (X s) (Y s) (Z s)) 0 := by
    unfold D
    fun_prop
  exact (wt_deriv q d.hasDerivAt (D_pos h)).differentiableAt

lemma diffSide (q : ℝ) (h : Regular (X 0) (Y 0) (Z 0))
    (dx : DifferentiableAt ℝ X 0) (dy : DifferentiableAt ℝ Y 0)
    (dz : DifferentiableAt ℝ Z 0) :
    DifferentiableAt ℝ (fun s => side q (X s) (Y s) (Z s)) 0 := by
  refine (((diffW q h dx dy dz).add (diffW q ?_ dx dy.neg dz)).add
    (diffW q ?_ dx dy dz.neg)).add (diffW q ?_ dx dy.neg dz.neg)
  all_goals simpa only [Pi.neg_apply,Regular,abs_neg] using h

lemma diffMass (q : ℝ) (h : Regular (X 0) (Y 0) (Z 0))
    (dx : DifferentiableAt ℝ X 0) (dy : DifferentiableAt ℝ Y 0)
    (dz : DifferentiableAt ℝ Z 0) :
    DifferentiableAt ℝ (fun s => mass q (X s) (Y s) (Z s)) 0 := by
  refine (diffSide q h dx dy dz).add (diffSide q ?_ dx.neg dy dz)
  simpa only [Pi.neg_apply,Regular,abs_neg] using h

lemma diffF (q : ℝ) (h : Regular (X 0) (Y 0) (Z 0))
    (dx : DifferentiableAt ℝ X 0) (dy : DifferentiableAt ℝ Y 0)
    (dz : DifferentiableAt ℝ Z 0) :
    DifferentiableAt ℝ (fun s => F q (X s) (Y s) (Z s)) 0 := by
  have a := diffSide q h dx dy dz
  have b := diffSide q (show Regular ((-X) 0) (Y 0) (Z 0) by
    simpa only [Pi.neg_apply,Regular,abs_neg] using h) dx.neg dy dz
  exact (((differentiableAt_const (1:ℝ)).sub dx).mul a).sub
    (((differentiableAt_const (1:ℝ)).add dx).mul b)

lemma even_diff {f : ℝ → ℝ} (hd : DifferentiableAt ℝ f 0) (he : ∀ s, f (-s) = f s) :
    HasDerivAt f 0 0 := by
  have h' : HasDerivAt f (deriv f 0) (- (0:ℝ)) := by simpa using hd.hasDerivAt
  have h : HasDerivAt f (deriv f 0 * (-1)) 0 := by
    have g := h'.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
    simpa only [Function.comp_def,he] using g
  have e := hd.hasDerivAt.unique h
  convert hd.hasDerivAt using 1
  linarith

lemma along_zero (q t z : ℝ) : HasDerivAt (fun s => F q t s z) 0 0 := by
  apply even_diff _ (fun s => fneg2 q t s z)
  exact diffF q (X := fun _ => t) (Y := fun s => s) (Z := fun _ => z)
    (by simp [Regular]) (by fun_prop) (by fun_prop) (by fun_prop)

lemma dGcurve {B T : ℝ → ℝ} {d : ℝ} (q : ℝ)
    (hB : HasDerivAt B 0 0) (hT : HasDerivAt T d 0)
    (hp : 0 < B 0 - 2*T 0) (hm : 0 < B 0 + 2*T 0) :
    HasDerivAt (fun s => G q (B s) (T s)) (d * J q (B 0) (T 0)) 0 := by
  convert (wt_deriv q (hB.sub (hT.const_mul 2)) hp).sub
    (wt_deriv q (hB.add (hT.const_mul 2)) hm) using 1
  unfold J
  rw [wt_next _ hp,wt_next _ hm]
  ring

def pairJ (q x y z t : ℝ) := J q (base x y z) t + J q (base x y (-z)) t

lemma dPairCurve {T : ℝ → ℝ} {d z : ℝ} (q : ℝ)
    (hb : ∀ c, HasDerivAt (fun s => base (X s) (Y s) c) 0 0)
    (hT : HasDerivAt T d 0) (ht : 0 ≤ T 0)
    (hp : 2*T 0 < base (X 0) (Y 0) z) (hm : 2*T 0 < base (X 0) (Y 0) (-z)) :
    HasDerivAt (fun s => pairG q (X s) (Y s) z (T s))
      (d * pairJ q (X 0) (Y 0) z (T 0)) 0 := by
  unfold pairJ
  rw [mul_add]
  exact (dGcurve q (hb z) hT (sub_pos.mpr hp) (by linarith)).add
    (dGcurve q (hb (-z)) hT (sub_pos.mpr hm) (by linarith))


def transverse (q t z : ℝ) := 2*pairJ q t 0 z t - mass q t 0 z

lemma transverse_diff {t : ℝ} (q z : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => F q s t z) (transverse q t z) 0 := by
  have b : ∀ c, HasDerivAt (fun s => base t s c) 0 0 := by
    intro c
    unfold base
    convert ((((hasDerivAt_id' (0:ℝ)).pow 2).const_add (3+t^2)).add_const (c^2)).sub_const (2*c)
      using 1
    norm_num
  have g : ∀ c, 2*t < base t 0 c := by
    intro c
    simpa only [add_zero] using base_gt (show Regular t 0 c by simp [Regular])
  have i := hasDerivAt_id' (0:ℝ)
  have m := diffMass q (X := fun _ => t) (Y := fun s => s) (Z := fun _ => z)
    (by simp [Regular]) (by fun_prop) (by fun_prop) (by fun_prop)
  have gp := dPairCurve (X := fun _ => t) (Y := fun s => s) (z := z) q b (i.const_add t)
    (by simpa using ht) (by simpa using g z) (by simpa using g (-z))
  have gm := dPairCurve (X := fun _ => t) (Y := fun s => s) (z := z) q b (i.const_sub t)
    (by simpa using ht) (by simpa using g z) (by simpa using g (-z))
  convert (gp.sub gm).sub (i.mul m.hasDerivAt) using 1
  · exact funext (fun s => pair_split2 q t s z)
  · simp only [add_zero,sub_zero,transverse]
    ring

lemma transverse_pos {q t z : ℝ} (hq : 0 < q) (ht : 0 < t) (hf : F q t 0 z = 0) :
    0 < transverse q t z := by
  have g : ∀ c, 2*t < base t 0 c := by
    intro c
    simpa only [add_zero] using base_gt (show Regular t 0 c by simp [Regular])
  have p := (secant hq ht (g z)).2
  have m := (secant hq ht (g (-z))).2
  rw [pair_split,add_zero,sub_zero] at hf
  unfold pairG at hf
  unfold transverse pairJ
  apply pos_of_mul_pos_right _ ht.le
  linarith only [hf,p,m]


def splitting (q t : ℝ) := 2*pairJ q t t 0 0 - mass q t t 0

lemma splitting_diff (q : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => F q (t+s) (t-s) 0) (splitting q t) 0 := by
  have i := hasDerivAt_id' (0:ℝ)
  have ip := i.const_add t
  have im := i.const_sub t
  have b : ∀ c, HasDerivAt (fun s => base (t+s) (t-s) c) 0 0 := by
    intro c
    convert (((((ip.pow 2).const_add 3).add (im.pow 2)).add_const (c^2)).sub_const (2*c))
      using 1
    ring
  have g : 2*(t+t) < base t t 0 := base_gt (by simp [Regular])
  have g' : 0 < base t t 0 := by unfold base; nlinarith [sq_nonneg t]
  have dm := diffMass q (X := fun s => t+s) (Y := fun s => t-s) (Z := fun _ => 0)
    (by simp [Regular]) (by fun_prop) (by fun_prop) (by fun_prop)
  have de := even_diff dm (fun s => by
    simp only [← sub_eq_add_neg,sub_neg_eq_add]
    exact mass12 q (t-s) (t+s) 0)
  have gs := dPairCurve (X := fun s => t+s) (Y := fun s => t-s) (z := 0) q b (ip.add im)
    (by linarith) (by simpa using g) (by simpa using g)
  have gd := dPairCurve (X := fun s => t+s) (Y := fun s => t-s) (z := 0) q b (ip.sub im)
    (by simp) (by simpa using g') (by simpa using g')
  convert (gs.add gd).sub (ip.mul de) using 1
  · exact funext (fun s => pair_split q (t+s) (t-s) 0)
  · simp only [add_zero,sub_zero,sub_self,splitting]
    ring

lemma splitting_neg {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (hf : F q t t 0 = 0) :
    splitting q t < 0 := by
  have g : 2*(t+t) < base t t 0 := base_gt (by simp [Regular])
  have hs := (secant hq (add_pos ht ht) g).1
  rw [pair_split,sub_self] at hf
  have h0 : ∀ b, G q b 0 = 0 := by intro b; simp [G]
  simp only [pairG,neg_zero,h0,add_zero] at hf
  simp only [splitting,pairJ,neg_zero]
  apply neg_of_mul_neg_right _ ht.le
  linarith only [hf,hs]

lemma origin_pos {q : ℝ} (hq : 3 < 2*q) : 0 < transverse q 0 0 := by
  have h := wt_pos q (show (0:ℝ) < 3 by norm_num)
  unfold transverse pairJ J mass side w D base
  norm_num
  rw [wt_next q (by norm_num : (0:ℝ) < 3)]
  linarith only [mul_pos (show 0 < 2*q-3 by linarith) h]

end

/-! ## Three orthogonal eigendirections at each representative -/

section

-- The field is the gradient divided by the positive scalar p.
def Eigen (q x y z i j k l : ℝ) :=
  HasDerivAt (fun s => F q (x+s*i) (y+s*j) (z+s*k)) (l*i) 0 ∧
  HasDerivAt (fun s => F q (y+s*j) (x+s*i) (z+s*k)) (l*j) 0 ∧
  HasDerivAt (fun s => F q (z+s*k) (x+s*i) (y+s*j)) (l*k) 0

def CenterStable (q : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ Eigen q 0 0 0 1 0 0 c ∧ Eigen q 0 0 0 0 1 0 c ∧
    Eigen q 0 0 0 0 0 1 c
def FaceSaddle (q t : ℝ) :=
  ∃ r b : ℝ, r < 0 ∧ 0 < b ∧ Eigen q t 0 0 1 0 0 r ∧ Eigen q t 0 0 0 1 0 b ∧
    Eigen q t 0 0 0 0 1 b
def EdgeSaddle (q t : ℝ) :=
  ∃ r d b : ℝ, r < 0 ∧ d < 0 ∧ 0 < b ∧ Eigen q t t 0 1 1 0 r ∧
    Eigen q t t 0 1 (-1) 0 d ∧ Eigen q t t 0 0 0 1 b

lemma center_morse {q : ℝ} (hq : 3 < 2*q) : CenterStable q := by
  have h := transverse_diff q 0 (le_refl (0:ℝ))
  have c := hasDerivAt_const (0:ℝ) (0:ℝ)
  refine ⟨_,origin_pos hq,?_⟩
  simp only [Eigen,mul_zero,mul_one,add_zero,zero_add,fzero]
  exact ⟨⟨h,c,c⟩,⟨c,h,c⟩,⟨c,c,h⟩⟩

lemma shift_ray {k q t : ℝ} (hk : k=1 ∨ k=2) (hq : 3 < 2*q) (ht : Radius k q t) :
    HasDerivAt (fun s => ray k q (t+s)) (deriv (ray k q) t) 0 := by
  have hd := (ray_derivs hk hq (Ioo_subset_Icc_self ht.1)).1.differentiableAt.hasDerivAt
  have hd' : HasDerivAt (ray k q) (deriv (ray k q) t) (t+0) := by simpa using hd
  simpa only [Function.comp_def,mul_one] using
    hd'.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add t)

lemma along_zero3 (q t z : ℝ) : HasDerivAt (fun s => F q t z s) 0 0 := by
  rw [show (fun s => F q t z s) = (fun s => F q t s z) from funext (fun s => fyz _ _ _ _)]
  exact along_zero q t z

lemma face_morse {q t : ℝ} (hq : 3 < 2*q) (ht : Radius 1 q t) : FaceSaddle q t := by
  have hr : HasDerivAt (fun s => F q (t+s) 0 0) (4*deriv (ray 1 q) t) 0 := by
    simp only [face_ray]
    exact (shift_ray (.inl rfl) hq ht).const_mul 4
  have hp := transverse_pos (show 0 < q by linarith) ht.1.1
    (show F q t 0 0 = 0 by rw [face_ray,ht.2.1,mul_zero])
  have h := transverse_diff q 0 ht.1.1.le
  have c := hasDerivAt_const (0:ℝ) (0:ℝ)
  refine ⟨_,_,mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<4) ht.2.2.1,hp,?_⟩
  simp only [Eigen,mul_zero,mul_one,add_zero,zero_add,fzero]
  exact ⟨⟨hr,c,c⟩,⟨along_zero q t 0,h,c⟩,⟨along_zero3 q t 0,c,h⟩⟩

lemma edge_morse {q t : ℝ} (hq : 3 < 2*q) (ht : Radius 2 q t) : EdgeSaddle q t := by
  have hr : HasDerivAt (fun s => F q (t+s) (t+s) 0) (2*deriv (ray 2 q) t) 0 := by
    simp only [edge_ray]
    exact (shift_ray (.inr rfl) hq ht).const_mul 2
  have hf : F q t t 0 = 0 := by rw [edge_ray,ht.2.1,mul_zero]
  have hq' : 0 < q := by linarith
  have hp := transverse_pos hq' ht.1.1 (show F q t 0 t = 0 by rw [fyz]; exact hf)
  have hd := splitting_neg hq' ht.1.1 hf
  have h := transverse_diff q t ht.1.1.le
  have c := hasDerivAt_const (0:ℝ) (0:ℝ)
  have d := splitting_diff q ht.1.1
  have d' : HasDerivAt (fun s => F q (t-s) (t+s) 0) (-splitting q t) 0 := by
    have e : HasDerivAt (fun s => F q (t+s) (t-s) 0) (splitting q t) (-(0:ℝ)) :=
      by simpa using d
    simpa only [Function.comp_def,← sub_eq_add_neg,sub_neg_eq_add,mul_neg_one] using
      e.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  refine ⟨_,_,_,mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<2) ht.2.2.1,hd,hp,?_⟩
  simp only [Eigen,mul_zero,mul_one,mul_neg_one,← sub_eq_add_neg,add_zero,zero_add,fzero]
  exact ⟨⟨hr,hr,c⟩,⟨d,d',c⟩,⟨along_zero3 q t t,along_zero3 q t t,h⟩⟩

theorem morse {p : ℝ} (hp : 1 < p) :
    ∃ u v : ℝ, Radius 1 (p/2+1) u ∧ Radius 2 (p/2+1) v ∧
    (∀ x y z, Stationary p x y z ↔ Shape u v |x| |y| |z|) ∧
    CenterStable (p/2+1) ∧ FaceSaddle (p/2+1) u ∧ EdgeSaddle (p/2+1) v := by
  obtain ⟨u,v,hu,hv,h⟩ := classification hp
  have hq : 3 < 2*(p/2+1) := by linarith
  exact ⟨u,v,hu,hv,h,center_morse hq,face_morse hq hu,edge_morse hq hv⟩

end

/-! ## Algebraic coordinates for the inverse-square potential -/

section

def facePolynomial (X : ℝ) := 3 - 6*X - X^2
def edgePolynomial (X : ℝ) := 27+72*X-104*X^2-32*X^3-16*X^4

lemma wt_two (x : ℝ) (hx : 0 ≤ x) : wt 2 x = 1/x^2 := by
  unfold wt
  rw [Real.rpow_neg hx,Real.rpow_two,one_div]

lemma face_poly {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ray 1 2 t = 0 ↔ facePolynomial (t^2) = 0 := by
  obtain ⟨ap,mp,np,_,_⟩ := factors (k := 1) (.inl rfl)
    (q := 2) (by norm_num) (Ioo_subset_Icc_self ht)
  have e : ray 1 2 t = 2*t*facePolynomial (t^2)/(m 1 t ^ 2*n 1 t ^ 2) := by
    unfold ray facePolynomial
    rw [wt_two _ mp.le,wt_two _ np.le]
    field_simp
    unfold m n a
    ring
  rw [e,div_eq_zero_iff]
  simp [mp.ne',np.ne',ht.1.ne']

lemma edge_poly {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ray 2 2 t = 0 ↔ edgePolynomial (t^2) = 0 := by
  obtain ⟨ap,mp,np,_,_⟩ := factors (k := 2) (.inr rfl)
    (q := 2) (by norm_num) (Ioo_subset_Icc_self ht)
  have e : ray 2 2 t = 4*t*edgePolynomial (t^2)/(a 2 t ^ 2*m 2 t ^ 2*n 2 t ^ 2) := by
    unfold ray edgePolynomial
    rw [wt_two _ mp.le,wt_two _ np.le,wt_two _ ap.le]
    field_simp
    unfold m n a
    ring
  rw [e,div_eq_zero_iff]
  simp [mp.ne',np.ne',ap.ne',ht.1.ne']

theorem inverseSquare :
    ∃ u v : ℝ, u = Real.sqrt (2*Real.sqrt 3 - 3) ∧
      v ∈ Ioo (0:ℝ) 1 ∧ edgePolynomial (v^2) = 0 ∧
      (∀ X ∈ Ioo (0:ℝ) 1, edgePolynomial X = 0 → X = v^2) ∧
      (∀ x y z, Stationary 2 x y z ↔ Shape u v |x| |y| |z|) ∧
      CenterStable 2 ∧ FaceSaddle 2 u ∧ EdgeSaddle 2 v := by
  have h := morse (p := 2) (by norm_num)
  rw [show (2:ℝ)/2+1=2 by norm_num] at h
  obtain ⟨u,v,hu,hv,c,cs,fs,es⟩ := h
  refine ⟨u,v,?_,hv.1,(edge_poly hv.1).mp hv.2.1,?_,c,cs,fs,es⟩
  · have e := (face_poly hu.1).mp hu.2.1
    unfold facePolynomial at e
    have e' : u^2+3 = 2*Real.sqrt 3 := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      linarith only [e,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    rw [← e',add_sub_cancel_right,Real.sqrt_sq hu.1.1.le]
  · intro X hX e
    have rt := Real.sqrt_pos.mpr hX.1
    have sq := Real.sq_sqrt hX.1.le
    have hh : Real.sqrt X ∈ Ioo (0:ℝ) 1 := ⟨rt,by nlinarith [hX.2]⟩
    have he := hv.2.2.2 _ hh ((edge_poly hh).mpr (by rwa [sq]))
    rw [← he,sq]

end

end
end Cube

#print axioms Cube.partialV
#print axioms Cube.classification
#print axioms Cube.count
#print axioms Cube.morse
#print axioms Cube.inverseSquare

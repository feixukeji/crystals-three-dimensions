import Ground.Mono

namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

lemma ic_down {x y : ℕ} (xy : x ≤ y) (hy : y ≤ 18000) : ic y ≤ ic x := by
  induction y,xy using Nat.le_induction with
  | base => exact le_rfl
  | succ y h ih =>
    have g := checkDown y (by omega)
    have t : ic (y+1) ≤ ic y := by
      simp only [decreasing,Bool.or_eq_true,decide_eq_true_eq] at g
      exact g.resolve_left (by omega)
    exact t.trans (ih (by omega))

lemma is_nonneg {x : ℕ} (h : x ≤ 18000) : 0 ≤ is x := by
  have u : 0 ≤ ic 9000 := by decide +kernel
  unfold is; split <;> exact u.trans (ic_down (by omega) (by decide))

def loNum (a b : Box) (t : ℕ) :=
  let d := min 18000 (t + (half a+half b))
  min (min (entry a.x b.x d) (entry a.x (b.x+b.w) d))
    (min (entry (a.x+a.w) b.x d) (entry (a.x+a.w) (b.x+b.w) d)) - error a b

def hiNum (a b : Box) (t : ℕ) :=
  let d := t - (half a+half b)
  max (max (entry a.x b.x d) (entry a.x (b.x+b.w) d))
    (max (entry (a.x+a.w) b.x d) (entry (a.x+a.w) (b.x+b.w) d)) + error a b

lemma entry_down {i j x y : ℕ} (hi : i ≤ 18000) (hj : j ≤ 18000)
    (xy : x ≤ y) (hy : y ≤ 18000) : entry i j y ≤ entry i j x :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (ic_down xy hy)
    (mul_nonneg (is_nonneg hi) (is_nonneg hj)))

lemma lo_down {a b : Box} (ha : a.x+a.w ≤ 18000) (hb : b.x+b.w ≤ 18000)
    {x y : ℕ} (xy : x ≤ y) : loNum a b y ≤ loNum a b x := by
  apply sub_le_sub _ le_rfl
  apply min_le_min <;> apply min_le_min <;> apply entry_down <;> omega

lemma hi_down {a b : Box} (ha : a.x+a.w ≤ 18000) (hb : b.x+b.w ≤ 18000)
    {x y : ℕ} (xy : x ≤ y) (hy : y ≤ 18000) : hiNum a b y ≤ hiNum a b x := by
  apply add_le_add _ le_rfl
  apply max_le_max <;> apply max_le_max <;> apply entry_down <;> omega

-- Cutoffs are angular separations in hundredths of a degree.
structure Cut where
  start : ℕ
  stop : ℕ
  far : ℕ

def checkCut (a b : Box) (c : Cut) : Bool :=
  (c.start == 0 || decide (500000000000000000000000 < loNum a b (c.start-1))) &&
  (decide (18000 < c.stop) || decide (hiNum a b c.stop < 500000000000000000000000)) &&
  (c.far == 0 || decide (206200000000000000000000 < loNum a b (c.far-1)))

def alike (a b : Box) := a.x = b.x ∧ a.w = b.w ∧ a.h = b.h
lemma cut_sound {a b u v : Box} {c : Cut}
    (ha : u.x+u.w ≤ 18000) (hb : v.x+v.w ≤ 18000) (ua : alike u a) (vb : alike v b)
    (ok : checkCut u v c) :
    (short a b → c.start ≤ arc a b ∧ arc a b < c.stop) ∧
    (long a b → c.far ≤ arc a b) := by
  have eq : lower a b = loNum u v (arc a b) ∧ upper a b = hiNum u v (arc a b) := by
    obtain ⟨e,f,g⟩ := ua
    obtain ⟨r,s,t⟩ := vb
    simp only [lower,minimum,du,upper,maximum,dl,error,loNum,hiNum,half,e,f,g,r,s,t]
    constructor <;> trivial
  simp only [checkCut,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  unfold short long
  rw [eq.1,eq.2]
  have h := arc_le a b
  constructor
  · rintro ⟨l,r⟩
    constructor <;> by_contra! hr
    · have m := lo_down ha hb (show arc a b ≤ c.start - 1 by omega)
      omega
    · have m := hi_down ha hb (show c.stop ≤ arc a b by omega) h
      omega
  · intro l
    by_contra! hr
    have m := lo_down ha hb (show arc a b ≤ c.far-1 by omega)
    omega
end Ground.Star

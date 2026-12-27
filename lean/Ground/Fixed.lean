import Ground.Interpolate
noncomputable section
open Real
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1600000

def ic (i : ℕ) : ℤ := if i ≤ 9000 then approx (1000*i)
  else -approx (1000 * (18000 - (i:ℤ)))
def is (i : ℕ) := if i ≤ 9000 then ic (9000-i) else ic (i-9000)
def scale (n : ℤ) := (n:ℝ)/100000000

lemma ic_ok {i : ℕ} (h : i ≤ 18000) :
    |C i - scale (ic i)| ≤ 0.00000002 := by
  unfold scale ic
  split
  · next e =>
      have t := approx_bound (1000*i) (by omega) (by omega)
      rw [show (↑(1000*(i:ℤ)):ℝ)/1000 = i by push_cast; ring] at t
      exact t
  · next e =>
      have t := approx_bound (1000*(18000-(i:ℤ))) (by omega) (by omega)
      rw [show (↑(1000*(18000-(i:ℤ))):ℝ)/1000 = 18000-i by push_cast; ring,
        C,rad_sub,rad_half,cos_pi_sub] at t
      push_cast
      rw [abs_le] at t ⊢
      unfold C
      constructor <;> linarith

lemma is_ok {i : ℕ} (h : i ≤ 18000) :
    |S i - scale (is i)| ≤ 0.00000002 := by
  rw [S,← cos_pi_div_two_sub,← show rad 9000 = π/2 by unfold rad; ring,← rad_sub,← C,is]
  split
  · next e =>
      simpa only [Nat.cast_sub e,Nat.cast_ofNat] using ic_ok (i := 9000-i) (by omega)
  · next e =>
      rw [show (9000:ℝ)-i = -((i:ℝ)-9000) by ring,c_neg]
      simpa only [Nat.cast_sub (show 9000 ≤ i by omega),Nat.cast_ofNat] using
        ic_ok (i := i-9000) (by omega)

lemma times {x y a b e : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (ea : |x-a| ≤ e) (eb : |y-b| ≤ 0.00000002) :
    |x*y-a*b| ≤ 0.00000002+1.00000002*e := by
  have hb : |b| ≤ 1.00000002 := by
    rw [abs_le] at hy eb ⊢
    constructor <;> linarith
  rw [show x*y-a*b = x*(y-b)+b*(x-a) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul hx eb (abs_nonneg _) (by norm_num),
    mul_le_mul hb ea (abs_nonneg _) (by norm_num)]

def entry (i j d : ℕ) : ℤ :=
  ic i * ic j * 100000000 + is i * is j * ic d

def value (n : ℤ) := (n:ℝ)/1000000000000000000000000

lemma entry_ok {i j d : ℕ} (hi : i ≤ 18000) (hj : j ≤ 18000) (hd : d ≤ 18000) :
    |sph i j d - value (entry i j d)| ≤ 0.0000002 := by
  have h := times (abs_cos_le_one _) (abs_cos_le_one _) (ic_ok hi) (ic_ok hj)
  have b := times (abs_sin_le_one _) (abs_sin_le_one _) (is_ok hi) (is_ok hj)
  have hh : |S i*S j| ≤ 1 := by
    rw [abs_mul]
    simpa [S] using mul_le_mul (abs_sin_le_one (rad i)) (abs_sin_le_one (rad j))
      (abs_nonneg _) (by norm_num)
  have t := times hh (abs_cos_le_one _) b (ic_ok hd)
  rw [abs_le] at h t ⊢
  unfold sph value entry
  push_cast
  unfold scale at h t
  unfold C S at *
  constructor <;> linarith

def mid (a : Box) := a.y + a.h/2
def half (a : Box) := (a.h+1)/2
def arc (a b : Box) : ℕ :=
  let k := ((mid a:ℤ) - mid b).natAbs
  min k (36000-k)
def dl (a b : Box) := arc a b - (half a + half b)
def du (a b : Box) := min 18000 (arc a b + (half a+half b))
def circ (x : ℝ) := min |x| (36000 - |x|)

lemma arc_le (a b : Box) : arc a b ≤ 18000 := by
  unfold arc; dsimp; omega

lemma circ_arc {a b : Box} (ha : mid a ≤ 36000) (hb : mid b ≤ 36000) :
    (arc a b:ℝ) = circ ((mid a:ℝ)-mid b) := by
  let k := ((mid a:ℤ) - mid b).natAbs
  have e : (k:ℝ) = |(mid a:ℝ)-mid b| := by
    unfold k; norm_cast; rw [← Int.cast_natCast, Int.natCast_natAbs]
  change ((min k (36000-k):ℕ):ℝ) = _
  rw [Nat.cast_min,Nat.cast_sub (show k ≤ 36000 by unfold k; omega),Nat.cast_ofNat,e]
  rfl

lemma near_mid {a : Box} {x y : ℝ} (h : Inside a x y) :
    (mid a:ℝ) - half a ≤ y ∧ y ≤ (mid a:ℝ) + half a := by
  have l : mid a ≤ a.y + half a := by unfold mid half; omega
  have r : a.y+a.h ≤ mid a + half a := by unfold mid half; omega
  have l' : (mid a:ℝ) ≤ a.y + (half a:ℝ) := by exact_mod_cast l
  have r' : (a.y:ℝ)+a.h ≤ mid a + (half a:ℝ) := by exact_mod_cast r
  unfold Inside at h
  constructor <;> linarith

lemma circ_bounds {a b : Box} {x y z w : ℝ} (ha : mid a ≤ 36000) (hb : mid b ≤ 36000)
    (u : Inside a x y) (v : Inside b z w) (ly : 0 ≤ y) (lw : 0 ≤ w)
    (uy : y ≤ 36000) (uw : w ≤ 36000) :
    (dl a b:ℝ) ≤ circ (y-w) ∧ circ (y-w) ≤ (du a b:ℝ) := by
  have l := near_mid u
  have r := near_mid v
  have h : |circ (y-w) - (arc a b:ℝ)| ≤ (half a:ℝ) + half b := by
    rw [circ_arc ha hb,abs_le]
    have g := abs_abs_sub_abs_le_abs_sub (y-w) ((mid a:ℝ)-mid b)
    have g' : abs (|y-w| - |(mid a:ℝ)-mid b|) ≤ (half a:ℝ) + half b :=
      g.trans (abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [abs_le] at g'
    unfold circ
    simp only [min_def]; split_ifs <;> constructor <;> linarith
  rw [abs_le] at h
  constructor
  · by_cases ht : half a + half b ≤ arc a b
    · rw [dl,Nat.cast_sub ht,Nat.cast_add]; linarith
    · rw [dl,Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,circ,le_min_iff]
      exact ⟨abs_nonneg _,sub_nonneg.mpr (abs_le.mpr ⟨by linarith,by linarith⟩)⟩
  · rw [du,Nat.cast_min,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,le_min_iff]
    refine ⟨?_,by linarith⟩
    unfold circ
    rw [min_le_iff]
    by_cases hj : |y-w| ≤ 18000
    · exact Or.inl hj
    · exact Or.inr (by linarith)

def valid (a : Box) : Prop := a.x+a.w ≤ 18000 ∧ mid a ≤ 36000
def minimum (a b : Box) : ℤ :=
  let d := du a b
  min (min (entry a.x b.x d) (entry a.x (b.x+b.w) d))
    (min (entry (a.x+a.w) b.x d) (entry (a.x+a.w) (b.x+b.w) d))
def maximum (a b : Box) : ℤ :=
  let d := dl a b
  max (max (entry a.x b.x d) (entry a.x (b.x+b.w) d))
    (max (entry (a.x+a.w) b.x d) (entry (a.x+a.w) (b.x+b.w) d))
def error (a b : Box) : ℤ :=
  200000000000000000+40000000000000000*((a.w:ℤ)^2+(b.w:ℤ)^2)
def lower (a b : Box) := minimum a b - error a b
def upper (a b : Box) := maximum a b + error a b

lemma corner_lo {a b : Box} {i j : ℝ}
    (ha : valid a) (hb : valid b)
    (hi : i=a.x ∨ i=(a.x:ℝ)+a.w) (hj : j=b.x ∨ j=(b.x:ℝ)+b.w) :
    value (minimum a b)-0.0000002 ≤ sph i j (du a b) := by
  have aux {k m : ℕ} (x : k ≤ a.x+a.w) (y : m ≤ b.x+b.w)
      (f : minimum a b ≤ entry k m (du a b)) :
      value (minimum a b) - 0.0000002 ≤ sph k m (du a b) := by
    have g := (abs_le.mp (entry_ok (x.trans ha.1) (y.trans hb.1)
      (show du a b ≤ 18000 from min_le_left _ _))).1
    have e : ((minimum a b):ℝ) ≤ entry k m (du a b) := by exact_mod_cast f
    unfold value at *
    linarith
  rw [← Nat.cast_add] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    apply aux (by omega) (by omega) <;> simp [minimum,min_le_iff]

lemma corner_hi {a b : Box} {i j : ℝ}
    (ha : valid a) (hb : valid b)
    (hi : i=a.x ∨ i=(a.x:ℝ)+a.w) (hj : j=b.x ∨ j=(b.x:ℝ)+b.w) :
    sph i j (dl a b) ≤ value (maximum a b)+0.0000002 := by
  have aux {k m : ℕ} (x : k ≤ a.x+a.w) (y : m ≤ b.x+b.w)
      (f : entry k m (dl a b) ≤ maximum a b) :
      sph k m (dl a b) ≤ value (maximum a b) + 0.0000002 := by
    have g := (abs_le.mp (entry_ok (x.trans ha.1) (y.trans hb.1)
      (show dl a b ≤ 18000 from (Nat.sub_le _ _).trans (arc_le a b)))).2
    have e : (entry k m (dl a b):ℝ) ≤ maximum a b := by exact_mod_cast f
    unfold value at *
    linarith
  rw [← Nat.cast_add] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    apply aux (by omega) (by omega) <;> simp [maximum,le_max_iff]

lemma cosine_arc {x : ℝ} : C (circ x) = C x := by
  have t : C |x| = C x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,c_neg]
  unfold circ; rw [min_def]; split
  · exact t
  · rw [c_turn,t]

lemma enclose {a b : Box} {x y z w : ℝ} (ha : valid a) (hb : valid b)
    (u : Inside a x y) (v : Inside b z w) (ly : 0 ≤ y) (lw : 0 ≤ w)
    (uy : y ≤ 36000) (uw : w ≤ 36000) :
    value (lower a b) ≤ sph x z (y-w) ∧ sph x z (y-w) ≤ value (upper a b) := by
  have hl := (sph_bound (L := value (minimum a b)-0.0000002) (U := 1)
    (d := du a b) u.1 u.2.1 v.1 v.2.1
    (fun i hi j hj => ⟨corner_lo ha hb hi hj,(sph_range _ _ _).2⟩)).1
  have hr := (sph_bound (L := -1) (U := value (maximum a b)+0.0000002)
    (d := dl a b) u.1 u.2.1 v.1 v.2.1
    (fun i hi j hj => ⟨(sph_range _ _ _).1,corner_hi ha hb hi hj⟩)).2
  have f {q : Box} {x y} (hq : valid q) (o : Inside q x y) : 0 ≤ S x :=
    spos ((Nat.cast_nonneg _).trans o.1) (o.2.1.trans (by exact_mod_cast hq.1))
  have pos := mul_nonneg (f ha u) (f hb v)
  obtain ⟨m,n⟩ := circ_bounds ha.2 hb.2 u v ly lw uy uw
  have mx : (du a b:ℝ) ≤ 18000 := by exact_mod_cast (show du a b ≤ 18000 from min_le_left _ _)
  have mn : (0:ℝ) ≤ dl a b := Nat.cast_nonneg _
  have g {r s : ℝ} (a : 0 ≤ r) (b : s ≤ 18000) (c : r ≤ s) :
      sph x z s ≤ sph x z r := by
    have t : C s ≤ C r := cos_le_cos_of_nonneg_of_le_pi (by simpa using rad_le.mpr a)
      (by simpa using rad_le.mpr b) (rad_le.mpr c)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left t pos)
  rw [show sph x z (y-w) = sph x z (circ (y-w)) by rw [sph,sph,cosine_arc]]
  refine ⟨le_trans ?_ (g (mn.trans m) mx n),le_trans (g mn (n.trans mx) m) ?_⟩
  · unfold lower value error
    push_cast
    unfold fee value at hl
    linarith
  · unfold upper value error
    push_cast
    unfold fee value at hr
    linarith
end Ground.Star

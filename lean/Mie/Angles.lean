import Mie.Pole
import Ground.Sectors

/-! Adapted cyclic ordering argument from Ground.Degree and Ground.Sectors.
The angular uncertainty still fits the original integer windows. -/
noncomputable section
open scoped RealInnerProductSpace Classical
open Ground (E)
open Ground.Star Finset
namespace Mie.Star
set_option maxHeartbeats 1500000
variable {V : Finset E} {p : E} {x y : E → ℝ}

lemma sector_ok {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 18000)
    (h : 0.333322 ≤ C t ∧ C t ≤ 0.333346 ∨ C t ≤ -0.0583) : SectorOK t := by
  rcases h with h|h
  · left
    constructor <;> by_contra! he
    · linarith [c_cos lo (by norm_num) he,narrow_low]
    · linarith [c_cos (by norm_num) hi he,narrow_high]
  · right
    by_contra! he
    linarith [c_cos lo (by norm_num) he,wide_low]

lemma pair_sector (s : Polar V p x y) (g : GapOK V) {u v}
    (hu : u ∈ adj V p) (hv : v ∈ adj V p) (e : u ≠ v) (l : y u ≤ y v) :
    SectorOK (y v-y u) ∧ SectorOK (36000-(y v-y u)) := by
  have m := g _ (mem_filter.mp hv).1 _ (mem_filter.mp hu).1 e.symm
  have cl := Or.imp (link_cos s hv hu).1 (link_cos s hv hu).2 m
  have b := s.west _ (mem_filter.mp hu).1
  have a := s.east _ (mem_filter.mp hv).1
  by_cases t : y v-y u ≤ 18000
  · exact ⟨sector_ok (by linarith) t cl,Or.inr (by linarith)⟩
  · exact ⟨Or.inr (by linarith),sector_ok (by linarith) (by linarith) (by rw [c_turn]; exact cl)⟩

lemma sort_adj (s : Polar V p x y) (g : GapOK V) {n : ℕ} (c : n ≤ (adj V p).card) :
    ∃ z : Fin n → ℝ, StrictMono z ∧ ∀ i, ∃ v ∈ adj V p, y v = z i := by
  have inj : Set.InjOn y (adj V p) := by
    intro u hu v hv e
    by_contra ne
    linarith [(pair_sector s g hu hv ne e.le).1.min]
  have h : n ≤ ((adj V p).image y).card := by rw [card_image_of_injOn inj]; exact c
  obtain ⟨t,sub,ct⟩ := exists_subset_card_eq h
  exact ⟨t.orderEmbOfFin ct,(t.orderEmbOfFin ct).strictMono,
    fun i => mem_image.mp (sub (t.orderEmbOfFin_mem ct i))⟩

lemma around_adj (s : Polar V p x y) (g : GapOK V) {n : ℕ} (c : n ≤ (adj V p).card) :
    ∃ v : Fin n → E, (∀ i, v i ∈ adj V p) ∧ StrictMono (fun i => y (v i)) ∧
     ∀ i j, i < j → SectorOK (y (v j)-y (v i)) ∧ SectorOK (36000-(y (v j)-y (v i))) := by
  obtain ⟨z,m,w⟩ := sort_adj s g c
  choose v a b using w
  have t : StrictMono (fun i => y (v i)) := by simpa only [b] using
    (show StrictMono (fun i => z i) from m)
  refine ⟨v,a,t,fun i j ij => pair_sector s g (a _) (a _) ?_ (t ij).le⟩
  exact fun h => (t ij).ne (congrArg y h)

theorem adj_bound (un : Ground.Star.Unit V) (g : GapOK V) (hp : p ∈ V) : (adj V p).card ≤ 4 := by
  by_contra! h
  obtain ⟨x,y,s⟩ := polarize un hp
  obtain ⟨v,_,_,m⟩ := around_adj s g (n := 5) h
  have a := (m 0 1 (by decide)).1
  have b := (m 1 2 (by decide)).1
  have c := (m 2 3 (by decide)).1
  have d := (m 3 4 (by decide)).1
  have e := (m 0 4 (by decide)).2
  have f {i} (t : SectorOK i) (l : i ≤ 8000) : i ≤ 7052.95 := by
    rcases t with t|t
    · exact t.2
    · linarith
  have ha := a.min
  have hb := b.min
  have hc := c.min
  have hd := d.min
  have he := e.min
  linarith [f a (by linarith),f b (by linarith),f c (by linarith),f d (by linarith),
    f e (by linarith)]

structure Four (V : Finset E) (p : E) (x y : E → ℝ) (a b c d : E) : Prop where
  polar : Polar V p x y
  eq : adj V p = {a,b,c,d}
  ord : y a < y b ∧ y b < y c ∧ y c < y d
  one : SectorOK (y b-y a)
  two : SectorOK (y c-y b)
  three : SectorOK (y d-y c)
  four : SectorOK (36000-(y d-y a))

theorem find_four (un : Ground.Star.Unit V) (g : GapOK V) (c : V.card = 12) :
    ∃ p ∈ V, ∃ x y a b c d, Four V p x y a b c d := by
  obtain ⟨p,hp,h⟩ := pole_exists un c g
  obtain ⟨x,y,s⟩ := polarize un hp
  obtain ⟨v,l,k,m⟩ := around_adj s g h
  have e : Function.Injective v := fun i j e => k.injective (congrArg y e)
  have eq : (univ.image v) = adj V p := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => l i) ?_
    rw [card_image_of_injective _ e,card_univ,Fintype.card_fin]
    exact adj_bound un g hp
  rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide] at eq
  simp only [image_insert,image_singleton] at eq
  exact ⟨p,hp,x,y,v 0,v 1,v 2,v 3,s,eq.symm,
    ⟨k (by decide : (0:Fin 4)<1),k (by decide : (1:Fin 4)<2),k (by decide : (2:Fin 4)<3)⟩,
    (m 0 1 (by decide)).1,(m 1 2 (by decide)).1,(m 2 3 (by decide)).1,(m 0 3 (by decide)).2⟩

def Circuit (V : Finset E) (p : E) (x : E → ℝ) (i j k l : ℝ) :=
  ∃ y a b c d, Four V p x y a b c d ∧ y a = 0 ∧ y b = i ∧ y c = i+j ∧
    y d = i+j+k ∧ i+j+k+l=36000

variable {a b c d : E} {i j k l : ℝ}

lemma Four.init (q : Four V p x y a b c d) :
    Circuit V p x (y b-y a) (y c-y b) (y d-y c) (36000-(y d-y a)) := by
  have h : a ∈ V := (mem_filter.mp (show a ∈ adj V p by simp [q.eq])).1
  have qa := q.ord
  obtain ⟨h1,h2,h3⟩ := qa
  have e0 : turn y a false a = 0 := by simp [turn,modTurn]
  have e1 : turn y a false b = y b-y a := ite_eq_right (by linarith : ¬ y b-y a < 0)
  have e2 : turn y a false c = y c-y a := ite_eq_right (by linarith : ¬ y c-y a < 0)
  have e3 : turn y a false d = y d-y a := ite_eq_right (by linarith : ¬ y d-y a < 0)
  refine ⟨turn y a false,a,b,c,d,⟨q.polar.turn h _,q.eq,?_,?_,?_,?_,?_⟩,e0,e1,by linarith,
    by linarith,by ring⟩
  · rw [e0,e1,e2,e3]; exact ⟨by linarith,by linarith,by linarith⟩
  · rw [e1,e0,sub_zero]; exact q.one
  · rw [e2,e1,sub_sub_sub_cancel_right]; exact q.two
  · rw [e3,e2,sub_sub_sub_cancel_right]; exact q.three
  · rw [e3,e0,sub_zero]; exact q.four

lemma Circuit.rotate (z : Circuit V p x i j k l) : Circuit V p x j k l i := by
  obtain ⟨y,a,b,c,d,q,h0,h1,h2,h3,h4⟩ := z
  obtain ⟨u,v,w⟩ := q.ord
  have hb : b ∈ V := (mem_filter.mp (show b ∈ adj V p by simp [q.eq])).1
  have e0 : turn y b false b = 0 := by simp [turn,modTurn]
  have e1 : turn y b false c = y c-y b := ite_eq_right (by linarith : ¬ y c-y b < 0)
  have e2 : turn y b false d = y d-y b := ite_eq_right (by linarith : ¬ y d-y b < 0)
  have e3 : turn y b false a = y a-y b+36000 := ite_eq_left (by linarith : y a-y b < 0)
  have f := q.four.min
  refine ⟨turn y b false,b,c,d,a,⟨q.polar.turn hb _,?_,?_,?_,?_,?_,?_⟩,e0,by linarith,
    by linarith,by linarith,by linarith⟩
  · rw [q.eq]; ext; simp only [mem_insert,mem_singleton,or_comm,or_left_comm]
  · exact ⟨by linarith,by linarith,by linarith⟩
  · rw [e1,e0,sub_zero]; exact q.two
  · rw [e2,e1,sub_sub_sub_cancel_right]; exact q.three
  · rw [show turn y b false a - turn y b false d = 36000-(y d-y a) by linarith]; exact q.four
  · rw [show 36000-(turn y b false a - turn y b false b) = y b-y a by linarith]; exact q.one

lemma Circuit.mirror (z : Circuit V p x i j k l) : Circuit V p x l k j i := by
  obtain ⟨y,a,b,c,d,q,h0,h1,h2,h3,h4⟩ := z
  obtain ⟨u,v,w⟩ := q.ord
  have ha : a ∈ V := (mem_filter.mp (show a ∈ adj V p by simp [q.eq])).1
  have e0 : turn y a true a = 0 := by simp [turn,modTurn]
  have e1 : turn y a true d = y a-y d+36000 := ite_eq_left (by linarith : y a-y d < 0)
  have e2 : turn y a true c = y a-y c+36000 := ite_eq_left (by linarith : y a-y c < 0)
  have e3 : turn y a true b = y a-y b+36000 := ite_eq_left (by linarith : y a-y b < 0)
  have f := q.four.min
  refine ⟨turn y a true,a,d,c,b,⟨q.polar.turn ha _,?_,?_,?_,?_,?_,?_⟩,e0,by linarith,
    by linarith,by linarith,by linarith⟩
  · rw [q.eq]; ext; simp only [mem_insert,mem_singleton,or_comm,or_left_comm]
  · exact ⟨by linarith,by linarith,by linarith⟩
  · rw [show turn y a true d - turn y a true a = 36000-(y d-y a) by linarith]; exact q.four
  · rw [show turn y a true c - turn y a true d = y d-y c by linarith]; exact q.three
  · rw [show turn y a true b - turn y a true c = y c-y b by linarith]; exact q.two
  · rw [show 36000-(turn y a true b - turn y a true a) = y b-y a by linarith]; exact q.one

def Thin (t : ℝ) := 7052.80 ≤ t ∧ t ≤ 7052.95
variable {i j k l : ℝ} {V : Finset E} {p : E} {x : E → ℝ}
lemma fit_three (hi : Thin i) (hj : Thin j) (hk : Thin k) :
    Fits (i+j) (i+j+k) := by
  refine ⟨(az 14105 1,az 21158 1),by simp [windows],?_⟩
  unfold Thin at *
  norm_num [Inside,az]
  constructor <;> constructor <;> linarith

lemma fit_one (hi : Thin i) (hj : 9334 ≤ j) (hk : 9334 ≤ k) (hl : 9334 ≤ l)
    (e : i+j+k+l=36000) : Fits (i+j) (i+j+k) := by
  unfold Thin at hi
  by_cases h : i+j ≤ 16866
  · refine ⟨(az 16386 480,az 25719 947),by simp [windows],?_⟩
    norm_num [Inside,az]
    constructor <;> constructor <;> linarith
  · refine ⟨(az 16866 466,az 26200 466),by simp [windows],?_⟩
    norm_num [Inside,az]
    constructor <;> constructor <;> linarith

lemma fit_alt (hi : Thin i) (hj : 9334 ≤ j) (hk : Thin k)
    (e : i+j ≤ 18001) : Fits (i+j) (i+j+k) := by
  unfold Thin at *
  obtain ⟨r,hr,l,u⟩ := interval (by linarith) e
  refine ⟨_,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hr)),?_⟩
  norm_num [Inside,az]
  constructor <;> constructor <;> linarith

lemma fit_adj (hi : Thin i) (hj : Thin j) (hk : 9334 ≤ k)
    (e : i+k ≤ 18001) : Fits (i+j) (i+j+k) := by
  unfold Thin at *
  obtain ⟨r,hr,l,u⟩ := interval (by linarith) e
  refine ⟨_,mem_union_right _ (mem_image_of_mem _ hr),?_⟩
  norm_num [Inside,az]
  constructor <;> constructor <;> linarith

def Selected (V : Finset E) (p : E) (x : E → ℝ) : Prop :=
  ∃ i j k l, Circuit V p x i j k l ∧ Thin i ∧ Fits (i+j) (i+j+k)

lemma selectThree (g : Circuit V p x i j k l) (hi : Thin i) (hj : Thin j)
    (hk : Thin k) : Selected V p x :=
  ⟨_,_,_,_,g,hi,fit_three hi hj hk⟩

lemma selectOne (g : Circuit V p x i j k l) (hi : Thin i) (hj : 9334 ≤ j)
    (hk : 9334 ≤ k) (hl : 9334 ≤ l) : Selected V p x := by
  have h : i+j+k+l=36000 := by obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := g; exact h.2
  exact ⟨_,_,_,_,g,hi,fit_one hi hj hk hl h⟩

lemma selectAlt (g : Circuit V p x i j k l) (hi : Thin i) (hj : 9334 ≤ j)
    (hk : Thin k) (hl : 9334 ≤ l) : Selected V p x := by
  have h : i+j+k+l=36000 := by obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := g; exact h.2
  by_cases w : i+j ≤ 18001
  · exact ⟨_,_,_,_,g,hi,fit_alt hi hj hk w⟩
  · exact ⟨_,_,_,_,g.rotate.rotate,hk,fit_alt hk hl hi (by linarith)⟩

lemma selectAdj (g : Circuit V p x i j k l) (hi : Thin i) (hj : Thin j)
    (hk : 9334 ≤ k) (hl : 9334 ≤ l) : Selected V p x := by
  have h : i+j+k+l=36000 := by obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := g; exact h.2
  by_cases w : i+k ≤ 18001
  · exact ⟨_,_,_,_,g,hi,fit_adj hi hj hk w⟩
  · exact ⟨_,_,_,_,g.mirror.rotate.rotate,hj,fit_adj hj hi hl (by linarith)⟩

theorem Four.select {y a b c d} (q : Four V p x y a b c d) : Selected V p x := by
  have g := q.init
  have g1 := g.rotate
  have g2 := g1.rotate
  have g3 := g2.rotate
  rcases q.one with i|i <;> rcases q.two with j|j <;> rcases q.three with k|k <;>
    rcases q.four with l|l
  · linarith
  · exact selectThree g i j k
  · exact selectThree g3 l i j
  · exact selectAdj g i j k l
  · exact selectThree g2 k l i
  · exact selectAlt g i j k l
  · exact selectAdj g3 l i j k
  · exact selectOne g i j k l
  · exact selectThree g1 j k l
  · exact selectAdj g1 j k l i
  · exact selectAlt g1 j k l i
  · exact selectOne g1 j k l i
  · exact selectAdj g2 k l i j
  · exact selectOne g2 k l i j
  · exact selectOne g3 l i j k
  · linarith
end Mie.Star

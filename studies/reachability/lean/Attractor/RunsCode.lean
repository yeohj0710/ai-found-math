import Attractor.RunsRank
import Attractor.RunsBits
import Attractor.RunsDecode
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T U f g : ℤ → α} {u n m : ℕ} {a b c s t : ℤ} {d : Bool}

variable [Zero α] [LinearOrder α] [Fintype α]
def leaves (T : ℤ → α) (u : ℕ) := labs T u false ∪ labs T u true
def groups (L : Finset (Lab α)) := L.image group
abbrev Cell (α : Type) := Group α × Tri
def label (T : ℤ → α) (u : ℕ) (a b : ℤ) (f : ℤ → α) (d : Bool) :=
  lab T u d (pt d a b) f
@[simp] lemma label_group : group (label T u a b f d) = orb f := orb_sh _ _

lemma Edge.leaf (h : Edge T u d s f) : lab T u d s f ∈ leaves T u := by
  have hh := mem_labs.mpr (show hasLab T u d (lab T u d s f) from ⟨s,f,h,rfl⟩)
  cases d
  · exact mem_union_left _ hh
  · exact mem_union_right _ hh

lemma Med.leaf (h : Med T u a b f) (d : Bool) : label T u a b f d ∈ leaves T u := (h.edge d).leaf

def coords (L : Finset (Lab α)) (T : ℤ → α) (u : ℕ) (a b : ℤ) (f : ℤ → α) : Tri :=
  (rk L (label T u a b f false),rk L (label T u a b f true),qval a b f)

def bound (L : Finset (Lab α)) (u : ℕ) := L.card+64*u
def data (L : Finset (Lab α)) (T : ℤ → α) (u : ℕ) (G : Group α) :=
  collect fun z => ∃ a b f, Med T u a b f ∧ orb f = G ∧ coords L T u a b f = z
variable {L : Finset (Lab α)} {G : Group α} {z : Tri}
lemma coords_le (L : Finset (Lab α)) (h : Med T u a b f) :
    let x := coords L T u a b f
    x.1 ≤ bound L u ∧ x.2.1 ≤ bound L u ∧ x.2.2 ≤ bound L u := by
  have sm (y : Lab α) : rk L y ≤ L.card := rk_small.trans (by
    unfold root
    simpa using card_filter_le (univ : Finset L) (fun t => group t.val = group y))
  have := h.hi
  have p := Nat.div_le_self (b-a).toNat (per f)
  simp only [coords,bound,qval]
  exact ⟨(sm _).trans (by omega),(sm _).trans (by omega),by omega⟩

lemma data_mem : z ∈ data L T u G ↔ ∃ a b f, Med T u a b f ∧ orb f = G ∧ coords L T u a b f = z := by
  apply collect_iff
  let F := range (bound L u + 1)
  apply (F ×ˢ (F ×ˢ F)).finite_toSet.subset
  rintro x ⟨a,b,f,h,_,rfl⟩
  obtain ⟨h1,h2,h3⟩ := coords_le L h
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h1),mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le h2),mem_range.mpr (Nat.lt_succ_of_le h3)⟩⟩

lemma top (L : Finset (Lab α)) (T : ℤ → α) (u : ℕ) (G : Group α) :
    live (data L T u G) (bound L u) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hn,hh⟩ := mem_erase.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
  obtain ⟨a,b,f,h,_,rfl⟩ := data_mem.mp hy
  obtain ⟨l,r,q⟩ := coords_le L h
  have p := Nat.lt_two_pow_self (n := bound L u)
  exact hn (Prod.ext (Nat.div_eq_of_lt (l.trans_lt p))
    (Prod.ext (Nat.div_eq_of_lt (r.trans_lt p)) (Nat.div_eq_of_lt (q.trans_lt p))))

def send (L : Finset (Lab α)) (T : ℤ → α) (u : ℕ) :=
  mask L (flag T u false) ++ (mask L (flag T u true) ++
    concat (groups L) fun G => bits (bound L u) (data L T u G))
def code (u _m : ℕ) (T : ℤ → α) := send (leaves T u) T u

lemma reconstruct (hL : leaves T u = L) (hL' : leaves U u = L)
    (fl : ∀ d x, x ∈ L → (flag T u d x ↔ flag U u d x))
    (de : ∀ G ∈ groups L, data L T u G = data L U u G) : Knows T U u := by
  constructor
  · intro d x hx
    apply (fl d x ?_).mp hx
    obtain ⟨s,f,h,rfl⟩ := hx
    rw [← hL]
    exact h.1.leaf
  · rintro _ _ _ ⟨a,b,f,h,rfl,rfl,rfl⟩
    have l (d : Bool) : label T u a b f d ∈ L := hL ▸ h.leaf d
    have m : coords L T u a b f ∈ data L U u (orb f) := by
      rw [← de _ (mem_image.mpr ⟨_,l false,label_group⟩)]
      exact data_mem.mpr ⟨a,b,f,h,rfl,rfl⟩
    obtain ⟨a',b',g,w,e,r⟩ := data_mem.mp m
    have l' (d : Bool) : label U u a' b' g d ∈ L := hL' ▸ w.leaf d
    have eq (d : Bool) : label T u a b f d = label U u a' b' g d := by
      apply rk_inj (l d) (l' d) (by simp [e])
      cases d
      · exact congrArg Prod.fst r.symm
      · exact congrArg (fun z : Tri => z.2.1) r.symm
    exact ⟨a',b',g,w,eq false,eq true,congrArg (fun z : Tri => z.2.2) r.symm⟩

lemma parse {s t : List Bool} (hm : 16*u ≤ m) (sp : S T m = S U m)
    (e : code u m T ++ s = code u m U ++ t) : s = t ∧ Knows T U u ∧ Knows U T u := by
  have eq : leaves U u = leaves T u := by unfold leaves; rw [labs_eq sp.symm hm,labs_eq sp.symm hm]
  simp only [code,eq,send,List.append_assoc] at e
  obtain ⟨e1,p⟩ := mask_parse e
  obtain ⟨e2,q⟩ := mask_parse e1
  let L := leaves T u
  obtain ⟨de,r⟩ := concat_parse (groups L) _ _ (fun G => data L T u G = data L U u G)
    (fun G _ s t => bits_parse _ _ _ s t (top L T u G) (top L U u G)) _ _ e2
  have fl : ∀ d x, x ∈ L → (flag T u d x ↔ flag U u d x) := by rintro (_|_) <;> assumption
  exact ⟨r,reconstruct rfl eq fl de,reconstruct eq rfl (fun d x hx => (fl d x hx).symm)
    (fun G hg => (de G hg).symm)⟩

def occupied (T : ℤ → α) (u j : ℕ) : Finset (Cell α) :=
  let L := leaves T u
  (groups L).biUnion fun G => ({G} : Finset _) ×ˢ live (data L T u G) j

lemma occ_mem {j : ℕ} {x : Cell α} (hx : x ∈ occupied T u j) :
    x.2 ≠ 0 ∧ ∃ a b f, Med T u a b f ∧ orb f = x.1 ∧
      down (2^j) (coords (leaves T u) T u a b f) = x.2 := by
  obtain ⟨g,_,hg⟩ := mem_biUnion.mp hx
  obtain ⟨e,he⟩ := mem_product.mp hg
  obtain ⟨hn,hm⟩ := mem_erase.mp he
  obtain ⟨z,hz,r⟩ := mem_image.mp hm
  obtain ⟨a,b,f,h,l,rfl⟩ := data_mem.mp hz
  exact ⟨hn,a,b,f,h,l.trans (mem_singleton.mp e).symm,r⟩

lemma code_size (T : ℤ → α) (u m : ℕ) :
    (code u m T).length ≤ 4*(leaves T u).card +
      17*∑ j ∈ range (bound (leaves T u) u), (occupied T u j).card := by
  let L := leaves T u
  have eq (j : ℕ) : (occupied T u j).card = ∑ G ∈ groups L, (live (data L T u G) j).card := by
    unfold occupied
    dsimp only
    rw [card_biUnion]
    · simp [L]
    · intro G _ H _ ne
      exact disjoint_left.mpr fun x hx hy => ne ((mem_singleton.mp (mem_product.mp hx).1).symm.trans
        (mem_singleton.mp (mem_product.mp hy).1))
  simp only [code,send,List.length_append,mask_length,concat_length]
  have h := sum_le_sum (s := groups L) (fun G _ => bits_size (bound L u) (data L T u G))
  rw [sum_add_distrib,← mul_sum,sum_comm] at h
  simp_rw [← eq] at h
  have g : (groups L).card ≤ L.card := card_image_le
  simp only [sum_const,smul_eq_mul] at h
  unfold L at *
  omega

end Attractor.RC

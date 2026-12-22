import Mathlib
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T U f g : ℤ → α} {u n m : ℕ} {a b c s t : ℤ} {d : Bool}

abbrev Tri := ℕ × ℕ × ℕ
def down (k : ℕ) (x : Tri) : Tri := (x.1/k,x.2.1/k,x.2.2/k)
def live (D : Finset Tri) (j : ℕ) := (D.image (down (2^j))).erase 0
def par (D : Finset Tri) := D.image (down 2)
def box (x : Tri) : Finset Tri :=
  Icc (2*x.1) (2*x.1+1) ×ˢ (Icc (2*x.2.1) (2*x.2.1+1) ×ˢ Icc (2*x.2.2) (2*x.2.2+1))
def kids (D : Finset Tri) := D.biUnion box
def mask {β : Type} (F : Finset β) (p : β → Prop) := F.toList.map fun x => decide (p x)
@[simp] lemma mask_length {β : Type} (F : Finset β) (p : β → Prop) : (mask F p).length = F.card := by
  simp [mask]

lemma mask_parse {β : Type} {F : Finset β} {p q : β → Prop} {s t : List Bool}
    (h : mask F p ++ s = mask F q ++ t) : s = t ∧ ∀ x ∈ F, p x ↔ q x := by
  obtain ⟨e,r⟩ := List.append_inj h (by simp)
  exact ⟨r,fun x hx => by simpa using List.map_inj_left.mp e x (mem_toList.mpr hx)⟩

lemma sub_kids (D : Finset Tri) : D ⊆ kids (par D) := by
  intro x hx
  refine mem_biUnion.mpr ⟨_,mem_image_of_mem _ hx,?_⟩
  simp [box,down]; omega

lemma kids_size (D : Finset Tri) : (kids D).card ≤ 8*D.card := by
  have e (x : Tri) : (box x).card = 8 := by
    have eq (a : ℕ) : a+1+1-a = 2 := by omega
    simp [box,Nat.card_Icc,eq]
  apply card_biUnion_le.trans
  simp [e,mul_comm]

def bits : ℕ → Finset Tri → List Bool
  | 0,D => [decide (0 ∈ D)]
  | j+1,D => if D.erase 0 = ∅ then [false,decide (0 ∈ D)]
    else true :: (bits j (par D) ++ mask (kids (par D)) (· ∈ D))

lemma level_par (D : Finset Tri) (j : ℕ) :
    (par D).image (down (2^j)) = D.image (down (2^(j+1))) := by
  rw [par,image_image]
  congr 1
  ext x <;> simp [down,Nat.div_div_eq_div_mul,pow_succ']

lemma zero_parse {D E : Finset Tri} {s t : List Bool} (hd : D.erase 0 = ∅)
    (he : E.erase 0 = ∅) (h : (decide (0 ∈ D)) :: s = (decide (0 ∈ E)) :: t) : D = E ∧ s = t := by
  simp only [List.cons.injEq,decide_eq_decide] at h
  refine ⟨Finset.ext fun x => ?_,h.2⟩
  by_cases hx : x = 0
  · exact hx ▸ h.1
  · have a := Finset.ext_iff.mp hd x
    have b := Finset.ext_iff.mp he x
    simp [hx] at a b
    simp [a,b]

lemma bits_parse (j : ℕ) (D E : Finset Tri) (s t : List Bool)
    (hd : live D j = ∅) (he : live E j = ∅) (h : bits j D ++ s = bits j E ++ t) :
    D = E ∧ s = t := by
  induction j generalizing D E s t with
  | zero =>
    have eq : down (2^0) = id := by ext <;> simp [down]
    simp only [live,eq,image_id] at hd he
    exact zero_parse hd he h
  | succ j ih =>
    simp only [bits] at h
    split at h <;> split at h <;> simp only [List.cons_append,List.cons.injEq,List.nil_append,
      List.append_assoc,Bool.false_eq_true,Bool.true_eq_false,false_and,true_and] at h
    · exact zero_parse ‹_› ‹_› (List.cons.injEq .. |>.mpr h)
    · obtain ⟨eq,h'⟩ := ih (par D) (par E) _ _ (by rwa [live,level_par]) (by rwa [live,level_par]) h
      rw [eq] at h'
      obtain ⟨r,p⟩ := mask_parse h'
      refine ⟨Finset.ext fun x => ⟨fun hx => ?_,fun hx => ?_⟩,r⟩
      · exact (p x (eq ▸ sub_kids D hx)).mp hx
      · exact (p x (sub_kids E hx)).mpr hx

lemma bits_size (j : ℕ) (D : Finset Tri) :
    (bits j D).length ≤ 2+17*∑ i ∈ range j, (live D i).card := by
  induction j generalizing D with
  | zero => simp [bits]
  | succ j ih =>
    rw [bits,sum_range_succ']
    split
    · simp
    · rename_i ne
      have e : live D 0 = D.erase 0 := by
        have eq : down (2^0) = id := by ext <;> simp [down]
        simp only [live,eq,image_id]
      have l : 0 < (D.erase 0).card := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
      have b : (par D).card ≤ D.card := card_image_le
      have c : D.card ≤ (D.erase 0).card+1 := by
        by_cases h : (0:Tri) ∈ D
        · rw [card_erase_of_mem h]; omega
        · simp [erase_eq_of_notMem h]
      have hh := ih (par D)
      have eq (i : ℕ) : live (par D) i = live D (i+1) := by rw [live,level_par]; rfl
      simp_rw [eq] at hh
      simp only [List.length_cons,List.length_append,mask_length,e]
      have := kids_size (par D)
      omega

def concat {β : Type} (F : Finset β) (p : β → List Bool) := F.toList.flatMap p
lemma concat_length {β : Type} (F : Finset β) (p : β → List Bool) :
    (concat F p).length = ∑ x ∈ F, (p x).length := by
  simp [concat,List.length_flatMap,← List.sum_toFinset _ F.nodup_toList,Function.comp_def]

lemma concat_parse {β : Type} (F : Finset β) (p q : β → List Bool) (R : β → Prop)
    (h : ∀ x ∈ F, ∀ s t, p x ++ s = q x ++ t → R x ∧ s = t) (s t : List Bool)
    (e : concat F p ++ s = concat F q ++ t) : (∀ x ∈ F, R x) ∧ s = t := by
  suffices ∀ l : List β, (∀ x ∈ l, x ∈ F) → ∀ s t, l.flatMap p ++ s = l.flatMap q ++ t →
      (∀ x ∈ l, R x) ∧ s = t by
    simpa using this F.toList (by simp) s t e
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro hl s t hh
    simp only [List.flatMap_cons,List.append_assoc] at hh
    obtain ⟨a,b⟩ := h x (hl x (by simp)) _ _ hh
    obtain ⟨c,d⟩ := ih (fun y hy => hl y (by simp [hy])) _ _ b
    simpa [a,d] using c

end Attractor.RC

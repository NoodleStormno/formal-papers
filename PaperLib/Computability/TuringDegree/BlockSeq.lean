/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Ramsey.FiniteSums
public import PaperLib.Computability.TuringDegree.UniformArithmetical
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Padics.PadicVal.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RecursiveIn

/-!
# Binary Block Sequences, Mask Evaluation, and Finite Block-Ordered Sums

This module develops binary block-sequence coordinates (`IsBlockSeq`, `evalMask`) for IP sets in
$\mathbb{N}_+$, together with uniform single-oracle program combinators (`twoPowSeqCode`,
`evalMaskCode`, `compBlockSeqCode`), finite nonempty block-ordered sums (`blockNU`), and
primitive recursive block-ordering predicates (`listBitBound`, `isBlockListAbove`).

All definitions and theorems live in `namespace PaperLib.Computability` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `IsBlockSeq`: binary block sequences with strictly separated binary supports.
- `evalMask`, `evalMaskCode`, `compBlockSeqCode`, `twoPowSeqCode`: evaluation of binary masks
  against block sequences and their uniform single-oracle program combinators.
- `blockNU`, `listBitBound`, `isBlockListAbove`: finite nonempty subset sums and primitive
  recursive block-ordering predicates.
-/

public section

open scoped Computability

namespace PaperLib.Computability

open Encodable Denumerable TauCeti.Oracle.Single

/-! ### 1. Binary bit-index and block-sequence coordinates -/

private lemma pfun_bind_some {α β : Type} (a : α) (f : α →. β) :
    (Part.some a >>= f) = f a :=
  Part.bind_some a (fun x ↦ f x)

/-- `2 ^ k` divides a nonzero natural number `x` iff `k ≤ padicValNat 2 x`. -/
theorem two_pow_dvd_iff_le_padicValNat {k x : ℕ} (hx : x ≠ 0) :
    2 ^ k ∣ x ↔ k ≤ padicValNat 2 x := by
  rw [Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity (by decide) hx

/-- The `2`-adic valuation of `2 ^ k` is `k`. -/
@[simp]
theorem padicValNat_two_pow (k : ℕ) : padicValNat 2 (2 ^ k) = k := by
  have hne : (2 ^ k : ℕ) ≠ 0 := by positivity
  refine le_antisymm ?_ ((two_pow_dvd_iff_le_padicValNat hne).mp dvd_rfl)
  have hdvd : 2 ^ padicValNat 2 (2 ^ k) ∣ 2 ^ k :=
    (two_pow_dvd_iff_le_padicValNat hne).mpr le_rfl
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by positivity) hdvd)

/-- Every positive integer has a nonempty list of set bit indices. -/
theorem bitIndices_ne_nil_of_pos {x : ℕ} (hx : 0 < x) : x.bitIndices ≠ [] := by
  intro hnil
  have hsum := Nat.sum_map_two_pow_bitIndices x
  rw [hnil, List.map_nil, List.sum_nil] at hsum
  omega

/-- The binary bit indices of a positive integer start at `padicValNat 2 x`. -/
theorem bitIndices_pos_cons {x : ℕ} (hx : 0 < x) :
    ∃ rest : List ℕ, x.bitIndices = padicValNat 2 x :: rest ∧
      ∀ a ∈ x.bitIndices, padicValNat 2 x ≤ a := by
  let v : ℕ := padicValNat 2 x
  obtain ⟨q, hxq⟩ : 2 ^ v ∣ x := (two_pow_dvd_iff_le_padicValNat hx.ne').mpr le_rfl
  have hq_not_dvd : ¬ 2 ∣ q := by
    rintro ⟨m, rfl⟩
    have hdvd : 2 ^ (v + 1) ∣ x := ⟨m, by rw [hxq, pow_succ, mul_assoc]⟩
    have hle : v + 1 ≤ v := (two_pow_dvd_iff_le_padicValNat hx.ne').mp hdvd
    omega
  have hq_odd : q = 2 * (q / 2) + 1 := by omega
  have hbits : x.bitIndices = v :: (((q / 2).bitIndices.map (· + 1)).map (· + v)) := by
    rw [hxq, Nat.bitIndices_two_pow_mul]
    nth_rw 1 [hq_odd]
    rw [Nat.bitIndices_two_mul_add_one, List.map_cons, zero_add]
  refine ⟨((q / 2).bitIndices.map (· + 1)).map (· + v), hbits, ?_⟩
  intro a ha
  rw [hbits, List.mem_cons] at ha
  rcases ha with rfl | ha
  · exact le_rfl
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
    exact Nat.le_add_left v u

/-- Every set bit index of `x` is at most `Nat.log 2 x`. -/
theorem le_log_two_of_mem_bitIndices {x a : ℕ} (ha : a ∈ x.bitIndices) : a ≤ Nat.log 2 x :=
  Nat.le_log_of_pow_le (by decide) (Nat.two_pow_le_of_mem_bitIndices ha)

/-- `Nat.log 2 x` is a set bit index of every positive integer `x`. -/
theorem mem_bitIndices_log_two {x : ℕ} (hx : 0 < x) : Nat.log 2 x ∈ x.bitIndices := by
  have hle : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx.ne'
  have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by decide) x
  have hdiv : x / 2 ^ Nat.log 2 x = 1 := by
    have hpow_pos : 0 < 2 ^ Nat.log 2 x := Nat.pos_of_ne_zero (by positivity)
    have hge1 : 1 ≤ x / 2 ^ Nat.log 2 x :=
      (Nat.le_div_iff_mul_le hpow_pos).mpr (by simpa using hle)
    have hlt2 : x / 2 ^ Nat.log 2 x < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpow_pos]
      rw [pow_succ, mul_comm] at hlt
      exact hlt
    omega
  rw [Nat.mem_bitIndices, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  rfl

private lemma le_getLast_of_pairwise_lt {l : List ℕ} (hne : l ≠ []) (hp : l.Pairwise (· < ·)) :
    ∀ a ∈ l, a ≤ l.getLast hne := by
  induction l with
  | nil => exact absurd rfl hne
  | cons b tail ih =>
    rcases tail with _ | ⟨c, rest⟩
    · intro a ha; simp [List.mem_singleton.mp ha]
    · rw [List.pairwise_cons] at hp
      intro a ha
      have hne' : c :: rest ≠ [] := List.cons_ne_nil c rest
      rw [List.getLast_cons hne']
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact (hp.1 c List.mem_cons_self).le.trans (ih hne' hp.2 c List.mem_cons_self)
      · exact ih hne' hp.2 a ha'

/-- The last set bit index of a positive integer `x` is `Nat.log 2 x`. -/
theorem getLast_bitIndices {x : ℕ} (hx : 0 < x) :
    x.bitIndices.getLast (bitIndices_ne_nil_of_pos hx) = Nat.log 2 x := by
  let hne := bitIndices_ne_nil_of_pos hx
  exact le_antisymm
    (le_log_two_of_mem_bitIndices (List.getLast_mem hne))
    (le_getLast_of_pairwise_lt hne (List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted)
      (Nat.log 2 x) (mem_bitIndices_log_two hx))

/-- For positive `x`, `padicValNat 2 x ≤ Nat.log 2 x`. -/
theorem padicValNat_two_le_log_two {x : ℕ} (hx : 0 < x) : padicValNat 2 x ≤ Nat.log 2 x := by
  obtain ⟨rest, hbits, -⟩ := bitIndices_pos_cons hx
  exact le_log_two_of_mem_bitIndices (by simp [hbits])

/-- For positive `x`, `x < 2 ^ M ↔ Nat.log 2 x < M`. -/
theorem lt_two_pow_iff_log_lt {x M : ℕ} (hx : 0 < x) : x < 2 ^ M ↔ Nat.log 2 x < M := by
  constructor
  · intro hlt
    exact (Nat.log_lt_iff_lt_pow (by decide) hx.ne').mpr hlt
  · intro hlt
    exact (Nat.lt_pow_succ_log_self (by decide) x).trans_le
      (Nat.pow_le_pow_right (by decide) hlt)

/-- If `Nat.log 2 x < padicValNat 2 y` and `0 < y`, then `(x + y).bitIndices` concatenates the
bit-index lists of `x` and `y`. -/
theorem bitIndices_add_of_log_lt_padicValNat {x y : ℕ} (hy : 0 < y)
    (hlt : Nat.log 2 x < padicValNat 2 y) :
    (x + y).bitIndices = x.bitIndices ++ y.bitIndices := by
  obtain ⟨_, -, hy_lb⟩ := bitIndices_pos_cons hy
  have hp : (x.bitIndices ++ y.bitIndices).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted,
      List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted, fun a ha b hb ↦ ?_⟩
    exact lt_of_le_of_lt (le_log_two_of_mem_bitIndices ha) (lt_of_lt_of_le hlt (hy_lb b hb))
  have hsum : ((x.bitIndices ++ y.bitIndices).map (fun i ↦ 2 ^ i)).sum = x + y := by
    rw [List.map_append, List.sum_append, Nat.sum_map_two_pow_bitIndices,
      Nat.sum_map_two_pow_bitIndices]
  rw [← hsum, Nat.bitIndices_sum_map_two_pow hp]

/-- Adding a block-larger integer preserves the `2`-adic valuation of the lower block. -/
theorem padicValNat_add_of_log_lt {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hlt : Nat.log 2 x < padicValNat 2 y) :
    padicValNat 2 (x + y) = padicValNat 2 x := by
  have hbits := bitIndices_add_of_log_lt_padicValNat hy hlt
  obtain ⟨rx, hrx, -⟩ := bitIndices_pos_cons hx
  obtain ⟨rxy, hrxy, -⟩ := bitIndices_pos_cons (Nat.add_pos_left hx y)
  rw [hrx, hrxy, List.cons_append] at hbits
  exact (List.cons.inj hbits).1

/-- Adding a block-smaller integer preserves `Nat.log 2` of the upper block. -/
theorem log_add_of_log_lt {x y : ℕ} (hy : 0 < y) (hlt : Nat.log 2 x < padicValNat 2 y) :
    Nat.log 2 (x + y) = Nat.log 2 y := by
  have hbits := bitIndices_add_of_log_lt_padicValNat hy hlt
  have hne_y := bitIndices_ne_nil_of_pos hy
  have hne_xy := bitIndices_ne_nil_of_pos (Nat.add_pos_right x hy)
  rw [← getLast_bitIndices (Nat.add_pos_right x hy), ← getLast_bitIndices hy]
  have hlast : (x + y).bitIndices.getLast hne_xy = (x.bitIndices ++ y.bitIndices).getLast
      (by rwa [← hbits]) := by congr 1
  rw [hlast, List.getLast_append_of_ne_nil _ hne_y]

/-- `Nat.log 2` is primitive recursive. -/
theorem primrec_log_two : Primrec (Nat.log 2) := by
  have hf : Primrec (fun x : ℕ ↦ (x.bitIndices.reverse.head?).getD 0) :=
    Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.list_reverse.comp
      Primrec.nat_bitIndices)) (Primrec.const 0)
  refine hf.of_eq fun x ↦ ?_
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hne := bitIndices_ne_nil_of_pos hx
    rw [List.head?_reverse, List.getLast?_eq_some_getLast hne, Option.getD_some,
      getLast_bitIndices hx]

/-- A binary block sequence: strictly positive integers whose binary supports occupy strictly
increasing disjoint intervals. -/
def IsBlockSeq (g : ℕ → ℕ) : Prop :=
  ∀ k, 0 < g k ∧ Nat.log 2 (g k) < padicValNat 2 (g (k + 1))

/-- Characterization of `IsBlockSeq`. -/
theorem isBlockSeq_iff {g : ℕ → ℕ} :
    IsBlockSeq g ↔ ∀ k, 0 < g k ∧ Nat.log 2 (g k) < padicValNat 2 (g (k + 1)) := by rfl

theorem IsBlockSeq.pos {g : ℕ → ℕ} (hg : IsBlockSeq g) (k : ℕ) : 0 < g k := (hg k).1

theorem IsBlockSeq.log_lt_padicValNat {g : ℕ → ℕ} (hg : IsBlockSeq g) {i j : ℕ} (hij : i < j) :
    Nat.log 2 (g i) < padicValNat 2 (g j) := by
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
    · exact (ih hlt).trans_le ((padicValNat_two_le_log_two (hg.pos j)).trans (hg j).2.le)
    · exact (hg i).2

theorem IsBlockSeq.strictMono {g : ℕ → ℕ} (hg : IsBlockSeq g) : StrictMono g := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hlog : Nat.log 2 (g k) < Nat.log 2 (g (k + 1)) :=
    (hg k).2.trans_le (padicValNat_two_le_log_two (hg.pos (k + 1)))
  by_contra hge
  push Not at hge
  have hle : Nat.log 2 (g (k + 1)) ≤ Nat.log 2 (g k) := Nat.log_mono_right hge
  omega

/-- Evaluate a binary mask `e` against a sequence `g : ℕ → ℕ` by summing `g i` over the set bit
indices `i ∈ e.bitIndices`. -/
def evalMask (g : ℕ → ℕ) (e : ℕ) : ℕ :=
  (e.bitIndices.map g).sum

/-- Definitional unfolding of `evalMask`. -/
theorem evalMask_def (g : ℕ → ℕ) (e : ℕ) : evalMask g e = (e.bitIndices.map g).sum := by rfl

@[simp]
theorem evalMask_zero (g : ℕ → ℕ) : evalMask g 0 = 0 := by
  simp [evalMask]

@[simp]
theorem evalMask_two_pow (g : ℕ → ℕ) (k : ℕ) : evalMask g (2 ^ k) = g k := by
  simp [evalMask]

/-- `k ↦ 2 ^ k` is the identity block sequence under `evalMask`. -/
theorem isBlockSeq_two_pow : IsBlockSeq (fun k : ℕ ↦ 2 ^ k) := by
  intro k
  refine ⟨by positivity, ?_⟩
  rw [Nat.log_pow (by decide), padicValNat_two_pow]
  omega

@[simp]
theorem evalMask_two_pow_seq (e : ℕ) : evalMask (fun k : ℕ ↦ 2 ^ k) e = e :=
  Nat.sum_map_two_pow_bitIndices e

/-- On block-ordered masks, `evalMask` is additive. -/
theorem evalMask_add (g : ℕ → ℕ) {e₁ e₂ : ℕ} (he₂ : 0 < e₂)
    (hlt : Nat.log 2 e₁ < padicValNat 2 e₂) :
    evalMask g (e₁ + e₂) = evalMask g e₁ + evalMask g e₂ := by
  rw [evalMask, bitIndices_add_of_log_lt_padicValNat he₂ hlt, List.map_append, List.sum_append]
  rfl

private lemma blockSum_list_props {g : ℕ → ℕ} (hg : IsBlockSeq g) :
    ∀ l : List ℕ, (hne : l ≠ []) → l.Pairwise (· < ·) →
      0 < (l.map g).sum ∧
      padicValNat 2 (l.map g).sum = padicValNat 2 (g (l.head hne)) ∧
      Nat.log 2 (l.map g).sum = Nat.log 2 (g (l.getLast hne)) := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons a tail ih =>
    intro _ hp
    rcases tail with _ | ⟨b, rest⟩
    · simp [hg.pos a]
    · rw [List.pairwise_cons] at hp
      have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
      obtain ⟨hpos', hpad', hlog'⟩ := ih hne' hp.2
      have hab : a < b := hp.1 b List.mem_cons_self
      have hlt : Nat.log 2 (g a) < padicValNat 2 ((b :: rest).map g).sum := by
        rw [hpad']
        exact hg.log_lt_padicValNat hab
      rw [List.map_cons, List.sum_cons]
      refine ⟨Nat.add_pos_left (hg.pos a) _, ?_, ?_⟩
      · simpa using padicValNat_add_of_log_lt (hg.pos a) hpos' hlt
      · rw [log_add_of_log_lt hpos' hlt, hlog', List.getLast_cons hne']

theorem evalMask_pos {g : ℕ → ℕ} (hg : IsBlockSeq g) {e : ℕ} (he : 0 < e) : 0 < evalMask g e :=
  (blockSum_list_props hg e.bitIndices (bitIndices_ne_nil_of_pos he)
    (List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted)).1

theorem padicValNat_evalMask {g : ℕ → ℕ} (hg : IsBlockSeq g) {e : ℕ} (he : 0 < e) :
    padicValNat 2 (evalMask g e) = padicValNat 2 (g (padicValNat 2 e)) := by
  have hprops := (blockSum_list_props hg e.bitIndices (bitIndices_ne_nil_of_pos he)
    (List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted)).2.1
  obtain ⟨rest, hbits, -⟩ := bitIndices_pos_cons he
  have hhead : e.bitIndices.head (bitIndices_ne_nil_of_pos he) = padicValNat 2 e := by
    simp [hbits]
  simpa [evalMask, hhead] using hprops

theorem log_evalMask {g : ℕ → ℕ} (hg : IsBlockSeq g) {e : ℕ} (he : 0 < e) :
    Nat.log 2 (evalMask g e) = Nat.log 2 (g (Nat.log 2 e)) := by
  have hprops := (blockSum_list_props hg e.bitIndices (bitIndices_ne_nil_of_pos he)
    (List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted)).2.2
  rw [getLast_bitIndices he] at hprops
  exact hprops

/-- Composing two block sequences via `evalMask` yields a block sequence. -/
theorem isBlockSeq_comp {T g : ℕ → ℕ} (hT : IsBlockSeq T) (hg : IsBlockSeq g) :
    IsBlockSeq (fun i ↦ evalMask T (g i)) := by
  intro k
  refine ⟨evalMask_pos hT (hg.pos k), ?_⟩
  rw [log_evalMask hT (hg.pos k), padicValNat_evalMask hT (hg.pos (k + 1))]
  exact hT.log_lt_padicValNat (hg k).2

/-- Mask evaluation composes associatively along block sequences. -/
theorem evalMask_comp {T g : ℕ → ℕ} (hg : IsBlockSeq g) (e : ℕ) :
    evalMask (fun i ↦ evalMask T (g i)) e = evalMask T (evalMask g e) := by
  suffices ∀ l : List ℕ, l.Pairwise (· < ·) →
      (l.map fun i ↦ evalMask T (g i)).sum = evalMask T (l.map g).sum from
    this e.bitIndices (List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted)
  intro l hp
  induction l with
  | nil => simp
  | cons a tail ih =>
    rcases tail with _ | ⟨b, rest⟩
    · simp
    · rw [List.pairwise_cons] at hp
      have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
      obtain ⟨hpos', hpad', -⟩ := blockSum_list_props hg (b :: rest) hne' hp.2
      have hlt : Nat.log 2 (g a) < padicValNat 2 ((b :: rest).map g).sum := by
        rw [hpad']
        exact hg.log_lt_padicValNat (hp.1 b List.mem_cons_self)
      rw [List.map_cons, List.sum_cons, ih hp.2, ← evalMask_add T hpos' hlt]
      rfl

/-- For a block sequence `g`, `(Set.range g).finiteSums` consists precisely of `evalMask g e` for
positive integers `e > 0`. -/
theorem mem_finiteSums_range_iff {g : ℕ → ℕ} (hg : IsBlockSeq g) (x : ℕ) :
    x ∈ (Set.range g).finiteSums ↔ ∃ e > 0, evalMask g e = x := by
  rw [Set.mem_finiteSums_iff]
  have hinj : Function.Injective g := hg.strictMono.injective
  constructor
  · rintro ⟨F, hF, hne, rfl⟩
    classical
    let I : Finset ℕ := F.preimage g (fun a _ b _ hab ↦ hinj hab)
    have hFI : I.image g = F := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact Finset.mem_preimage.mp hi
      · intro hy
        obtain ⟨i, rfl⟩ := hF hy
        exact ⟨i, Finset.mem_preimage.mpr hy, rfl⟩
    have hIne : I.Nonempty := by
      obtain ⟨y, hy⟩ := hne
      obtain ⟨i, rfl⟩ := hF hy
      exact ⟨i, Finset.mem_preimage.mpr hy⟩
    let l : List ℕ := I.sort (· ≤ ·)
    have hl_nodup : l.Nodup := I.sort_nodup (· ≤ ·)
    have hl_sorted : l.SortedLT := by
      rw [List.sortedLT_iff_pairwise]
      exact ((I.pairwise_sort (· ≤ ·)).and (List.nodup_iff_pairwise_ne.mp hl_nodup)).imp
        fun h ↦ lt_of_le_of_ne h.1 h.2
    let e : ℕ := (l.map fun i ↦ 2 ^ i).sum
    have he_bits : e.bitIndices = l := Nat.bitIndices_sum_map_two_pow hl_sorted
    have he_pos : 0 < e := by
      obtain ⟨i, hi⟩ := hIne
      have hil : i ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hi
      have hle : 2 ^ i ≤ e := List.le_sum_of_mem (List.mem_map.mpr ⟨i, hil, rfl⟩)
      have hp : 0 < 2 ^ i := by positivity
      omega
    have htoFin : l.toFinset = I := by
      ext i
      rw [List.mem_toFinset, Finset.mem_sort]
    refine ⟨e, he_pos, ?_⟩
    rw [evalMask, he_bits, ← List.sum_toFinset g hl_nodup, htoFin, ← hFI,
      Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  · rintro ⟨e, he, rfl⟩
    let I : Finset ℕ := e.bitIndices.toFinset
    have hnodup : e.bitIndices.Nodup :=
      (List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted).imp fun h ↦ h.ne
    have hIne : I.Nonempty := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (bitIndices_ne_nil_of_pos he)
      exact ⟨a, List.mem_toFinset.mpr ha⟩
    refine ⟨I.image g, ?_, hIne.image g, ?_⟩
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i, rfl⟩
    · rw [Finset.sum_image (fun a _ b _ h ↦ hinj h), evalMask, ← List.sum_toFinset g hnodup]

/-- A strictly increasing sequence `g` computable in `O` has `(Set.range g).oracle ≤ᵀ O`. -/
theorem turingReducible_range_of_strictMono {O : Set ℕ} {g : ℕ → ℕ}
    (hmono : StrictMono g) (hg : ComputableIn {O.oracle} g) :
    (Set.range g).oracle ≤ᵀ O.oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hcheck : ComputableIn₂ {O.oracle} (fun (x k : ℕ) ↦ decide (g k = x)) :=
    (PrimrecRel.decide (R := (· = ·)) Primrec.eq).computableIn.comp
      ((hg.comp ComputableIn.snd).pair ComputableIn.fst)
  have hlist : ComputableIn {O.oracle}
      (fun x : ℕ ↦ (List.range (x + 1)).map fun k ↦ decide (g k = x)) :=
    (ComputableIn₂.list_range_map hcheck).comp
      (ComputableIn.id.pair (Primrec.succ.computableIn))
  have hany_prim : Primrec (fun bs : List Bool ↦ if bs.any id then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.list_any Primrec.id Primrec.snd.to₂) (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)
  refine (hany_prim.computableIn.comp hlist).of_eq fun x ↦ congrArg Part.some ?_
  dsimp only [Function.comp_apply]
  have hiff : ((List.range (x + 1)).map fun k ↦ decide (g k = x)).any id = true ↔
      x ∈ Set.range g := by
    simp only [List.any_eq_true, List.mem_map, List.mem_range, id_eq]
    constructor
    · rintro ⟨_, ⟨k, -, rfl⟩, hgk⟩
      exact ⟨k, of_decide_eq_true hgk⟩
    · rintro ⟨k, rfl⟩
      exact ⟨true, ⟨k, Nat.lt_succ_of_le (hmono.id_le k), by simp⟩, rfl⟩
  by_cases hx : x ∈ Set.range g
  · simp [hiff.mpr hx, Set.indicator_of_mem hx]
  · have hf : ((List.range (x + 1)).map fun k ↦ decide (g k = x)).any id = false :=
      Bool.eq_false_iff.mpr (mt hiff.mp hx)
    simp [hf, Set.indicator_of_notMem hx]

/-- A monochromatic block sequence `g` gives a positive Hindman solution `Set.range g`. -/
theorem isHindmanSolution_range_of_blockSeq {r : ℕ} {c : ℕ → Fin r} {g : ℕ → ℕ}
    (hg : IsBlockSeq g) (hmono : ∀ e > 0, c (evalMask g e) = c (g 0)) :
    (∀ x ∈ Set.range g, 0 < x) ∧ Combinatorics.IsHindmanSolution c (Set.range g) := by
  refine ⟨by rintro _ ⟨k, rfl⟩; exact hg.pos k, ?_⟩
  rw [Combinatorics.isHindmanSolution_iff]
  refine ⟨Set.infinite_range_of_injective hg.strictMono.injective, c (g 0), fun x hx ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := (mem_finiteSums_range_iff hg x).mp hx
  exact hmono e he

/-! ### 2. Program combinators for `evalMask` and finite block-ordered unions -/

private lemma primrec_twoPow : Primrec fun k : ℕ ↦ 2 ^ k :=
  Primrec.nat_pow.comp (Primrec.const 2) Primrec.id

/-- Query-free program computing the identity block sequence `k ↦ 2 ^ k`. -/
noncomputable def twoPowSeqCode : Code :=
  primCode primrec_twoPow

@[simp]
theorem eval_twoPowSeqCode (O : ℕ →. ℕ) (k : ℕ) :
    Code.eval O twoPowSeqCode k = Part.some (2 ^ k) :=
  eval_primCode primrec_twoPow O k

private lemma primrec_bitIndices_enc : Primrec fun e : ℕ ↦ encode e.bitIndices :=
  Primrec.encode.comp Primrec.nat_bitIndices

private lemma primrec_sndListSum : Primrec fun p : ℕ ↦ (ofNat (List ℕ) p.unpair.2).sum :=
  Primrec.list_sum ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair))

/-- Given a program `eg` computing `g : ℕ → ℕ`, returns a program computing `e ↦ evalMask g e`. -/
noncomputable def evalMaskCode (eg : Code) : Code :=
  queryBatchCode (primCode primrec_bitIndices_enc) (primCode primrec_sndListSum) eg

/-- `evalMaskCode` is primitive recursive. -/
theorem primrec_evalMaskCode : Primrec evalMaskCode :=
  primrec_queryBatchCode.comp
    (Primrec.pair (Primrec.const (primCode primrec_bitIndices_enc, primCode primrec_sndListSum))
      Primrec.id)

/-- Semantic correctness of `evalMaskCode` relative to any set oracle `Z`. -/
theorem eval_evalMaskCode {Z : Set ℕ} {eg : Code} {g : ℕ → ℕ}
    (hg : ∀ k, Code.eval Z.oracle eg k = Part.some (g k)) (e : ℕ) :
    Code.eval Z.oracle (evalMaskCode eg) e = Part.some (evalMask g e) := by
  refine eval_queryBatchCode (q := e.bitIndices) (f := g) ?_ (fun u _ ↦ hg u) ?_
  · exact eval_primCode primrec_bitIndices_enc Z.oracle e
  · rw [eval_primCode, Nat.unpair_pair, ofNat_encode, evalMask]

/-- Compose two block-sequence programs `eT` and `eg` to compute `i ↦ evalMask T (g i)`. -/
noncomputable def compBlockSeqCode (eT eg : Code) : Code :=
  Code.comp (evalMaskCode eT) eg

/-- `compBlockSeqCode` is primitive recursive. -/
theorem primrec₂_compBlockSeqCode : Primrec₂ compBlockSeqCode :=
  Code.primrec₂_comp.comp (primrec_evalMaskCode.comp Primrec.fst) Primrec.snd

/-- Semantic correctness of `compBlockSeqCode`. -/
theorem eval_compBlockSeqCode {Z : Set ℕ} {eT eg : Code} {T g : ℕ → ℕ}
    (hT : ∀ k, Code.eval Z.oracle eT k = Part.some (T k))
    (hg : ∀ k, Code.eval Z.oracle eg k = Part.some (g k)) (i : ℕ) :
    Code.eval Z.oracle (compBlockSeqCode eT eg) i = Part.some (evalMask T (g i)) := by
  rw [compBlockSeqCode, Code.eval_comp, hg i, pfun_bind_some, eval_evalMaskCode hT]

/-- All nonempty sums of sublists of `D : List ℕ`, indexed by positive bit-masks
`1 ≤ e < 2 ^ D.length`. -/
def blockNU (D : List ℕ) : List ℕ :=
  (List.range (2 ^ D.length - 1)).map fun i ↦
    ((i + 1).bitIndices.map fun j ↦ D.getD j 0).sum

/-- `blockNU` is primitive recursive. -/
theorem primrec_blockNU : Primrec blockNU := by
  have hlen : Primrec fun D : List ℕ ↦ 2 ^ D.length - 1 :=
    Primrec.nat_sub.comp (Primrec.nat_pow.comp (Primrec.const 2) Primrec.list_length)
      (Primrec.const 1)
  have hterm : Primrec₂ fun (D : List ℕ) (i : ℕ) ↦
      ((i + 1).bitIndices.map fun j ↦ D.getD j 0).sum := by
    have hbits : Primrec fun p : List ℕ × ℕ ↦ (p.2 + 1).bitIndices :=
      Primrec.nat_bitIndices.comp (Primrec.succ.comp Primrec.snd)
    have hmap : Primrec fun p : List ℕ × ℕ ↦ (p.2 + 1).bitIndices.map fun j ↦ p.1.getD j 0 :=
      Primrec.list_map hbits ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
        Primrec.snd).to₂
    exact Primrec.list_sum hmap
  exact Primrec.list_map (Primrec.list_range.comp hlen) hterm

/-- Membership characterization of `blockNU D`. -/
theorem mem_blockNU_iff {D : List ℕ} {x : ℕ} :
    x ∈ blockNU D ↔
      ∃ e, 0 < e ∧ e < 2 ^ D.length ∧ x = (e.bitIndices.map fun j ↦ D.getD j 0).sum := by
  simp only [blockNU, List.mem_map, List.mem_range]
  have hpow : 1 ≤ 2 ^ D.length := Nat.one_le_two_pow
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + 1, Nat.succ_pos i, by omega, rfl⟩
  · rintro ⟨e, he, hlt, rfl⟩
    refine ⟨e - 1, by omega, ?_⟩
    have h1 : e - 1 + 1 = e := by omega
    rw [h1]

/-- For a block sequence `g` and `e > 0`, `evalMask g e` belongs to `blockNU` of the prefix of
length `Nat.log 2 e + 1`. -/
theorem evalMask_mem_blockNU_ofFn (g : ℕ → ℕ) {e : ℕ} (he : 0 < e) :
    evalMask g e ∈ blockNU (List.ofFn fun i : Fin (Nat.log 2 e + 1) ↦ g i) := by
  rw [mem_blockNU_iff]
  refine ⟨e, he, by simpa using Nat.lt_pow_succ_log_self (by decide) e, ?_⟩
  rw [evalMask]
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  have hj_lt : j < Nat.log 2 e + 1 := Nat.lt_succ_of_le (le_log_two_of_mem_bitIndices hj)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj_lt),
    Option.getD_some, List.getElem_ofFn]

/-- Strict upper bit-length bound for all entries of a list `L : List ℕ`. -/
def listBitBound (L : List ℕ) : ℕ :=
  L.foldl (fun acc x ↦ max acc (Nat.log 2 x + 1)) 0

/-- `listBitBound` is primitive recursive. -/
theorem primrec_listBitBound : Primrec listBitBound :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (primrec_log_two.comp (Primrec.snd.comp Primrec.snd)))).to₂

private lemma le_foldl_max_log (L : List ℕ) (init : ℕ) :
    init ≤ L.foldl (fun acc x ↦ max acc (Nat.log 2 x + 1)) init ∧
    ∀ x ∈ L, Nat.log 2 x + 1 ≤ L.foldl (fun acc x ↦ max acc (Nat.log 2 x + 1)) init := by
  induction L generalizing init with
  | nil => exact ⟨le_rfl, fun _ hx ↦ absurd hx List.not_mem_nil⟩
  | cons a rest ih =>
    obtain ⟨h1, h2⟩ := ih (max init (Nat.log 2 a + 1))
    refine ⟨(le_max_left _ _).trans h1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact (le_max_right _ _).trans h1
    · exact h2 x hxr

theorem log_succ_le_listBitBound {L : List ℕ} {x : ℕ} (hx : x ∈ L) :
    Nat.log 2 x + 1 ≤ listBitBound L :=
  (le_foldl_max_log L 0).2 x hx

/-- Decidable primitive recursive predicate asserting that `D` is a nonempty block-ordered list
of positive integers whose lowest bit is at least `M`. -/
def isBlockListAbove (M : ℕ) (D : List ℕ) : Bool :=
  decide (D ≠ []) &&
  D.all (fun x ↦ decide (0 < x)) &&
  decide (D.getD 0 0 % 2 ^ M = 0) &&
  (List.range (D.length - 1)).all fun i ↦
    decide (D.getD (i + 1) 0 % 2 ^ (Nat.log 2 (D.getD i 0) + 1) = 0)

/-- `isBlockListAbove` is primitive recursive in `(M, D)`. -/
theorem primrec₂_isBlockListAbove : Primrec₂ isBlockListAbove := by
  have hne : Primrec fun p : ℕ × List ℕ ↦ decide (p.2 ≠ []) :=
    (Primrec.not.comp (Primrec.beq.comp Primrec.snd (Primrec.const []))).of_eq fun p ↦ by
      cases p.2 <;> simp
  have hpos : Primrec fun p : ℕ × List ℕ ↦ p.2.all (fun x ↦ decide (0 < x)) :=
    Primrec.list_all Primrec.snd
      ((PrimrecRel.decide (R := (· < ·)) Primrec.nat_lt).comp (Primrec.const 0) Primrec.snd).to₂
  have hM : Primrec fun p : ℕ × List ℕ ↦ decide (p.2.getD 0 0 % 2 ^ p.1 = 0) :=
    (PrimrecRel.decide (R := (· = ·)) Primrec.eq).comp
      (Primrec.nat_mod.comp ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0))
        (Primrec.nat_pow.comp (Primrec.const 2) Primrec.fst))
      (Primrec.const 0)
  have hstep : Primrec₂ fun (p : ℕ × List ℕ) (i : ℕ) ↦
      decide (p.2.getD (i + 1) 0 % 2 ^ (Nat.log 2 (p.2.getD i 0) + 1) = 0) := by
    have hD : Primrec fun q : (ℕ × List ℕ) × ℕ ↦ q.1.2 := Primrec.snd.comp Primrec.fst
    have hi : Primrec fun q : (ℕ × List ℕ) × ℕ ↦ q.2 := Primrec.snd
    have ha : Primrec fun q : (ℕ × List ℕ) × ℕ ↦ q.1.2.getD (q.2 + 1) 0 :=
      (Primrec.list_getD 0).comp hD (Primrec.succ.comp hi)
    have hb : Primrec fun q : (ℕ × List ℕ) × ℕ ↦ 2 ^ (Nat.log 2 (q.1.2.getD q.2 0) + 1) :=
      Primrec.nat_pow.comp (Primrec.const 2)
        (Primrec.succ.comp (primrec_log_two.comp ((Primrec.list_getD 0).comp hD hi)))
    exact (PrimrecRel.decide (R := (· = ·)) Primrec.eq).comp
      (Primrec.nat_mod.comp ha hb) (Primrec.const 0)
  have hall : Primrec fun p : ℕ × List ℕ ↦
      (List.range (p.2.length - 1)).all fun i ↦
        decide (p.2.getD (i + 1) 0 % 2 ^ (Nat.log 2 (p.2.getD i 0) + 1) = 0) :=
    Primrec.list_all
      (Primrec.list_range.comp (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.const 1)))
      hstep
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hne hpos) hM) hall

/-- Characterization of `isBlockListAbove M D = true`. -/
theorem isBlockListAbove_eq_true_iff {M : ℕ} {D : List ℕ} :
    isBlockListAbove M D = true ↔
      D ≠ [] ∧ (∀ x ∈ D, 0 < x) ∧ M ≤ padicValNat 2 (D.getD 0 0) ∧
      ∀ i (hi : i + 1 < D.length), Nat.log 2 D[i] < padicValNat 2 D[i + 1] := by
  simp only [isBlockListAbove, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨⟨⟨hne, hpos⟩, hM⟩, hstep⟩
    have h0pos : 0 < D.getD 0 0 := by
      have hlen : 0 < D.length := List.length_pos_of_ne_nil hne
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      exact hpos D[0] (List.getElem_mem hlen)
    refine ⟨hne, hpos, (two_pow_dvd_iff_le_padicValNat h0pos.ne').mp (Nat.dvd_of_mod_eq_zero hM),
      fun i hi ↦ ?_⟩
    have hi' : i < D.length - 1 := by omega
    have hdiv := Nat.dvd_of_mod_eq_zero (hstep i hi')
    have hg1 : D.getD (i + 1) 0 = D[i + 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hg0 : D.getD i 0 = D[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hg1, hg0] at hdiv
    have hpos1 : 0 < D[i + 1] := hpos D[i + 1] (List.getElem_mem hi)
    exact (two_pow_dvd_iff_le_padicValNat hpos1.ne').mp hdiv
  · rintro ⟨hne, hpos, hM, hstep⟩
    have h0pos : 0 < D.getD 0 0 := by
      have hlen : 0 < D.length := List.length_pos_of_ne_nil hne
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      exact hpos D[0] (List.getElem_mem hlen)
    refine ⟨⟨⟨hne, hpos⟩,
      Nat.mod_eq_zero_of_dvd ((two_pow_dvd_iff_le_padicValNat h0pos.ne').mpr hM)⟩, fun i hi ↦ ?_⟩
    have hi' : i + 1 < D.length := by omega
    have hg1 : D.getD (i + 1) 0 = D[i + 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    have hg0 : D.getD i 0 = D[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hg1, hg0]
    have hpos1 : 0 < D[i + 1] := hpos D[i + 1] (List.getElem_mem hi')
    exact Nat.mod_eq_zero_of_dvd ((two_pow_dvd_iff_le_padicValNat hpos1.ne').mpr (hstep i hi'))

theorem isBlockListAbove_singleton_two_pow (M : ℕ) : isBlockListAbove M [2 ^ M] = true := by
  rw [isBlockListAbove_eq_true_iff]
  refine ⟨List.cons_ne_nil _ _, fun x hx ↦ ?_, ?_, fun i hi ↦ by simp at hi⟩
  · simp only [List.mem_singleton] at hx; subst hx; positivity
  · simp [padicValNat_two_pow]

theorem isBlockListAbove_append_singleton {M s : ℕ} {D : List ℕ}
    (hD : isBlockListAbove M D = true) (hs : 0 < s)
    (hdvd : 2 ^ max M (listBitBound D) ∣ s) :
    isBlockListAbove M (D ++ [s]) = true := by
  obtain ⟨hne, hpos, hM, hstep⟩ := isBlockListAbove_eq_true_iff.mp hD
  rw [isBlockListAbove_eq_true_iff]
  refine ⟨by simp, fun x hx ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact hpos x h
    · simp only [List.mem_singleton] at h; exact h ▸ hs
  · have hlen : 0 < D.length := List.length_pos_of_ne_nil hne
    have h0 : (D ++ [s]).getD 0 0 = D.getD 0 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
    rwa [h0]
  · simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · simpa [List.getElem_append_left hlt, List.getElem_append_left (by omega : i < D.length)]
        using hstep i hlt
    · have hiD : i < D.length := by omega
      have hbd : Nat.log 2 D[i] + 1 ≤ max M (listBitBound D) :=
        (log_succ_le_listBitBound (List.getElem_mem hiD)).trans (le_max_right _ _)
      have hdvd' : 2 ^ (Nat.log 2 D[i] + 1) ∣ s :=
        (Nat.pow_dvd_pow 2 hbd).trans hdvd
      have hpad : Nat.log 2 D[i] < padicValNat 2 s :=
        (two_pow_dvd_iff_le_padicValNat hs.ne').mp hdvd'
      have hidx : i + 1 = D.length := by omega
      have hget1 : (D ++ [s])[i + 1]'(by simp; omega) = s := by
        rw [List.getElem_append_right (by omega)]
        simp [hidx]
      simpa [List.getElem_append_left hiD, hget1] using hpad

private lemma isBlockListAbove_log_lt {M : ℕ} {D : List ℕ} (hD : isBlockListAbove M D = true)
    {i j : ℕ} (hij : i < j) (hj : j < D.length) :
    Nat.log 2 D[i] < padicValNat 2 D[j] := by
  obtain ⟨-, hpos, -, hstep⟩ := isBlockListAbove_eq_true_iff.mp hD
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
    · have hj_lt : j < D.length := by omega
      exact (ih hlt hj_lt).trans_le
        ((padicValNat_two_le_log_two (hpos D[j] (List.getElem_mem hj_lt))).trans (hstep j hj).le)
    · exact hstep i hj

/-- Every element of `blockNU D` for `isBlockListAbove M D` is positive, divisible by `2 ^ M`,
and strictly less than `2 ^ listBitBound D`. -/
theorem blockNU_props_of_isBlockListAbove {M : ℕ} {D : List ℕ}
    (hD : isBlockListAbove M D = true) {d : ℕ} (hd : d ∈ blockNU D) :
    0 < d ∧ 2 ^ M ∣ d ∧ Nat.log 2 d < listBitBound D := by
  obtain ⟨hne, hpos, hM, -⟩ := isBlockListAbove_eq_true_iff.mp hD
  obtain ⟨e, he, hlt, rfl⟩ := mem_blockNU_iff.mp hd
  have hbits_lt : ∀ j ∈ e.bitIndices, j < D.length := fun j hj ↦
    (le_log_two_of_mem_bitIndices hj).trans_lt ((lt_two_pow_iff_log_lt he).mp hlt)
  suffices ∀ l : List ℕ, (hlne : l ≠ []) → l.Pairwise (· < ·) → (hlb : ∀ j ∈ l, j < D.length) →
      let s := (l.map fun j ↦ D.getD j 0).sum
      0 < s ∧ padicValNat 2 s = padicValNat 2 (D.getD (l.head hlne) 0) ∧
        Nat.log 2 s < listBitBound D by
    have hlne := bitIndices_ne_nil_of_pos he
    obtain ⟨h1, h2, h3⟩ := this e.bitIndices hlne
      (List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted) hbits_lt
    have hhd_lt : e.bitIndices.head hlne < D.length := hbits_lt _ (List.head_mem hlne)
    have hMa : M ≤ padicValNat 2 (D.getD (e.bitIndices.head hlne) 0) := by
      rcases Nat.eq_zero_or_pos (e.bitIndices.head hlne) with h0 | hpos_hd
      · rwa [h0]
      · have h0len : 0 < D.length := List.length_pos_of_ne_nil hne
        have h0eq : D.getD 0 0 = D[0] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0len, Option.getD_some]
        have hhdeq : D.getD (e.bitIndices.head hlne) 0 = D[e.bitIndices.head hlne] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhd_lt, Option.getD_some]
        rw [h0eq] at hM
        rw [hhdeq]
        exact hM.trans ((padicValNat_two_le_log_two (hpos D[0] (List.getElem_mem h0len))).trans
          (isBlockListAbove_log_lt hD hpos_hd hhd_lt).le)
    rw [← h2] at hMa
    exact ⟨h1, (two_pow_dvd_iff_le_padicValNat h1.ne').mpr hMa, h3⟩
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a tail ih =>
    intro _ hp hlb
    have ha : a < D.length := hlb a List.mem_cons_self
    have hga : D.getD a 0 = D[a] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
    have hpa : 0 < D[a] := hpos D[a] (List.getElem_mem ha)
    rcases tail with _ | ⟨b, rest⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.head_cons, hga]
      exact ⟨hpa, trivial, log_succ_le_listBitBound (List.getElem_mem ha)⟩
    · rw [List.pairwise_cons] at hp
      have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
      have hlb' : ∀ j ∈ b :: rest, j < D.length := fun j hj ↦ hlb j (List.mem_cons_of_mem a hj)
      obtain ⟨hpos', hpad', hlog'⟩ := ih hne' hp.2 hlb'
      have hb : b < D.length := hlb' b List.mem_cons_self
      have hgb : D.getD b 0 = D[b] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
      have hlt_ab : Nat.log 2 D[a] < padicValNat 2 ((b :: rest).map fun j ↦ D.getD j 0).sum := by
        rw [hpad', List.head_cons, hgb]
        exact isBlockListAbove_log_lt hD (hp.1 b List.mem_cons_self) hb
      rw [List.map_cons, List.sum_cons, hga, List.head_cons, hga]
      refine ⟨Nat.add_pos_left hpa _, padicValNat_add_of_log_lt hpa hpos' hlt_ab, ?_⟩
      rw [log_add_of_log_lt hpos' hlt_ab]
      exact hlog'

/-- Decomposition of `blockNU (D ++ [s])` into `blockNU D`, `{s}`, and `blockNU D + s`. -/
theorem mem_blockNU_append_singleton_iff {D : List ℕ} {s x : ℕ} :
    x ∈ blockNU (D ++ [s]) ↔ x ∈ blockNU D ∨ x = s ∨ ∃ d ∈ blockNU D, x = d + s := by
  constructor
  · intro hx
    obtain ⟨e, he, hlt, rfl⟩ := mem_blockNU_iff.mp hx
    simp only [List.length_append, List.length_singleton, pow_succ] at hlt
    let N : ℕ := 2 ^ D.length
    have hN : 0 < N := by positivity
    let r : ℕ := e % N
    let q : ℕ := e / N
    have heq : e = r + N * q := by
      have hdm := Nat.div_add_mod e N
      dsimp only [r, q]; omega
    have hq_lt : q < 2 := (Nat.div_lt_iff_lt_mul hN).mpr (by dsimp only [N]; omega)
    have hr_lt : r < N := Nat.mod_lt e hN
    have hget_left : ∀ j < D.length, (D ++ [s]).getD j 0 = D.getD j 0 := fun j hj ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    have hget_last : (D ++ [s]).getD D.length 0 = s := by
      simp [List.getD_eq_getElem?_getD]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq_lt) with hq0 | hq1
    · left
      rw [hq0, mul_zero, add_zero] at heq
      have he_lt : e < 2 ^ D.length := heq ▸ hr_lt
      rw [mem_blockNU_iff]
      refine ⟨e, he, he_lt, ?_⟩
      congr 1
      refine List.map_congr_left fun j hj ↦ hget_left j ?_
      exact (le_log_two_of_mem_bitIndices hj).trans_lt ((lt_two_pow_iff_log_lt he).mp he_lt)
    · rw [hq1, mul_one] at heq
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · right; left
        have he_eq : e = 2 ^ D.length := by rw [hr0, zero_add] at heq; exact heq
        simp [he_eq]
      · right; right
        have he_eq : e = r + 2 ^ D.length := heq
        have hlt_log : Nat.log 2 r < padicValNat 2 (2 ^ D.length) := by
          rw [padicValNat_two_pow]
          exact (lt_two_pow_iff_log_lt hr_pos).mp hr_lt
        have hbits : e.bitIndices = r.bitIndices ++ [D.length] := by
          rw [he_eq, bitIndices_add_of_log_lt_padicValNat (by positivity) hlt_log,
            Nat.bitIndices_two_pow]
        refine ⟨(r.bitIndices.map fun j ↦ D.getD j 0).sum,
          mem_blockNU_iff.mpr ⟨r, hr_pos, hr_lt, rfl⟩, ?_⟩
        rw [hbits, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          hget_last]
        congr 2
        refine List.map_congr_left fun j hj ↦ hget_left j ?_
        exact (le_log_two_of_mem_bitIndices hj).trans_lt ((lt_two_pow_iff_log_lt hr_pos).mp hr_lt)
  · rintro (h | rfl | ⟨d, hd, rfl⟩)
    · obtain ⟨e, he, hlt, rfl⟩ := mem_blockNU_iff.mp h
      rw [mem_blockNU_iff]
      refine ⟨e, he, hlt.trans (by simp [pow_succ]), ?_⟩
      congr 1
      refine List.map_congr_left fun j hj ↦ ?_
      have hj_lt : j < D.length :=
        (le_log_two_of_mem_bitIndices hj).trans_lt ((lt_two_pow_iff_log_lt he).mp hlt)
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj_lt]
    · rw [mem_blockNU_iff]
      refine ⟨2 ^ D.length, by positivity, by simp [pow_succ], ?_⟩
      simp [List.getD_eq_getElem?_getD]
    · obtain ⟨r, hr, hlt, rfl⟩ := mem_blockNU_iff.mp hd
      rw [mem_blockNU_iff]
      refine ⟨r + 2 ^ D.length, by positivity, by simp [pow_succ]; omega, ?_⟩
      have hlt_log : Nat.log 2 r < padicValNat 2 (2 ^ D.length) := by
        rw [padicValNat_two_pow]
        exact (lt_two_pow_iff_log_lt hr).mp hlt
      rw [bitIndices_add_of_log_lt_padicValNat (by positivity) hlt_log, Nat.bitIndices_two_pow,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      congr 2
      refine List.map_congr_left fun j hj ↦ ?_
      have hj_lt : j < D.length :=
        (le_log_two_of_mem_bitIndices hj).trans_lt ((lt_two_pow_iff_log_lt hr).mp hlt)
      simp [List.getElem?_append_left hj_lt]

end PaperLib.Computability

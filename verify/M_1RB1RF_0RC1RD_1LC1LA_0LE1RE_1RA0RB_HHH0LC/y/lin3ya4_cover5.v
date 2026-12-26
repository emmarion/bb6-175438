(* lin3ya4_cover5, by hand (stage lin3ya4): THE CHILD COVER WITHOUT KID_occ_one (after lin3ya4_cover4.kid_or_gap4).   X = 4^P, A = 12P+16+4 contact.
   kid_low_one : C = 1 mod 4, 16 X < A, 15 A <= 352 X: the merge of the line's retry band, read by the child (lin3ya4_low0).
   kid_or_gap5 : NOTHING ASSUMED: the machine's step kidStep, or KIDGAP5.  The occupied root at C = 1 mod 4 is left with KID_mid_one only.
   gap5_sub : KIDGAP5 implies KIDGAP4.   gap5_false96, gap5_false288.
   No level cap, no number test as a premise.  Not a statement that the machine never halts, and it does not say that a level in a gap fails. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3ya0_width lin3ya0_free lin3ya1_cond lin3ya1_gaps lin3xw1_two lin3ex1_levels lin3x05_guard lin3e223_place lin3e671_law lin3e259_index lin3f27_link lin3i22_rear lin3v05_end lin3xu0_row lin3xv7_cover lin3xw8_cover lin3xw8b_cover lin3ya4_prod lin3ya4_rear4 lin3ya4_occ0 lin3ya4_low0.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xw1_cover lin3ya4_cover2 lin3ya4_cover3 lin3ya4_cover4.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation upperP := lin3e223_place.upperP.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation A k := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Local Opaque lin3e671_law.rootDate.
Definition KIDROOT5 (k:nat) : Prop := KID_mid_one k \/ lin3xw8_cover.GAP_occ_three6 k \/ lin3xw8b_cover.GAP_cell_thin7 k \/ KID_miss_thin k.
Definition KIDGAP5 (k:nat) : Prop := KIDSTOP2 k \/ KIDROWS k \/ KIDTWO k \/ KIDROOT5 k.
Theorem gap5_sub k : KIDGAP5 k -> KIDGAP4 k.
Proof. unfold KIDGAP5,KIDROOT5,KIDGAP4,KIDROOT4. tauto. Qed.
Section Kid.
Context {wdt:lin3ya0_width.Width}.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis K4 : k mod 4=0.
Theorem kid_low_one : C mod 4=1 -> (16*X k<A k)%Z -> (15*A k<=352*X k)%Z -> Step n0 z \/ lin3ya4_rear4.REARGAP k \/ KIDROWS k \/ KIDTWO k.
Proof.
 intros M Lo Hi. pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k K) as Pk. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _). unfold KIDTWO.
 destruct (lin3ya4_low0.law_low n0 z Kz M Lo Hi) as (X6 & Cap & Ro).
 destruct (lin3ya4_rear4.rear_cover n z Kz K4 Pk) as [(hh & cb & St)|G];[|right;left;exact G].
 destruct (kid_rows_cover n0 z Kz Z1) as [(G & Rw)|R];[|right;right;left;exact R].
 destruct (kind_dec (kindOf k 0) Carry) as [Cy|Nc];[right;right;right;left;exact (proj1 (kind_carry _ _) Cy)|].
 destruct (Nat.lt_ge_cases (rM k 0) (rU k 0+5)) as [Nr|Far];[right;right;right;right;exact Nr|].
 destruct (lin3xw1_two.two_kid n z Kz G Nc Far) as (mg & fr3 & Mg & Two). left. intros src Start Nx.
 exact (lin3ya4_occ0.gen_sweep n0 z hh cb _ _ _ mg fr3 src Kz K4 Z1 C12 Cq (lin3ya4_occ0.sweep_occ k K Pk (lin3xv7_cover.odd_one _ M) Cap) Ro (lin3ya4_low0.read_low k K C12 M X6) ltac:(lia) St Two (Rw _ _ mg fr3 Mg (lin3xw1_two.two_ok k K G Nc Far)) Start Nx).
Qed.
End Kid.
(* AT THE CHAIN'S WIDTH *)
Local Existing Instance lin3ya0_width.w1024.
Theorem kid_or_gap5 n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=0 -> lin3ya1_cond.kidStep n0 z \/ KIDGAP5 (level (S n0)).
Proof.
 intros Kz Z1 K4. destruct (kid_or_gap4 n0 z Kz Z1 K4) as [S|G];[left;exact S|]. unfold KIDGAP4,KIDROOT4 in G. unfold KIDGAP5,KIDROOT5.
 destruct G as [G|[G|[G|[G|[G|G]]]]];try tauto.
 destruct G as ((M & (Lo & _) & _) & Hi). destruct (kid_low_one n0 z Kz Z1 K4 M Lo Hi) as [H|H];[|unfold KIDSTOP2;unfold lin3ya4_rear4.REARGAP in H;tauto].
 left. intros src Start En. destruct (H src Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)].
Qed.
Theorem child_step5 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP5 k.
Proof.
 intros K K4. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia).
 destruct (kid_or_gap5 (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4)) as [H|H];[left;exact (lin3ya1_cond.kid_stepAt k K K4 H)|right;rewrite E in H;exact H].
Qed.
Theorem gap5_false96 : ~KIDGAP5 96. Proof. intro G. exact (gap4_false96 (gap5_sub _ G)). Qed.
Theorem gap5_false288 : ~KIDGAP5 288. Proof. intro G. exact (gap4_false288 (gap5_sub _ G)). Qed.

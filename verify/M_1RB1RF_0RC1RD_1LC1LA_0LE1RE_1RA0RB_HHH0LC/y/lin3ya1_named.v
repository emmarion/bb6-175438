(* lin3ya1_named (stage lin3ya1, by hand): THE CONDITIONAL THEOREM WITH ONE HYPOTHESIS: the root and rows of the LINE.
   Pinch and fold: level step or regGap (lin3ya1_open.reg_or_gap), nothing assumed.
   Child: level step or a named gap (child_or_gap), nothing assumed.  The stop is lin3ya5's kid_cover_quad (kidGap5), what follows it lin3xw1's kid_rest_cover (KIDGAP), here split in kidTape (gaps of the tape laws) and rowDate.
     WARNING on the stop: StopM is three implications from the class of the root; where the root has none of those classes StopM holds for EVERY hh, cb (stopM_empty) and the stop cover says nothing.
     The theorem is not weakened by that: such a level (missing root) is in the gap KID_miss, a part of kidTape (lin3xw1_cover.parts_not_miss).  Do not count the child's stop as covered there.
   Line: the stop is covered by lin3xw5 with lin3ya9's cut of CrossFour: one of three endings, or lineGap4 (LINE_two, LINE_four_low, LINE_quad, LINE_lean).  What follows an ending is OWED: lineRests GT, whose every branch concludes stepFrom, a run of the machine, or the free gap GT.
     (lin3ya1_open.owesK asked lineOwes GL GT over LineStop; replaced here.)
   rowDate is NOT a tape gap: number facts about the dates of the rows (Q38) that nobody has proved.  It stands apart in the child's list and in regGap.
   The theorems hold for any sound lists R, L of checkers (soundR, soundL), so a longer list needs no new proof; checkR, checkL are the instance given here.
   A reduction.  Nothing here says that a gap is empty, or that the machine never halts.  No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith ZArith Lia.
From L3 Require lin3ya8_z_xu1_kid lin3ya5_cover lin3e699_guard lin3e695_law lin3e696_last lin3e670_initial lin3e671_law lin3x05_guard lin3e9_unit lin3e41_tow lin3e257_measured lin3xv6_cover lin3xw3_cover lin3xw1_cover.
From L3 Require Import lin3r_rules lin3e221_loop lin3ex1_levels lin3xw5_use lin3ya9_lcover lin3ya1_cond lin3ya1_parts lin3ya1_gaps lin3ya1_all lin3ya1_open.
Local Open Scope nat_scope.
Theorem stopM_empty n hh cb : let k:=level n in let C:=lin3e671_law.rootDate k in
 ~lin3e695_law.rootFirst k C -> ~lin3e696_last.rootFull k C -> ~lin3e670_initial.rootEmpty k C ->
 ~(C mod 2=1 /\ (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z) -> lin3ya8_z_xu1_kid.StopM n hh cb.
Proof. intros k C NF NU NE NO. unfold lin3ya8_z_xu1_kid.StopM. cbv zeta. split;[intros [R|[R|R]] _;exfalso;[exact (NF R)|exact (NU R)|exact (NE R)]|]. split;[intros O Ca _;exfalso;exact (NO (conj O Ca))|intro R;exfalso;exact (NF R)]. Qed.
(* 1. THE CHILD *)
Definition kidRow (k:nat) : Prop := (* rows three and up *)
 lin3xw1_cover.KID_lean k            (* some row's price between AP and its toll *)
 \/ lin3xv6_cover.GAP_edge k          (* an unpaid row one date short of a tie *)
 \/ lin3xv6_cover.GAP_spent_high k    (* unpaid at 2 mod 4, charge above the law *)
 \/ lin3xv6_cover.GAP_carry_high k    (* unpaid at 0 mod 4, price above the law *)
 \/ lin3xw1_cover.KID_three_even k    (* row three unpaid at an even date *)
 \/ lin3xw1_cover.KID_carry_up k.     (* row four or higher unpaid at 0 mod 4 *)
Definition kidTape (k:nat) : Prop := kidRow k
 \/ lin3xw1_cover.KIDTWO k            (* row two unpaid at 0 mod 4, or fewer than five dates before its mark *)
 \/ lin3xw1_cover.KIDROOT k           (* occupied root outside the proved bands; root behind the shorter child; missing root (KID_miss: there the stop is not covered either) *)
 \/ lin3xw1_cover.KIDPAIR k.          (* occupied root at C = 3 mod 4 with row two not paid, or its marker 0 gone *)
Lemma kid_split k z : k=z+7 -> 1<=z -> lin3xw1_cover.KIDGAP k -> kidTape k \/ rowDate k.
Proof.
 intros Kz Z1 G. pose proof (lin3xw3_cover.date_two k z Kz Z1) as D. unfold lin3xw1_cover.KIDGAP,lin3xw1_cover.KIDROWS in G. unfold kidTape,kidRow,rowDate. tauto.
Qed.
Definition childGap (k:nat) : Prop := kidGap5 k \/ kidTape k \/ rowDate k.
Theorem child_or_gap k : 9<=k -> k mod 4=0 -> stepAt k \/ childGap k.
Proof.
 intros K M. assert (E:level (S (k-5))=k) by (unfold level;clear - K;lia).
 pose proof (owesK_step lin3xw1_cover.KIDGAP (fun _=>False) (fun _=>False) k K) as H.
 pose proof (lin3xw1_cover.kid_rest_cover (k-5) (k-7) ltac:(rewrite E;clear - K;lia) ltac:(clear - K;lia) ltac:(rewrite E;exact M)) as R. rewrite E in R.
 unfold owesK,namedGap in H. rewrite M in H. destruct (H R) as [S|[G|G]];[left;exact S|right;left;exact G|right;right;exact (kid_split k (k-7) ltac:(clear - K;lia) ltac:(clear - K;lia) G)].
Qed.
(* 2. EVERY LEVEL *)
Definition namedL (GT:nat->Prop) (k:nat) : Prop := match k mod 4 with 0 => childGap k | 1 => lineGap4 k \/ GT k | _ => regGap k end.
Theorem step_or_named GT k : 9<=k -> (k mod 4=1 -> lineRests GT k) -> stepAt k \/ namedL GT k.
Proof.
 intros K H. pose proof (child_or_gap k K) as Ch. pose proof (line_off_gaps4 GT k K) as Ln. pose proof (reg_or_gap k K) as Rg. pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B. unfold namedL.
 destruct (k mod 4) as [|[|m]];[exact (Ch eq_refl)|exact (Ln eq_refl (H eq_refl))|]. apply Rg. clear - B. lia.
Qed.
(* the levels that are not lines: no hypothesis at all *)
Corollary off_line k : 9<=k -> k mod 4<>1 -> stepAt k \/ childGap k \/ regGap k.
Proof. intros K M. destruct (step_or_named (fun _=>False) k K (fun E=>match M E with end)) as [S|G];[left;exact S|right]. unfold namedL in G. destruct (k mod 4) as [|[|m]];[left;exact G|destruct (M eq_refl)|right;exact G]. Qed.
(* 3. THE THEOREMS, for any sound lists *)
Section Lists.
Variables (R:checkerR) (L:checkerL).
Hypotheses (SR:soundR R) (SL:soundL L).
Lemma k_nine k : 287<=k -> 9<=k. Proof. exact (Nat.le_trans _ _ _ (proj1 (Nat.leb_le 9 287) eq_refl)). Qed.
(* what a halt would mean: some level from 287 on is in one of the named gaps *)
Theorem halt_in_named GT : (forall k,287<=k -> k mod 4=1 -> coverP R L k \/ stepAt k \/ lineRests GT k) -> halts tm c0 -> exists k,287<=k /\ namedL GT k.
Proof.
 intro H. apply (halt_in_gap _ R L SR SL). intros k K. destruct (Nat.eq_dec (k mod 4) 1) as [E|E].
 - destruct (H k K E) as [C|[C|C]];[left;exact C|right;left;exact C|right;exact (step_or_named GT k (k_nine k K) (fun _=>C))].
 - right. exact (step_or_named GT k (k_nine k K) (fun F=>match E F with end)).
Qed.
(* a level in a gap may be paid by a table or by its own step *)
Theorem never_halts_unless GT :
 (forall k,287<=k -> k mod 4=1 -> coverP R L k \/ stepAt k \/ lineRests GT k) -> (forall k,287<=k -> namedL GT k -> coverP R L k \/ stepAt k) -> ~halts tm c0.
Proof.
 intros H G Hh. destruct (halt_in_gap (fun _=>False) R L SR SL) as (k & _ & F);[|exact Hh|exact F]. intros k K.
 assert (O:coverP R L k \/ stepAt k \/ namedL GT k).
 { destruct (Nat.eq_dec (k mod 4) 1) as [E|E].
   - destruct (H k K E) as [C|[C|C]];[left;exact C|right;left;exact C|right;exact (step_or_named GT k (k_nine k K) (fun _=>C))].
   - right. exact (step_or_named GT k (k_nine k K) (fun F=>match E F with end)). }
 destruct O as [O|[O|O]];[left;exact O|right;left;exact O|]. destruct (G k K O) as [C|C];[left;exact C|right;left;exact C].
Qed.
End Lists.
(* the merged lists of lin3ya1_all *)
Definition halt_in_named_check := halt_in_named checkR checkL checkR_sound checkL_sound.
Definition never_halts_unless_check := never_halts_unless checkR checkL checkR_sound checkL_sound.

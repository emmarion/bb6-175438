(* lin3ya1_open (stage lin3ya1, by hand): PINCH AND FOLD WITH NOTHING ASSUMED.
   stop_new: a stop over the old pass base is a stop over the new one (the reserve is 9, below the constant 2^29).
   pinch_fold_or_gap, and reg_or_gap in the level k: for EVERY k >= 9 with k mod 4 = 2, 3: the level step, or k is in regGap, a finite list of named conditions on k alone.
     stop: stop_cover_all = lin3xv8_cover.stop_cover5_next with lin3ya5_side.quad_stop;  root and rows: lin3ya6_level.level_or_gap (over lin3xv7_cover's root ladder and lin3xv6_cover's rows cover).  No table, no root class left over, no K3, no K6.
   halt_in_named_gap: the conditional theorem; pinch and fold owe nothing, child and line as in lin3ya1_cover.
   rowDate is NOT a tape gap: it is number facts about the dates of the rows (Q38) that nobody has proved.  Nothing here says that a gap is empty, or that the machine never halts.  No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith ZArith Lia.
From L3 Require lin3xs6_rel lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3xs4_stop lin3ya3_z_xs4_stop lin3xv1_cover lin3xv1_next lin3xv2_cover lin3xv8_cover lin3xv6_cover lin3xv7_cover lin3ya6_class lin3ya6_level lin3ya8_z_xu1_kid lin3ya8_z_xv1_cover lin3xv1_kid lin3xv1_kidm lin3ya5_price lin3ya5_num lin3ya5_side lin3ya5_cover lin3xw3_cover lin3xs8_grest lin3e699_guard lin3e699_pin lin3e83_law lin3e671_law lin3x05_guard lin3e223_place.
From L3 Require Import lin3r_rules lin3e221_loop lin3ex1_levels lin3ya1_cond lin3ya1_parts lin3ya1_gaps lin3ya1_all lin3ya1_cover.
Local Open Scope nat_scope.
(* 1. old stops are new stops *)
Lemma front_new P fr q s : lin3h97_link.frontS 9 P fr q s -> lin3xs6_z_h97_link.frontS 9 P fr q s.
Proof. intro H. exact (proj2 (lin3xs6_rel.marginF_low 9 _ _ _ _ _ s ltac:(lia)) H). Qed.
Theorem stop_new n z mm : lin3xs4_stop.StopOK n z mm -> lin3ya3_z_xs4_stop.StopOK n z mm.
Proof.
 intros (M & fr & qe & h & L & Sz). exists M,fr,qe,h. split;[|exact Sz]. destruct L as [(E & P)|(E & W & P)];[left;split;[exact E|]|right;split;[exact E|split;[exact W|]]];
 intros rear c S;destruct (P rear c S) as (mid & R & Mt);exists mid;(split;[exact R|]);refine (lin3i03_meter.met_weaken _ _ _ _ _ _ _ Mt);intro s;apply front_new.
Qed.
(* 2. THE COMBINED STOP COVER: lin3xv8's nested late crossing and lin3ya5's fourth merge together *)
Local Notation quadLeft := lin3ya5_cover.quadLeft.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK.
Definition GAP_sliver (k:nat) : Prop := k mod 8=2 /\ (let s:=lin3xv1_next.sliver (k-4) in s 459998 460084 \/ s 460193 460201 \/ s 460310 460318 \/ s 460779 460787 \/ s 461248 461255)%Z /\
 ~lin3xs8_grest.restClear (k-4) (lastTurn k) /\ quadLeft k.
(* 3. THE LIST.  k is the level; every item is a condition on integers computed from k *)
Definition stopGap5 (k:nat) : Prop :=
 lin3xv1_cover.GAP_two k            (* CrossTwo between 60/13 and 19208/4091 *)
 \/ lin3xv8_cover.GAP_four_nest k     (* CrossFour in the same range, no late and no once-nested late window at any depth *)
 \/ (lin3xv1_cover.GAP_merge_four k /\ quadLeft k) (* MergeFour between 5 and 75/11, k mod 8 <> 2: the part the fourth-merge law leaves *)
 \/ lin3ya5_cover.GAP_odd k          (* MergeFour, k mod 8 = 2, near 5.1 *)
 \/ GAP_sliver k.                    (* the same, five slivers near 5.2, only where the short word has no room *)
Definition rootGap4 (k:nat) : Prop :=
 lin3xv2_cover.GAP_mid_one k        (* occupied root at C = 1 mod 4, between the low and high law *)
 \/ lin3xv7_cover.GAP_occ_three4 k    (* occupied root at C = 3 mod 4, two bands *)
 \/ lin3xv2_cover.GAP_miss_odd k      (* the root's price between AP and the toll, C odd *)
 \/ lin3xv2_cover.GAP_miss_even k.    (* the same, C even, above the lean band *)
Definition rowGap (k:nat) : Prop :=
 lin3xv6_cover.GAP_miss k           (* some row's price between AP and its toll *)
 \/ lin3xv6_cover.GAP_edge k          (* an unpaid row one date short of a tie *)
 \/ lin3xv6_cover.GAP_spent_high k    (* unpaid at 2 mod 4, charge above the law *)
 \/ lin3xv6_cover.GAP_carry_high k    (* unpaid at 0 mod 4, price above the law *)
 \/ lin3xv6_cover.GAP_two_tie k       (* row two is a tie *)
 \/ lin3xv6_cover.GAP_carry_up k      (* row four or higher unpaid at 0 mod 4 *)
 \/ lin3xv6_cover.GAP_carry_next k    (* row two or three unpaid at 0 mod 4, the row above it not paid *)
 \/ lin3xv6_cover.GAP_carry_tall k.   (* the same over a paid row whose marker 0 is gone *)
Definition rowDate (k:nat) : Prop := lin3xw3_cover.ROWGAP_date2 k. (* NOT a tape gap: unproved NUMBER facts about the rows' dates (Q38): GAP_low_cut, or not (NatLow and NatUp) *)
Definition againTall (k:nat) : Prop := let C:=lin3e671_law.rootDate k in (* C = 3 mod 4, occupied root: row two paid, raised, marker 0 gone *)
 C mod 4=3 /\ (4*lin3x05_guard.contact k<=23*4^Z.of_nat (lin3e223_place.upperP k))%Z /\ lin3xv6_cover.GAP_again_tall k.
Definition regGap (k:nat) : Prop := stopGap5 k \/ rootGap4 k \/ rowGap k \/ againTall k \/ rowDate k.
Lemma row_split k z : k=z+7 -> 1<=z -> lin3xv6_cover.ROWGAP k -> rowGap k \/ rowDate k.
Proof. intros Kz Z1 G. pose proof (lin3xw3_cover.date_two k z Kz Z1) as D. unfold lin3xv6_cover.ROWGAP in G. unfold rowGap,rowDate. tauto. Qed.
(* 4. the stop *)
Lemma odd_left n : let k:=level n in (0<2^pK k)%Z -> lin3xv1_next.NEXT_merge_four_odd n -> quadLeft k \/ lin3ya5_num.quadDrop (lin3ya5_side.sideOf k) k (lastTurn k).
Proof.
 intros k A0 (M & H). fold k in M,H. assert (B:(5*(1021*256*1021*measured k (lastTurn k))<2^pK k /\ 11*2^pK k<=75*(1021*256*1021*measured k (lastTurn k)))%Z).
 { destruct H as [H|[H|(H & _)]];unfold lin3xv1_next.sliver in H;fold k in H;clear - H A0;lia. }
 destruct (lin3ya5_cover.quad_or_left k B) as [Q|Q];[right|left];exact Q.
Qed.
Theorem stop_cover_all n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> lin3ya8_z_xv1_cover.StopAt n z \/ stopGap5 k.
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (Z.pow_pos_nonneg 2 (pK k) eq_refl ltac:(clear - P64;lia)) as A0. assert (En:k-4=n) by (unfold k,level;clear;lia).
 assert (Go:lin3ya5_num.quadDrop (lin3ya5_side.sideOf k) k (lastTurn k) -> lin3ya8_z_xv1_cover.StopAt n z) by (intro B;left;exact (lin3ya5_side.quad_stop n0 z Kz Z1 P64 Rt B)).
 unfold stopGap5. destruct (lin3xv8_cover.stop_cover5_next n0 z Kz Z1 P64 Rt) as [H|[H|[H|[H|H]]]];fold n in H;try (fold k in H).
 - left. destruct H as [H|(H1 & H2 & H)];[left;exact (stop_new _ _ _ H)|right;exact (conj H1 (conj H2 (stop_new _ _ _ H)))].
 - tauto.
 - tauto.
 - destruct (lin3ya5_cover.quad_or_left k (proj2 H)) as [B|B];[left;exact (Go B)|tauto].
 - destruct (odd_left n A0 H) as [Q|B];[|left;exact (Go B)]. fold k in Q. destruct H as (M & H). fold k in M,H. pose proof Q as (B1 & B2).
   destruct H as [(_ & H)|[(H & _)|(H & R)]].
   + right;right;right;right;left. exact (conj M (conj H B2)).
   + exfalso. unfold lin3ya5_side.sideOf in B1. rewrite M in B1. unfold lin3ya5_price.sideTop in B1. clear - B1 H A0. lia.
   + right;right;right;right;right. unfold GAP_sliver. rewrite En. exact (conj M (conj H (conj R Q))).
Qed.
Theorem stop_covered5 n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> stopC n0 z \/ stopGap5 (level (S n0)).
Proof.
 intros Kz Z1 M. destruct (stop_cover_all n0 z Kz Z1 (scale64 (level (S n0)) ltac:(clear - Kz;lia)) M) as [[H|(_ & _ & H)]|H];[left;eexists;exact H|left;eexists;exact H|right;exact H].
Qed.
(* 5. THE LEVEL, NO HYPOTHESIS on stop, root or rows (64 <= pK k holds at every such k, so it is not asked).
   A REDUCTION, not a proof that the machine never halts: it says what is left at a pinch or fold level.  Of the five parts of regGap, stopGap5, rootGap4, rowGap and againTall are gaps of the tape laws;
   rowDate is not: it is number facts that nobody has proved. *)
Theorem pinch_fold_or_gap n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> regStep n0 z \/ regGap (level (S n0)).
Proof.
 intros Kz Z1 M. unfold regGap. destruct (stop_covered5 n0 z Kz Z1 M) as [St|G];[|right;left;exact G].
 destruct (lin3ya6_level.level_or_gap n0 z Kz Z1 M (scale64 (level (S n0)) ltac:(clear - Kz;lia)) St) as [S|[G|[G|G]]].
 - left. exact S.
 - right;right;left. exact G.
 - right;right;right. destruct (row_split _ z Kz Z1 G) as [R|R];[left;exact R|right;right;exact R].
 - right;right;right;right;left. exact G.
Qed.
Theorem reg_or_gap k : 9<=k -> k mod 4=2 \/ k mod 4=3 -> stepAt k \/ regGap k.
Proof.
 intros K M. assert (E:level (S (k-5))=k) by (unfold level;clear - K;lia).
 destruct (pinch_fold_or_gap (k-5) (k-7) ltac:(rewrite E;clear - K;lia) ltac:(clear - K;lia) ltac:(rewrite E;exact M)) as [S|G];[left;exact (reg_stepAt k K M S)|right;rewrite E in G;exact G].
Qed.
(* 6. THE CONDITIONAL THEOREM, OLDER FORM.  Superseded by lin3ya1_named: there the child owes nothing and the line's stop is covered by lin3xw5.  Only the child and the line owe anything; GH, GL, GT are their free gaps.
   At owesK: StopM is three implications from the root's class; at a missing root none applies, StopM holds for every hh, cb (lin3ya1_named.stopM_empty), the stop is NOT covered there, and kidRest has to prove the step from nothing. *)
(* the child's stop with lin3ya5's fourth merge: four gaps *)
Definition kidGap5 (k:nat) : Prop := lin3xv1_kid.KID_two k \/ lin3xv1_cover.GAP_four k \/ (lin3xv1_kid.KID_merge_four k /\ quadLeft k) \/ lin3xv1_kidm.KID_toll k.
Definition owesK (GH GL GT:nat->Prop) (k:nat) : Prop := match k mod 4 with 0 => kidRest lin3ya8_z_xu1_kid.StopM (k-5) (k-7) \/ GH k | 1 => lineOwes GL GT k | _ => True end.
Definition namedGap (GH GL GT:nat->Prop) (k:nat) : Prop := match k mod 4 with 0 => kidGap5 k \/ GH k | 1 => GL k \/ GT k | _ => regGap k end.
Theorem owesK_step GH GL GT k : 9<=k -> owesK GH GL GT k -> stepAt k \/ namedGap GH GL GT k.
Proof.
 intros K H. assert (E:level (S (k-5))=k) by (unfold level;clear - K;lia).
 pose proof (owesR_step (fun _=>True) GH GL GT k K) as Old. pose proof (reg_or_gap k K) as New. pose proof (kid_stepAt k K) as Sk. pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B.
 unfold owesR,openGap in Old. unfold owesK,namedGap in *. destruct (k mod 4) as [|[|m]] eqn:M;[|exact (Old H)|].
 - pose proof (lin3ya5_cover.kid_cover_quad (S (k-5)) (k-7) ltac:(rewrite E;clear - K;lia) ltac:(rewrite E;exact M) (scale64 (level (S (k-5))) ltac:(rewrite E;clear - K;lia))) as A. rewrite E in A.
   destruct (kid_cover _ (k-5) (k-7) (kidGap5 k) (GH k) A H) as [S|G];[left;exact (Sk eq_refl S)|right;exact G].
 - apply New. clear - B. lia.
Qed.
Theorem halt_in_named_gap GH GL GT :
 (forall k,287<=k -> coverP checkR checkL k \/ stepAt k \/ owesK GH GL GT k) -> halts tm c0 -> exists k,287<=k /\ namedGap GH GL GT k.
Proof.
 intro H. apply (halt_in_gap _ checkR checkL checkR_sound checkL_sound). intros k K. destruct (H k K) as [C|[C|C]];[left;exact C|right;left;exact C|right].
 exact (owesK_step GH GL GT k (Nat.le_trans _ _ _ (proj1 (Nat.leb_le 9 287) eq_refl) K) C).
Qed.
(* the same, asking only the child and the line; a level in a gap may be paid by a table or by its own step *)
Corollary never_halts_unless_named GH GL GT :
 (forall k,287<=k -> k mod 4=0 \/ k mod 4=1 -> coverP checkR checkL k \/ stepAt k \/ owesK GH GL GT k) ->
 (forall k,287<=k -> namedGap GH GL GT k -> coverP checkR checkL k \/ stepAt k) -> ~halts tm c0.
Proof.
 intros H G. apply levels_never. intros k K. assert (K9:9<=k) by exact (Nat.le_trans _ _ _ (proj1 (Nat.leb_le 9 287) eq_refl) K).
 assert (O:coverP checkR checkL k \/ stepAt k \/ owesK GH GL GT k).
 { destruct (Nat.eq_dec (k mod 4) 0) as [E|E];[exact (H k K (or_introl E))|]. destruct (Nat.eq_dec (k mod 4) 1) as [E1|E1];[exact (H k K (or_intror E1))|].
   right;right. unfold owesK. destruct (k mod 4) as [|[|m]];[destruct (E eq_refl)|destruct (E1 eq_refl)|exact I]. }
 destruct O as [O|[O|O]];[left;exact O|right;exact O|]. destruct (owesK_step GH GL GT k K9 O) as [S|N];[right;exact S|exact (G k K N)].
Qed.

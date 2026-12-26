(* lin3xy7_cover, by hand (stage lin3xy7): THE CHILD'S ROWS LIST WITH GAP_missL AND GAP_edge SPLIT AND NARROWED BY lin3xy7_far.
   GAP_short : a row with date + 1 = deadline, unpaid, at j >= 3 (row five and up): rows two, three, four are never so (two_far, near_far). Its own gap; its law is lin3xz1's (all routes).
   GAP_missF : a row_missL row with date + 1 < deadline, priced under 8 X, or over 10.66 X, or at an even date under 8.67 X.
   missL_split : GAP_missL -> GAP_missF \/ GAP_short.   edge_short : GAP_edge -> GAP_short.   short_in : GAP_short -> GAP_missL \/ GAP_edge.
   KIDGAP11  : lin3ya4_cover10.KIDGAP10 (= lin3ya1_end.childR) with GAP_missL, GAP_edge replaced by GAP_missF, GAP_short.   gap11_10 : inclusion.   child_step11 : stepAt k \/ KIDGAP11 k, k >= 9.
   gap11_false96 / gap11_false288 : through lin3ya4_cover10.gap10_false96 / 288.   No level cap; no level, no step bound. *)
From L3 Require lin3xy7_far lin3xy6_cover lin3ya4_cover10 lin3exv_dates lin3e9_unit lin3e41_tow lin3ya4_cover6 lin3ya6_lcover lin3xv6_cover lin3xv6_kind lin3xw1_cover lin3xy1_near lin3xu0_row lin3ex1_levels lin3ya0_width.
From Coq Require Import Arith ZArith Lia.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation price := lin3xv6_kind.price.
Local Notation top := lin3xv6_kind.top.

(* the one-short row: date + 1 = deadline, unpaid, row five and up (j >= 3): its own gap (lin3xz1 owns its law on every route) *)
Definition row_short (k j:nat) : Prop := 3<=j /\ S (rU k j)=rM k j /\ (price k j<lin3xv6_kind.rowToll k j)%Z.
Definition GAP_short (k:nat) : Prop := exists j,j+5<=k /\ row_short k j.
(* the far missing row: date + 1 < deadline *)
Definition row_missF (k j:nat) : Prop := lin3ya6_lcover.row_missL k j /\ S (rU k j)<rM k j /\
 ((price k j<8*top k j)%Z \/ (1066*top k j<100*price k j)%Z \/ (rU k j mod 2=0 /\ (100*price k j<867*top k j)%Z)).
Definition GAP_missF (k:nat) : Prop := exists j,j+5<=k /\ row_missF k j.

Lemma not_short k j : 9<=k -> j+5<=k -> j<3 -> S (rU k j)=rM k j -> (lin3xv6_kind.rowToll k j<=price k j)%Z.
Proof.
 intros K J G A. destruct j as [|j].
 - exfalso. pose proof (lin3xy1_near.two_far k ltac:(lia)). lia.
 - exact (lin3xy7_far.near_far k (S j) K J ltac:(lia) A).
Qed.
Theorem missL_split k : 9<=k -> lin3ya6_lcover.GAP_missL k -> GAP_missF k \/ GAP_short k.
Proof.
 intros K (j & J & M). destruct (lin3ya6_lcover.missL_form k j M) as ((_ & Pt) & C).
 destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [E|E].
 - right. exists j. split;[exact J|]. split;[|exact (conj E Pt)]. destruct (Nat.le_gt_cases 3 j) as [G|G];[exact G|exfalso].
   pose proof (not_short k j K J G E). lia.
 - left. exists j. split;[exact J|]. split;[exact M|]. pose proof (proj1 (proj1 M)) as Lt. split;[lia|]. destruct C as [C|[C|[C|C]]];[tauto|tauto|tauto|lia].
Qed.
Theorem edge_short k : 9<=k -> lin3xv6_cover.GAP_edge k -> GAP_short k.
Proof.
 intros K G. destruct (lin3xy7_far.edge_five k K G) as (j & J3 & J & (E & Ap)). exists j. split;[exact J|]. split;[exact J3|]. split;[exact E|].
 pose proof (lin3exv_dates.toll_ratio' k j ltac:(lia)) as R. unfold lin3xv6_kind.rowToll. rewrite (lin3xu0_row.row_size k j ltac:(lia) ltac:(lia)) in Ap|-*. lia.
Qed.
Theorem short_in k : 9<=k -> GAP_short k -> lin3ya6_lcover.GAP_missL k \/ lin3xv6_cover.GAP_edge k.
Proof.
 intros K (j & J & (J3 & E & Pt)). destruct (Z_le_gt_dec (price k j) (lin3e9_unit.AP (lin3e41_tow.dP (lin3xu0_row.rD k j)))) as [A|A].
 - right. exists j. exact (conj J (conj E A)).
 - left. exists j. split;[exact J|]. split;[unfold lin3xv6_kind.row_miss;split;[lia|split;lia]|]. intros (Lt & _). lia.
Qed.

Definition KIDROWS11 (k:nat) : Prop := GAP_missF k \/ GAP_short k \/ lin3ya4_cover10.KID_wide_up k \/ lin3xy6_cover.GAP_next k.
Definition KIDGAP11 (k:nat) : Prop := KIDROWS11 k \/ lin3ya4_cover6.KID_carry_next k \/ lin3xy6_cover.KID_low_root9 k.

Lemma missF_L k : GAP_missF k -> lin3ya6_lcover.GAP_missL k.
Proof. intros (j & J & (M & _)). exists j. exact (conj J M). Qed.
Theorem gap11_10 k : 9<=k -> KIDGAP11 k -> lin3ya4_cover10.KIDGAP10 k.
Proof. intro K. pose proof (missF_L k). pose proof (short_in k K). unfold KIDGAP11,KIDROWS11,lin3ya4_cover10.KIDGAP10,lin3ya4_cover10.KIDROWS10. tauto. Qed.
Theorem kid_rows11 k : 9<=k -> lin3ya4_cover10.KIDGAP10 k -> KIDGAP11 k.
Proof. intros K. pose proof (missL_split k K). pose proof (edge_short k K). unfold KIDGAP11,KIDROWS11,lin3ya4_cover10.KIDGAP10,lin3ya4_cover10.KIDROWS10. tauto. Qed.
Theorem child_step11 k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAP11 k.
Proof. intros K M. destruct (lin3ya4_cover10.child_step10 k K M) as [H|G];[left;exact H|right;exact (kid_rows11 k K G)]. Qed.
Theorem gap11_false96 : ~KIDGAP11 96. Proof. intro G. exact (lin3ya4_cover10.gap10_false96 (gap11_10 96 ltac:(lia) G)). Qed.
Theorem gap11_false288 : ~KIDGAP11 288. Proof. intro G. exact (lin3ya4_cover10.gap10_false288 (gap11_10 288 ltac:(lia) G)). Qed.

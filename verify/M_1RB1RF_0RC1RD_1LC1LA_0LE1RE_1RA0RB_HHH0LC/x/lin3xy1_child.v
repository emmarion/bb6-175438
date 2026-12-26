(* lin3xy1_child (stage lin3xy1): KID_two_near LEAVES THE CHILD'S LIST (lin3xy1_near.two_near_gone); row two is never tied (two_free), so GAP_two_tie leaves the pinch / fold list too.
   KIDGAPN = lin3ya4_cover6.KIDGAP6 less KID_two_near; child_stepN; false at 96 and 288 by inclusion.  No level by itself, no step bound. *)
From L3 Require lin3xy1_near lin3ya4_cover6 lin3ya4_cover2 lin3xw1_cover lin3xv6_cover lin3xw9_cover lin3xu0_row lin3ex1_levels.
From Coq Require Import Arith Lia.
Local Open Scope nat_scope.
Theorem two_free k : 8<=k -> lin3xu0_row.rU k 0<lin3xu0_row.rM k 0.
Proof. intro K. pose proof (lin3xy1_near.two_far k K). lia. Qed.
Theorem two_tie_gone k : 8<=k -> lin3xv6_cover.GAP_two_tie k -> False.
Proof. intros K G. unfold lin3xv6_cover.GAP_two_tie in G. pose proof (two_free k K). lia. Qed.
Definition KIDTWON (k:nat) : Prop := lin3ya4_cover6.KID_carry_next k \/ lin3ya4_cover6.KID_low_root k.
Definition KIDGAPN (k:nat) : Prop := lin3ya4_cover2.KIDSTOP2 k \/ lin3ya4_cover6.KIDROWS6 k \/ KIDTWON k \/ lin3ya4_cover6.KIDROOT6 k.
Theorem kid_two_less k : 8<=k -> lin3xw1_cover.KIDTWO k -> lin3xw1_cover.KID_two_carry k.
Proof. intros K [G|G];[exact G|destruct (lin3xy1_near.two_near_gone k K G)]. Qed.
Theorem kid_split k : 8<=k -> lin3ya4_cover6.KIDGAP6 k <-> KIDGAPN k.
Proof.
 intro K. unfold KIDGAPN,KIDTWON,lin3ya4_cover6.KIDGAP6,lin3ya4_cover6.KIDTWO6. pose proof (lin3xy1_near.two_near_gone k K). tauto.
Qed.
Theorem child_stepN k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ KIDGAPN k.
Proof. intros K K4. destruct (lin3ya4_cover6.child_step6 k K K4) as [H|H];[left;exact H|right;exact (proj1 (kid_split k ltac:(lia)) H)]. Qed.
Theorem gapN_false96 : ~KIDGAPN 96. Proof. intro G. exact (lin3ya4_cover6.gap6_false96 (proj2 (kid_split 96 ltac:(lia)) G)). Qed.
Theorem gapN_false288 : ~KIDGAPN 288. Proof. intro G. exact (lin3ya4_cover6.gap6_false288 (proj2 (kid_split 288 ltac:(lia)) G)). Qed.

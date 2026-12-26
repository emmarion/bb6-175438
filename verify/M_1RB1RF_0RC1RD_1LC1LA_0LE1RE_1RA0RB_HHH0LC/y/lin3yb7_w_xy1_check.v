(* lin3yb7_w_xy1_check: the controls at real line levels (97 and 133 are in no root gap and in no row gap of the shortened lists), one tuple of the theorems of the stage, one Print Assumptions. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3xy1_rect lin3yb7_w_xy1_kind lin3yb7_w_xy1_kind2 lin3yb7_w_xy1_cover lin3yb7_w_xy1_ckind lin3yb7_w_xy1_line4 lin3xy1_corner lin3xy1_near lin3xy1_child lin3yb1_ctl lin3yb1_ctls lin3yb1_line lin3yb1_line2 lin3yb7_w_yb1_line3 lin3exe_line97 lin3ex6u_line133 lin3xg2_level lin3xg2_root lin3x03_mid.
From Coq Require Import List Arith ZArith Bool Lia.
From L3 Require Import lin3e221_loop lin3y01h_cap lin3w48_fast lin3ex6u_base.
Local Open Scope Z_scope.
(* lin3yb1_ctls.ctl_sound for the row list alone, whatever the ending *)
Theorem own_sound N r : (9<=level N)%nat -> lR r=Ordinary -> lin3yb1_ctls.ctlT N r=true -> ~lin3yb1_line.ownGap (level N).
Proof.
 intros K O T. unfold lin3yb1_ctls.ctlT in T. repeat rewrite lazy_and in T. destruct T as ((((A & B) & C) & D) & E). apply Z.leb_le in B. apply Z.ltb_lt in C.
 assert (M:Z.of_nat (Z.to_nat (lM r))=lM r) by (apply Z2Nat.id;exact B).
 assert (RF:lin3xg2_level.rootFact N r (Z.to_nat (lM r))).
 { apply (lin3xg2_root.root32_sound N r (Z.to_nat (lM r)) ltac:(lia) M);[|exact D]. unfold lin3xg2_level.startAt. rewrite O. unfold lin3x03_mid.cutDate. pose proof (proj2 (lin3w48_c_y01g_num.turn_ok _ _ A)). lia. }
 destruct (lin3yb1_line.record_own N r _ K RF) as (Em & _). apply (lin3yb1_ctl.dates_sound (level N) (lU r::datesZ (N-2) (lCut r)) K). rewrite <-Em,M. exact E.
Qed.
Theorem own_false97 : ~lin3yb1_line.ownGap 97.
Proof. exact (own_sound 93 lin3exe_line97.r97 ltac:(apply Nat.leb_le;reflexivity) eq_refl (eq_trans (eq_sym (lin3yb1_ctls.ctl_q _ _)) lin3yb1_ctls.t97)). Qed.
Theorem own_false133 : ~lin3yb1_line.ownGap 133.
Proof. exact (own_sound 129 lin3ex6u_line133.r133 ltac:(apply Nat.leb_le;reflexivity) eq_refl (eq_trans (eq_sym (lin3yb1_ctls.ctl_q _ _)) lin3yb1_ctls.t133)). Qed.
Lemma four_out k : (9<=k)%nat -> ~lin3yb1_root.rootGap k -> ~lin3yb1_line.ownGap k -> ~(lin3yb1_line2.rootGap2 k \/ lin3yb7_w_xy1_line4.rowsGapL4 k).
Proof.
 intros K R O [G|(_ & G)];[exact (R (lin3yb1_line2.gap2_in k ltac:(lia) G))|]. apply O. apply lin3yb7_w_yb1_line3.own3_in. apply lin3yb7_w_xy1_line4.own4_split. left. exact G.
Qed.
Theorem line_false97 : ~(lin3yb1_line2.rootGap2 97 \/ lin3yb7_w_xy1_line4.rowsGapL4 97).
Proof. exact (four_out 97 ltac:(lia) (proj1 lin3yb1_ctls.out97) own_false97). Qed.
Theorem line_false133 : ~(lin3yb1_line2.rootGap2 133 \/ lin3yb7_w_xy1_line4.rowsGapL4 133).
Proof. exact (four_out 133 ltac:(lia) (proj1 lin3yb1_ctls.out133) own_false133). Qed.
Definition all := (lin3xy1_rect.rects,lin3xy1_rect.rect_down,lin3yb7_w_xy1_kind.kinds_all,lin3yb7_w_xy1_kind.rows_or,lin3yb7_w_xy1_kind2.again_two,
 lin3yb7_w_xy1_cover.row_split,lin3yb7_w_xy1_cover.own_split,lin3yb7_w_xy1_cover.rows_in,lin3yb7_w_xy1_cover.line_rows_cover3,lin3yb7_w_xy1_cover.line_bumped_cover3,lin3yb7_w_xy1_cover.line_level3,
 lin3yb7_w_xy1_ckind.rows_offC,lin3yb7_w_xy1_ckind.bumped_offC,lin3yb7_w_xy1_line4.own4_split,lin3yb7_w_xy1_line4.gap4_in,lin3yb7_w_xy1_line4.line_rests4,lin3yb7_w_xy1_line4.line_level4,
 line_false97,line_false133,lin3xy1_corner.corner_is,lin3xy1_corner.corner_win,
 lin3xy1_near.root_over,lin3xy1_near.over_dead,lin3xy1_near.five_back,lin3xy1_near.two_far,lin3xy1_near.two_near_gone,
 lin3xy1_child.two_free,lin3xy1_child.two_tie_gone,lin3xy1_child.kid_split,lin3xy1_child.child_stepN,lin3xy1_child.gapN_false96,lin3xy1_child.gapN_false288).
Print Assumptions all.

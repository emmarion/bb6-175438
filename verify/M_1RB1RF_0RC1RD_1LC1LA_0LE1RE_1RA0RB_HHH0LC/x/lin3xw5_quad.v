(* lin3xw5_quad (stage lin3xw5, by hand): THE LINE'S STOP COVER WITH THE FOURTH MERGE'S SHORTER CHILD (lin3ya5_line.line_quad_pass) called.
   In h = 2400/R the line's MergeFour gap was 352..480 (k = 5 mod 8) and 352..421.2, 445..480 (k = 1 mod 8).  Left, LINE_quad:
   k = 5 mod 8 (register on K1): 460 < h <= 472;  k = 1 mod 8 (register on KE): 400 < h < 421.2 and 445 < h <= 472.
   Exact integers; 2401 in place of 2400 at the lower edges.  Not a statement that the machine never halts. *)
From L3 Require lin3e308_factor lin3e308_gate lin3e308_test lin3e787_stop lin3e709_walk lin3v20_tail4 lin3x07_four lin3ya5_num lin3ya5_price lin3ya5_line lin3ya3_z_xs4_line lin3ya3_lstop lin3h05_origin lin3e227_relay lin3h94_tail lin3e368_origin.
From Coq Require Import Arith Lia ZArith.
From L3 Require Import lin3e83_law lin3e221_loop lin3h92_meter lin3xw5_facts lin3xw5_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lastTurnL measuredL.
Definition LINE_quad (k:nat) : Prop := let w:=(266864896*measuredL k (lastTurnL k))%Z in
 (k mod 8=5 /\ (460*2^pK k<2401*w /\ 2400*w<=472*2^pK k)%Z) \/
 (k mod 8=1 /\ ((400*2^pK k<2401*w /\ 24000*w<4212*2^pK k) \/ (4450*2^pK k<24000*w /\ 2400*w<=472*2^pK k))%Z).
Section Line.
Variable N : nat.
Local Notation k := (level N).
Local Notation y := (measuredL (level N) (lastTurnL (level N))).
Local Notation A := (2^pK (level N))%Z.
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Lemma side_of : lin3ya5_line.lineSide N=Nat.eqb (k mod 8) 5.
Proof.
 pose proof (Nat.div_mod_eq k 8) as D. unfold lin3ya5_line.lineSide,lin3e709_walk.lastSide.
 destruct (mod_eight N K9 K41) as [M|M];rewrite M in *;cbn [Nat.eqb].
 - rewrite (lin3x07_four.turns_four_even N (2*(k/8)-1) ltac:(clear - D K9;lia) K9). destruct (k/8) as [|j] eqn:Ej;[exfalso;clear - D K9;lia|].
   replace (2*S j-1) with (S (2*j)) by (clear;lia). rewrite Nat.even_succ,<-Nat.negb_even,Nat.even_mul. reflexivity.
 - rewrite (lin3x07_four.turns_four_even N (2*(k/8)) ltac:(clear - D K9;lia) K9). rewrite Nat.even_mul. reflexivity.
Qed.
Lemma quad_pass : lin3ya5_num.quadRange (lin3ya5_line.lineSide N) A (266864896*y) -> lin3ya3_z_xs4_line.LinePass N.
Proof.
 intro H. assert (K7:7<=k) by (clear - K9;lia). pose proof (FD N K9) as Fd. apply (lin3ya5_line.line_quad_pass N K41 K9 Fd).
 unfold lin3ya5_line.fourDropL. pose proof (lin3v20_tail4.large_line true N (lastTurnL k) Fd) as Lg.
 destruct (lin3e308_factor.four_amounts k _ _ ltac:(clear - K9;lia) Lg) as (_ & _ & A6 & _). unfold lin3e308_gate.amount in A6. rewrite A6.
 assert (U:lin3e308_gate.amount k (lin3e227_relay.nextEight (lin3h05_origin.indexO true (lastTurnL k)+8)) (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL k)))))=y).
 { replace (lin3e227_relay.nextEight (lin3h05_origin.indexO true (lastTurnL k)+8)) with (17+8*(lastTurnL k+2)) by (unfold lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [lin3e368_origin.origin];clear;lia).
   replace (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL k))))) with (2+2*(lastTurnL k+2)) by (unfold lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [lin3e368_origin.origin];clear;lia).
   exact (meter_formulaL k (lastTurnL k+2)). }
 unfold lin3e308_gate.amount in U. rewrite U. exact H.
Qed.
Theorem merge_mode_quad : (5*(266864896*y)<A)%Z -> (11*A<=75*(266864896*y))%Z -> lin3ya3_z_xs4_line.LinePass N \/ LINE_quad k.
Proof.
 intros L H. pose proof side_of as Sd. pose proof quad_pass as Q. unfold lin3ya5_num.quadRange,lin3ya5_price.sideTop in Q. rewrite Sd in Q.
 destruct (Z_lt_le_dec (472*A) (2400*(266864896*y))) as [T|T];[left;exact (Q (conj H (conj L (or_intror T))))|].
 unfold LINE_quad. destruct (mod_eight N K9 K41) as [M|M];rewrite M in *;cbn [Nat.eqb] in Q.
 - destruct (Z_lt_le_dec (400*A) (2401*(266864896*y))) as [B|B];[|left;exact (Q (conj H (conj L (or_introl B))))].
   destruct (Z_lt_le_dec (24000*(266864896*y)) (4212*A)) as [C|C];[right;right;split;[reflexivity|left;exact (conj B C)]|].
   destruct (Z_lt_le_dec (4450*A) (24000*(266864896*y))) as [D|D];[right;right;split;[reflexivity|right;exact (conj D T)]|left;exact (coll_pass N K9 K41 M C D)].
 - destruct (Z_lt_le_dec (460*A) (2401*(266864896*y))) as [B|B];[right;left;exact (conj eq_refl (conj B T))|left;exact (Q (conj H (conj L (or_introl B))))].
Qed.
Theorem line_stop_cover_quad : LineGood N \/ LINE_two k \/ LINE_four k \/ LINE_quad k \/ LINE_lean k.
Proof.
 unfold LineGood. pose proof (proj1 (turn_lineL k (K8 N K9))) as Top.
 destruct (Z_lt_le_dec (5*(266864896*y)) A) as [H1|H1];[|pose proof (low_modes N K9 K41 H1);tauto].
 destruct (Z_lt_le_dec (75*(266864896*y)) (11*A)) as [H2|H2];[pose proof (full_late N K9 K41 H2 Top);tauto|pose proof (merge_mode_quad H1 H2);tauto].
Qed.
Theorem line_stop_kinds_quad : lin3ya3_lstop.LineStopAt N \/ LINE_two k \/ LINE_four k \/ LINE_quad k.
Proof.
 assert (Ps:lin3ya3_z_xs4_line.LinePass N -> lin3ya3_lstop.LineStopAt N) by (intro H;exists lin3ya3_lstop.KPass;exact H). pose proof (proj1 (turn_lineL k (K8 N K9))) as Top.
 destruct (Z_lt_le_dec (5*(266864896*y)) A) as [H1|H1];[|pose proof (low_modes N K9 K41 H1);tauto].
 destruct (Z_lt_le_dec (75*(266864896*y)) (11*A)) as [H2|H2];[left;exact (full_kinds N K9 H2 Top)|pose proof (merge_mode_quad H1 H2);tauto].
Qed.
(* it is a part of the two gaps of lin3xw5_cover *)
Theorem quad_inside : LINE_quad k -> LINE_merge_five k \/ LINE_merge_one k.
Proof.
 pose proof (YP N K9) as P. unfold LINE_quad,LINE_merge_five,LINE_merge_one. cbv zeta. intros [(M & B & T)|(M & [(B & C)|(D & T)])].
 - left. split;[exact M|]. clear - P B T. lia.
 - right. split;[exact M|right]. clear - P B C. lia.
 - right. split;[exact M|left]. clear - P D T. lia.
Qed.
End Line.

From BusyCoq Require BB62 TM.
From L3 Require lin3xs4_reg lin3ya3_z_xs4_four lin3ya3_z_exv_num lin3xs4_product lin3ya3_z_xs4_product lin3e20_zone lin3e223_place lin3e257_measured lin3e504_hist lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e786_test lin3e83_law lin3ex4_pass lin3f27_link lin3w48_c_w12_level lin3ya0_z_xf5_kid lin3ya0_z_xh1_reg lin3ya3_z_xs4_more lin3ya3_z_xs4_parts lin3xs4_product lin3ya3_z_xs4_product lin3xs4_roots lin3xs4_rows lin3ya3_z_xs4_stop lin3ya3_z_xs4_tails lin3ya0_z_y03_gap.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num.
From L3 Require Import lin3xs4_reg lin3ya3_z_xs4_reg.
From L3 Require lin3ya0_width lin3xs4_over lin3xh0_reg lin3ya3_z_xs4_more lin3xt4_reg lin3ya3_z_xt4_reg lin3ya3_oddpass lin3ya3_z_xs8_stop lin3ya3_z_xs8_test.
From L3 Require Import lin3xu1_four lin3ya3_z_xu1_four.
From L3 Require Import lin3ya0_free.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation F1 := lin3f27_link.F1.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation upperP := lin3e223_place.upperP.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation RootLaw := lin3ya3_z_xs4_parts.RootLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation RootOK := lin3ya3_z_xs4_product.RootOK.
Local Notation SecondLaw := lin3ya3_z_xs4_parts.SecondLaw.
Local Notation SecondOK := lin3ya3_z_xs4_parts.SecondOK.
Local Notation TailLaw := lin3ya3_z_xs4_parts.TailLaw.
Local Notation RestOK := lin3ya3_z_xs4_parts.RestOK.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation mark k := (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k))).
Local Open Scope nat_scope.
From L3 Require lin3e83_law lin3ya5_price lin3ya5_num lin3ya5_line lin3ya5_side lin3ya3_lstop lin3ya3_line lin3ya0_z_y03_num lin3ya0_z_w48_c_y01g_num lin3e308_factor lin3e308_gate lin3h92_meter lin3w02_s16gen lin3ya8_z_xu1_kid lin3y03_kid lin3e35_kap.
From L3 Require Import lin3ya3_prod.
(* lin3ya5_test: THE ONE NUMBER TEST OF THE FOURTH MERGE'S SHORTER CHILD, run on whole numbers.
   quadG le ge b : the test over any two comparison tests; quadT k Q (pinch, fold, child: the date's integer `measured`), quadLT k Q (line: `measuredL`).
   quadS is a stopTest with oneSound; quadL a passTest with passK KPass; quad_kid_ok gives StopM.  No own checker, no level cap. *)
Local Open Scope Z_scope.
Local Notation N4 := (1021*256*1021).
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition quadG (le ge:Z->Z->bool) (b:bool) : bool :=
 ge (75*N4) 11 &&& le (1048576*(5*N4)+1) 1048576 &&& (if le (2401*N4) (lin3ya5_price.sideTop b) then true else ge (1048576*(2400*N4)) (1048576*472+1)).
Lemma quadG_ok le ge b a y : 0<a -> 0<y -> (forall c d,0<=c -> 0<=d -> le c d=true -> c*y<=d*a) -> (forall c d,0<=c -> 0<=d -> ge c d=true -> d*a<=c*y) ->
 quadG le ge b=true -> lin3ya5_num.quadRange b a (N4*y).
Proof.
 intros A Y Le Ge H. unfold quadG in H. apply both in H. destruct H as (H & S). apply both in H. destruct H as (Lo & Hi).
 apply Ge in Lo;[|discriminate|discriminate]. apply Le in Hi;[|discriminate|discriminate].
 split;[clear - Lo;lia|]. split;[clear - Hi Y;lia|].
 destruct (le (2401*N4) (lin3ya5_price.sideTop b)) eqn:E.
 - left. apply Le in E;[|discriminate|destruct b;discriminate]. clear - E. lia.
 - right. apply Ge in S;[|discriminate|discriminate]. clear - S A. lia.
Qed.
Definition quadT (k:nat) (Q:Z) : bool := (1<=?Q) &&& quadG (lin3ya0_z_y03_num.leT k Q) (lin3ya0_z_y03_num.geT k Q) (lin3ya5_side.sideOf k).
Theorem quad_ok k Q : (7<=k)%nat -> quadT k Q=true -> Z.of_nat (lastTurn k)=Q /\ lin3ya5_num.quadDrop (lin3ya5_side.sideOf k) k (lastTurn k).
Proof.
 intros K H. unfold quadT in H. apply both in H. destruct H as (Q1 & H). apply Z.leb_le in Q1.
 assert (X:0<=lin3e83_law.pK k) by (rewrite lin3y03_num.scale_ok;exact (lin3y03_num.scale_nn k)).
 pose proof (Z.pow_pos_nonneg 2 (lin3e83_law.pK k) eq_refl X) as W.
 assert (B:lin3ya5_num.quadDrop (lin3ya5_side.sideOf k) k (Z.to_nat Q)).
 { refine (quadG_ok _ _ _ _ _ W (lin3y03_num.meas_pos k Q) _ _ H).
   - intros c d C D. exact (lin3ya0_z_y03_num.le_ok k Q K Q1 c d C D).
   - intros c d C D. exact (lin3ya0_z_y03_num.ge_ok k Q K Q1 c d C D). }
 assert (E:lastTurn k=Z.to_nat Q).
 { apply (lin3e699_pin.fourth_date k _ K). destruct B as (Lo & Hi & _). unfold lin3e699_pin.fourthBand. cbv zeta. clear - Lo Hi W. lia. }
 rewrite E. split;[exact (Z2Nat.id Q ltac:(clear - Q1;lia))|exact B].
Qed.
Definition quadS : stopTest := fun n0 _ Q => let k:=level (S n0) in (if m2 k then true else m3 k) &&& quadT k Q.
Theorem quad_sound : oneSound quadS.
Proof.
 split.
 - intros n0 s Q H. unfold quadS in H. cbv zeta in H. apply both in H. exact (route_not n0 (proj1 H)).
 - intros n0 z Kz Z1 P64 s Q H. unfold quadS in H. cbv zeta in H. apply both in H. destruct H as (R & F). assert (K:(7<=level (S n0))%nat) by (clear - Kz;lia).
   destruct (quad_ok _ Q K F) as (VQ & B). split;[exact VQ|]. intros _ _.
   exact (lin3ya5_side.quad_stop n0 z Kz Z1 P64 (lin3xs4_reg.route_ok n0 R) B).
Qed.
Theorem quad_kid_ok n z Q : let k:=level n in let q:=lastTurn k in (k=z+7)%nat -> (k mod 4=0)%nat -> 64<=lin3e83_law.pK k -> quadT k Q=true ->
 Z.of_nat q=Q /\ lin3ya8_z_xu1_kid.StopM n (lin3y03_kid.hhOf lin3y03_num.Four q) (lin3y03_kid.cbOf lin3y03_num.Four (lin3e35_kap.PK k)).
Proof.
 intros k q Kz M P64 H. destruct (quad_ok k Q ltac:(clear - Kz;lia) H) as (VQ & B). split;[exact VQ|exact (lin3ya5_side.quad_stop_kid n z Kz M P64 B)].
Qed.
(* the line *)
Definition quadLT : lin3ya3_line.passTest := fun k Q => lin3w48_c_y01g_num.firstT k Q &&& quadG (lin3ya0_z_w48_c_y01g_num.underT k Q) (lin3ya0_z_w48_c_y01g_num.overT k Q) (lin3ya5_side.sideOf k).
Theorem line_range n : (9<=level n)%nat -> (level n mod 4=1)%nat -> (lin3h05_origin.first_dateO true (level n)<=lin3h92_meter.lastTurnL (level n))%nat ->
 lin3ya5_num.quadRange (lin3ya5_side.sideOf (level n)) (2^lin3e83_law.pK (level n)) (N4*lin3h92_meter.measuredL (level n) (lin3h92_meter.lastTurnL (level n))) -> lin3ya5_line.fourDropL n.
Proof.
 intros K9 M FD B. unfold lin3ya5_line.fourDropL. rewrite (lin3ya5_side.side_line n K9 M).
 pose proof (lin3ya5_line.date_large n FD) as Lg.
 set (Q:=lin3h92_meter.lastTurnL (level n)) in *.
 set (i:=lin3e227_relay.nextEight (lin3h05_origin.indexO true Q+8)) in *. set (t:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [lin3e368_origin.origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [lin3e368_origin.origin];clear;lia).
 destruct (lin3e308_factor.four_amounts (level n) i t ltac:(clear - K9;lia) Lg) as (_ & _ & A6 & _).
 assert (U:lin3e308_gate.amount (level n) i t=lin3h92_meter.measuredL (level n) Q) by (rewrite Ei,Et;exact (lin3h92_meter.meter_formulaL (level n) (Q+2))).
 change (lin3e83_law.Yq (level n) (i+6) (2+S (S t))) with (lin3e308_gate.amount (level n) (i+6) (S (S t))). rewrite A6,U. exact B.
Qed.
Theorem line_quad_at n : (9<=level n)%nat -> (level n mod 4=1)%nat -> (lin3h05_origin.first_dateO true (level n)<=lin3h92_meter.lastTurnL (level n))%nat ->
 lin3ya5_num.quadRange (lin3ya5_side.sideOf (level n)) (2^lin3e83_law.pK (level n)) (N4*lin3h92_meter.measuredL (level n) (lin3h92_meter.lastTurnL (level n))) ->
 lin3ya3_lstop.LineStopAt n /\ lin3ya7_exit.lineExit n (S (lin3h92_meter.lastTurnL (level n))) lin3f27_link.FE (lin3ya5_line.qeQuad n).
Proof.
 intros K9 M FD B. pose proof (line_range n K9 M FD B) as D. split;[exists lin3ya3_lstop.KPass;exact (lin3ya5_line.line_quad_pass n M K9 FD D)|exact (lin3ya5_line.line_quad_exit n M K9 FD D)].
Qed.
Theorem quad_line_ok : lin3ya3_lstop.passK lin3ya3_lstop.KPass quadLT.
Proof.
 intros N Q K9 K41 Tu H. unfold quadLT in H. apply both in H. destruct H as (F & H). assert (K7:(7<=level N)%nat) by (clear - K9;lia).
 destruct (lin3ya0_z_w48_c_y01g_num.band_base N Q Tu) as (E & Y & P). pose proof (lin3ya0_z_w48_c_y01g_num.first_ok N Q K7 Tu F) as Fd.
 assert (W:0<2^lin3e83_law.pK (level N)) by (apply Z.pow_pos_nonneg;[reflexivity|rewrite lin3y03_num.scale_ok;exact (lin3y03_num.scale_nn _)]).
 apply (lin3ya5_line.line_quad_pass N K41 K9 Fd). apply (line_range N K9 K41 Fd).
 refine (quadG_ok _ _ _ _ _ W P _ _ H).
 - intros c d C D. exact (lin3ya0_z_w48_c_y01g_num.under_ok _ _ Q E Y c d C D).
 - intros c d C D. exact (lin3ya0_z_w48_c_y01g_num.over_ok _ _ Q E Y c d C D).
Qed.
End WidthS.

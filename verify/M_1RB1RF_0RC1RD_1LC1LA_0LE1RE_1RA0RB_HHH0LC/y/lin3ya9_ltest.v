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
From L3 Require lin3ya9_test lin3ya9_lnum lin3ya9_lkid lin3ya9_lline lin3xw6_chain lin3xw6_stop lin3xv3_cover lin3e134_tok lin3e92_inv lin3e227_relay lin3e368_origin lin3xw5_facts lin3xw5_cover lin3v20_tail4 lin3xj2_pass lin3e308_gate lin3ya5_test lin3xv3_site lin3xv3_stop lin3ya9_kid lin3ya9_lcover lin3ya9_lpass lin3ya1_open lin3ya4_prop lin3ya4_prod lin3ya4_stops2 lin3w02_s16gen lin3e787_stop lin3xv1_cover lin3ya5_cover lin3e83_law lin3ya5_price lin3ya5_num lin3ya5_line lin3ya5_side lin3ya3_lstop lin3ya3_line lin3ya0_z_y03_num lin3ya0_z_w48_c_y01g_num lin3e308_factor lin3e308_gate lin3h92_meter lin3w02_s16gen lin3ya8_z_xu1_kid lin3y03_kid lin3e35_kap.
From L3 Require Import lin3ya3_prod.

Local Open Scope Z_scope.
Local Notation N4 := (1021*256*1021).
(* lin3ya9_ltest: THE ONE NUMBER TEST OF THE LATE CROSSFOUR, windows of depth e = 0 .. 4 below 60/13 (lin3ya9_lnum.lateEdgeE), whole numbers.
   lateG le ge e : the three linear tests of depth e over any two comparison tests;  anyG : some e <= 4.  lateT k Q (pinch, fold, child: `measured`), lateLT k Q (line: `measuredL`).
   The parts, one for each stop list: lateS (a stopTest, oneSound), lateK (a kidStop, kidStopSound), lateLT (a passTest, passK KPass).  No own checker, no level cap.
   Nested windows (two steps or more) and depths e >= 5 are covered by the laws (lin3ya9_lkid, lin3ya9_lline, lin3xw6_stop), not by this test. *)
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition lateG (le ge:Z->Z->bool) (e:nat) : bool := let F:=16*4^Z.of_nat e in le (F*7680*N4) (F*1664-129) &&& ge (F*7680*N4) (F*1664-511) &&& ge (7680*N4) 1641.
Definition anyG (le ge:Z->Z->bool) : bool := if lateG le ge 0 then true else if lateG le ge 1 then true else if lateG le ge 2 then true else if lateG le ge 3 then true else lateG le ge 4.
Lemma lateG_ok le ge k y e : (e<=4)%nat -> (forall c d,0<=c -> 0<=d -> le c d=true -> c*y<=d*2^lin3e83_law.pK k) -> (forall c d,0<=c -> 0<=d -> ge c d=true -> d*2^lin3e83_law.pK k<=c*y) ->
 lateG le ge e=true -> lin3ya9_lnum.lateEdgeE k e (N4*y).
Proof.
 intros E4 Le Ge H. unfold lateG in H. cbv zeta in H. apply both in H. destruct H as (H & C). apply both in H. destruct H as (A & B).
 pose proof (Z.pow_le_mono_r 4 0 (Z.of_nat e) ltac:(lia) ltac:(lia)) as F1. change (4^0) with 1 in F1.
 apply Le in A;[|clear - F1;lia|clear - F1;lia]. apply Ge in B;[|clear - F1;lia|clear - F1;lia]. apply Ge in C;[|discriminate|discriminate].
 unfold lin3ya9_lnum.lateEdgeE. cbv zeta. set (F:=4^Z.of_nat e) in *. clearbody F. set (a:=2^lin3e83_law.pK k) in *. clearbody a.
 replace ((16*F*1664-129)*a) with (16*F*1664*a-129*a) in A by ring. replace ((16*F*1664-511)*a) with (16*F*1664*a-511*a) in B by ring.
 replace (16*F*7680*N4*y) with (16*F*7680*(N4*y)) in A,B by ring. split;[clear - A;lia|]. split;[clear - B;lia|clear - C;lia].
Qed.
Lemma anyG_ok le ge k y : (forall c d,0<=c -> 0<=d -> le c d=true -> c*y<=d*2^lin3e83_law.pK k) -> (forall c d,0<=c -> 0<=d -> ge c d=true -> d*2^lin3e83_law.pK k<=c*y) ->
 anyG le ge=true -> exists e,(e<=4)%nat /\ lin3ya9_lnum.lateEdgeE k e (N4*y).
Proof.
 intros Le Ge H. unfold anyG in H.
 destruct (lateG le ge 0) eqn:E0;[exists 0%nat;split;[lia|exact (lateG_ok le ge k y 0 ltac:(lia) Le Ge E0)]|]. destruct (lateG le ge 1) eqn:E1;[exists 1%nat;split;[lia|exact (lateG_ok le ge k y 1 ltac:(lia) Le Ge E1)]|].
 destruct (lateG le ge 2) eqn:E2;[exists 2%nat;split;[lia|exact (lateG_ok le ge k y 2 ltac:(lia) Le Ge E2)]|]. destruct (lateG le ge 3) eqn:E3;[exists 3%nat;split;[lia|exact (lateG_ok le ge k y 3 ltac:(lia) Le Ge E3)]|].
 exists 4%nat. split;[lia|exact (lateG_ok le ge k y 4 ltac:(lia) Le Ge H)].
Qed.
(* the band inside CrossFour, below 60/13 *)
Lemma edge_band k e y : 0<2^lin3e83_law.pK k -> lin3ya9_lnum.lateEdgeE k e y -> 60*y<13*2^lin3e83_law.pK k /\ 2^lin3e83_law.pK k<=5*y.
Proof.
 intros A0 (H1 & _ & H3). pose proof (Z.pow_le_mono_r 4 0 (Z.of_nat e) ltac:(lia) ltac:(lia)) as F1. change (4^0) with 1 in F1. set (F:=4^Z.of_nat e) in *. clearbody F. set (a:=2^lin3e83_law.pK k) in *. clearbody a.
 split;[|clear - H3 A0;lia]. destruct (Z_lt_le_dec (60*y) (13*a)) as [L|L];[exact L|exfalso].
 assert (Q:F*(13*a)<=F*(60*y)) by (apply Z.mul_le_mono_nonneg_l;[clear - F1;lia|exact L]). clear - H1 Q A0. lia.
Qed.
(* THE HEAD TOKEN of pinch, fold and child *)
Lemma head_six k : (7<=k)%nat -> let q:=lastTurn k in let i:=(lin3e368_origin.firstIndex false (18+4*q)+6)%nat in let j:=(S (S (3+2*(q+2)))+2)%nat in
 lin3e92_inv.expOK i j /\ lin3e83_law.Yq k i j=N4*lin3e699_pin.measured k q.
Proof.
 intros K q i j. set (j0:=lin3e368_origin.firstIndex false (18+4*q)) in *. set (d:=(3+2*(q+2))%nat) in *.
 pose proof (lin3e699_space.mature_room k K) as MR. pose proof (proj1 (lin3e699_bound.turn_spec k K)) as L. fold q in L.
 assert (Ej:j0=(20+8*(q+2))%nat) by (unfold j0,lin3e368_origin.firstIndex,lin3e368_origin.origin;lia).
 assert (LE:lin3e224_class.largeExp k j0 d) by (rewrite Ej;unfold d;apply lin3e525_relay.current_range;lia). unfold lin3e224_class.largeExp in LE.
 assert (U:lin3e83_law.Yq k j0 (2+d)=lin3e699_pin.measured k q) by (rewrite Ej;exact (lin3e699_guard.meter_formula k (q+2))).
 split;[unfold lin3e92_inv.expOK,i,j;lia|]. unfold i,j. rewrite <-U.
 assert (K3:(3<=k)%nat) by lia.
 pose proof (lin3e134_tok.Yq_j1 k K3 j0 (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 pose proof (lin3e134_tok.Yq_j1 k K3 j0 (S (2+d)) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B1.
 replace (S (S d)+2)%nat with (S (S (2+d))) by lia. replace (j0+6)%nat with (j0+2+2+2)%nat by lia.
 rewrite !(lin3e134_tok.Yq_i2 k K3) by (unfold lin3e134_tok.expZ;lia). lia.
Qed.
Definition lateAt (k:nat) : Prop := exists e,(e<=4)%nat /\ lin3ya9_lnum.lateEdgeE k e (N4*lin3e699_pin.measured k (lastTurn k)).
Theorem late_window k : (7<=k)%nat -> lateAt k -> exists e,lin3xw6_chain.nestW k (S e) [] (lin3xv3_cover.lateT k).
Proof.
 intros K (e & E4 & H). destruct (head_six k K) as (Ex & Y). cbv zeta in Ex,Y. exists e.
 refine (lin3ya9_lnum.late_edge_nest k K _ _ e E4 _ Ex _);[lia|]. rewrite Y. exact H.
Qed.
Lemma late_stop k q : 0<2^lin3e83_law.pK k -> 60*(N4*lin3e699_pin.measured k q)<13*2^lin3e83_law.pK k -> 2^lin3e83_law.pK k<=5*(N4*lin3e699_pin.measured k q) -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour.
Proof.
 intros A0 H1 H2. unfold lin3e787_stop.chooseStop. cbv zeta. revert H1 H2 A0. generalize (lin3e699_pin.measured k q) (2^lin3e83_law.pK k). clear. intros y a H1 H2 A0.
 do 4 (match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end).
 match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[reflexivity|lia] end.
Qed.
Definition lateT (k:nat) (Q:Z) : bool := (1<=?Q) &&& anyG (lin3ya0_z_y03_num.leT k Q) (lin3ya0_z_y03_num.geT k Q).
Theorem late_ok k Q : (7<=k)%nat -> lateT k Q=true -> Z.of_nat (lastTurn k)=Q /\ lateAt k /\ lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossFour /\ 60*(N4*lin3e699_pin.measured k (lastTurn k))<13*2^lin3e83_law.pK k.
Proof.
 intros K H. unfold lateT in H. apply both in H. destruct H as (Q1 & H). apply Z.leb_le in Q1.
 assert (X:0<=lin3e83_law.pK k) by (rewrite lin3y03_num.scale_ok;exact (lin3y03_num.scale_nn k)).
 pose proof (Z.pow_pos_nonneg 2 (lin3e83_law.pK k) eq_refl X) as W.
 destruct (anyG_ok _ _ k (lin3e699_pin.measured k (Z.to_nat Q)) (fun c d C D=>lin3ya0_z_y03_num.le_ok k Q K Q1 c d C D) (fun c d C D=>lin3ya0_z_y03_num.ge_ok k Q K Q1 c d C D) H) as (e & E4 & B).
 destruct (edge_band k e _ W B) as (B1 & B2). pose proof (late_stop k _ W B1 B2) as S.
 assert (E:lastTurn k=Z.to_nat Q).
 { rewrite (lin3y03_num.q_succ Q Q1) in S|-*. apply (lin3w02_s16gen.stop_turn k _ K);rewrite S;discriminate. }
 unfold lateAt. rewrite E. split;[exact (Z2Nat.id Q ltac:(clear - Q1;lia))|]. split;[exists e;exact (conj E4 B)|exact (conj S B1)].
Qed.
(* pinch and fold *)
Definition lateS : stopTest := fun n0 _ Q => let k:=level (S n0) in (if m2 k then true else m3 k) &&& lateT k Q.
Theorem late_reg n0 z : let n:=S n0 in let k:=level n in (k=z+7)%nat -> (1<=z)%nat -> (k mod 4=2 \/ k mod 4=3)%nat ->
 lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossFour -> 60*(N4*lin3e699_pin.measured k (lastTurn k))<13*2^lin3e83_law.pK k -> lateAt k -> StopOK n z (S (lastTurn k)).
Proof.
 intros n k Kz Z1 Rt St Lo B. destruct (late_window k ltac:(clear - Kz;lia) B) as (e & Win). apply lin3ya1_open.stop_new.
 destruct Rt as [M|M];[exact (lin3xw6_stop.chain_pinch n0 z (S e) [] Kz Z1 St Lo Win M)|exact (lin3xw6_stop.chain_fold n0 z (S e) [] Kz Z1 St Lo Win M)].
Qed.
Theorem late_sound : oneSound lateS.
Proof.
 split.
 - intros n0 s Q H. unfold lateS in H. cbv zeta in H. apply both in H. exact (route_not n0 (proj1 H)).
 - intros n0 z Kz Z1 P64 s Q H. unfold lateS in H. cbv zeta in H. apply both in H. destruct H as (R & F). assert (K:(7<=level (S n0))%nat) by (clear - Kz;lia).
   destruct (late_ok _ Q K F) as (VQ & B & St & Lo). split;[exact VQ|]. intros _ _.
   exact (late_reg n0 z Kz Z1 (lin3xs4_reg.route_ok n0 R) St Lo B).
Qed.
(* the child: all three kinds of root *)
Definition lateK : lin3ya4_prod.kidStop := fun n0 fi s Q => lateT (level (S n0)) Q.
Theorem lateK_sound : lin3ya4_prod.kidStopSound lateK.
Proof.
 intros n0 z fi k Kz K4 Z1 Pk Cq Big s Q H. assert (K:(7<=k)%nat) by (clear - Kz;lia). destruct (late_ok k Q K H) as (_ & B & St & Lo).
 destruct (late_window k K B) as (e & Win). do 2 eexists.
 exact (lin3ya4_prop.stop_all _ _ _ _ (lin3ya9_lkid.late_kid (S n0) z (S e) [] Kz K4 Win St Lo Pk)).
Qed.
(* the line *)
Definition lateLT : lin3ya3_line.passTest := fun k Q => anyG (lin3ya0_z_w48_c_y01g_num.underT k Q) (lin3ya0_z_w48_c_y01g_num.overT k Q).
Theorem line_late_at n : (9<=level n)%nat -> (level n mod 4=1)%nat ->
 (exists e,(e<=4)%nat /\ lin3ya9_lnum.lateEdgeE (level n) e (N4*lin3h92_meter.measuredL (level n) (lin3h92_meter.lastTurnL (level n)))) -> lin3ya3_z_xs4_line.LinePass n.
Proof.
 intros K9 M (e & E4 & B). pose proof (lin3xw5_cover.FD n K9) as Fd. pose proof (lin3xw5_cover.YP n K9) as P.
 assert (W:0<2^lin3e83_law.pK (level n)) by (apply Z.pow_pos_nonneg;[reflexivity|rewrite lin3y03_num.scale_ok;exact (lin3y03_num.scale_nn _)]).
 destruct (edge_band _ e _ W B) as (B1 & B2).
 assert (Sp:lin3e787_stop.stopSpec (level n) (lin3e227_relay.nextEight (lin3h05_origin.indexO true (lin3h92_meter.lastTurnL (level n))+8)) (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lin3h92_meter.lastTurnL (level n)))))) lin3e787_stop.CrossFour).
 { refine (lin3xj2_pass.four_spec n ltac:(clear - K9;lia) Fd P _ _);revert P B1 B2 W;generalize (lin3h92_meter.measuredL (level n) (lin3h92_meter.lastTurnL (level n))) (2^lin3e83_law.pK (level n));clear;intros;lia. }
 pose proof (lin3ya9_lpass.line_six n K9 M Fd) as Y.
 refine (lin3ya9_lline.line_late n (S e) [] K9 M Fd Sp B1 _). unfold lin3ya9_lline.lateL.
 set (i:=lin3e227_relay.nextEight (lin3h05_origin.indexO true (lin3h92_meter.lastTurnL (level n))+8)) in *. set (d:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lin3h92_meter.lastTurnL (level n)))))) in *.
 pose proof (lin3v20_tail4.large_line true n _ Fd) as Lg. fold i d in Lg. unfold lin3e224_class.largeExp in Lg.
 replace (S (S d)+2)%nat with (2+S (S d))%nat by (clear;lia).
 refine (lin3ya9_lnum.late_edge_nest (level n) ltac:(clear - K9;lia) _ _ e E4 _ _ _);[clear;lia|unfold lin3e92_inv.expOK;clear - Lg;lia|]. rewrite Y. exact B.
Qed.
Theorem lateL_ok : lin3ya3_lstop.passK lin3ya3_lstop.KPass lateLT.
Proof.
 intros N Q K9 K41 Tu H. destruct (lin3ya0_z_w48_c_y01g_num.band_base N Q Tu) as (E & Y & P).
 apply (line_late_at N K9 K41). refine (anyG_ok _ _ _ _ _ _ H).
 - intros c d C D. exact (lin3ya0_z_w48_c_y01g_num.under_ok _ _ Q E Y c d C D).
 - intros c d C D. exact (lin3ya0_z_w48_c_y01g_num.over_ok _ _ Q E Y c d C D).
Qed.
End WidthS.

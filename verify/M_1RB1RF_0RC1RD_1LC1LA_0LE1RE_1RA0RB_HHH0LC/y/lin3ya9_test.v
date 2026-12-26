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
From L3 Require lin3ya5_test lin3xv3_site lin3xv3_stop lin3ya9_kid lin3ya9_lcover lin3ya9_lpass lin3ya1_open lin3ya4_prop lin3ya4_prod lin3ya4_stops2 lin3w02_s16gen lin3e787_stop lin3xv1_cover lin3ya5_cover lin3e83_law lin3ya5_price lin3ya5_num lin3ya5_line lin3ya5_side lin3ya3_lstop lin3ya3_line lin3ya0_z_y03_num lin3ya0_z_w48_c_y01g_num lin3e308_factor lin3e308_gate lin3h92_meter lin3w02_s16gen lin3ya8_z_xu1_kid lin3y03_kid lin3e35_kap.
From L3 Require Import lin3ya3_prod.

Local Open Scope Z_scope.
Local Notation N4 := (1021*256*1021).
(* lin3ya9_test: THE ONE NUMBER TEST OF CROSSFOUR'S SHORTER CHILD, 19208 w <= 4091 * 2^pK <= 4091 * 5 w (w = N4 * measured; the line: measuredL), run on whole numbers.
   fourG le ge : the test over any two comparison tests.  fourT k Q (pinch, fold, child), fourLT k Q (line).
   The parts, one for each stop list: fourS (a stopTest, oneSound), fourK (a kidStop, kidStopSound), fourLT (a passTest, passK KPass).  No own checker, no level cap. *)
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition fourG (le ge:Z->Z->bool) : bool := le (19208*N4) 4091 &&& ge (5*N4) 1.
Lemma fourG_ok le ge a y : (forall c d,0<=c -> 0<=d -> le c d=true -> c*y<=d*a) -> (forall c d,0<=c -> 0<=d -> ge c d=true -> d*a<=c*y) ->
 fourG le ge=true -> 19208*(N4*y)<=4091*a /\ a<=5*(N4*y).
Proof.
 intros Le Ge H. unfold fourG in H. apply both in H. destruct H as (A & B). apply Le in A;[|discriminate|discriminate]. apply Ge in B;[|discriminate|discriminate].
 split;[clear - A;lia|clear - B;lia].
Qed.
Definition fourT (k:nat) (Q:Z) : bool := (1<=?Q) &&& fourG (lin3ya0_z_y03_num.leT k Q) (lin3ya0_z_y03_num.geT k Q).
Lemma drop_four k q : 0<2^lin3e83_law.pK k -> lin3xv3_site.fourDrop k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour.
Proof.
 intros A0 (H1 & H2). unfold lin3e787_stop.chooseStop. cbv zeta. revert H1 H2 A0. generalize (lin3e699_pin.measured k q) (2^lin3e83_law.pK k). clear. intros y a H1 H2 A0.
 do 4 (match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end).
 match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[reflexivity|lia] end.
Qed.
Theorem four_ok k Q : (7<=k)%nat -> fourT k Q=true -> Z.of_nat (lastTurn k)=Q /\ lin3xv3_site.fourDrop k (lastTurn k) /\ lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossFour.
Proof.
 intros K H. unfold fourT in H. apply both in H. destruct H as (Q1 & H). apply Z.leb_le in Q1.
 assert (X:0<=lin3e83_law.pK k) by (rewrite lin3y03_num.scale_ok;exact (lin3y03_num.scale_nn k)).
 pose proof (Z.pow_pos_nonneg 2 (lin3e83_law.pK k) eq_refl X) as W.
 assert (B:lin3xv3_site.fourDrop k (Z.to_nat Q)).
 { refine (fourG_ok _ _ _ _ _ _ H).
   - intros c d C D. exact (lin3ya0_z_y03_num.le_ok k Q K Q1 c d C D).
   - intros c d C D. exact (lin3ya0_z_y03_num.ge_ok k Q K Q1 c d C D). }
 pose proof (drop_four k _ W B) as S.
 assert (E:lastTurn k=Z.to_nat Q).
 { rewrite (lin3y03_num.q_succ Q Q1) in S|-*. apply (lin3w02_s16gen.stop_turn k _ K);rewrite S;discriminate. }
 rewrite E. split;[exact (Z2Nat.id Q ltac:(clear - Q1;lia))|exact (conj B S)].
Qed.
(* pinch and fold *)
Definition fourS : stopTest := fun n0 _ Q => let k:=level (S n0) in (if m2 k then true else m3 k) &&& fourT k Q.
Theorem four_reg n0 z : let n:=S n0 in let k:=level n in (k=z+7)%nat -> (1<=z)%nat -> 64<=lin3e83_law.pK k -> (k mod 4=2 \/ k mod 4=3)%nat ->
 lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossFour -> lin3xv3_site.fourDrop k (lastTurn k) -> StopOK n z (S (lastTurn k)).
Proof.
 intros n k Kz Z1 P64 Rt St B. apply lin3ya1_open.stop_new. destruct Rt as [M|M];[exact (lin3xv3_stop.four_drop_pinch n0 z Kz Z1 P64 St B M)|exact (lin3xv3_stop.four_drop_fold n0 z Kz Z1 P64 St B M)].
Qed.
Theorem four_sound : oneSound fourS.
Proof.
 split.
 - intros n0 s Q H. unfold fourS in H. cbv zeta in H. apply both in H. exact (route_not n0 (proj1 H)).
 - intros n0 z Kz Z1 P64 s Q H. unfold fourS in H. cbv zeta in H. apply both in H. destruct H as (R & F). assert (K:(7<=level (S n0))%nat) by (clear - Kz;lia).
   destruct (four_ok _ Q K F) as (VQ & B & St). split;[exact VQ|]. intros _ _.
   exact (four_reg n0 z Kz Z1 P64 (lin3xs4_reg.route_ok n0 R) St B).
Qed.
(* the child: all three kinds of root *)
Definition fourK : lin3ya4_prod.kidStop := fun n0 fi s Q => fourT (level (S n0)) Q.
Theorem fourK_sound : lin3ya4_prod.kidStopSound fourK.
Proof.
 intros n0 z fi k Kz K4 Z1 Pk Cq Big s Q H. destruct (four_ok k Q ltac:(clear - Kz;lia) H) as (_ & B & St). do 2 eexists.
 exact (lin3ya4_prop.stop_all _ _ _ _ (lin3ya9_kid.cross_kid (S n0) z Kz K4 Pk St B)).
Qed.
(* the line *)
Definition fourLT : lin3ya3_line.passTest := fun k Q => fourG (lin3ya0_z_w48_c_y01g_num.underT k Q) (lin3ya0_z_w48_c_y01g_num.overT k Q).
Theorem fourL_ok : lin3ya3_lstop.passK lin3ya3_lstop.KPass fourLT.
Proof.
 intros N Q K9 K41 Tu H. destruct (lin3ya0_z_w48_c_y01g_num.band_base N Q Tu) as (E & Y & P).
 apply (lin3ya9_lcover.four_drop_line N K9 K41). unfold lin3ya9_lpass.fourDropL. cbv zeta. refine (fourG_ok _ _ _ _ _ _ H).
 - intros c d C D. exact (lin3ya0_z_w48_c_y01g_num.under_ok _ _ Q E Y c d C D).
 - intros c d C D. exact (lin3ya0_z_w48_c_y01g_num.over_ok _ _ Q E Y c d C D).
Qed.
End WidthS.

From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3y03_kid.
From L3 Require lin3xv1_date lin3xv1_margin lin3ya8_z_xu1_kid lin3xs4_kid lin3ya8_z_xs4_kid lin3xs9_kid lin3ya8_z_xs9_kid lin3ya8_z_xs9_part lin3ya8_z_xs9_lift lin3ex4_kid lin3ya8_z_xu9_test lin3xu9_reg lin3ya8_z_xu5_kid lin3ya8_z_xu6_kid lin3xu6_branch lin3ya8_z_xu6_branch lin3xu6_stop lin3xs8_kstop lin3ya8_z_xs8_kstop lin3ya8_z_xs8_kfirst lin3xs8_band lin3xm8_stop lin3x05_shape lin3x05_guard lin3x05_child lin3e41_tow lin3e9_unit lin3w48_c_w41_level lin3w37_stop lin3ex4_ostop lin3e27_geo lin3i20_start lin3e696_law lin3e695_law lin3e227_upper lin3e504_hist lin3e659_bound lin3e259_index lin3f18_sweep lin3e671_law lin3e787_stop lin3e699_guard lin3e699_pin lin3e83_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3y03_num lin3ya0_z_y03_num lin3xv1_cover lin3ya8_z_xv1_cover lin3xv1_kid.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xv1_kidm.
From L3 Require lin3ya5_price lin3ya5_num lin3ya5_side lin3ya5_test lin3ya8_z_xv1_kidm lin3e787_stop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require lin3ya5_cover lin3xw2_room lin3xw2_num lin3xw2_side lin3xw2_test lin3xw2_line lin3ya5_line lin3ya3_z_xs4_stop lin3ya8_z_xu1_kid lin3ya3_lstop lin3h92_meter lin3h05_origin.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Local Notation sideOf := lin3ya5_side.sideOf.
Local Notation quadLeft := lin3ya5_cover.quadLeft.
Local Notation GAP_odd := lin3ya5_cover.GAP_odd.
Local Notation LineStopAt := lin3ya3_lstop.LineStopAt.
(* lin3xw2_cover: THE COVERS OF lin3ya5_cover WITH THE GAP OF THE FOURTH MERGE SHRUNK TO THIN STRIPS, and the three statements leftReg / leftKid / leftLine of work/lin3ya5/FOR_MATH.md outside those strips.
   rungStrip b a Y : w = 2400 Y / a just above the side's top (KE below 400.09, K1 below 460.03), or within 0.0094 of a rung's cut:
     KE  400.20  400.31  400.78  401.25  403.13  405  412.5  420  450;   K1  460.05  460.08  460.20  460.31  460.78  461.25  463.13  465  (472.5 is outside the band). *)
Definition innerCuts : list Z := [256;512;576;640;656;672;676;680;681]%Z.
Definition rungStrip (b:bool) (a Y:Z) : Prop := let U:=lin3xw2_room.unitB b in
 (20480*lin3ya5_price.sideTop b*a<49154400*Y /\ 2048000*Y<(409600-17050*U+8)*a \/ exists c,In c innerCuts /\ (409600-25*c*U-8)*a<2048000*Y<(409600-25*c*U+8)*a)%Z.
Theorem rung_or_strip b a Y : (0<a -> 11*a<=75*Y -> 5*Y<a -> lin3xw2_num.rungRange b a Y \/ (rungStrip b a Y /\ 2400*Y<=472*a))%Z.
Proof.
 intros A Lo Hi. assert (Ub:(lin3xw2_room.unitB b=1 /\ lin3ya5_price.sideTop b=460 \/ lin3xw2_room.unitB b=4 /\ lin3ya5_price.sideTop b=400)%Z) by (destruct b;[left|right];split;reflexivity).
 unfold lin3xw2_num.rungRange,rungStrip. cbv zeta. generalize dependent (lin3xw2_room.unitB b). generalize dependent (lin3ya5_price.sideTop b). intros tp U Ub.
 destruct (Z_lt_le_dec (472*a) (2400*Y)) as [S|S];[left;split;[exact Lo|split;[exact Hi|right;left;exact S]]|].
 destruct (Z_lt_le_dec (20480*tp*a) (49154400*Y)) as [B|B];[|left;split;[exact Lo|split;[exact Hi|left;exact B]]].
 destruct (Z_lt_le_dec (2048000*Y) ((409600-17050*U+8)*a)) as [C|C];[right;split;[left;split;[exact B|exact C]|exact S]|].
 (* one step: above the low edge of a band: inside it, or above *)
 assert (St:forall lo hi,In (lo,hi) lin3xw2_room.rungCuts -> ((409600-25*hi*U+8)*a<=2048000*Y)%Z ->
   (11*a<=75*Y /\ 5*Y<a /\ (49154400*Y<=20480*tp*a \/ 472*a<2400*Y \/ exists lo hi,In (lo,hi) lin3xw2_room.rungCuts /\ (409600-25*hi*U+8)*a<=2048000*Y<=(409600-25*lo*U-8)*a))%Z \/ ((409600-25*lo*U-8)*a<2048000*Y)%Z).
 { intros lo hi I H. destruct (Z_lt_le_dec ((409600-25*lo*U-8)*a) (2048000*Y)) as [G|G];[right;exact G|left]. split;[exact Lo|]. split;[exact Hi|]. right. right. exists lo. exists hi. split;[exact I|split;[exact H|exact G]]. }
 assert (Cu:forall c,In c innerCuts -> ((409600-25*c*U-8)*a<2048000*Y)%Z -> ((409600-25*c*U+8)*a<=2048000*Y)%Z \/ exists c,In c innerCuts /\ ((409600-25*c*U-8)*a<2048000*Y<(409600-25*c*U+8)*a)%Z).
 { intros c I H. destruct (Z_lt_le_dec (2048000*Y) ((409600-25*c*U+8)*a)) as [G|G];[right;exists c;split;[exact I|split;[exact H|exact G]]|left;exact G]. }
 pose proof (St 681 682 ltac:(cbn;tauto) ltac:(clear - C;lia))%Z as Q.
 destruct Q as [Q|Q];[left;exact Q|]. destruct (Cu 681 ltac:(cbn;tauto) Q)%Z as [Q1|Q1];[clear Q|right;split;[right;exact Q1|exact S]].
 pose proof (St 680 681 ltac:(cbn;tauto) Q1)%Z as Q. clear Q1.
 destruct Q as [Q|Q];[left;exact Q|]. destruct (Cu 680 ltac:(cbn;tauto) Q)%Z as [Q1|Q1];[clear Q|right;split;[right;exact Q1|exact S]].
 pose proof (St 676 680 ltac:(cbn;tauto) Q1)%Z as Q. clear Q1.
 destruct Q as [Q|Q];[left;exact Q|]. destruct (Cu 676 ltac:(cbn;tauto) Q)%Z as [Q1|Q1];[clear Q|right;split;[right;exact Q1|exact S]].
 pose proof (St 672 676 ltac:(cbn;tauto) Q1)%Z as Q. clear Q1.
 destruct Q as [Q|Q];[left;exact Q|]. destruct (Cu 672 ltac:(cbn;tauto) Q)%Z as [Q1|Q1];[clear Q|right;split;[right;exact Q1|exact S]].
 pose proof (St 656 672 ltac:(cbn;tauto) Q1)%Z as Q. clear Q1.
 destruct Q as [Q|Q];[left;exact Q|]. destruct (Cu 656 ltac:(cbn;tauto) Q)%Z as [Q1|Q1];[clear Q|right;split;[right;exact Q1|exact S]].
 pose proof (St 640 656 ltac:(cbn;tauto) Q1)%Z as Q. clear Q1.
 destruct Q as [Q|Q];[left;exact Q|]. destruct (Cu 640 ltac:(cbn;tauto) Q)%Z as [Q1|Q1];[clear Q|right;split;[right;exact Q1|exact S]].
 pose proof (St 576 640 ltac:(cbn;tauto) Q1)%Z as Q. clear Q1.
 destruct Q as [Q|Q];[left;exact Q|]. destruct (Cu 576 ltac:(cbn;tauto) Q)%Z as [Q1|Q1];[clear Q|right;split;[right;exact Q1|exact S]].
 pose proof (St 512 576 ltac:(cbn;tauto) Q1)%Z as Q. clear Q1.
 destruct Q as [Q|Q];[left;exact Q|]. destruct (Cu 512 ltac:(cbn;tauto) Q)%Z as [Q1|Q1];[clear Q|right;split;[right;exact Q1|exact S]].
 pose proof (St 256 512 ltac:(cbn;tauto) Q1)%Z as Q. clear Q1.
 destruct Q as [Q|Q];[left;exact Q|]. destruct (Cu 256 ltac:(cbn;tauto) Q)%Z as [Q1|Q1];[clear Q|right;split;[right;exact Q1|exact S]].
 pose proof (St 0 256 ltac:(cbn;tauto) Q1)%Z as Q. clear Q1.
 destruct Q as [Q|Q];[left;exact Q|]. exfalso. clear - Q S A. lia.
Qed.
Definition rungLeft (k:nat) : Prop := rungStrip (sideOf k) (2^pK k) (1021*256*1021*measured k (lastTurn k)).
Lemma pK_pos k : (0<2^pK k)%Z.
Proof. apply Z.pow_pos_nonneg;[reflexivity|unfold lin3e83_law.pK;lia]. Qed.
Lemma left_band k : quadLeft k -> (11*2^pK k<=75*(1021*256*1021*measured k (lastTurn k)) /\ 5*(1021*256*1021*measured k (lastTurn k))<2^pK k)%Z.
Proof. intros (A & B). pose proof (pK_pos k) as P. unfold lin3ya5_price.sideTop in A. destruct (sideOf k);clear - A B P;lia. Qed.
Lemma band_or_left k : let w:=(1021*256*1021*measured k (lastTurn k))%Z in (5*w<2^pK k /\ 11*2^pK k<=75*w)%Z -> lin3xw2_num.rungDrop (sideOf k) k (lastTurn k) \/ rungLeft k.
Proof. intros w (Hi & Lo). destruct (rung_or_strip (sideOf k) (2^pK k) w (pK_pos k) Lo Hi) as [H|(H & _)];[left;exact H|right;exact H]. Qed.
(* the three statements asked for, for either side, outside the strips *)
Theorem left_reg n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> quadLeft k ->
 lin3ya3_z_xs4_stop.StopOK n z (S (lastTurn k)) \/ rungLeft k.
Proof. intros n k Kz Z1 P64 Rt L. destruct (left_band k L) as (Lo & Hi). destruct (band_or_left k (conj Hi Lo)) as [B|B];[left;exact (lin3xw2_side.any_stop n0 z Kz Z1 P64 Rt B)|right;exact B]. Qed.
Theorem left_kid n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> quadLeft k -> (exists hh cb,lin3ya8_z_xu1_kid.StopM n hh cb) \/ rungLeft k.
Proof. intros k Kz K4 P64 L. destruct (left_band k L) as (Lo & Hi). destruct (band_or_left k (conj Hi Lo)) as [B|B];[left;do 2 eexists;exact (lin3xw2_side.any_stop_kid n z Kz K4 P64 B)|right;exact B]. Qed.
Theorem left_line n : let k:=level n in let w:=(1021*256*1021*lin3h92_meter.measuredL k (lin3h92_meter.lastTurnL k))%Z in
 9<=k -> k mod 4=1 -> lin3h05_origin.first_dateO true k<=lin3h92_meter.lastTurnL k -> (11*2^pK k<=75*w /\ 5*w<2^pK k)%Z -> LineStopAt n \/ (rungStrip (sideOf k) (2^pK k) w /\ (2400*w<=472*2^pK k)%Z).
Proof. intros k w K9 M FD (Lo & Hi). destruct (rung_or_strip (sideOf k) (2^pK k) w (pK_pos k) Lo Hi) as [B|B];[left;exact (proj1 (lin3xw2_test.line_any_at n K9 M FD B))|right;exact B]. Qed.
Theorem stop_cover_rung n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3ya8_z_xv1_cover.StopAt n z \/ GAP_two k \/ GAP_four k \/ (GAP_merge_four k /\ rungLeft k) \/ (GAP_odd k /\ rungLeft k) \/ (GAP_rest n /\ rungLeft k).
Proof.
 intros n k Kz Z1 P64 Rt.
 assert (Go:lin3xw2_num.rungDrop (sideOf k) k (lastTurn k) -> lin3ya8_z_xv1_cover.StopAt n z) by (intro B;left;exact (lin3xw2_side.any_stop n0 z Kz Z1 P64 Rt B)).
 assert (Tr:quadLeft k -> lin3ya8_z_xv1_cover.StopAt n z \/ rungLeft k).
 { intro L. destruct (left_band k L) as (Lo & Hi). destruct (band_or_left k (conj Hi Lo)) as [B|B];[left;exact (Go B)|right;exact B]. }
 destruct (lin3ya5_cover.stop_cover_quad n0 z Kz Z1 P64 Rt) as [H|[H|[H|[(H & L)|[H|(H & L)]]]]];fold n k in H;[tauto|tauto|tauto| | |].
 - destruct (Tr L);tauto.
 - assert (Bd:(5*(1021*256*1021*measured k (lastTurn k))<2^pK k /\ 11*2^pK k<=75*(1021*256*1021*measured k (lastTurn k)))%Z) by (pose proof (pK_pos k) as A0;destruct H as (_ & H);cbv zeta in H;clear - H A0;lia).
   destruct (band_or_left k Bd) as [B|B];[left;exact (Go B)|tauto].
 - destruct (Tr L);tauto.
Qed.
Theorem kid_cover_rung n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z ->
 (exists hh cb,lin3ya8_z_xu1_kid.StopM n hh cb) \/ KID_two k \/ GAP_four k \/ (KID_merge_four k /\ rungLeft k) \/ KID_toll k.
Proof.
 intros k Kz K4 P64. destruct (lin3ya5_cover.kid_cover_quad n z Kz K4 P64) as [H|[H|[H|[(H & L)|H]]]];fold k in H;[tauto|tauto|tauto| |tauto].
 destruct (left_kid n z Kz K4 P64 L);tauto.
Qed.

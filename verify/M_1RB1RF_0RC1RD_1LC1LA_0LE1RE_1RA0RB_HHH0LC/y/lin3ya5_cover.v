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
(* lin3ya5_cover: THE STOP COVER WITH THE GAP OF THE FOURTH MERGE SHRUNK, over the base (lin3ya8_z_xv1_cover / _kidm called, not changed).
   In w = 2400/R the gap was 352..480.  Left (quadLeft): the register on KE (k mod 8 = 3, 4, 6; line 1) 400 < w <= 472; on K1 (k mod 8 = 0, 7) 460 < w <= 472;
   at k = 2 mod 8, where the old tight and room laws also stand, 463.1 < w <= 472 and the rest strip GAP_rest above w = 460. *)
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation pK := lin3e83_law.pK.
Definition quadLeft (k:nat) : Prop := let w:=(1021*256*1021*measured k (lastTurn k))%Z in
 (lin3ya5_price.sideTop (lin3ya5_side.sideOf k)*2^pK k<2401*w /\ 2400*w<=472*2^pK k)%Z.
Lemma quad_or_left k : let w:=(1021*256*1021*measured k (lastTurn k))%Z in (5*w<2^pK k /\ 11*2^pK k<=75*w)%Z ->
 lin3ya5_num.quadDrop (lin3ya5_side.sideOf k) k (lastTurn k) \/ quadLeft k.
Proof.
 intros w (Hi & Lo). unfold quadLeft,lin3ya5_num.quadDrop,lin3ya5_num.quadRange. cbv zeta. fold w.
 destruct (Z_lt_le_dec (lin3ya5_price.sideTop (lin3ya5_side.sideOf k)*2^pK k) (2401*w)) as [A|A];[|left;split;[exact Lo|split;[exact Hi|left;exact A]]].
 destruct (Z_lt_le_dec (472*2^pK k) (2400*w)) as [B|B];[left;split;[exact Lo|split;[exact Hi|right;exact B]]|right;split;[exact A|exact B]].
Qed.
Definition GAP_odd (k:nat) : Prop := let w:=(1021*256*1021*measured k (lastTurn k))%Z in k mod 8=2 /\ (4631*2^pK k<24000*w /\ 2400*w<=472*2^pK k)%Z.
Theorem stop_cover_quad n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3ya8_z_xv1_cover.StopAt n z \/ GAP_two k \/ GAP_four k \/ (GAP_merge_four k /\ quadLeft k) \/ GAP_odd k \/ (GAP_rest n /\ quadLeft k).
Proof.
 intros n k Kz Z1 P64 Rt. pose proof (Z.pow_pos_nonneg 2 (pK k) eq_refl ltac:(clear - P64;lia)) as A0.
 assert (Go:lin3ya5_num.quadDrop (lin3ya5_side.sideOf k) k (lastTurn k) -> lin3ya8_z_xv1_cover.StopAt n z) by (intro B;left;exact (lin3ya5_side.quad_stop n0 z Kz Z1 P64 Rt B)).
 destruct (lin3ya8_z_xv1_cover.stop_cover n0 z Kz Z1 P64 Rt) as [H|[H|[H|[H|[H|H]]]]];fold n k in H;[left;exact H|right;left;exact H|right;right;left;exact H| | |].
 - destruct (quad_or_left k (proj2 H)) as [B|B];[left;exact (Go B)|right;right;right;left;exact (conj H B)].
 - assert (Bd:(5*(1021*256*1021*measured k (lastTurn k))<2^pK k /\ 11*2^pK k<=75*(1021*256*1021*measured k (lastTurn k)))%Z) by (destruct H as (_ & [H|H]);clear - H A0;lia).
   destruct (quad_or_left k Bd) as [B|(B1 & B2)];[left;exact (Go B)|]. destruct H as (M & [(_ & H)|(H & _)]).
   + right;right;right;right;left. exact (conj M (conj H B2)).
   + exfalso. unfold lin3ya5_side.sideOf in B1. rewrite M in B1. unfold lin3ya5_price.sideTop in B1. clear - B1 H A0. lia.
 - assert (Bd:(5*(1021*256*1021*measured k (lastTurn k))<2^pK k /\ 11*2^pK k<=75*(1021*256*1021*measured k (lastTurn k)))%Z).
   { destruct H as (_ & (H & _)). cbv zeta in H. fold k in H. clear - H A0. lia. }
   destruct (quad_or_left k Bd) as [B|B];[left;exact (Go B)|right;right;right;right;right;exact (conj H B)].
Qed.
Theorem kid_cover_quad n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z ->
 (exists hh cb,lin3ya8_z_xu1_kid.StopM n hh cb) \/ KID_two k \/ GAP_four k \/ (KID_merge_four k /\ quadLeft k) \/ KID_toll k.
Proof.
 intros k Kz K4 P64. destruct (@lin3ya8_z_xv1_kidm.kid_cover_m lin3ya0_width.w1024 n z Kz K4 P64) as [H|[H|[H|[H|H]]]];fold k in H;[tauto|tauto|tauto| |tauto].
 destruct (quad_or_left k H) as [B|B];[left;do 2 eexists;exact (lin3ya5_side.quad_stop_kid n z Kz K4 P64 B)|tauto].
Qed.

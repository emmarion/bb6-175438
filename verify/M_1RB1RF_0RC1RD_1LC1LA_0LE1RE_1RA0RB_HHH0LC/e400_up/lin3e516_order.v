From L3 Require lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_link lin3e504_age lin3e504_hist lin3e508_dist lin3e511_price lin3e511_rem lin3e511_scale lin3e512_range lin3e516_origin lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e504_hist lin3e38_k2 lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque kap2K c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e504_age lin3e511_scale lin3e512_range lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt aged lin3e507_seq.fee lin3e257_div.token.
From L3 Require Import lin3e508_dist lin3e511_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt aged payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt kap2K c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt kap2K c2K due payout lin3e507_seq.fee.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e223_place.upperP payout lin3e507_seq.fee lin3e227_relay.balanceAt lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP payout lin3e507_seq.fee lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e35_kap lin3e93_sweep.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt kap2K c2K lin3e223_place.upperP aged lin3e507_seq.fee lin3e257_div.token payout lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e511_price lin3e511_rem lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt aged payout lin3e507_seq.fee lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap due.
From L3 Require Import lin3e39_link lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque kap2K aged due lin3e223_place.upperP.
From L3 Require Import lin3e516_origin lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Definition odd_at n x := exists z, x=p4 n*(1+2*z).
Lemma odd_times n m x y : odd_at n x -> odd_at m y -> odd_at (n+m) (x*y).
Proof.
 intros [a ->] [b ->]. exists (a+b+2*a*b). rewrite quad_plus. ring.
Qed.
Lemma odd_unit n x y : odd_at 0 x -> odd_at n y -> odd_at n (x*y).
Proof. exact (odd_times 0 n x y). Qed.
Lemma seed_digit ka : (60<=ka)%nat -> odd_at 25 (15*vL lam2 (kap2K ka) (due ka 0)).
Proof.
 intro K.
 assert (W:(2*26<=P0K ka)%nat).
 { pose proof (proj1 (upper_room ka 0 ltac:(unfold spanT;lia))) as U. lia. }
 destruct (pay_base ka 0 26 ltac:(lia) W) as (a & X).
 destruct (fee_mod ka 26 ltac:(lia) W) as (b & Y).
 assert (Z:exists t,comp ka 0 0=p4 25*(1+2*t)).
 { unfold comp. change (weight 0 0) with (273537564925*1479*1021^3*p4 25).
   set (m:=273537564925*1479*1021^3).
   exists ((87*m-1)/2+15*m*p4 ka).
   change ((87*m-1)/2) with 18730597595172823444235512.
   unfold m. ring. }
 destruct Z as [t T]. rewrite T in X.
 change (p4 26) with (4*p4 25) in X,Y.
 change (p4 25) with 1125899906842624 in X,Y.
 exists (-(lam2-1)*t-lam2/2+2*((lam2-1)*a+b)).
 unfold vL,lam2 in *. change (p4 25) with 1125899906842624. lia.
Qed.
Lemma due_digit ka d : (60<=ka)%nat ->
 odd_at (25+8*d) (15*vL lam2 (kap2K ka) (due ka d)).
Proof.
 intro K. induction d as [|d IH];[exact (seed_digit ka K)|].
 replace (25+8*S d)%nat with (8+(25+8*d))%nat by lia.
 rewrite due_step by lia.
 change (lam2*due ka d+kap2K ka) with (scG lam2 (kap2K ka) (due ka d)).
 rewrite vL_scG. rewrite (Z.mul_comm lam2),Z.mul_assoc,Z.mul_comm.
 apply odd_times;[exists 521220;reflexivity|exact IH].
Qed.
Lemma anchor_digit ka d : (60<=ka)%nat ->
 odd_at (25+8*d) (15*vL lam2 (kap2K ka) (anchor ka d)).
Proof.
 intro K. unfold anchor. generalize (d-1)%nat. intro j.
 induction j as [|j IH].
 - exact (due_digit ka d K).
 - rewrite age_more,age_law. rewrite (Z.mul_comm (muL lam2)),Z.mul_assoc,Z.mul_comm.
   apply odd_unit;[exists 136634826750;reflexivity|exact IH].
Qed.

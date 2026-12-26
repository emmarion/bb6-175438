From L3 Require lin3e27_geo lin3e35_kap lin3e38_k2 lin3e504_age lin3e504_band lin3e504_hist lin3e511_price lin3e511_rem lin3e511_scale lin3e512_range lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e504_hist lin3e504_band lin3e38_k2 lin3e93_sweep.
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
From L3 Require Import lin3e511_scale lin3e93_sweep.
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
Lemma seed_moves ka : (60<=ka)%nat -> 0<vL lam2 (kap2K ka) (due ka 0).
Proof.
 intro K. pose proof (proj2 (proj2 (due_band ka 0 ltac:(lia) ltac:(lia)))) as H.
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
 unfold vL,lam2 in *. lia.
Qed.
Lemma growing ka d :
 (60<=ka)%nat ->
 let a:=aged ka (S d) (due ka d) in
 let b:=aged ka (S (S d)) (due ka (S d)) in
 vL lam2 (kap2K ka) b=muL lam2*lam2*vL lam2 (kap2K ka) a.
Proof.
 intros K a b. unfold a,b. rewrite !aged_mass.
 rewrite (due_step ka d ltac:(lia)).
 rewrite (Nat2Z.inj_succ (S d)),Z.pow_succ_r by lia. unfold vL. ring.
Qed.
Lemma convex l k r a b c :
 1<l -> 1<r -> 0<vL l k a ->
 vL l k b=r*vL l k a -> vL l k c=r*vL l k b ->
 b-a<c-b.
Proof.
 intros L R H A B.
 assert (U:vL l k a<vL l k b) by (rewrite A;nia).
 assert (D:vL l k b-vL l k a<vL l k c-vL l k b).
 { rewrite B. nia. }
 unfold vL in D. nia.
Qed.
Theorem payment_accelerates ka d : (60<=ka)%nat ->
 let a:=fun i=>aged ka (S i) (due ka i) in
 a (S d)-a d<a (S (S d))-a (S d).
Proof.
 intros K a.
 assert (H:0<vL lam2 (kap2K ka) (a d)).
 { unfold a. induction d.
   - rewrite age_more,age_law. apply Z.mul_pos_pos;[unfold muL,lam2;lia|exact (seed_moves ka K)].
   - rewrite (growing ka d K). apply Z.mul_pos_pos;[unfold muL,lam2;lia|exact IHd]. }
 pose proof (growing ka d K) as A. pose proof (growing ka (S d) K) as B.
 exact (convex lam2 (kap2K ka) (muL lam2*lam2) (a d) (a (S d)) (a (S (S d))) eq_refl eq_refl H A B).
Qed.

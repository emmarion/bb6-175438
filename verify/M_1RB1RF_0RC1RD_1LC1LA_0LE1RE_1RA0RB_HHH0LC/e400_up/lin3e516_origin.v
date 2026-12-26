From L3 Require lin3e237_affine lin3e27_geo lin3e38_k2 lin3e39_link lin3e504_age lin3e504_hist lin3e504_update lin3e505_pay lin3e505_survive lin3e512_range.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e504_hist lin3e504_update lin3e38_k2.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K c2K.
From L3 Require Import lin3e505_pay.
Local Open Scope nat_scope.
Local Opaque kap2K c2K.
From L3 Require Import lin3e505_survive.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e504_age lin3e512_range.
Local Open Scope nat_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt aged lin3e507_seq.fee lin3e257_div.token.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt aged payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt kap2K c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt kap2K c2K due payout lin3e507_seq.fee.
Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e223_place.upperP payout lin3e507_seq.fee lin3e227_relay.balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP payout lin3e507_seq.fee lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Opaque payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt kap2K c2K lin3e223_place.upperP aged lin3e507_seq.fee lin3e257_div.token payout lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt aged payout lin3e507_seq.fee lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap due.
From L3 Require Import lin3e39_link lin3e237_affine.
Local Open Scope Z_scope.
Local Opaque kap2K aged due lin3e223_place.upperP.
Definition anchor ka d := aged ka (d-1) (due ka d).
Lemma rise_age ka d j : (6<=ka)%nat ->
 aged ka j (due ka (S d))=scG lam2 (kap2K ka) (aged ka j (due ka d)).
Proof. intro K. rewrite due_step by exact K. apply aged_scale. Qed.
Lemma rise_mark ka d j : (6<=ka)%nat ->
 exitPay ka (j+d) j=aged ka j (due ka d).
Proof.
 intro K. rewrite written_exit by lia. unfold atAge.
 replace (j+d-j)%nat with d by lia. replace (j+d-d)%nat with j by lia. reflexivity.
Qed.
Lemma anchor_age ka d : (1<=d)%nat ->
 reG lam2 (kap2K ka) (anchor ka d)=aged ka d (due ka d).
Proof.
 intro H. unfold anchor,reG. rewrite <-age_more. replace (S (d-1)) with d by lia. reflexivity.
Qed.
Lemma anchor_rows ka d : (6<=ka)%nat -> (1<=d)%nat ->
 let u:=anchor ka d in let k:=kap2K ka in
 exitPay ka (2*d) d=reG lam2 k u /\
 exitPay ka (2*d+1) (S d)=rbG lam2 k u /\
 exitPay ka (2*d+2) (S d)=rcG lam2 k u /\
 payout ka d=rdG lam2 k u /\
 anchor ka (S (S d))=next3 ka u.
Proof.
 intros K D u k.
 replace (2*d)%nat with (d+d)%nat at 1 by lia.
 replace (2*d+1)%nat with (S d+d)%nat by lia.
 replace (2*d+2)%nat with (S d+S d)%nat by lia.
 rewrite !rise_mark,payout_age by lia.
 unfold u,k,next3,T4G,rdG,rcG,rbG. rewrite anchor_age by lia.
 unfold anchor. replace (S (S d)-1)%nat with (S d) by lia.
 rewrite !rise_age by lia. rewrite !age_more. unfold reG,scG,muL. repeat split;ring.
Qed.

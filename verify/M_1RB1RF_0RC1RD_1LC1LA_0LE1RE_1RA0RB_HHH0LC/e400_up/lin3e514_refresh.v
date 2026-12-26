From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c3_marker lin3d27_death lin3d38_level0 lin3e13_turn lin3e205_turn lin3e20_asc lin3e223_place lin3e223_token lin3e486_front lin3e494_front lin3e494_place lin3e506_follow lin3e506_wipe lin3e512_turn lin3e93_sweep lin3e9_inv lin3e9_ret lin3r_round lin3r_rules lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3c3_marker lin3d27_death lin3e9_inv lin3e9_ret lin3e13_turn lin3e20_asc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token.
From L3 Require Import lin3e512_turn lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due lin3e512_range.payout lin3e507_seq.fee.
From L3 Require Import lin3e494_front lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt.
From L3 Require Import lin3e506_wipe lin3e205_turn lin3e223_token lin3e506_follow lin3e494_place lin3e486_front lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Definition refreshed m v := startRow m (N.of_nat (v-2)).
Lemma place_returned ka b t X l r v Bs out :
 6<=ka -> 2*(2+t)+5<=b+2<=12*ka -> lowerTrail ka (b+2) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 3<=v -> ge2 Bs ->
 gapsR Bs ([S0]^^(v-2) *> mk6 *> r)=[S0]^^(N.to_nat (X-2)) *> out ->
 let i:=b+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 lin3w_wipe.CHr (ls (ls (two_in ka b l) (btoks (stripe ka b t))) (btoks Bs))
      [2;v] [Tp] r -[tm]->+ placed ka i (S t) l w out.
Proof.
 intros K F J U V GE Gap i w.
 assert (OK:Forall (le 2) ([2;v]++btoks Bs)).
 { constructor;[lia|]. constructor;[lia|exact (btoks_ge2 Bs GE)]. }
 assert (Side:rs (tl0 (lin3w_episodes.fw ([2;v]++btoks Bs) [Tp])) r =
    [S0]^^(N.to_nat (X-2)) *> out).
 { rewrite lin3d38_level0.fw_app,walk_blocks by (exact GE || apply lin3d38_level0.startsPO'_fw;reflexivity).
   rewrite lin3e205_turn.peel by exact V. exact Gap. }
 destruct (place_under ka b t X l out _ [Tp] r K F J U OK eq_refl Side) as (T & _ & P).
 split;[exact T|]. rewrite !lin3d27_death.CHr_ls. exact P.
Qed.

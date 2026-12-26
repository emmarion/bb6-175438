From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3c3_marker lin3e137_cnt lin3e20_asc lin3e20_zone lin3e213_pair lin3e221_loop lin3e222_pair lin3e223_place lin3e223_token lin3e224_rear lin3e360_open lin3e486_front lin3e494_front lin3e500_amount lin3e500_join lin3e500_rise lin3e500_up lin3e506_cycle lin3e506_move lin3e514_refresh lin3e92_inv lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3c3_marker lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e221_loop lin3e137_cnt lin3e506_move lin3e500_amount lin3e500_rise lin3e500_join lin3e224_rear lin3e360_open.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e506_cycle.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due lin3e512_range.payout lin3e507_seq.fee.
From L3 Require Import lin3e494_front.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt.
From L3 Require Import lin3e223_token lin3e486_front lin3e500_up lin3e213_pair lin3e92_inv.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e514_refresh lin3e222_pair.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Transparent lin3e227_relay.balanceAt upperP.
Definition returnPoint n Fb b u Bs v r :=
 lin3w_wipe.CHr
   (ls (ls (from_index (S n) Fb (b+8)) (btoks (stripe (level n) (b+6) (S (S u))))) (btoks Bs))
   [2;v] [Tp] r.
Theorem shift_return n Fb b u s m Bs v r out :
 let ka:=level n in
 6<=ka -> 2*(2+u)+5<=b -> b+14<=12*ka -> b+16<=cntA (S n) false ->
 stripeGate ka b u -> carryData ka b u s m -> 3<=v -> ge2 Bs ->
 gapsR Bs ([S0]^^(v-2) *> mk6 *> r)=[S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 onStripe n Fb (returnPoint n Fb b u Bs v r) b u out.
Proof.
 intros ka K I J Count (Tr & Cy & d & H & Test) C V GE Gap.
 set (j:=b+8) in *. set (e:=S (S u)) in *.
 assert (D:2*(2+u)+5<=b /\ b+6<=12*ka) by lia.
 pose proof (amount_from_child ka b u s m K D C) as A.
 rewrite (saved_exact ka b u s m K D C) in Gap.
 set (l:=from_index (S n) Fb (b+16)).
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 destruct (place_returned ka (b+6) e (saved_amount ka b u) L r v Bs out K
   ltac:(unfold e;lia) ltac:(replace (b+6+2) with j by (unfold j;lia);exact Tr)
   (proj1 A) V GE Gap) as (F & Move).
 replace (b+6+2) with j in F,Move by (unfold j;lia).
 assert (Z:S (S (sizeM ka))<=upperP ka)
  by (rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia).
 destruct (full_cycle ka j e (lowerGap ka j e (saved_amount ka b u)) l out (upperP ka)
   K ltac:(unfold j,e;lia) ltac:(unfold j;lia) Cy Z F)
   as ((W & G) & (B & _) & rho & a & Pay & Run).
 destruct (tested_ascent ka j (2+e) d (produced ka j e) rho a (saved_gap ka b u)
   l (stripe ka (j+6) (S (S e))) out K ltac:(lia)
   ltac:(unfold expOK,j,e;lia) ltac:(unfold j;lia) H Test W Pay G B)
   as (_ & s' & x & C' & End).
 split;[exact (amount_from_child ka j e s' x K ltac:(unfold j,e;lia) C')|].
 exists s',x. split;[exact C'|].
 split;[exact (saved_balance ka b u s' x K (conj (proj1 D) J) A C')|].
 unfold returnPoint. rewrite (four_from n Fb b Count).
 exact (progress_trans _ _ _ _ Move (progress_trans _ _ _ _ Run End)).
Qed.

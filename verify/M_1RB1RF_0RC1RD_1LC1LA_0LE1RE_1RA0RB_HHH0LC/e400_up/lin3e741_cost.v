From L3 Require lin3e707_cost.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e472_entry lin3e123_tg lin3e206_toll lin3e111_conv.
Import ListNotations.
From L3 Require Import lin3e111_marg lin3e714_reserve lin3e714_train lin3e740_test lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 credit.
Lemma freeze_budget m q I P b :
 128<=P -> 64<=q -> q<=limit P -> paidEnd m q ->
 margin 16 (p4 P) K1 0 q b (K1,[],q,I) ->
 (12*Z.of_nat q+12<=I /\ credit m+3*p4 (q-17)<=I-4*Z.of_nat q-6)%Z.
Proof.
 intros L Q U D A.
 destruct (bounds 16 (p4 P) K1 0 q b _ ltac:(lia) (big_price P L) (lin3e707_cost.small_cost P q L U) A)
    as (t & M & B & C).
 cbn [Mg] in M. cbn [zl keep isV] in C. pose proof (BQ_ge q).
 assert (Y:(256*p4 (q-16)<=p4 q)%Z).
 { replace 256%Z with (4^4)%Z by reflexivity.
   rewrite !p4_eq,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 pose proof (big_price P L). unfold paidEnd in D. rewrite (spare q Q) in Y,D.
 pose proof (p4_pos (q-17)). lia.
Qed.

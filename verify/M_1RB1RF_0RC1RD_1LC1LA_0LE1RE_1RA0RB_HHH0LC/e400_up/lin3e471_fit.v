From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e123_chk lin3e471_wake lin3e471_margin lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition outgoing b q c p : cst :=
 (KE,0,new_res b,(q+1)%N,(c-cost (2*Z.of_nat p+3) (zex 0 (q+1)))%Z).
Lemma head_budget q p c b :
 (64<=q)%N -> (bqe q<=2*Z.of_nat p+2)%Z ->
 (BQ (N.to_nat q)<=frzroom KE p)%Z /\
 (UU*(frzroom KE p+40)<=
 (c-(c-cost (2*Z.of_nat p+3) (zex 0 (q+1))))*
 zlK (KE,0%nat,N.to_nat (q+1),new_res b))%Z.
Proof.
 intros H E. pose proof (room_bd KE p) as R. cbn [isV] in R.
 split.
 - pose proof (bqe_ok q). pose proof (pow2_le (bqe q) (2*Z.of_nat p+2) ltac:(unfold bqe in *;lia)). lia.
 - rewrite zlK_zex. replace (c-(c-cost (2*Z.of_nat p+3) (zex 0 (q+1))))%Z
    with (cost (2*Z.of_nat p+3) (zex 0 (q+1))) by ring.
   pose proof (zex_ge 0 (q+1) ltac:(lia)).
   apply (cost_ok (2*Z.of_nat p+3) _ _ 40);[lia|lia|lia|apply UU_small;lia].
Qed.
Theorem head_fit s q p c b :
 (64<=q)%N -> (1<=c)%Z -> b<4 -> (bqe q<=2*Z.of_nat p+2)%Z ->
 fitsT s (toT (KE,1,b,q,c)) ->
 exists h I, s=(KE,[h],N.to_nat q,I) /\
 h<=1 /\ (8<=lval [h] (N.to_nat q) I)%Z /\
 (2*lval [h] (N.to_nat q) I+Z.of_nat (head_cost (N.to_nat q))+4<=
 8*p4 (N.to_nat q)*(Z.of_nat h+1))%Z /\ head_cost (N.to_nat q)<=6*Lp p /\
 fitsT (woke (N.to_nat q) p I) (toT (outgoing b q c p)).
Proof.
 intros Q C B E [F (m & H & M)].
 pose proof (marg_BQ s (KE,1,N.to_nat q,b) c m F ltac:(cbn [qK];lia) C M) as L.
 destruct (head_budget q p c b Q E) as [R D].
 destruct s as [[[k hd] j] I]. destruct F as (-> & Len & -> & Hb).
 destruct hd as [|h [|t hd]];cbn [length] in Len;try discriminate.
 assert (A:b=bres I) by (unfold bokP in Hb;lia). subst b.
 destruct (head_margin _ _ _ _ _ H L R) as (a & u & v & w & H1 & Z1).
 exists h,I. split;[reflexivity|]. split;[exact a|]. split;[exact u|].
 split;[exact v|]. split;[exact w|].
 assert (F1:fits (woke (N.to_nat q) p I) (KE,0%nat,N.to_nat (q+1),new_res (bres I))).
 { unfold fits,woke. split;[reflexivity|]. split;[reflexivity|]. split;[lia|].
   rewrite head_res. left. split;[unfold new_res;destruct (Nat.even (bres I));lia|reflexivity]. }
 split;[exact F1|]. exists (frzM KE m (frzroom KE p)). split;[exact H1|].
 rewrite <- (zl_fits _ _ F1) in D.
 eapply (marg_step c _ _ _ 4 m _ (frzroom KE p) 40 ltac:(lia) Z1 M);[|exact D].
 unfold frzM. cbn [isV]. lia.
Qed.

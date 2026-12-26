From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e69_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e67_step lin3e72_ind lin3e69_stop lin3e69_size lin3e65_child lin3e84_seq lin3e69_lci lin3e72_join lin3e196_num lin3e65_const lin3e69_step.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma top_bound F a p L Q G Sv H :
 F=4096*Q -> 2208*a+577<=Q -> 1<=a -> p=46*a+12 ->
 16*p<=L -> 3*L+1<=Q -> G<=24*L -> Sv<=4370*Q -> H<=8*L ->
 3*((22*F^2-120*(2*p+4+3)*(F+1)-127-30*F*(80*a+28-8*p-30)-15*(4-4)
  + 5*(3*(p+2+G+H+12*p+51)+3*(Sv-80*a-22-4)+2*F+24*p+103))/15+6)<=5*F^2.
Proof.
 intros. assert (Y:30*F*(80*a+28-8*p-30)>=-F^2) by nia.
 assert (U:120*(2*p+4+3)*(F+1)>=0) by nia.
 assert (F^2>=500000*F) by nia. lia.
Qed.
Lemma upper_even m : Nat.even m=true -> 3*tAS m<=5*scale m^2.
Proof.
 intro O. destruct (memo_seq_closed m) as (_ & HN & HL & _).
 assert (M:(1<=S m)%nat) by lia.
 pose proof (lev_pa (S m) (seqL m) M HN HL) as Pa.
 pose proof (lev_am _ _ M HN HL) as Am.
 pose proof (lev_Lp _ _ M HN HL) as Lp.
 destruct (Q_bd _ _ M HN HL) as (Q1 & Q2 & _).
 pose proof (proj2 (Sv_bd _ _ M HN HL)) as Sv.
 pose proof (proj1 (lin3e69_step.F_Q _ _ M HN HL)) as F.
 pose proof (proj2 (G_val _ _ M HN HL)) as G.
 pose proof (proj1 (z_closed _ _ M HN HL (kOf (seqL m)))) as Z0.
 assert (A:0<=16^Z.of_nat (kOf (seqL m))) by (apply Z.pow_nonneg;lia).
 assert (B:- (3312+5760*aL (S m))*16^Z.of_nat (kOf (seqL m))<=0) by nia.
 unfold tAS. rewrite O. unfold tAz,N15f,UcR,scale.
 rewrite (Yg_val _ _ M HN HL),(proj1 (Fb2_val _ _ M HN HL)),(proj2 (EvF_lv _ _ M HN HL)).
 replace (Z.of_nat (2*lp (seqL m)+4)) with (2*Z.of_nat (lp (seqL m))+4) by lia.
 pose proof (qKv_k (lp (seqL m)) ltac:(lia)) as Q.
 rewrite (absQ_k (lp (seqL m)) ltac:(lia)).
 eapply top_bound;[exact F|exact Q2|lia|exact Pa|exact Lp|exact Q1|lia|exact Sv|lia].
Qed.

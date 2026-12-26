From L3 Require lin3e0_fastphi lin3e23_seq.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e84_seq lin3e96_ind.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e98_train lin3e93_sweep lin3e197_dash lin3e72_ind lin3e121_lev lin3e22_chk lin3e112_join lin3e91_irr lin3e112_cls lin3e200_touch lin3e24_coord lin3e74_c0 lin3e74_run lin3e72_join lin3e69_seq lin3e56_memo lin3e48_abse.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma sum_four q : exists k, Z.of_N (sumN (dtsN q))+2*Z.of_nat q=4*k.
Proof.
 induction q as [|q [k H]];[exists 0;reflexivity|].
 pose proof (lin3e98_train.six_mod4 q) as M.
 pose proof (N.div_mod (6*lin3e0_fastphi.LpF q) 4 ltac:(lia)).
 cbn [dtsN sumN]. exists (k + Z.of_N (6*lin3e0_fastphi.LpF q/4)+1). lia.
Qed.
Lemma sub_four n : let t:=lp (seqL (S n)) in
 exists k, EvEK t (lin3e23_seq.xqN (S (S n)+2) 0) = 4*k.
Proof.
 intros t. pose proof (memo_seq_closed (S n)) as R.
 pose proof (na_seq (S n)) as N.
 pose proof (EV0_15 (S (S n)) (seqL (S n)) ltac:(lia) R N) as U.
 destruct (EV0_bd (S (S n)) (seqL (S n)) ltac:(lia) R N) as [_ F].
 fold t in U,F.
 exists (EvEK t (lin3e23_seq.xqN (S (S n)+2) 0) / 4). lia.
Qed.
Lemma gap_mod n u : Nat.even n=false ->
 let q:=S (qE n) in let b:=Fb0of n (aEBN n u) in
 gDeath (S (S n)) (seqL (S n)) b (dtsN q) mod 4=2.
Proof.
 intros E q b. destruct (eb_far n u E) as (A & M & _). fold b in A,M.
 pose proof (N.div_mod (b-4) 4 ltac:(lia)) as B.
 destruct (sub_four n) as (w & F).
 destruct (sum_four q) as (s & D).
 destruct (Uout_mod4 (P0K (S (S n)+2))) as (t & T).
 destruct (Kd_mod4 (P0K (S (S n)+2))) as (k & K).
 pose proof (lp_S n) as L.
 destruct (memo_seq_closed (S n)) as (_ & J & H & _).
 pose proof (lev_a4 (S (S n)) (seqL (S n)) ltac:(lia) J H) as P.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in P by lia.
 unfold gDeath,Fb1I. rewrite dtsN_length,F,T,K. lia.
Qed.
Theorem two n u G gd X m h : Nat.even n=false ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 at_irr n G gd X m h -> h=2%nat.
Proof.
 intros E B (_ & _ & _ & V & _ & H). destruct (Ew4 X) as (a & A).
 pose proof (gap_mod n u E) as J. cbv zeta in J. rewrite <- B in J.
 unfold afterE in V. lia.
Qed.
Local Open Scope nat_scope.

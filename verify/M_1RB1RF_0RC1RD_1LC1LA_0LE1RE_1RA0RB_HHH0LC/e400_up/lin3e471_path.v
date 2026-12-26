From L3 Require lin3e44_reach.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e51_sweepv lin3e107_cfold lin3e17_val.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e111_item lin3e123_tg lin3e123_chk lin3e459_join lin3e130_cy lin3e470_length lin3e51_wakef lin3e470_exit lin3e471_wake lin3e471_margin lin3e471_fit lin3e98_frz0 lin3e93_frz lin3e347_tail lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wake_total p z :=
 (z+Z.of_nat (length (fzBL p (Nfz p)))-Z.of_nat (length (fbL p 0)))%Z.
Theorem reach_awake q p c b z :
 1<=p -> (64<=q)%N -> (1<=c)%Z -> b<4 -> (bqe q<=2*Z.of_nat p+2)%Z ->
 reaches6 (KE,1,b,q,c) (fzB p 0inf) z ->
 reaches6 (outgoing b q c p) (fbehind p 0 0inf) (wake_total p z).
Proof.
 intros P Q C B E (s & W & G & n & F & R & A & Run).
 destruct (head_fit _ _ _ _ _ Q C B E F) as (h & I & -> & H & L & U & Cost & F1).
 destruct (counted_head _ _ _ _ 0 P H L U Cost _ _ R left6 n 0inf)
   as (V & K & j & R1 & Walk & Eq).
 rewrite Nat.add_0_r,lin3e44_reach.zeros_blank in Walk.
 exists (woke (N.to_nat q) p I),V,K,j. split;[exact F1|]. split;[exact R1|]. split.
 - unfold wake_total. rewrite Nat.add_0_r in Eq. lia.
 - exact (progress_evstep_trans _ _ _ _ Run Walk).
Qed.
Definition awake6 b : cst := (KE,0,new_res b,150132234%N,999992306%Z).
Lemma awake_number b :
 outgoing b 150132233 999992308 terminal6=awake6 b.
Proof.
 unfold outgoing,terminal6. rewrite N_nat_Z. reflexivity.
Qed.
Definition end6 : cst := (K1,0,0,262914490%N,999992294%Z).
Definition final_class p := JOc (OTb (terminal_train (p-1)) 0 160 160).
Definition final_train p := XO (OT (dtsN p) (2^160)%N).
Lemma train_test b :
 cchk (awake6 b) [final_class terminal6]=Some end6.
Proof.
 unfold final_class,terminal_train,terminal6.
 rewrite !Nat2N.inj_sub,N2Nat.id.
 unfold awake6,new_res. destruct (Nat.even b);vm_compute;reflexivity.
Qed.
Lemma train_class p : 4<=p ->
 Forall2 inItB [final_train p] (map toIt [final_class p]).
Proof.
 intro P. constructor;[|constructor]. split.
 - destruct p as [|p];[lia|]. replace (S p-1) with p by lia.
   apply terminal_segments. lia.
 - split;[reflexivity|]. split;apply Z.le_refl.
Qed.
Lemma train_side p : fbehind p 0 0inf=itemsV [final_train p] 0inf.
Proof.
 unfold fbehind,final_train. cbn [itemsV objsV map].
 rewrite !lin3e44_reach.zeros_blank,dts_dtsN. reflexivity.
Qed.
Definition sweep_credit total :=
 exists b z, b<4 /\ terminal_credit b z /\
 total=(wake_total terminal6 z+Z.of_nat (ilen [final_train terminal6]))%Z.

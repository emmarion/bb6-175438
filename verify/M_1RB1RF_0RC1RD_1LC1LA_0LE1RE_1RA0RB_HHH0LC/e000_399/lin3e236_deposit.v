From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e20_zone lin3e214_end lin3e216_room lin3e221_loop lin3e223_place lin3e224_cross lin3e38_fin lin3e226_space lin3e42_fast lin3e229_hit lin3e230_fire lin3e234_scale lin3e233_pass lin3e233_train lin3e232_upper lin3e227_room lin3e34_tr lin3e232_psi lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition deposit s m inc := bigToken s (inc+m)%N.
Definition front3 ka:=Pnx (upperP ka).
Definition depositSize n:=S (S (z3 (third (level n)) (span3 n))).
Lemma deposit_scale n :
 front3 (level n)+5<=depositSize n /\ exitSize n<=depositSize n /\
 even3 n=S (depositSize n).
Proof.
 destruct (train_scale n) as (A & H & Q). unfold depositSize,front3,even3,z3.
 unfold third in *. lia.
Qed.
Lemma deposit_price n y :
 (p4 (even3 n)<=4*Z.of_N (y-2))%Z ->
 (p4 (depositSize n)<=Z.of_nat (N.to_nat y))%Z.
Proof. rewrite (proj2 (proj2 (deposit_scale n))),fourS. lia. Qed.
Lemma deposit_room n x g rho m s inc :
 let ka:=level n in let a:=deposit s m inc in
 fired ka x g rho m s inc ->
 (2*hitValue (upperP ka) x (Z.of_N g)<=5*4^Z.of_nat (qHigh ka))%Z ->
 (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 (p4 (exitSize n)<=Z.of_nat (N.to_nat a))%Z /\
 (B0of (upperP ka) (M2K ka)<=Z.of_N (a-2))%Z.
Proof.
 intros ka a H B. assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (fired_large _ _ _ _ _ _ _ K H B) as D.
 assert (U:(p4 (third ka)<=2*Z.of_N (a-2))%Z) by
   (unfold psi in D; unfold a,deposit,bigToken;lia).
 split;[exact U|]. split.
 - pose proof (separate n) as Y. cbv zeta in Y. fold ka in Y.
   pose proof (four_pos (upperP ka)). pose proof (four_pos (exitSize n)). lia.
 - set (P:=upperP ka) in *.
   apply large_B0.
   + exact (regA_PL ka 1 K).
   + pose proof (lvk2_K _ K) as F. fold (upperP ka) in F. fold P in F.
     destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A & C & _). lia.
   + pose proof (compare_p4 (S (S (S (S (S (S (P+P))))))) (third ka)
       ltac:(unfold third,Pnx;fold P;lia)) as A.
     rewrite !fourS,p4plus in A. lia.
Qed.

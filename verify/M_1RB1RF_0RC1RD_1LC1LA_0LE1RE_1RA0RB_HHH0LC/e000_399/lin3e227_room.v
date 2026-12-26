From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e35_kap lin3e20_zone lin3e214_end lin3e216_room lin3e221_loop lin3e38_sz lin3e223_place lin3e224_cross lin3e38_fin lin3e226_train lin3e226_space lin3e42_fast lin3e42_e3 lin3e34_tr lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma large_B0 P M G : RegA P -> 4*M<=4^Z.of_nat P ->
 2048*(p4 P*p4 P)<=Z.of_N G -> B0of P M<=Z.of_N G.
Proof.
 intros A B F. rewrite p4_eq in F.
 pose proof (proj1 A) as H.
 pose proof (A_big _ H) as Q. pose proof (L_A _ H) as L.
 set (a:=4^Z.of_nat P) in *.
 pose proof (pos_room P M (Z.to_N (1024*(a*a))) A B
    ltac:(fold a;rewrite Z2N.id by nia;lia)) as E.
 rewrite Z2N.id in E by nia.
 unfold B0of. rewrite (KR_R _ H),(UoN_R _ H),(KdC_R _ H). nia.
Qed.
Lemma stack_room n y :
 p4 (exitSize n)<=Z.of_nat y ->
 B0of (upperP (level n)) (M2K (level n))<=Z.of_N (N.of_nat (y-2)).
Proof.
 intro Y. set (ka:=level n) in *.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 apply large_B0.
 - exact (regA_PL ka 1 K).
 - unfold M2K,upperP. pose proof (Z.div_mod (4^Z.of_nat (Pnx (PK ka)) -
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (4^Z.of_nat (Pnx (PK ka)) -
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)). lia.
 - set (P:=upperP ka).
   assert (Q:(S (S (S (S (S (S (P+P))))))<=exitSize n)%nat).
   { unfold exitSize,trainExit,qHigh,P,ka. lia. }
   pose proof (compare_p4 _ _ Q) as H.
   rewrite !fourS,p4plus in H.
   pose proof (four_pos P). nia.
Qed.

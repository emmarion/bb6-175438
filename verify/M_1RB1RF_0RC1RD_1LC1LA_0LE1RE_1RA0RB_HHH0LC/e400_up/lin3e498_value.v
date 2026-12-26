From L3 Require lin3e19_can.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3s7_blk.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e83_law lin3e223_place.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e12_unit2 lin3e495_res lin3e38_win lin3e498_words lin3e69_stop lin3e481_width lin3e488_res lin3e214_end lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition new_c n := upper_res (n+45) 12 1 (S (n+50)).
Lemma powers_high n :
 p4 (n+45)=1237940039285380274899124224*p4 n /\ p4 (S (n+50))=5070602400912917605986812821504*p4 n /\
 p4 (n+50)=1267650600228229401496703205376*p4 n /\ p4 (S (S (n+50)))=20282409603651670423947251286016*p4 n.
Proof.
 rewrite !fourS,!p4plus. change (p4 45) with 1237940039285380274899124224.
 change (p4 50) with 1267650600228229401496703205376. repeat split;ring.
Qed.
Lemma size_high n :
 3*Z.of_nat (upperP (n+45))=227780967228509970581438857216*p4 n-40.
Proof.
 pose proof (P2_u (n+45) ltac:(lia)) as A.
 rewrite <-p4_eq,(proj1 (powers_high n)) in A. unfold upperP. lia.
Qed.
Lemma high_value n :
 let P:=Z.of_nat (upperP (n+45)) in let T:=Z.of_N (Tv (wNF (uL2 n))) in
 new_c n=p4 (S (n+50))-5-3*P-T.
Proof.
 intros P T. destruct (powers_high n) as (A & B & _).
 pose proof (size_high n) as V. fold P in V.
 pose proof (lin3e498_words.wNF_Tv n) as L.
 pose proof (radix_Z n) as R. pose proof (lin3e19_can.p4_pos n) as F.
 assert (D:3*T=792281625142643375935439503360*p4 n+123475272527927852662700114048)
   by (unfold T;lia).
 set (z:=p4 (S (n+50))-5-3*P-T).
 assert (E:15*z= -5960*p4 (n+45)-115-273537564925*Yq (n+45) 12 3+
             p4 (S (n+50))*51974707253471786041344015).
 { unfold Yq,cqK. change (1021^Z.of_nat (3-2)) with 1021.
   change (p2 (4*Z.of_nat 12-6-8*Z.of_nat (3-2))) with 17179869184.
   change (uK (n+45)) with (4^Z.of_nat (n+45)). rewrite <-p4_eq. unfold z. lia. }
 assert (Y:0<=z<p4 (S (n+50))) by (unfold z;lia).
 unfold new_c,upper_res. change (2+1)%nat with 3%nat.
 transitivity (z mod p4 (S (n+50)));[|apply Z.mod_small;exact Y].
 rewrite (residue15 _ _ _ _ E). f_equal. ring.
Qed.
Lemma high_last n : new_c n mod 4=3.
Proof.
 rewrite high_value. cbv zeta.
 pose proof (size_high n) as V. pose proof (Tv_mod4 (wNF (uL2 n))) as T.
 pose proof (N.div_mod (Tv (wNF (uL2 n))) 4 ltac:(lia)) as D.
 rewrite (proj1 (proj2 (powers_high n))). lia.
Qed.

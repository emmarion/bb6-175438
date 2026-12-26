From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e35_cst.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e214_end lin3e216_room lin3e9_unit lin3e27_law lin3e221_loop lin3e223_place lin3e224_cross lin3e225_path lin3e226_train lin3e226_space lin3e42_fast lin3e34_tr lin3e227_room lin3e227_upper lin3e39_sz lin3e35_hcr lin3e30_e2c lin3e36_deb lin3e19_cert lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition thirdGap (P:nat) (gf:N) :=
 Z.of_N gf-Z.of_nat (debc (2*P+3))-U16' P.
Lemma cost_child P : RegA P ->
 debB (2*P+3)=true /\ 0<=U16' P /\
 Z.of_nat (debc (2*P+3))+U16' P<=1024*(p4 P*p4 P).
Proof.
 intros (R & C & _).
 split;[apply debB_all;lia|]. split;[rewrite U16'_fast;apply hu16c_gen;lia|].
 rewrite (ccU_R _ R C), p4_eq.
 pose proof (pow4_L (2*P+3)) as H.
 replace (Z.of_nat (S (2*P+3))) with (Z.of_nat P+Z.of_nat P+4) in H by lia.
 rewrite !Z.pow_add_r in H by lia. change (4^4) with 256 in H. nia.
Qed.
Lemma cost_merge P b : RegA P -> 4*b<=4^Z.of_nat P ->
 KR P + tollL P + 8 + MRof P b<=2048*(p4 P*p4 P).
Proof.
 intros R B. set (S0':=2048*(p4 P*p4 P)).
 pose proof (four_pos P) as Pos. assert (A:0<=S0') by (unfold S0';nia).
 pose proof (large_B0 P b (Z.to_N S0') R B ltac:(rewrite Z2N.id by lia;exact (Z.le_refl _))) as H.
 rewrite Z2N.id in H by exact A. unfold B0of in H. fold (tollL P) in H. lia.
Qed.
Lemma exit_reserve n y :
 p4 (exitSize n)<=Z.of_nat y ->
 let P:=upperP (level n) in 2*(2+3072*(p4 P*p4 P))<=Z.of_nat y.
Proof.
 intros Y P.
 assert (Q:(S (S (S (S (S (S (S (P+P)))))))<=exitSize n)%nat).
 { unfold exitSize,trainExit,qHigh,P,childP. lia. }
 pose proof (compare_p4 _ _ Q) as H.
 rewrite !fourS,p4plus in H. pose proof (four_pos P). nia.
Qed.

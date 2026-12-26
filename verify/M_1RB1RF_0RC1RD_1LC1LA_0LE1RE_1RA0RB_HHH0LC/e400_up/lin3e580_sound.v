From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e36_deb.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m3_child lin3r13_psi lin3e19_cert.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e424_gate lin3e425_enter lin3e580_gate lin3e273_merge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cd_sound P n rho g Y a j k :
 n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 (psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y)%Z ->
 (0<=Y)%Z -> (2*Y<=5*4^Z.of_nat n)%Z ->
 cdGate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Proof.
 intros -> L R G E B T W.
 destruct (debB_spec P (debB_all P ltac:(lia))) as (y & D & A).
 assert (U:(2*Z.to_N Y<=5*4^N.of_nat (S P))%N).
 { apply N2Z.inj_le. rewrite !N2Z.inj_mul,Z2N.id by exact B.
   rewrite N2Z.inj_pow,nat_N_Z. exact T. }
 assert (V:Z.of_N (Z.to_N Y)=(psi (FE (S P) tE) rho-Z.of_N g+(4*Z.of_nat (S P)+8))%Z).
 { rewrite Z2N.id by exact B. symmetry. exact E. }
 exact (cd_child P rho g _ y (Z.to_N Y) a j k L ltac:(lia) G D A V U W).
Qed.
Definition allGate n a j k y :=
 (lin3e273_merge.gate n a j k y || (adGate n a j k y || cdGate n a j k y))%bool.
Theorem all_sound P n rho g Y a j k :
 n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 (psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y)%Z ->
 (0<=Y)%Z -> (2*Y<=5*4^Z.of_nat n)%Z ->
 allGate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Proof.
 intros H L R G E B T W. unfold allGate in W. rewrite !orb_true_iff in W.
 destruct W as [W|[W|W]].
 - exact (gate_sound P n rho g Y a j k H L R G E B T W).
 - exact (ad_sound P n rho g Y a j k H L R G E B T W).
 - exact (cd_sound P n rho g Y a j k H L R G E B T W).
Qed.

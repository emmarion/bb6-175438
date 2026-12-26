From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3s7_blk lin3e105_tw lin3e107_cons lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e105_skel lin3e123_tg lin3e123_chk lin3e51_vseg lin3e106_cons lin3e395_pieces lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition smallKap (p:N) : N :=
 let t:=11%nat in
 let m:=(p-11)%N in
 (m + cellsW (blkN t (LpN t - (2+m))))%N.
Lemma smallKap_ok p : (11<=p<=2009427)%N ->
 kapG 2 (N.to_nat p)=smallKap p.
Proof.
 intro B. unfold smallKap. cbv zeta.
 replace (N.to_nat p) with (N.to_nat (p-11)+11)%nat by lia.
 rewrite kapG_split by (change (LpN 11) with 5592405%N || idtac;lia).
 rewrite N2Nat.id. reflexivity.
Qed.
Definition frozen_part p := 1+2*Z.of_N p+Z.of_N (smallKap p).
Lemma frozen_mod p g : (11<=p<=2009427)%N ->
 Z.of_nat (length (fzBL (N.to_nat p) (N.to_nat g))) mod 4 =
 (frozen_part p+Z.of_N g) mod 4.
Proof.
 intro B. unfold fzBL. rewrite !length_app,!len_p1,flat_len.
 pose proof (rl_fz (N.to_nat p)).
 pose proof (Nfz_kap (N.to_nat p) ltac:(lia)) as A.
 rewrite smallKap_ok in A by exact B. unfold frozen_part. lia.
Qed.
Lemma train_mod q n : Z.of_nat (tlenN (dsegN q n)) mod 4=0.
Proof.
 induction n as [|n IH];[reflexivity|].
 cbn [tlenN dsegN]. rewrite lin3e0_fastphi.LpF_eq.
 pose proof (LpN3 (q+n)) as E. rewrite <-p4_eq,p4S' in E. lia.
Qed.
Fixpoint seg_part ss :=
 match ss with
 | []=>0
 | GBm r _ _::t=>6+Z.of_nat r+seg_part t
 | DBt _ _::t=>seg_part t
 end.
Lemma seg_mod ss gs : segsOK gs (map toSeg ss) ->
 Z.of_nat (tlenN gs) mod 4=seg_part ss mod 4.
Proof.
 revert gs. induction ss as [|[r a b|q n] t IH];intros gs S0.
 - change (gs=[]) in S0. subst. reflexivity.
 - destruct S0 as (g & xs & -> & [E _] & X). unfold rN in E.
   specialize (IH xs X). cbn [tlenN seg_part]. lia.
 - destruct S0 as (xs & -> & X). specialize (IH xs X).
   rewrite tlen_join. pose proof (train_mod (N.to_nat q) (N.to_nat n)).
   cbn [seg_part]. lia.
Qed.

From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e17_any lin3e15_psi lin3r20_round lin3r19_jump lin3e9_unit lin3r20_jumpc lin3e190_merge lin3e194_cut lin3e49_vc lin3e399_vo lin3e399_stop lin3e366_train lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma phase4 F j : famOK F -> (j<=maxSN F)%N ->
 exists u, (psi F j-psi F 0=4*u)%Z.
Proof.
 intros K J.
 pose proof (used_psi F j j K J (N.le_refl _)) as P. rewrite N.sub_diag in P.
 pose proof (lin3r20_round.used_mod4 F j j K J (N.le_refl _)) as M.
 pose proof (N.div_mod (usedFN F j j) 4 ltac:(discriminate)) as E.
 rewrite M,N.add_0_r in E. rewrite E,N2Z.inj_mul in P.
 exists (Z.of_N (usedFN F j j/4)). lia.
Qed.
Lemma phase_V q : 1<=q ->
 exists u, (psi (FVO q) 0-lin3r20_jumpc.Kc (FVO q) (regN true)=4*u)%Z.
Proof.
 intro Q. assert (A:(1<LpN q)%N) by (pose proof (LpN_ge5 q Q);lia).
 pose proof (blk_okG q 1 A) as G. pose proof (idx_blkN q 1 A) as I.
 assert (L:length (blkN q 1)=q).
 { change 1%N with (N.of_nat 1). rewrite blkN_eq. apply blk_len. }
 destruct (psiVO_G q true _ Q G L ltac:(lia)) as (E & J).
 destruct (phase4 (FVO q) _ Q J) as (v & R).
 rewrite Ew_Ev in E. destruct (Ew4 (blkN q 1)) as (a & W).
 exists (a-v)%Z. lia.
Qed.
Theorem contact_residue q p I b B l r dst :
 1<=q -> stopped_V q (valueD p I-Z.of_nat b)%Z B l r dst ->
 remGap (FVO q) (vOffset q (valueD p I-Z.of_nat b))=b mod 4.
Proof.
 intros Q ((J & Eq & _) & _ & Small & _).
 destruct (phase_V q Q) as (u & U).
 destruct (phase4 (FVO q) _ Q J) as (v & V).
 unfold offset in Eq.
 set (h:=remGap _ _) in *.
 unfold vOffset,valueD in Eq,V.
 pose proof (Nat.div_mod b 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound b 4 ltac:(lia)).
 lia.
Qed.

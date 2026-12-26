From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e238_poly lin3e38_sz lin3e42_fast lin3e123_tg.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e340_class lin3e105_skel lin3e344_word lin3e297_threshold lin3e288_reserve lin3e230_cost lin3e9_inv lin3e227_upper lin3e34_tr lin3e346_margin lin3e214_end lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fees_mod P b :
 RegA P -> Z.of_nat P mod 4=0 ->
 (KR P+tollL P+8+MRof P b) mod 4=0.
Proof.
 intros R M. unfold tollL.
 rewrite <- (MRf_eq P R), <- (KRf_eq P R), <- (UKf_eq P R).
 unfold MRf,KRf,UKf,psiE0f,PEf. lia.
Qed.
Lemma save_value G a k t m :
 0<=k -> 0<=t -> 0<=m -> 0<=a ->
 k+t+8+m<=Z.of_N G ->
 Z.of_N (Z.to_N (Z.of_N (Z.to_N (Z.of_N G-4+4*a-k-t))-4-m))=
 Z.of_N G+4*a-(k+t+8+m).
Proof. intros. rewrite !Z2N.id by lia. lia. Qed.
Lemma keep_margin P G a b :
 RegA P -> Z.of_nat P mod 4=0 -> margin P G ->
 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 frozen_high P (save P G a b).
Proof.
 intros R M [I T] A X B Y.
 pose proof (cost_merge P b R Y) as H.
 pose proof (merge_floor P b R B) as U.
 destruct (costs_positive P (proj1 R)) as [K J].
 rewrite p4plus in U. rewrite !p4_eq in H,U.
 pose proof (lin3e38_sz.A_big P (proj1 R)) as L.
 pose proof (fees_mod P b R M) as F.
 pose proof (child_power P) as W.
 replace (2*Z.of_nat (Pnx P)+4) with (8*Z.of_nat P+20) in W by (unfold Pnx;lia).
 rewrite third_ff in T,W.
 assert (Z0:0<=MRof P b) by (clear - U;nia).
 assert (C:KR P+tollL P+8+MRof P b<=Z.of_N G) by (clear - T H L;nia).
 assert (E:Z.of_N (save P G a b)=Z.of_N G+4*a-(KR P+tollL P+8+MRof P b)).
 { rewrite <- (save_value _ _ _ _ _ K J Z0 A C). unfold save,hold,gz,MRof. cbv zeta.
   f_equal. f_equal. ring. }
 unfold frozen_high,inGZ,rN. rewrite E.
 replace (8*Z.of_nat P+21) with (8*Z.of_nat P+20+1) by lia.
 rewrite (Z.pow_add_r 2 _ 1) by lia. change (2^1) with 2. rewrite <- W.
 split;[clear - I F E;lia|]. clear - K J Z0 H A X T L. nia.
Qed.

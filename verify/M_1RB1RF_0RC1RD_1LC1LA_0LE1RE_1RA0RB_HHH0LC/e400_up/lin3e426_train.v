From BusyCoq Require Helper.
From L3 Require lin3e0_fastphi.
From L3 Require Import lin3e17_val lin3e233_pass lin3e51_sweepv lin3e197_span.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3d25_train lin3c3_marker lin3e116_abs.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma tail_blank p b : mk6 *> lin3e197_span.behind (S (S p)) 0 0inf=objsV [lastObj p b] 0inf.
Proof.
 unfold lin3e197_span.behind,lastObj.
 replace (S (S p)-1) with (S p) by lia.
 rewrite dts_train by lia.
 cbn [objsV]. rewrite (dtsN_S (S p)). cbn [map trainR].
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq,Nat2N.id.
 replace (N.to_nat (6*N.of_nat (Lp (S p)))) with (6*Lp (S p)) by lia.
 rewrite !zeros_inf. reflexivity.
Qed.

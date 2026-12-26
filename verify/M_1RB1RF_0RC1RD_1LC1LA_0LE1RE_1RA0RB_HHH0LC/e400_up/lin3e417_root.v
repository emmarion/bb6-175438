From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo.
Import ListNotations.
From L3 Require Import lin3e416_link lin3e263_age lin3e283_age lin3e227_relay lin3e224_class lin3e92_inv lin3e83_law lin3e38_k2 lin3e417_pass lin3e417_col lin3e368_origin lin3e259_block lin3e259_index lin3e374_dates lin3e389_date lin3e411_clock lin3e257_measured.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition supply i t:=4*Z.of_nat i-6-8*Z.of_nat t.
Theorem root_digits ka i t k :
 (3<=ka)%nat -> 0<=k<=supply i t ->
 (2^k|weight (lowD ka 3) (balanceAt ka i t)).
Proof.
 intros K E. change (2^k|vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t)))).
 unfold supply in E. rewrite factor_balance,(vv_tok ka K) by (unfold expOK;lia).
 apply Z.divide_mul_r. apply Z.divide_mul_l. apply Z.divide_mul_r.
 unfold Yq. rewrite p2_pow. apply Z.divide_mul_r.
 exists (2^(4*Z.of_nat i-6-8*Z.of_nat (2+t-2)-k)).
 rewrite <-Z.pow_add_r by lia. f_equal;lia.
Qed.
Definition cost3 ka m :=
 need_bits 2 highMode (start3 m) 16 (marker_bits ka (2*m)).
Definition supply3 irr m :=
 supply (indexB irr 8 (start3 m)) (waitB irr 8 (start3 m)).
Lemma cost_formula ka m : cost3 ka m=792+896*Z.of_nat m+2*Z.of_nat ka.
Proof.
 unfold cost3,start3,marker_bits. cbn [need_bits].
 unfold age. change (lost highMode) with 0%nat.
 cbv beta iota zeta delta [highMode over source older countAt markerAt transfer_cost].
 change (8/4)%nat with 2%nat.
 replace ((48+64*m)/4-0)%nat with (12+16*m)%nat
   by (replace (64*m)%nat with (16*m*4)%nat by lia;rewrite Nat.div_add by lia;change (48/4)%nat with 12%nat;lia).
 replace ((48+64*m+1)/2)%nat with (24+32*m)%nat
   by (replace (48+64*m+1)%nat with (1+(24+32*m)*2)%nat by lia;rewrite Nat.div_add by lia;change (1/2)%nat with 0%nat;lia).
 replace ((12+16*m+1)/2)%nat with (6+8*m)%nat
   by (replace (12+16*m+1)%nat with (1+(6+8*m)*2)%nat by lia;rewrite Nat.div_add by lia;change (1/2)%nat with 0%nat;lia).
 lia.
Qed.
Lemma supply_formula irr m :
 supply3 irr m=1010+1024*Z.of_nat m-4*Z.of_nat (origin irr).
Proof.
 unfold supply3,supply,indexB,waitB,indexAt,waitingAt,pairsAt,start3,origin. destruct irr;lia.
Qed.
Lemma budget_bits ka m irr :
 (ka<=107)%nat -> 0<=cost3 ka m<=supply3 irr m.
Proof.
 intro K. rewrite cost_formula,supply_formula. unfold origin. destruct irr;lia.
Qed.

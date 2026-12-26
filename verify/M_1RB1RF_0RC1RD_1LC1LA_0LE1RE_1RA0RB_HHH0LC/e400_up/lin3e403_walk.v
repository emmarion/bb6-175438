From BusyCoq Require Helper TM.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e107_cfold lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e394_cross lin3e116_abs lin3e213_train lin3e401_first lin3e401_through lin3e401_scale lin3e126_dv lin3e96_ind lin3e401_far lin3e402_finish lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition paid_out q e p I b j l dst :=
 let x:=e-2 in let z:=sizeD q x in
 let J:=(valueD x I-Z.of_nat b)%Z in
 outcome (Nat.eqb (b mod 4) 1) (p+S z) (trv p (pairV z p J)) l
  (j+trainMass (S (S x))+14+b+trainMass (S (S p))) dst.
Theorem costed q e p I b j l src :
 scales3 q (e-2) -> far_scale (sizeD q (e-2)) p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 lin3e233_middle.middle q I ->
 before_drop q (e-2) I j l b (farS (FarO (S (S p)))) src ->
 exists dst, src -[tm]->+ dst /\ paid_out q e p I b j l dst.
Proof.
 intros Scale Size Top Mid (W & n & g & RepW & Eq & Room & Cost & Bal).
 set (x:=e-2) in *. set (z:=sizeD q x) in *.
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E. fold x z in E.
 destruct (vtrainC_ok _ _ _ (through_far z p _ E) W _ RepW l n (Dv *> 0inf))
   as (Y & h & v & RepY & Run & Count).
 rewrite Nat2N.id,dts_dtsN in Run. rewrite Nat2N.id in Count.
 destruct (finish_far_train _ _ _ Y h l v Size E RepY) as (dst & Move & Out).
 exists dst. split.
 - rewrite Eq,far_odd_train by lia. exact (evstep_progress_trans _ _ _ _ Run Move).
 - assert (H:bres (valueD x I-Z.of_nat b)=b mod 4).
   { unfold bres,valueD. pose proof (Nat.div_mod b 4 ltac:(lia)).
     pose proof (Nat.mod_upper_bound b 4 ltac:(lia)). lia. }
   rewrite Count,H in Out. unfold paid_out. fold x z.
   replace (j+trainMass (S (S x))+14+b) with (n+cl KV [0] W+g) by lia.
   exact Out.
Qed.

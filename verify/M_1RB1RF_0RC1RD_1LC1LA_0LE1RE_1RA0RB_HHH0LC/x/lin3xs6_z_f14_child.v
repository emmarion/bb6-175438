(* lin3xs6_z_f14_child: lin3f14_child WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f14_child. *)
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_pair lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e213_train lin3e216_room lin3e123_tg lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f14_child.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma lift_ok r a w : rOK r -> a+34+Z.to_nat (r-536870911)<=w -> lin3xs6_rel.liftR r (p4 a) w.
Proof. intros (R & _) H. exact (lin3xs6_rel.liftR_ok r a w R H). Qed.
Definition deadM r k (b:bool) q :=
 if b then margin r (p4 (sizeM k)) KE 0 q 3 else margin r (p4 (sizeM k)) KV 0 q 3.

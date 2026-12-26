(* lin3xs6_z_e714_reserve: lin3e714_reserve WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3e714_reserve. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_marg lin3e123_tg.
Import ListNotations.
From L3 Require Import lin3e707_guard lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3e714_reserve.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition margin r X k h q b s := lin3xs6_rel.marginF r X k h q b s.
Theorem margin_start X k h q b s :
 safeFold X k h q b s -> margin 8 X k h q b s.
Proof. intro H. apply lin3xs6_rel.marginF_low;[lia|]. exact (lin3e714_reserve.margin_start X k h q b s H). Qed.
Lemma bounds r X k h q b s :
 1<=r -> 64<=X -> BQ q<=X -> margin r X k h q b s ->
 exists m,Mg s m /\ BQ q<=m /\ lin3xs6_rel.dn r*zl s<=lin3xs6_rel.nu r*(m-keep k X).
Proof. exact (lin3xs6_rel.boundsX r X k h q b s). Qed.
Lemma lift_reserve r X Y k h q b s :
 1<=r -> 0<=X -> 0<=Y ->
 lin3xs6_rel.liftR r Y q ->
 margin r X k h q b s -> margin (r+1) Y k h q b s.
Proof. exact (lin3xs6_rel.liftF_R r X Y k h q b s). Qed.

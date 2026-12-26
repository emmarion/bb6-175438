(* lin3xs6_z_i06_rear: lin3i06_rear WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i06_rear. *)
From L3 Require lin3e111_conv lin3e123_tg lin3e714_reserve lin3xs6_z_e714_reserve.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e123_tg lin3e714_reserve lin3xs6_z_e714_reserve.
Import ListNotations.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3i06_rear.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Local Open Scope nat_scope.
Lemma margin_mono r r' X j h q b s :
 (1<=r<=r')%Z -> (0<=X)%Z -> margin r X j h q b s -> margin r' X j h q b s.
Proof. intros R _. exact (lin3xs6_rel.marginF_mono r r' X j h q b s R). Qed.

From L3 Require lin3e111_conv lin3e123_tg lin3e714_reserve.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e123_tg lin3e714_reserve.
Import ListNotations.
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
Proof.
 intros R X0 (F & m & M & B). split;[exact F|]. exists m. split;[exact M|].
 pose proof (zlK_ge (j,h,q,b)) as D. cbn [qK] in D. rewrite <-(zl_fits _ _ F) in D.
 pose proof (lin3e111_conv.p4_pos q). assert (0<=m-keep j X)%Z by nia. nia.
Qed.

From L3 Require lin3b2_rle lin3e20_zone lin3e41_tow lin3e551_read lin3e570_row lin3f27_link lin3i38_kept.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Lemma present_runs d r u z (R:list run) : lin3e570_row.present d r u z ->
 runsZ (dP d) z R=rowRuns d r u u (lin3e551_read.visible z) (runsZ (Pnx (dP d)) (List.tl z) R).
Proof.
 intro Pz. pose proof (lin3i38_kept.present_kept d r u z R Pz) as K.
 apply (lin3i38_kept.kept_word d r u u (u/2) R z _ _ (le_n u)).
 - rewrite Nat.sub_diag. exact K.
 - rewrite Nat.sub_diag. reflexivity.
Qed.

From L3 Require lin3e20_zone lin3e41_tow lin3e714_train lin3e716_iter lin3e725_tag lin3f10_guard lin3f27_link lin3i42_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e716_iter lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3f10_guard lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e714_train lin3i42_link.
Lemma guard_tie mg d r u v f lo hi :
 rOK mg -> rOK (mg+1) -> 128<=dP d -> pricesFit d r u (u/2) ->
 gapsOKG f (u/2) -> botOKG (dP d) (gapsG f (u/2)) v ->
 Pnx (dP d)+39<=lo -> hi+(u+3*dP d+10)+3<=limit (dP d) ->
 rowGuardG mg d r u u v f lo hi.
Proof.
 intros R0 R1 L Pf Gk Bg Lo Hi. unfold rowGuardG,rowGrow. cbv zeta. rewrite Nat.sub_diag.
 change (savedCount d r u (u/2) 0) with (u/2).
 split;[exact R0|]. split;[exact R1|]. split;[exact L|]. split;[intro A;exfalso;lia|].
 split;[intros a A;exfalso;lia|]. split;[exact Pf|]. split;[exact Gk|]. split;[intro A;exfalso;lia|].
 split;[exact Bg|]. split;[exact Lo|].
 pose proof (Nat.Div0.mul_div_le u 2). lia.
Qed.

From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e221_loop lin3e584_plan lin3e626_kind lin3e721_fund lin3e740_test lin3e740_train lin3e741_train lin3e756_step lin3e769_width.
From Coq Require Import Arith Lia ZArith NArith List String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e584_plan lin3e221_loop.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv altitude lin3e93_sweep.p4 lin3e605_dispatch.inRange lin3e686_select.startDepth lin3e643_bridge.at_frame lin3e689_law.occupiedAt lin3e694_law.driveReturn.
From L3 Require Import lin3e626_kind lin3e721_fund lin3e740_train lin3e740_test lin3e741_train.
Local Open Scope nat_scope.
Local Opaque suffix trainRoom endSize bareEnd lin3e684_advance.afterSweep lin3e681_scale.leafAt.
Local Open Scope nat_scope.
Local Opaque lin3e729_inner.beforeTwo lin3e653_site.selected lin3e654_focus.pinned lin3e655_edge.lastTail lin3e682_model.cutoff lin3e682_law.atCutoff.
From L3 Require Import lin3e756_step.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ.
Local Open Scope nat_scope.
Local Opaque lin3e757_bound.measuredRear lin3e687_row.dbAt.
From L3 Require Import lin3e769_width.
Local Open Scope nat_scope.
Definition endKind n i early (B:lin3e756_step.sizes) (R:list run) Pc qf : Prop :=
 let k1:=level (S n) in
 qf+16<=upperLimit k1 i early /\ exists p,trainRoom Pc qf p /\
 ((3<=S n /\ paidEnd (S n) (bareEnd qf p) /\ funded (S n) true (bareEnd qf p) /\
   suffix PlainB p=den R 0inf /\ sweepRoom (S n) i early true (bareEnd qf p) Pc /\ B true (bareEnd qf p))
  \/
  (exists zz,8<=k1 /\ 1<=zz /\ k1-8<=zz /\ altitude k1 zz+100<=qf /\ paidEnd (S n) (endSize qf p) /\
   suffix DeathTrain p=den R 0inf /\ sweepRoom (S n) i early false (endSize qf p) Pc /\ B false (endSize qf p))).

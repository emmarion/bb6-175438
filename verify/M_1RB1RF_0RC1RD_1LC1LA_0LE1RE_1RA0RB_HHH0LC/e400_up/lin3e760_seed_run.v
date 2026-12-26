From BusyCoq Require Individual62 TM.
From L3 Require lin3e395_band lin3e584_plan lin3e681_map lin3e684_advance lin3e756_seven lin3e756_wide lin3e759_out_run lin3e760_seed lin3e91_chain lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e584_plan lin3e756_wide lin3e756_seven lin3e681_map lin3e684_advance.
Import ListNotations.
From L3 Require Import lin3e395_band lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e678_scale.dropScale lin3e227_upper.tollL lin3e525_bridge.freeAt lin3e546_gate.rootLimit lin3e653_start.horizonX lin3e668_law.finalCall lin3e716_iter.rearAfter lin3e719_room.afterRootSize lin3e720_land.slots lin3e507_seq.fee lin3e288_reserve.save lin3e549_second.normalGap lin3e505_pay.exitPay lin3e525_tick.sixGap lin3e720_second.secondTail lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e724_law.twoSize lin3e730_pass.rowBase lin3e729_outer.baseRear.
From L3 Require Import lin3e760_seed.
Theorem from_width :
 (initial_width 4 (Fb1R 4)<=p4 (altitude 8 2-7))%Z ->
 exists r t u T I dst,sizes8 r t u /\ c0 -[tm]->+ dst /\ afterSweep 4 t u T I dst /\
 Wide 4 t u (outGap 4 t u T I) (outDigit t T I) 1 Inner dst.
Proof. intro E. exact (lin3e759_out_run.from_second (seed_seven E)). Qed.

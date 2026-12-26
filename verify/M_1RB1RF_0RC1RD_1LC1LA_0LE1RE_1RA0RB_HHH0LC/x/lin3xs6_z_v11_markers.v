(* lin3xs6_z_v11_markers: lin3v11_markers WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v11_markers. *)
From L3 Require lin3e105_skel lin3e111_marg lin3e123_tg lin3e476_entries lin3e684_sweep lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e740_test lin3e93_sweep.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e476_entries lin3e93_sweep.
From L3 Require Import lin3e123_tg lin3e105_skel lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e684_sweep lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e707_cost lin3e740_test lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3v11_markers.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e597_height.contactHeight lin3e476_step.reserve_at.
Local Open Scope nat_scope.
Local Opaque lin3e681_scale.leafAt lin3e683_fold.countItems lin3e605_dispatch.inRange lin3e573_guard.nextHeight.
Local Open Scope nat_scope.
Local Opaque p4 lin3e136_foldv.vsweepV lin3e608_fold.mass lin3e683_rank.rank lin3e684_fund.longReserve lin3e502_close.reserve_fits.
Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv lin3e618_gap.entryGap lin3e626_kind.suffix.
Local Open Scope nat_scope.
Local Transparent lin3e684_fund.longReserve lin3e502_close.reserve_fits.
Local Open Scope nat_scope.
Local Transparent lin3e136_foldv.vsweepV lin3e683_rank.rank.
Lemma marker_testG r m T P u b a :
 (1<=r<=r)%Z -> 128<=P -> 64<=u -> u<=limit P -> paidEnd m u ->
 margin r (p4 P) KV 1 u b a ->
 exists I,endTests m T I u false a.
Proof. intros (R & _) L Q U D F. exact (lin3v11_markers.marker_testG 1073741824 m T P u b a ltac:(lia) L Q U D (lin3xs6_rel.marginF_cap r (p4 P) KV 1 u b a R F)). Qed.

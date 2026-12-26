(* lin3xs6_z_h97_link: lin3h97_link WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3h97_link. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e17_ret lin3e20_zone lin3e257_budget lin3e39_sz lin3e51_sweepv lin3e525_tick lin3e714_reserve lin3xs6_z_e714_reserve lin3e715_saved lin3e722_place lin3e723_intro lin3e77_real lin3e93_sweep lin3f27_link lin3xs6_z_f27_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e714_reserve lin3xs6_z_e714_reserve lin3e715_saved lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e39_sz lin3e77_real lin3e17_ret lin3e257_budget lin3e722_place lin3e723_intro lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3h97_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Definition frontS mg P fr q s := margin mg (p4 P) (fK fr) (sH fr) q 3 s.

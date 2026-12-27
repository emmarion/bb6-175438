(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e17_to_f74_low e20_to_ex5_tie e259_to_i38_budget e343_to_e695_law e409_to_h50_bridge e426_to_f44_endv
 e445_to_i49_final e472_to_e741_even e476_to_e683_wake e491_to_e706_join e56_to_e57_ev e601_to_zh2_arm e650_to_xv4_visit e687_to_x04_spent
 e714_to_x04_gap e72_to_e76_stop e741_to_v11_wordall.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e756_step.
Import String lin3r_rules lin3b2_rle lin3e221_loop lin3e476_step lin3e681_map lin3e684_advance lin3e653_site lin3e654_focus lin3e729_inner
 lin3e756_wide.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv lin3e584_plan.altitude lin3e93_sweep.p4 lin3e605_dispatch.inRange lin3e626_kind.suffix lin3e740_train.trainRoom
 lin3e740_train.endSize lin3e741_train.bareEnd afterSweep beforeTwo pinned.
Definition sizes := bool -> nat -> Prop.
End lin3e756_step.

Module lin3i08_kind.
Import String lin3b2_rle lin3e584_plan lin3e221_loop lin3e626_kind lin3e721_fund lin3e740_train lin3e740_test lin3e741_train lin3e756_step
 lin3e769_width.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv altitude lin3e93_sweep.p4 lin3e605_dispatch.inRange suffix trainRoom endSize bareEnd lin3e684_advance.afterSweep
 lin3e729_inner.beforeTwo lin3e654_focus.pinned lin3e687_row.dbAt.
Definition endKind n i early (B:lin3e756_step.sizes) (R:list run) Pc qf : Prop :=
 let k1:=level (S n) in
 qf+16<=upperLimit k1 i early /\ exists p,trainRoom Pc qf p /\
 ((3<=S n /\ paidEnd (S n) (bareEnd qf p) /\ funded (S n) true (bareEnd qf p) /\
   suffix PlainB p=den R 0inf /\ sweepRoom (S n) i early true (bareEnd qf p) Pc /\ B true (bareEnd qf p))
  \/
  (exists zz,8<=k1 /\ 1<=zz /\ k1-8<=zz /\ altitude k1 zz+100<=qf /\ paidEnd (S n) (endSize qf p) /\
   suffix DeathTrain p=den R 0inf /\ sweepRoom (S n) i early false (endSize qf p) Pc /\ B false (endSize qf p))).
End lin3i08_kind.

Module lin3i22_rear.
Import lin3e20_zone lin3e41_tow lin3e221_loop lin3e584_plan lin3e584_row lin3e756_wide lin3e626_kind lin3b2_rle String lin3e681_map lin3e684_advance
 lin3e756_step lin3e769_width lin3e690_price.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e696_law.rootCase.
Definition iceExp m (j:Z) : Prop :=
 (4*Z.of_nat (lin3e56_memo.lp (lin3e72_ind.seqL m))+12<=j)%Z /\
 (2*Z.of_nat (lin3e56_memo.lp (lin3e72_ind.seqL (S m)))<=j)%Z /\
 (2*Z.of_nat (lin3e35_kap.P0K (S (S m)+2))+2<=j)%Z.
Definition iceArithG m (j:Z) i (early:bool) P q p : Prop :=
 let k:=level m in let e:=lin3e584_plan.altitude k (S i) in
 early=false /\ 0<i /\ i+7<=k /\ q+16<=e /\ lin3e740_train.trainRoom P q p /\ 66<=q /\
 (j+10<=Z.of_nat P)%Z /\ P+8<=e /\ q+p+3+5<=e /\ S (lin3e35_kap.P0K k)<=q+p+3 /\
 lin3e584_plan.altitude k (S (k-8))+80<=q+p+2-17 /\ lin3e690_price.affordable k i true (q+p+2).
Definition endArithG n z (j:Z) i early (B:lin3e756_step.sizes) (t:bool) u r0 Pc qf : Prop :=
 let k:=level n in
 let q:=S (Pnx (dP (lin3e584_row.profile k (S z)))) in
 let s:=lin3e626_kind.nextKind (lin3e626_kind.Swept t) r0 in
 let p:=lin3e626_kind.nextSize (lin3e626_kind.Swept t) u (lin3e584_plan.altitude k (S z)) r0 in
 forall rho,rho<4 -> lin3e628_ratio.stableSize s p q ->
  let pp:=lin3e626_kind.nextSize s p q rho in
  match lin3e626_kind.nextKind s rho with
  | lin3e626_kind.FrozenV => iceArithG (S n) j i early Pc qf pp
  | kd => forall R:list run,lin3e626_kind.suffix kd pp=den R 0inf -> lin3i08_kind.endKind n i early B R Pc qf
  end.
Definition nextAt n i early (B:lin3e756_step.sizes) (dst:Q*tape) : Prop :=
 (exists b v T I,B b v /\ lin3e684_advance.afterSweep (S n) b v T I dst /\
   Wide (S n) b v (lin3e681_map.outGap (S n) b v T I) (lin3e681_map.outDigit b T I) i (lin3e769_width.outputRoute i early) dst) \/
 (exists u gd,lin3i14_entry.iceAfter (S n) u gd dst /\
   (lin3e756_wide.Wide (ic:=true)) (S n) true u gd (gd mod 4) i lin3e756_wide.Inner dst).
End lin3i22_rear.

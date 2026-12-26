From BusyCoq Require BB62 Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e35_kap lin3e41_tow lin3e56_memo lin3e584_plan lin3e584_row lin3e626_kind lin3e628_ratio lin3e681_map lin3e684_advance lin3e690_price lin3e72_ind lin3e740_train lin3e756_step lin3e756_wide lin3e769_width lin3i08_kind lin3i14_e756_wide lin3i14_entry.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e221_loop lin3e584_plan lin3e584_row lin3e756_wide lin3e626_kind lin3b2_rle.
Import ListNotations.
From Coq Require Import String.
From L3 Require Import lin3e681_map lin3e684_advance lin3e756_step lin3e769_width lin3e690_price.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e696_law.rootCase.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e696_law.rootCase.
Definition iceExp m (j:Z) : Prop :=
 (4*Z.of_nat (lin3e56_memo.lp (lin3e72_ind.seqL m))+12<=j)%Z /\
 (2*Z.of_nat (lin3e56_memo.lp (lin3e72_ind.seqL (S m)))<=j)%Z /\
 (2*Z.of_nat (lin3e35_kap.P0K (S (S m)+2))+2<=j)%Z.
Definition iceArithG m (j:Z) i (early:bool) P q p : Prop :=
 let k:=level m in let e:=lin3e584_plan.altitude k (S i) in
 early=false /\ 0<i /\ i+7<=k /\ q+16<=e /\ lin3e740_train.trainRoom P q p /\ 66<=q /\
 (j+10<=Z.of_nat P)%Z /\ P+8<=e /\ q+p+3+5<=e /\ S (lin3e35_kap.P0K k)<=q+p+3 /\
 lin3e584_plan.altitude k (k-8)+80<=q+p+2-17 /\ lin3e690_price.affordable k i true (q+p+2).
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
   lin3i14_e756_wide.Wide (S n) true u gd (gd mod 4) i lin3e756_wide.Inner dst).

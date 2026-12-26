From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e41_tow lin3e570_lift lin3e570_row lin3e626_kind lin3e631_shape lin3e636_base lin3i14_e626_kind.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e20_zone lin3e41_tow lin3b2_rle lin3e631_shape.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row lin3e570_lift.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside emptySlots.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize evenReady.
Local Opaque widthBudget payBand lin3e636_ports.shifted lin3e636_ports.shiftedDate.
Local Open Scope nat_scope.
Local Transparent lin3e636_ports.shiftedDate.
From L3 Require Import lin3e636_base.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount lin3e583_four.initialBill.
Local Open Scope nat_scope.
Local Transparent lin3e584_row.profile.
Local Opaque nextKind nextSize.
Definition postShort n D d r s p rho b c :=
 let P:=dP d in let q:=S (Pnx P) in
 widthBudget s p q (S b) /\ rho<4 /\
 exists R v t,suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 payBand p q v /\ emptySlots d r 3 (N.of_nat v) t [] /\
 clockState n D P (rowIn d r) R 3 t c.

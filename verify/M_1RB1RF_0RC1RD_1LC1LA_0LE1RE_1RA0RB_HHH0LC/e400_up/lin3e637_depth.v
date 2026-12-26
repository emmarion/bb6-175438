From L3 Require lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e572_step lin3e583_four lin3e626_kind lin3e634_seed lin3e635_stream lin3e636_ports lin3e637_law.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e20_zone lin3e41_tow lin3e42_fast.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e537_cross.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e635_stream lin3e572_step lin3e634_seed.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked next_input beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e636_ports lin3e583_four.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e637_credit.earlyCredit initialBill lin3e630_seed.fourFund parent_age.
Local Open Scope nat_scope.
Local Transparent parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget payBand shifted shiftedDate.
From L3 Require Import lin3e637_law.
Local Open Scope nat_scope.
Local Transparent shiftedDate.
Fixpoint horizon b m :=
 match b with 0=>m | S a=>parent_age 5 (horizon a m) end.
Lemma horizon_exact b m : horizon b m+3=4^b*(m+3).
Proof.
 induction b as [|b IH];[cbn;lia|].
 cbn [horizon]. unfold parent_age. rewrite Nat.pow_succ_r',<-Nat.mul_assoc,<-IH. lia.
Qed.
Lemma horizon_min b m : 1<=m -> 1<=horizon b m.
Proof. induction b;[exact (fun H=>H)|cbn [horizon];unfold parent_age;lia]. Qed.
Definition nextPrice d r := next_input d r 5.
Local Opaque nextPrice through_age nextRow loneAdmission RegA.
Fixpoint fundedRows (f:nat->ldat) (i:nat) (r:Z) (b m:nat) {struct b} : Prop :=
 match b with
 | 0=>True
 | S a=>let d:=f i in let u:=nextPrice d r in
   8<=dP d /\ RegA (dP d) /\ nextRow d (f (S i)) /\ RegA (Pnx (dP d)) /\
   initialBill d r /\ through_age d r 5 (horizon a m) /\ loneAdmission (f (S i)) u /\
   fundedRows f (S i) u a m
 end.
Fixpoint finalPrice (f:nat->ldat) (i:nat) (r:Z) (b:nat) {struct b} : Z :=
 match b with 0=>r | S a=>finalPrice f (S i) (nextPrice (f i) r) a end.
Fixpoint deepState (f:nat->ldat) (i:nat) (r:Z) (b:nat) (A:visitState) {struct b} : visitState :=
 match b with 0=>A | S a=>deepState f (S i) (nextPrice (f i) r) a (shifted A (f i) r 5) end.
Fixpoint deepDate b (Q:nat->nat) :=
 match b with 0=>Q | S a=>deepDate a (shiftedDate Q 5) end.
Lemma deep_date b Q j :
 deepDate b Q j=Q (4^b*(j+4)-4).
Proof.
 induction b as [|b IH] in Q |- *.
 - cbn [deepDate]. f_equal. cbn. lia.
 - cbn [deepDate]. rewrite IH. unfold shiftedDate,parent_age. f_equal.
   rewrite Nat.pow_succ_r',<-Nat.mul_assoc. pose proof (Nat.pow_nonzero 4 b ltac:(lia)). nia.
Qed.
Inductive pathWidth (f:nat->ldat) : nat -> nat -> suffixKind -> nat -> suffixKind -> nat -> Prop :=
| width_here i s p : pathWidth f i 0 s p s p
| width_both i b s p rho t w :
  rho<4 ->
  pathWidth f (S i) b (pairedKind s rho) (pairedSize (dP (f i)) s p rho) t w ->
  pathWidth f i (S b) s p t w.

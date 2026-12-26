From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e41_tow lin3e570_row lin3e635_stream lin3e636_ports lin3e637_credit lin3e637_depth lin3i14_e626_kind lin3i14_e636_law lin3i14_e636_ports lin3i14_e637_depth lin3i14_e637_law lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3i14_e626_kind lin3e41_tow lin3b2_rle.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e635_stream.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e636_ports lin3i14_e636_ports lin3i14_e636_law.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e637_credit.
Local Open Scope nat_scope.
Local Opaque earlyCredit lin3e583_four.initialBill lin3e630_seed.fourFund parent_age.
Local Open Scope nat_scope.
Local Transparent parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget lin3e626_kind.payBand shifted shiftedDate.
From L3 Require Import lin3i14_e637_law.
Local Open Scope nat_scope.
Local Transparent shiftedDate.
From L3 Require Import lin3e637_depth lin3i14_e637_depth.
Local Open Scope nat_scope.
Local Opaque visits lin3e583_four.initialBill readyChild suffix lin3e537_cross.loneAdmission lin3e572_step.nextRow lin3e42_fast.RegA pairedKind pairedSize.
Theorem depth_run n (f:nat->ldat) i r b m D Q A s p rem R t c :
 1<=m -> fundedRows f i r b m ->
 visits n D Q (dP (f i)) (rowIn (f i) r) (horizon b m) A ->
 readyChild (f i) r s p (b+rem) t -> suffix s p=den R 0inf -> A R 1 t c ->
 let g:=f (i+b) in let u:=finalPrice f i r b in let B:=deepState f i r b A in
 visits n (D+b) (deepDate b Q) (dP g) (rowIn g u) m B /\
 exists s' p' Rt w dst,pathWidth f i b s p s' p' /\ suffix s' p'=den Rt 0inf /\
 readyChild g u s' p' rem w /\ c -[tm]->* dst /\ (0<b -> c -[tm]->+ dst) /\ B Rt 1 w dst.
Proof.
 intro M. revert i r D Q A s p R t c.
 induction b as [|b IH];intros i r D Q A s p R t c F V H E Start;cbv zeta.
 - rewrite !Nat.add_0_r. split;[exact V|]. exists s,p,R,t,c.
   split;[constructor|]. refine (conj E (conj H (conj (evstep_refl _ _) (conj _ Start)))). lia.
 - cbn [fundedRows] in F. destruct F as (Size & G & N & RC & Bill & Fund & Price & Later).
   pose proof (horizon_min b m M) as Min.
   assert (L:13<=parent_age 5 (horizon b m)) by (unfold parent_age;lia).
   destruct (ready_step (f i) (f (S i)) r n D Q A (parent_age 5 (horizon b m)) s p (b+rem) R t c
      Size G N RC Bill (Fund 0 ltac:(lia)) (Fund 1 Min) Price L V H E Start)
     as (rho & R1 & v & y & z & mid & Digit & Tail & _ & _ & Next & Run & Out).
   pose proof (visits_deeper n D Q A (f i) r 5 (f (S i)) (horizon b m)
      G N ltac:(lia) eq_refl Fund V) as Deeper.
   destruct (IH (S i) (nextPrice (f i) r) (S D) (shiftedDate Q 5) (shifted A (f i) r 5)
     (pairedKind s rho) (pairedSize (dP (f i)) s p rho) R1 z mid Later Deeper Next Tail Out)
     as (Law & s' & p' & Rt & w & dst & Steps & Last & Ready & Path & _ & End).
   rewrite (Nat.add_succ_r i b), (Nat.add_succ_r D b).
   split;[exact Law|]. exists s',p',Rt,w,dst.
   pose proof (progress_evstep_trans _ _ _ _ Run Path) as Move.
   exact (conj (width_both _ _ _ _ _ _ _ _ Digit Steps) (conj Last (conj Ready
     (conj (progress_evstep _ _ _ Move) (conj (fun _=>Move) End))))).
Qed.

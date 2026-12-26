From BusyCoq Require TM.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e230_enter lin3e237_value lin3e30_e2c lin3e276_trail lin3e35_cst lin3e276_value lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e17_valb lin3e20_asc lin3e20_zone lin3e27_law.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e276_enter lin3e525_tick lin3e530_ledger lin3e570_row lin3e594_prefix lin3e664_prefix lin3e665_align lin3e695_turn lin3e767_merge lin3e767_shift lin3e767_cross.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR rowPrice passGaps.
From L3 Require Import lin3e769_ready.
Local Open Scope Z_scope.
Theorem ready_entry d r u z g gf s n Y :
 let P:=dP d in let x:=rowPrice d r u in
 viable d r -> durable d r u -> markedFrom d r u -> present d r u z ->
 shiftedPrice P x -> (4100<=g)%N -> slotReady P x g -> 0<=thirdGap P gf ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=rowIn d r u ->
 exists Bs j m, left_labels P (rowList d r u) (rowIn d r u) s n Bs /\ ge2 Bs /\
 measured_child P x g j m /\
 forall l Rt, upAt P l s n Y (denZ P [(passGaps d r u (u/2)++[sixGap P],Some g,Some gf)] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) j m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros P x V Long Dig Pres Band Hg W U S0 R.
 pose proof (proj1 V) as D. pose proof (proj1 (proj2 V)) as Sz.
 destruct (to_slot d r u z s n Y V Long (under_AP _ _ Sz Band) Pres S0 R)
   as (Bs & a & b & X & EBl & Due).
 destruct (slot_merge d x a b D Sz Band (Dig u _ (le_n _) (le_n _)) Due)
   as (rho & m & M & O & Q).
 assert (HP:(2<=P)%nat) by exact (proj1 D).
 assert (Z0:left_labels P (rowList d r u) (rowIn d r u) s n Bs).
 { unfold left_labels,rowList. unfold rowIn.
   assert (Le:(u/2<=u)%nat) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
   rewrite (drop_ledger _ _ _ (proj1 (proj2 D)) u (u/2)%nat P Le).
   unfold ledger,tagged. replace (S u-1)%nat with u by lia.
   rewrite map_map. exact EBl. }
 assert (Ep:PEof (dP d)=(2*S P+2)%nat) by (unfold PEof,P;lia).
 rewrite Ep in M,Q. fold P in M,O,Q.
 destruct (mergeB_ok _ _ _ _ _ _ _ _ 4100 0inf 0inf M ltac:(clear;lia)) as (_ & I & _).
 assert (J:(2*S P+2)%nat=S (pc3 P)) by (unfold pc3;lia).
 destruct (W (pc3 P) rho (g-4)%N J ltac:(unfold pc3;lia) I ltac:(clear - Hg;lia)
    ltac:(fold P;rewrite Q,N2Z.inj_sub by lia;reflexivity))
    as (ct & j & inc & HC & T).
 assert (Z1:(2*pc3 P+3)%nat=S (Pnx P)) by (unfold pc3,Pnx;lia).
 rewrite Z1 in HC,T. rewrite J in M.
 assert (HU:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 exists Bs,j,(inc+m)%N.
 refine (conj Z0 (conj (proj1 X) (conj (conj T (child_account P x g rho m ct j inc Hg O Q HC T)) _))).
 exact (enter_child P s n Y _ g gf Bs a b _ rho m ct j inc
    ltac:(clear - HP;lia) X M Hg HC U HU).
Qed.

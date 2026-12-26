From BusyCoq Require TM.
From L3 Require lin3e35_wok.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e9_unit lin3e137_cnt lin3e134_fast lin3e134_era lin3e368_origin lin3e451_pairs lin3e705_trail lin3e705_end lin3f01_tight lin3f01_trail lin3e134_tok lin3e134_pat lin3e108_l1b lin3e134_end lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves.
Local Open Scope nat_scope.
From Coq Require Import Bool.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require lin3e708_shape lin3e708_spacing lin3f11_trail lin3e26_step lin3e30_gen lin3e35_hcr lin3e707_token lin3e9_inv lin3b2_rle lin3e0_fastphi lin3w24_room.
From L3 Require Import lin3b1_jump lin3e89_tokj lin3e93_sweep lin3e108_end lin3v09_head.
From L3 Require Import lin3e212_merge lin3e772_index lin3e774_residue lin3f01_enter lin3xd9_head lin3xd9_merge lin3xd9_step.
Local Open Scope nat_scope.
From L3 Require Import lin3xd9_tail lin3xt4_mhead lin3xt4_mstep.
Local Open Scope nat_scope.
From L3 Require Import lin3xt4_mtail.
From L3 Require lin3h94_tail lin3h94_fold lin3e134_fast lin3e478_moves.
Local Open Scope nat_scope.
(* lin3xt4_mtrail: A MERGED TAIL IS AN ORDINARY LEAN TAIL ONE TURN LATER.  tailMerged n l h a t R = tailAtO false n l (h+1) (a+2) t (six-gap) R:
   so every opening of lin3xt6_route.Route applies to it and no route needs a reading of its own for the units behind the merged head.
   TAPE / TRAIL ONLY: no register, no margin, no rOK, no commonT. *)
Lemma genR_last c p : forall v x a W acc, exists e, lin3e134_fast.genR c p x (S v) a W acc=e::lin3e134_fast.genR c p x v a W acc.
Proof.
 induction v as [|v IH];intros x a W acc.
 - eexists. reflexivity.
 - remember (S v) as w eqn:Ew. cbn [lin3e134_fast.genR].
   match goal with |- exists e,lin3e134_fast.genR _ _ ?x1 _ ?a1 ?w1 ?acc1=_ => destruct (IH x1 a1 w1 acc1) as (e & E) end.
   exists e. rewrite E,Ew. reflexivity.
Qed.
Lemma plan_tl k y v : List.tl (plan k y (S v))=plan k y v.
Proof.
 unfold plan,lin3e134_fast.endW.
 destruct (genR_last (cqK k) (2*pK k+2) (S v) (2*Z.of_nat k+y) 0 1 []) as (e & E). rewrite E. reflexivity.
Qed.
Lemma turns_next m h : 2<=turnsLeft m h -> turnsLeft m (S h)=turnsLeft m h-1.
Proof.
 unfold turnsLeft. intro H.
 assert (E:cntA m false-2*h-leftCount m=(cntA m false-2*S h-leftCount m)+1*2).
 { destruct (Nat.le_gt_cases (2*S h+leftCount m) (cntA m false)) as [L|L];[lia|].
   exfalso. pose proof (Nat.Div0.div_le_mono (cntA m false-2*h-leftCount m) 2 2 ltac:(lia)) as D. change (2/2) with 1 in D. lia. }
 rewrite E,Nat.div_add by lia. lia.
Qed.
Theorem merged_is_lean n l h a t R dst : 2<=a -> 2<=turnsLeft (S n) h ->
 tailMerged n l h a t R dst -> lin3h94_tail.tailAtO false n l (S h) (a+2) t (L6K (level n)) R dst.
Proof.
 intros A U H. unfold tailMerged,mergedObjs in H. cbv zeta in H. unfold lin3h94_tail.tailAtO. cbv zeta.
 change (lin3h94_tail.turnsLeftO false (S n) (S h)) with (turnsLeft (S n) (S h)).
 change (lin3h94_tail.tailOffsetO false (S n)) with (tailOffset (S n)).
 change (lin3h94_tail.tailSeedO false (S n)) with (tailSeed (S n)).
 change (lin3h94_tail.leftCountO false (S n)) with (leftCount (S n)).
 rewrite (turns_next (S n) h U). set (u:=turnsLeft (S n) h) in *.
 replace (u-1) with (S (u-1-1)) in H by lia. rewrite plan_tl in H.
 replace (i0K (level n)+(a+2-2)) with (i0K (level n)+(a-2)+2) by lia.
 replace (a+2+2*(u-1)) with (a+2*u) by lia. rewrite trlG_six. exact H.
Qed.

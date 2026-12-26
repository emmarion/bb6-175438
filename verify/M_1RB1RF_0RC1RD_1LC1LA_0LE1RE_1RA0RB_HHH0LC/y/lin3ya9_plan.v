From BusyCoq Require TM.
From L3 Require lin3e108_l1s lin3e137_cnt lin3e20_zone lin3e221_loop lin3e36_res lin3e37_lean lin3e478_moves lin3e705_end lin3e706_single lin3xe0_trail lin3f01_trail lin3e134_fast lin3e134_inst lin3e35_kap lin3e92_inv lin3e92_crossz lin3e83_law.
From Coq Require Import Arith List ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require Import lin3e221_loop lin3e705_end lin3e478_moves lin3e108_l1s lin3e36_res lin3e37_lean lin3xe0_trail lin3f01_trail lin3e706_single lin3e137_cnt lin3e35_kap lin3e92_inv lin3e92_crossz lin3e83_law lin3e134_fast lin3e134_inst.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3ya9_plan: A LATE TRAIL IS AN ORDINARY TRAIL ONE PAIR FURTHER.
   tailLate (lin3xe0_trail), the trail behind a late or nested head at pair h, is tailAt (lin3f01_trail) at pair S h with the head token L6K and the late object in the REAR.
   So every law about an ordinary trail with a free rear (the child's site and stop interface, lin3f02_last.tail_child) applies to it.  No register, no window. *)
Lemma genR_step c p k : forall x a w acc,exists hd,genR c p x (S k) a w acc=hd::genR c p x k a w acc.
Proof.
 induction k as [|k IH];intros x a w acc;[eexists;reflexivity|].
 change (genR c p x (S (S k)) a w acc) with (let mW:=upF c x 8 a w in genR c p (x+8) (S k) (fst mW) (snd mW) ((fst mW,vSW c p (x+8*Z.of_nat (fst mW+1)) (1021*snd mW),snd mW)::acc))%Z.
 change (genR c p x (S k) a w acc) with (let mW:=upF c x 8 a w in genR c p (x+8) k (fst mW) (snd mW) ((fst mW,vSW c p (x+8*Z.of_nat (fst mW+1)) (1021*snd mW),snd mW)::acc))%Z.
 cbv zeta. apply IH.
Qed.
Lemma plan_tail ka y v : List.tl (plan ka y (S v))=plan ka y v.
Proof.
 unfold plan,endW. destruct (genR_step (cqK ka) (2*pK ka+2) (S v) (2*Z.of_nat ka+y) 0 1 [])%Z as (hd & E). rewrite E. reflexivity.
Qed.
Section Late.
Variables n h a t:nat.
Local Notation m := (S n).
Local Notation k := (level n).
Hypothesis N : 2*S h+4<=cntA m false.
Hypothesis A4 : 4<=a.
Hypothesis U2 : 2<=turnsLeft m h.
Lemma turns_next : turnsLeft m h=S (turnsLeft m (S h)).
Proof. destruct (turns_spec m h ltac:(lia)) as (_ & L1). destruct (turns_spec m (S h) N) as (_ & L2). lia. Qed.
Lemma late_objs : lateObjs n h a t=trlO k (i0K k+(a+2-2)) t (L6K k) [] (finalPlan n (S h)).
Proof.
 unfold lateObjs,finalPlan. cbv zeta. pose proof turns_next as E. rewrite E in *.
 destruct (turnsLeft m (S h)) as [|v];[lia|]. replace (S (S v)-1) with (S v) by lia. replace (S v-1) with v by lia. rewrite plan_tail.
 replace (i0K k+(a-2)+2) with (i0K k+(a+2-2)) by lia. reflexivity.
Qed.
Theorem late_ordinary l R dst : tailLate n l h a t R dst -> tailAt n l (S h) (a+2) t (L6K k) R dst.
Proof.
 unfold tailLate,tailAt. cbv zeta. rewrite late_objs,trlG_six. unfold finalPlan. rewrite turns_next.
 replace (a+2*S (turnsLeft m (S h))) with (a+2+2*turnsLeft m (S h)) by lia. exact (fun H=>H).
Qed.
Lemma late_runs R : runsL k (lateObjs n h a t) R=rearRuns n (S h) (a+2) t (L6K k) R.
Proof. rewrite late_objs. reflexivity. Qed.
End Late.

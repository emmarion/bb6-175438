From L3 Require lin3h05_origin.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e36_res lin3e92_inv lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e137_cnt lin3e368_origin lin3e478_moves lin3e96_ind lin3h94_tail.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition finalPlanO o n h := plan (level n) (tailOffsetO o (S n)) (turnsLeftO o (S n) h-1).
Definition rearRunsO o n h a t g R :=
 let k:=level n in let i:=i0K k+(a-2) in
 runsL k (trlO k i t g [] (finalPlanO o n h)) R.
Lemma stack_eqO o m :
 cntA m o+origin o=i0K (S m+2)+nnL m+1.
Proof.
 pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le (S m+2) 2).
 unfold nnL,cntA,i0K. unfold kL in *. destruct o;cbn [origin];destruct (Nat.even m);lia.
Qed.
Lemma terminal_indexO o n h a :
 let m:=S n in let k:=level n in
 firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> leftCountO o m=1 ->
 a+2*turnsLeftO o m h=nnL m.
Proof.
 intros m k H C One. destruct (turns_specO o m h C) as (_ & T).
 pose proof (stack_eqO o m) as Z. change (cntA m o+origin o=i0K k+nnL m+1) in Z.
 unfold firstIndex in *. lia.
Qed.
Lemma final_expO o m :
 let k:=S m+2 in
 Nat.even m=true -> leftCountO o m=1 ->
 expOK (i0K k+(nnL m-2)) (tailSeedO o m+1+1).
Proof.
 intros k E One. pose proof (kL_ge m).
 pose proof (Nat.Div0.mul_div_le k 2).
 unfold tailSeedO. rewrite E,One.
 unfold expOK,nnL,k,i0K in *. rewrite E.
 unfold kL in *. lia.
Qed.
Lemma left_line m : Nat.even m=true -> Nat.even (kL m)=true -> leftCountO true m=1.
Proof.
 intros E K. unfold leftCountO,cntA. rewrite E.
 destruct (Nat.even (kL m-1)) eqn:D;[|reflexivity]. exfalso.
 apply Nat.even_spec in D. destruct D as [x Dx]. apply Nat.even_spec in K. destruct K as [y Ky].
 pose proof (kL_ge m). lia.
Qed.
Lemma slot_line o ka Q : lin3h05_origin.first_dateO o ka<=Q ->
 let h:=S (lin3h05_origin.pairsO o Q) in firstIndex o h=i0K ka+trailIndexO ka o h.
Proof.
 intros L h. apply lin3h05_origin.correct_dateO in L.
 unfold h,trailIndexO,pairBase,firstIndex,lin3h05_origin.pairsO,i0K.
 pose proof (Nat.Div0.mul_div_le ka 2). destruct o;cbn [origin] in *;lia.
Qed.

From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e36_res lin3e92_inv.
Import ListNotations.
From L3 Require Import lin3e137_cnt lin3e368_origin lin3e705_end lin3e96_ind lin3e477_count.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition endIndex m := nnL m+1-leftCount m.
Lemma stack_eq m :
 cntA m false=i0K (S m+2)+nnL m+1.
Proof.
 pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le (S m+2) 2).
 unfold nnL,cntA,i0K. unfold kL in *. destruct (Nat.even m);lia.
Qed.
Lemma terminal_index n h a :
 let m:=S n in let k:=level n in
 firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 a+2*turnsLeft m h=endIndex m.
Proof.
 intros m k H C. destruct (turns_spec m h C) as (_ & T).
 pose proof (stack_eq m) as Z. change (cntA m false=i0K k+nnL m+1) in Z.
 unfold endIndex,firstIndex,origin in *. lia.
Qed.
Lemma final_exp m :
 let k:=S m+2 in let a:=endIndex m in
 expOK (i0K k+(a-2)) (tailSeed m+1+1).
Proof.
 intros k a. pose proof (kL_ge m).
 pose proof (Nat.Div0.mul_div_le k 2).
 unfold expOK,a,endIndex,nnL,tailSeed,leftCount,k,i0K in *.
 unfold kL in *. destruct (Nat.even (cntA m false)),(Nat.even m);lia.
Qed.
Lemma seven_left : leftCount 4=1.
Proof. unfold leftCount. rewrite pair_selected. reflexivity. Qed.

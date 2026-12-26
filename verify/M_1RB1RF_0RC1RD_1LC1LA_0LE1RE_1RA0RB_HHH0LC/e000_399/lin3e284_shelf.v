From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e221_loop lin3e263_period lin3e264_height lin3e264_layout lin3e281_clock lin3e283_test lin3e283_request lin3e270_complete lin3e268_horizon lin3e268_sizes lin3e268_profile lin3e137_cnt lin3e257_measured.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shelf (d f:ldat) (p:nat->ldat) m := d::f::map p (seq 0 m).
Definition due m b s := request_time (S (S m)) b s.
Definition after_due m b s Q := if due m b s <? Q then S m else m.
Lemma shelf_length d f p m : length (shelf d f p m)=S (S m).
Proof. unfold shelf. cbn [length]. rewrite length_map,length_seq. reflexivity. Qed.
Lemma next_shelf d f p m : shelf d f p (S m)=shelf d f p m++[p m].
Proof.
 unfold shelf. replace (S m) with (m+1) by lia.
 rewrite seq_app,map_app,Nat.add_0_l. reflexivity.
Qed.
Lemma due_capacity m b s :
 S m<=extraCount b (due m b s+1).
Proof.
 unfold extraCount. set (x:=due m b s+1-16*b).
 pose proof (proj1 (proj2 (height_band x))) as L.
 assert (P:0<4^(S (S m))) by (pose proof (Nat.pow_nonzero 4 (S (S m)) ltac:(lia));lia).
 assert (G:4^(S (S m))<=x) by (unfold x,due,request_time,firstTime;lia).
 destruct (le_dec (height x) (S (S m))) as [R|R];[|lia].
 pose proof (Nat.pow_le_mono_r 4 _ _ ltac:(lia) R). lia.
Qed.
Lemma shelf_ok n irr Q A b a j w v x u y m :
 let ka:=level n in
 m<=extraCount b Q -> 2*pairsAt A Q<=cntA (S n) irr ->
 TowD (shelf (lowD ka v) (d3K ka x u y) (higher ka a j w) m).
Proof.
 intros ka L H. apply all_sizes;[unfold ka,level;lia|].
 pose proof (frame_covered (S n) irr A b Q H (windows_all_levels (S n))) as D.
 replace (S n+3) with ka in D by (unfold ka,level;lia).
 intros z U. apply D. lia.
Qed.
Lemma due_step d f p m A b s Q r top :
 let ds:=shelf d f p m in let e:=p m in let z:=delayed A b m s in
 16*b<=Q -> Q<=due m b s -> canPay ds e z Q r top ->
 ds++appendRow ds e z Q=shelf d f p (after_due m b s (Q+1)).
Proof.
 intros ds e z L U C.
 pose proof (exact_request d f (map p (seq 0 m)) e A b s Q r top) as R.
 cbv zeta in R. cbn [length] in R. rewrite length_map,length_seq in R.
 specialize (R L C). change (appendRow ds e z Q=[e] <-> Q=due m b s) in R. unfold after_due.
 destruct (Nat.ltb_spec (due m b s) (Q+1)).
 - rewrite (proj2 R ltac:(lia)),next_shelf. reflexivity.
 - destruct (append_cases ds e z Q) as [E|E];[rewrite E,app_nil_r;reflexivity|].
   apply R in E. lia.
Qed.

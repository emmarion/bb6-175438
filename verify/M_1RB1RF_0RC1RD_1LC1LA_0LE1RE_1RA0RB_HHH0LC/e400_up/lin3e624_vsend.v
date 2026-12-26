From BusyCoq Require TM.
From L3 Require lin3e52_even.
From L3 Require Import lin3e213_train lin3e233_middle lin3e246_phase.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e292_room lin3e292_choose.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e190_merge lin3e194_cut lin3e292_account lin3e276_enter lin3e292_price lin3e20_zone lin3e624_price lin3e624_run lin3e624_vpaid lin3e621_exit lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition vReturn q p I B :=
 let o:=parity I in let y:=heightAt o q p in
 let t:=vBill o q p I in
 Z.to_nat (vAmount o y t (B+vSize o p-10)).
Theorem send_V P x g G s m p l c :
 let q:=S (Pnx P) in let I:=reading P x g G in let o:=parity I in
 let v:=vReturn q p I (weight P x g G) in let y:=heightAt o q p in
 separation q p -> measured_child P x g s m ->
 stoppedOdd q (lin3e52_even.fzV (S (S p)) 0inf) c l s m G ->
 (p4 y<=Z.of_nat v)%Z /\
 exists dst,c -[tm]->+ dst /\ exitForm l v (vTail o y) dst.
Proof.
 intros q I o v y A M (Hit & Band & ->).
 set (F:=FO q t1) in *. set (U:=offset F s (N.to_nat G)) in *.
 set (j:=stopAt F U) in *. set (h:=remGap F U) in *.
 set (B:=mass F s (N.to_nat m) (N.to_nat G)) in *.
 destruct (odd_cells q j h s G ltac:(destruct A;lia) Hit Band) as (W & R & E & D).
 rewrite D. set (I0:=atOdd q s G) in *.
 destruct (v_sweep q p I0 W (N.of_nat h) l (B-(cellsFN F j+h)) A Band R)
    as (dst & Run & Out).
 rewrite Nat2N.id in Run,Out. fold F in E. rewrite E in Out.
 assert (C:cellsFN F j+h<=B) by exact (no_truncation q s G m (proj1 M)).
 replace (B-(cellsFN F j+h)+cellsFN F j+h) with B in Out by lia.
 destruct (read_child P x g G s m M) as (L & J). fold I q I0 F B in L,J.
 unfold y,v,o,vReturn. rewrite L,J.
 pose proof (v_large (parity I0) q p I0 (B+vSize (parity I0) p-10) A Band) as Low.
 pose proof (four_pos (heightAt (parity I0) q p)).
 split;[lia|]. exists dst. split;[exact Run|]. exact (v_form (parity I0) (heightAt (parity I0) q p) (vBill (parity I0) q p I0) (B+vSize (parity I0) p-10) l dst ltac:(lia) Out).
Qed.

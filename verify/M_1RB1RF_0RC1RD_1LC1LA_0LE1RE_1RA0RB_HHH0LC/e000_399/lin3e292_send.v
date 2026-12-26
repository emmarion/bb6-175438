From BusyCoq Require Helper Individual62 TM.
From L3 Require lin3b1_jump lin3e190_merge lin3e194_cut lin3e20_zone lin3e233_middle lin3e246_phase lin3e276_enter lin3e292_account lin3e292_choose lin3e292_price lin3e292_return lin3e292_room lin3e93_sweep lin3m2_ahalf lin3r_rules lin3t_round.
From L3 Require Import lin3e233_middle lin3e246_phase.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e292_room lin3e292_choose lin3m2_ahalf.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e190_merge lin3e194_cut lin3e292_return lin3e292_account lin3e276_enter lin3e292_price lin3e20_zone lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition choice P x g G := parity (reading P x g G).
Definition savedSize P x g G p := sizeAt (choice P x g G) (S (Pnx P)) p.
Definition amount P x g G p := Z.to_N (returned P x g G p).
Local Opaque p4 Pnx backValue lin3e237_value.price3 lin3e257_div.token.
Theorem send_direct P x g G s m p l c :
 let q:=S (Pnx P) in let a:=amount P x g G p in
 separation q p -> measured_child P x g s m ->
 stoppedOdd q (WOv (S (S p)) *> 0inf) c l s m G ->
 (2<=a)%N /\ (p4 (p+q)<=Z.of_N (a-2))%Z /\
 c -[tm]->+ backState (choice P x g G) (savedSize P x g G p) l (N.to_nat a).
Proof.
 intros q a A M (Hit & Band & ->).
 set (F:=FO q t1) in *. set (U:=offset F s (N.to_nat G)) in *.
 set (j:=stopAt F U) in *. set (h:=remGap F U) in *.
 set (B:=mass F s (N.to_nat m) (N.to_nat G)) in *.
 destruct (odd_cells q j h s G ltac:(destruct A;lia) Hit Band) as (W & R & E & D).
 rewrite D. set (I0:=atOdd q s G) in *.
 destruct (direct_return q p I0 W (N.of_nat h) l (B-(cellsFN F j+h)) A Band R)
    as (t & T & V & Run).
 rewrite Nat2N.id in V,Run. fold F in E. rewrite E in V.
 assert (C:cellsFN F j+h<=B) by exact (no_truncation q s G m (proj1 M)).
 replace (B-(cellsFN F j+h)+cellsFN F j+h) with B in V by lia.
 destruct (read_child P x g G s m M) as (L & J). fold q I0 F B in L,J.
 assert (Y:Z.of_nat t=returned P x g G p) by (unfold returned;rewrite L,J;exact V).
 assert (Z0:a=N.of_nat t) by (unfold a,amount;rewrite <-Y;lia).
 rewrite Z0, Nat2N.id. split;[lia|]. split.
 - pose proof (back_large (parity I0) _ _ _ B A Band). lia.
 - unfold savedSize,choice. rewrite L. exact Run.
Qed.

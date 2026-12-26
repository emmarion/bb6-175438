From BusyCoq Require Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3e107_cfold lin3e190_merge lin3e194_cut lin3e203_ret lin3e20_zone lin3e230_cost lin3e233_mark lin3e233_word lin3e246_phase lin3e276_enter lin3e351_mass lin3e351_odd lin3e359_return lin3e366_drop lin3e366_train lin3e371_row lin3e529_amount lin3e93_sweep lin3r_round lin3r_rules lin3t_round lin3w_wipe.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3e20_zone lin3e276_enter lin3e203_ret lin3e359_return lin3e366_train lin3e366_drop lin3e371_row lin3e233_mark lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e107_cfold lin3e190_merge lin3e194_cut lin3e230_cost lin3e233_word lin3e246_phase lin3e351_odd lin3e351_mass lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi p4.
From L3 Require Import lin3e529_amount lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque mass stopMass stopValue thirdGap nextD billD.
Definition pricePair P x g gf e :=
 let q:=S (Pnx P) in let p:=e-2 in let I:=stopValue P x g gf in
 (returnD q p I (stopMass P x g gf),billD (sizeD q p) (valueD p I)).
Definition paidOut z h (pr:Z*Z) y f :=
 (p4 (S z)<=Z.of_nat y /\ Z.of_nat y=fst pr /\
  0<=snd pr<=power z /\ Z.of_nat f=Z.of_nat h-snd pr)%Z.
Theorem exact_back P x g gf s m e h r Rt c l :
 let q:=S (Pnx P) in let z:=sizeD q (e-2) in let G:=Z.to_N (thirdGap P gf) in
 scales3 q (e-2) -> stored e h r Rt -> (2*power z<=Z.of_nat h)%Z ->
 measured_child P x g s m ->
 stoppedOdd q (den Rt 0inf) c l s m G ->
 exists y f, paidOut z h (pricePair P x g gf e) y f /\
 c -[tm]->* lin3w_wipe.CHr l [2;y] [Tp] (end_train z f r).
Proof.
 intros q z G Scale Tail Budget Meas (Hit & M & ->).
 set (F:=FO q t1) in *.
 set (U:=offset F s (N.to_nat G)) in *.
 set (j:=stopAt F U) in *. set (a:=remGap F U) in *.
 set (B:=mass F s (N.to_nat m) (N.to_nat G)) in *.
 destruct (odd_exact q j a s G ltac:(destruct Scale;lia) Hit M) as (W & RepW & Cells & Eq).
 destruct (train_return _ _ _ _ _ h Scale M RepW Budget) as ((Range & Cost) & Path).
 unfold stored,trainE in Tail. replace (e-1) with (S (e-2)) in Tail by (destruct Scale;lia).
 rewrite <-Tail,Eq.
 destruct (Path l (B-(cellsFN F j+a)) r) as (y & (Low & Price) & Run).
 rewrite Nat2N.id in Run,Price. eexists. eexists. split;[|exact Run].
 pose proof (fits_stop F s (N.to_nat m) (N.to_nat G) (or_intror eq_refl) (proj1 Meas)) as Fit.
 change (cellsFN F j+a<=B) in Fit.
 cbn [clS firstOdd] in Cells. fold F in Cells.
 rewrite Cells in Price.
 replace (B-(cellsFN F j+a)+cellsFN F j+a) with B in Price by lia.
 destruct (stop_numbers _ _ _ gf _ _ Meas) as [I0 E]. fold q G in I0,E. fold F B in E.
 unfold pricePair. fold q. rewrite <-I0,<-E. exact (conj Low (conj Price (conj Range Cost))).
Qed.

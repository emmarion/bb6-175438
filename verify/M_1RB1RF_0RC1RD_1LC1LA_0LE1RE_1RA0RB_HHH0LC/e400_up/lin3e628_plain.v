From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e292_sweep lin3e233_middle lin3e233_word lin3e292_choose lin3e292_end lin3e292_even lin3e292_odd lin3e292_train lin3e292_return lin3e136_fs lin3e213_train lin3e52_even lin3w_wipe lin3e292_price lin3e216_room lin3e292_send lin3e107_cfold lin3e190_merge lin3e194_cut lin3e246_phase lin3e276_enter lin3e292_account lin3e628_space lin3e628_lane lin3e628_wake.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3e13_turn lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem wide_sweep_direct q p I :
 let o:=parity I in
 wide_separation q p -> lin3e233_middle.middle q I ->
 StepOKC (firstOdd q I) (frozenTape o q p) (totalLen o q p) (resultDb o q p I) /\
 (12*Z.of_nat (sizeAt o q p)<=score o q p I)%Z.
Proof.
 intros o A M. destruct (wide_after_contact o q p I A M) as (T & B).
 split;[|exact B].
 intros W G R l n r.
 rewrite <-(exact_length o q p (proj1 A)).
 unfold frozenTape,trailing. subst o;unfold parity in *.
 destruct (Nat.even (bres I)) eqn:C.
 - destruct (wide_even_contact q p I (waitDb (heightAt false q p)) A M C W G R l n r)
     as (X & U & m & H & P & E).
   destruct (T X U H l m r) as (Y & V & j & J & Run & F).
   exists Y,V,j. split;[exact J|]. split;[exact (evstep_trans _ _ _ _ P Run)|].
   cbn [negb widthAt initial_pad] in *. change (lane false (S q) (creditAt false q p I)) with
     (even_wake q p I) in F. lia.
 - destruct (wide_odd_contact q p I (waitDb (heightAt true q p)) A M C W G R l n r)
     as (X & U & m & H & P & E).
   destruct (T X U H l m r) as (Y & V & j & J & Run & F).
   exists Y,V,j. split;[exact J|]. split;[exact (evstep_trans _ _ _ _ P Run)|].
   cbn [negb widthAt initial_pad] in *. change (lane true (S q) (creditAt true q p I)) with
     (odd_wake q p I) in F. lia.
Qed.
Theorem wide_direct_return q p I W G l n :
 let o:=parity I in let e:=sizeAt o q p in
 wide_separation q p -> lin3e233_middle.middle q I -> Rep (firstOdd q I) W G ->
 exists a, 2<=a /\ Z.of_nat a=backValue o q p I (n+clS (firstOdd q I) W+N.to_nat G) /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> WOv (S (S p)) *> 0inf) -[tm]->+
 backState o e l a.
Proof.
 intros o e A M R.
 assert (Q:2<=e) by (unfold e,sizeAt,extent,heightAt,widthAt;destruct o;destruct A;lia).
 destruct (wide_sweep_direct q p I A M) as (S0a & H). fold o e in S0a,H.
 rewrite <-(bare_tape o q p).
 unfold backValue. fold e.
 destruct o.
 - destruct (freeze_V_blank _ _ _ e (score true q p I) Q S0a H W G R l [] n)
    as (a & Run & Eq).
   exists (S a). split;[lia|]. split;[lia|].
   unfold lin3w_wipe.CHr in Run. change (rs (repeat Tp a) _) with
     (rs (tl0 (repeat Tp (S a))) (lin3e52_even.fzV e 0inf)) in Run.
   rewrite rs_tl0_rep in Run. exact Run.
 - assert (U: (0<=p4 (S e))%Z) by (pose proof (four_pos (S e));lia).
   destruct (death_1_blank _ _ _ e (score false q p I) Q 0 S0a ltac:(lia) W G R l n)
     as (a & Run & Eq).
   exists a. split;[lia|]. split;[lia|].
   replace (6*Lp (e-1)+2) with (2+6*Lp (e-1)) in Run by lia. exact Run.
Qed.
Local Open Scope Z_scope.
Lemma wide_back_large o q p I B :
 wide_separation q p -> lin3e233_middle.middle q I ->
 p4 (p+q)+2<=backValue o q p I B.
Proof.
 intros A M. destruct (wide_train_ready o _ _ _ A M) as (K & G & _).
 pose proof (proj2 (wide_train_lower _ _ _ K G)) as T.
 set (z:=heightAt o q p). fold (heightAt o q p) in T. fold z in T.
 assert (J:(20<=z)%nat) by (destruct A;unfold z,heightAt,widthAt;destruct o;lia).
 pose proof (p4_lin z ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (compare_p4 (p+q) z ltac:(unfold z,heightAt,widthAt;destruct o;lia)).
 unfold backValue,score,sizeAt. fold z.
 pose proof (four_pos (S (extent o z))).
 unfold exitValue,extent,waitDb in *. destruct o; cbv iota;lia.
Qed.
Local Open Scope nat_scope.
Theorem wide_send_direct P x g G s m p l c :
 let q:=S (Pnx P) in let a:=amount P x g G p in
 wide_separation q p -> measured_child P x g s m ->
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
 destruct (wide_direct_return q p I0 W (N.of_nat h) l (B-(cellsFN F j+h)) A Band R)
    as (t & T & V & Run).
 rewrite Nat2N.id in V,Run. fold F in E. rewrite E in V.
 assert (C:cellsFN F j+h<=B) by exact (no_truncation q s G m (proj1 M)).
 replace (B-(cellsFN F j+h)+cellsFN F j+h) with B in V by lia.
 destruct (read_child P x g G s m M) as (L & J). fold q I0 F B in L,J.
 assert (Y:Z.of_nat t=returned P x g G p) by (unfold returned;rewrite L,J;exact V).
 assert (Z0:a=N.of_nat t) by (unfold a,amount;rewrite <-Y;lia).
 rewrite Z0, Nat2N.id. split;[lia|]. split.
 - pose proof (wide_back_large (parity I0) _ _ _ B A Band). lia.
 - unfold savedSize,choice. rewrite L. exact Run.
Qed.

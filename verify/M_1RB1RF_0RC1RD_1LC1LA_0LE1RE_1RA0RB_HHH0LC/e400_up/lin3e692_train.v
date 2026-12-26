From BusyCoq Require Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3e116_abs lin3e126_foldz lin3e126_dv lin3e213_train lin3e214_end lin3e628_lane lin3e628_space lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 trv.
From L3 Require Import lin3e692_band lin3e691_cross lin3e402_gate lin3e402_end lin3e401_far lin3e96_ind lin3e107_cfold lin3e476_step lin3b1_jump lin3e93_sweep.
Local Open Scope nat_scope.
Definition trainPayment e u J M :=
 let y:=u+e in
 (Z.of_nat (M+trainMass u+10)+evenEnd y (trv u J)-4*Z.of_nat (S (S y))-5)%Z.
Lemma marker_finish e u J M l src :
 let y:=u+e in let t:=trv u J in
 wide_scales4 e u -> driveBand e J ->
 exposed e J M l (right_at false u) src ->
 exists v,src -[tm]->+ frozen y l (S v) /\
 (Z.of_nat v=trainPayment e u J M /\ p4 (S y)<=Z.of_nat v)%Z.
Proof.
 intros y t S0 B (W & G & n & R & Size & ->).
 destruct (train_credit e u J S0 B) as (A & L & H). fold y t in A,L,H.
 pose proof (wide_train_after false e u J S0 (proj1 B) ltac:(discriminate)) as T.
 destruct (vtrainC_ok _ _ _ T W G R l n (Dv *> 0inf)) as (Y & h & v & D & Run & Count).
 rewrite dts_dtsN in Run. destruct S0 as (P & Q).
 set (g:=Z.to_N (2*p4 u)).
 assert (Eq:Z.of_N g=(2*p4 u)%Z) by (unfold g;pose proof (four_pos u);lia).
 assert (C:(4*(mdeZ (Z.of_nat y)+1)+32*Z.of_nat y+80<=2*p4 u)%Z).
 { pose proof (scale_square u P). unfold mdeZ,y. rewrite Nat2Z.inj_add. nia. }
 destruct (even_gate y t g ltac:(unfold y;lia) ltac:(lia) A ltac:(lia)
    ltac:(pose proof (four_pos y);lia)) as (Test & Bound).
 destruct (end_even y t g Y h l v Test Bound D) as (X & Step & Price).
 change (tlen tE) with 0 in Price.
 change (v+clS (KE,[0],y,t) Y+N.to_nat h=n+cl KE [0] W+N.to_nat G+trainMass u) in Count.
 rewrite Size in Count.
 rewrite Count in Price.
 assert (Floor:(p4 (S y)+1<=Z.of_nat X)%Z).
 { assert (N:(0<=mdeZ (Z.of_nat y))%Z) by (unfold mdeZ;nia).
   unfold evenEnd in Price. rewrite fourS. lia. }
 destruct X as [|w];[pose proof (four_pos (S y));lia|].
 exists w. split.
 - change (right_at false u) with (farS (FarO u)). rewrite far_odd_train by lia.
   exact (evstep_progress_trans _ _ _ _ Run Step).
 - unfold trainPayment. fold y t. lia.
Qed.

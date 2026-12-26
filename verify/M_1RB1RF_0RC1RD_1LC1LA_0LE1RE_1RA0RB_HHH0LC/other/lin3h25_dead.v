From BusyCoq Require BB62 Helper TM.
From L3 Require Import lin3e190_merge lin3e82_tok lin3d25_train.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From Coq Require Import Bool.
From L3 Require Import lin3e9_inv.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e197_span lin3c3_marker lin3r_round lin3e233_middle lin3e25_body lin3e233_train lin3e233_mark lin3h09_down lin3h09_side lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3h10_exit lin3e247_paid lin3e247_value lin3e249_guard lin3e213_contact lin3h21_fail lin3h09_frozen lin3e17_val lin3e51_wake lin3e51_wakef lin3d27_death lin3e213_train lin3e38_lvk.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma remnant r : rs [T1;T0] r=[S0] *> mk6 *> r.
Proof. reflexivity. Qed.
Lemma death_dts y g r : 2<=y ->
 mk6 *> lin3e197_span.behind y g r=trainR (dts y) (Ddeath *> [S0]^^g *> r).
Proof.
 intro H. destruct y as [|p];[lia|]. unfold lin3e197_span.behind.
 replace (S p-1) with p by lia.
 rewrite (lin3e17_val.dts_train p _ ltac:(lia)),lin3e51_wakef.dts_dtsN. reflexivity.
Qed.
Lemma fin_death y g : Fin (mk6 *> lin3e197_span.behind y g 0inf).
Proof. destruct (store_death y g 0inf fin_blank) as (T & E). exists T. exact E. Qed.
Theorem irr_dead n Fb s b y g Q z c :
 irrFar n Fb true s b (rs [T1;T0] (lin3e197_span.behind y g 0inf)) Q z c ->
 irrFar n Fb true s (S b) (mk6 *> lin3e197_span.behind y g 0inf) Q z c.
Proof.
 intros (_ & R & Far & Free). split;[apply fin_death|]. exists R. split;[|exact Free].
 unfold farSide in *. rewrite <-Far. unfold lin3e197_span.behind at 1 3.
 rewrite remnant. replace (S b) with (b+1) by lia. rewrite zsplit. reflexivity.
Qed.
Local Transparent after_any.
Theorem cross_dead q p b v c l Bs s m G :
 let f:=3+z3 q p in let I:=atOdd q s G in
 scales3 q p -> scales5 f v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 after_any q p (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf)) c (ls l (btoks Bs)) s m G ->
 exists B last, c -[tm]->* last /\
 tailState f (S v) (debt5 q p I b) B (ls l (btoks Bs)) (Ddeath *> 0inf) last.
Proof.
 intros f I A K T (M & _ & W & Z & u & X & RX & R & -> & Balance).
 destruct (contact5 q p _ b W Z u (ls l (btoks Bs)) (trainR (dts (S v)) (Ddeath *> 0inf)) A M T R) as (Ready & Step).
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q s G) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 T)). }
 fold f in K. change (size5 q p) with f in *.
 destruct K as ((V10 & Flo & Fhi) & Big). destruct Band as (Lo & _).
 pose proof (p4_lin f ltac:(lia)) as Lf. rewrite <-p4_eq in Lf.
 pose proof (p4_lin v ltac:(lia)) as Lv. rewrite <-p4_eq in Lv.
 pose proof (four_pos v) as Pv. pose proof (gapZ v) as Gz. rewrite !fourS in Gz.
 assert (Inv:PairInv f (S v) (debt5 q p (atOdd q s G) b) (full KE [] W u (N.to_nat Z+(b-paid4 p))) (ls l (btoks Bs)) (Ddeath *> 0inf)
   (point f (debt5 q p (atOdd q s G) b) (full KE [] W u (N.to_nat Z+(b-paid4 p))) (ls l (btoks Bs)) (trainR (dts (S v)) (Ddeath *> 0inf)))).
 { split;[|split;[exact Ready|reflexivity]]. split;[lia|]. rewrite fourS. lia. }
 destruct (across_train _ _ _ _ _ _ _ Inv ltac:(lia)) as (mid & last & R1 & _ & R2 & Tail).
 eexists. exists last. split;[|exact Tail].
 exact (evstep_trans _ _ _ _ Step (evstep_trans _ _ _ _ R1 R2)).
Qed.
Local Opaque after_any.

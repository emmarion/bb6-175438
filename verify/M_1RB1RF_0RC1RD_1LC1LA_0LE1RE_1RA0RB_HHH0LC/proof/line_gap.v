(* A line starts with a wide gap, passes all visits but the first, and its death leaves the rest of the gap. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List ZArith Lia.
From L3 Require wake_level_end tape_walk train_left register_late register_end reading_table line_descent frozen_open register_end counter_visit
 counter_start level_death parent_dies train_step.
From L3 Require Import row_visit level_wake merge_token frozen_word counter_pass counter_levels counter_level.
From L3 Require Import size_regular.


Import register_end machine_rules register_round tape_walk train_left counter_word counter_cycle size_level frozen_word register_late counter_level
 counter_level_numbers counter_levels counter_start counter_visit counter_visit_gap register_head level_death register_state level_gaps level_wake
 line_descent register_end counter_first_gap contact_child_words wake_level_end.wake_level_end wake_level_end.wake_level_count.
Local Open Scope Z_scope.
Definition DeathGap (m:nat) (g:nat) (rr:side) (dst:Q*tape) : Prop :=
 exists gd:nat,level_wake.last_gap m gd /\ dst=DthAt (S m) true gd
   (frozen_word.fzB (PbS m (S (qE m))) ([S1] *> [S0]^^g *> rr)).
Lemma next_front m : PbS m (S (qE m))=frozen_open.front (line_descent.t0 m).
Proof. unfold frozen_open.front,line_descent.t0. rewrite !(register_late.lp_S (S _)). lia. Qed.
(* A level whose first gap has 1000*4^p*4^p blanks more than at a regular start
   passes all its visits but the opening one, and its death leaves the rest. *)
Lemma level_dies n (e:nat) R : let p:=lp (S n) in let ka:=(S n+2)%nat in
 1000*(p4 p*p4 p)<=Z.of_nat e ->
 exists gd:nat, Z.of_nat gd=visitFb (S n) 0+Z.of_nat e-visitV (S n) 1-6*Z.of_nat p-24-price_register.tollL (P0K ka) /\
 Start p (visK p (seqA n) (startY (S n)) (landY (S n)) 1) (visitP (S n) 1) (Z.to_N (visitFb (S n) 0)) ([S0]^^e *> R) -[tm]->+ DthAt n true gd R.
Proof.
 intros p ka HB. assert (M:(1<=S n)%nat) by lia.
 pose proof (Q_big (S n)) as Qb. pose proof (P4_big (S n)) as Pb. pose proof (P0K_real (S n) M) as PK. fold p ka in Qb,Pb,PK.
 destruct (visit_room (S n) M 0 ltac:(lia)) as (_ & _ & Pos). pose proof (visit_pos (S n) M 1 ltac:(pose proof (proj1 (list_fits (S n) M 0) (Nat.le_0_l _));lia)) as VP.
 pose proof (visit_free (S n) M 0 ltac:(lia)) as Free.
 pose proof (KdU_bnd (P0K ka) ltac:(lia)) as KU.
 pose proof (register_size.LpN_Z (P0K ka)) as LK. replace (S (P0K ka)) with (2*p+4)%nat in LK by lia. rewrite counter_level_numbers.double_power in LK. change (p4 4) with 256 in LK.
 unfold visitU in Free. fold p in Free.
 destruct (at_death true n (Z.to_N (visitFb (S n) 0)+N.of_nat e) R ltac:(unfold startPrice;fold p ka;clear -HB KU LK Qb Pb PK Free VP Pos;lia)) as (gd & Egd & Run).
 unfold startPrice in Egd. fold p ka in Egd. exists gd. split;[clear -Egd Pos;lia|]. rewrite Start_split in Run. exact Run.
Qed.
Theorem start_gap m (g:nat) rr : Nat.even m=false -> register_size.p4 (3*qE m+6)<=Z.of_nat g ->
 exists dst h,
 walk_left_end.Barr0 (retS (pinchK m) ([S0]^^(N.to_nat (aEBN m)) *>
   train Short (S (qE m)) g rr)) -[tm]->+ dst /\
 Z.of_nat g-register_size.p4 (3*qE m+6)<=Z.of_nat h<=Z.of_nat g /\ DeathGap m h rr dst.
Proof.
 intros Odd Room. set (q:=S (qE m)).
 assert (M:(1<=S (S m))%nat) by lia.
 destruct (eb_far m Odd) as (Fb & F3 & F1 & F2 & F4). cbv zeta in F1. fold q in F4.
 destruct (facts m) as (Big & Lin & _ & Q). unfold base in Big,Lin. fold q in Q.
 pose proof (visit_crosses (S (S m)) M 0 ltac:(lia)) as Cr.
 pose proof (EV0_15 (S (S m))) as E15. destruct (EV0_bd (S (S m)) M) as (_ & Drop).
 pose proof (lev_pa (S (S m))) as Pa. pose proof (P4_L (S (S m))) as PL. pose proof (eq_refl : visitY (S (S m)) 0=40*aL (S (S m))+19) as X0.
 assert (N0:visitV (S (S m)) 0+2*Z.of_nat (2*lp (S (S m))+4)+fall_early_value.exitB (lp (S (S m))) (S (lp (S (S m)))) (visitP (S (S m)) 0)+12=visitN (S (S m)) 0+2)
  by (rewrite <- visit_row;unfold fall_early_value.exitRow,fall_early_value.exitB,visitV;clear;lia).
 destruct (visit_room (S (S m)) M 0 ltac:(lia)) as (_ & N1Q & _).
 set (p:=lp (S (S m))) in *. set (E:=visitV (S (S m)) 0) in *.
 set (R0:=train Short q g rr).
 pose proof (pinch_seq m (aEBN m) Fb (6*Lp (qE m)) (train Short (qE m) g rr) F3) as Pinch.
 change (mk6 *> [S0]^^(6*Lp (qE m)) *> train _ _ _ _) with R0 in Pinch.
 fold p in Pinch.
 (* the register behind its own train *)
 pose proof (fall_early_value.arrives (S p) p _ Cr) as Ar. change (fall_early.exitV p (S p) _) with E in Ar.
 replace (S p+p+3)%nat with (2*p+4)%nat in Ar by (clear;lia).
 pose proof (row_constants.p4_lin p ltac:(clear -Pa;unfold aL in Pa;lia)) as P100.
 destruct (merge_token.leaves_holds (2*p+4) _ _ _ (N.to_nat Fb) (register_view.pile (seqA (S m))) R0 Ar ltac:(clear -F1 P100 Big;lia))
   as (c1 & M1 & Run1 & Mass1 & H1).
 cbv beta in Run1. rewrite Nnat.N2Nat.id in Run1. replace (E+4-Z.of_nat (N.to_nat Fb)) with (E-Z.of_N Fb+4) in H1 by (clear;lia).
 set (I:=E-Z.of_N Fb+4) in *. set (x:=p4 p) in *.
 assert (Eq:p4 q=16*x) by (unfold x;rewrite Q,p4plus;apply Z.mul_comm).
 fold x in F4,E15. rewrite Eq in F4.
 assert (X2:1000000*x<=x*x) by (apply Z.mul_le_mono_nonneg_r;clear -Big;lia).
 assert (XA:0<=138*(x*aL (S (S m)))<=x*x).
 { replace (138*(x*aL (S (S m)))) with (x*(138*aL (S (S m)))) by ring.
   split;[apply Z.mul_nonneg_nonneg|apply Z.mul_le_mono_nonneg_l];clear -Pa Lin Big;unfold aL in *;lia. }
 assert (IB:16*x+x*x<=I<=274*(x*x)) by (unfold I;clear -F1 F4 E15 XA X2 Big;lia).
 (* It reads the whole train and dies in the gap. Its value there is known. *)
 set (z:=(2+(2*p+4+q))%nat). set (V:=16*absI I (dtsN q)+16).
 assert (EV:15*V=3840*(x*I)-32768*(x*x)+7680*x-112).
 { unfold V. rewrite Z.mul_add_distr_l,Z.mul_shuffle3,absI_train,Eq. ring. }
 assert (X3:1000000*(x*x)<=x*(x*x)) by (apply Z.mul_le_mono_nonneg_r;clear -Big X2;lia).
 assert (XI:x*(x*x)<=x*I<=x*(274*(x*x))) by (split;apply Z.mul_le_mono_nonneg_l;clear -Big IB;lia).
 assert (VB:2000*(x*x)<=V /\ V+2000*(x*x)<=140000*(x*(x*x))) by (clear -EV X3 XI X2 Big;lia). destruct VB as (VL & VU).
 pose proof (reads_short q (2*p+4) I 0 ltac:(unfold bres,I;clear -E15 F2 Pa;lia) ltac:(unfold V in VL;clear -VL X2 Big;lia)) as Reads.
 change (N.to_nat 0) with 0%nat in Reads. cbn [Z.of_N] in Reads. rewrite Z.sub_0_r in Reads. fold z V in Reads. unfold R0 in H1. change g with (0+g)%nat in H1. rewrite train_zeros in H1.
 destruct (merge_token.pass_word _ _ _ _ _ _ _ _ Reads H1) as (c2 & Run2 & (Y & G & t & RX & Sum & ->)).
 assert (C:p4 (3*qE m+6)=262144*(x*(x*x))).
 { replace (3*qE m+6)%nat with (p+(p+p)+9)%nat by (clear -Q;lia). rewrite !p4plus. change (p4 9) with 262144. fold x. ring. }
 rewrite C in Room |- *. pose proof (visit_landing.Tthr_range z) as CB.
 destruct (gap_end (K1,[],z,V) Y G g ltac:(split;[unfold z;clear;lia|cbn [length];clear -VL Lin Q Big X2;unfold z;lia]) RX ltac:(cbn [endNeed];clear -CB VU Room Lin Q Big X2;unfold z in *;lia)
   (register_view.pile (seqA (S m))) t rr) as (y & Run3 & Count).
 (* what it read more than at a regular start enters the first gap *)
 rewrite <-row_visit.ready_zeros in Run3. cbn [endTail length register_end.leftBy freeze_tape isV kT] in Run3.
 pose proof (register_cells.mass_formula q) as Mass. rewrite Eq in Mass.
 cbn [register_cells.tofs endGap endNeed length] in Count,Run3.
 replace (S (S (z-2))-1)%nat with (2*p+5+q)%nat in Run3 by (unfold z;clear;lia).
 set (n0:=visitN (S (S m)) 0) in *. set (e:=(y-Z.to_nat n0)%nat).
 assert (Ey:Z.of_nat y-n0=V-E+Z.of_N Fb+Z.of_nat (register_cells.trainMass q)-4*Z.of_nat p-7).
 { clear -Count Sum Mass1 Q N0. unfold z in *. clearbody q E n0 V. lia. }
 assert (Lo:1000*(x*x)<=Z.of_nat e /\ Z.of_nat y=n0+Z.of_nat e) by (unfold e;clear -Ey VL E15 XA F1 F4 X2 Big Mass Q N1Q;lia). destruct Lo as (Lo & Ee).
 set (Z:=fzB _ _) in Run3.
 assert (Run4:Start p (seqA (S m)) (visitP (S (S m)) 0) Fb R0 -[tm]->+
   Start p (visK p (seqA (S m)) (startY (S (S m))) (landY (S (S m))) 1) (visitP (S (S m)) 1) (Z.to_N (visitFb (S (S m)) 0)) ([S0]^^e *> Z)).
 { apply (start_extra (S (S m)) M _ _ (seq_runs (S m)) Fb R0 Z e). fold n0.
   replace (Z.to_nat n0+e)%nat with y by (clear -Ee N1Q X2 Big;lia).
   exact (evstep_progress_trans _ _ _ _ Run1 (evstep_progress_trans _ _ _ _ Run2 Run3)). }
 (* and the level runs to its death *)
 destruct (level_dies (S m) e Z Lo) as (gd & Egd & Run5).
 eexists. exists (Z.to_nat (Z.of_nat g-(V+word_cell_count.Tthr z+2))). split;[exact (progress_trans _ _ _ _ Pinch (progress_trans _ _ _ _ Run4 Run5))|].
 split;[clear -CB VL VU Room X2 Lin Q Big;unfold z in *;lia|]. exists gd. split;[|reflexivity].
 unfold last_gap,base. fold p x. unfold visitFb in Egd. fold p E in Egd. destruct (toll_mod4 (P0K (S (S m)+2)) ltac:(clear;unfold P0K;lia)) as (o & U4).
 pose proof (price_register.toll_nonneg (P0K (S (S m)+2))) as U0. split.
 + clear -Egd Ee Ey E15 Drop Pa X0 Q F2 Mass U4. unfold V in *. lia.
 + clear -Egd Ee Ey E15 Drop Pa X0 F4 Mass Q Lin VU X2 XA PL U0 Big. lia.
Qed.

(* 8 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret e101_to_e121_lev e126_to_e402_gate
 e12_to_e17_bval e131_to_e197_turn e196_to_e205_collision e197_bounds_to_dash e197_to_e213_contact e200_edge_to_touch e200_to_i39_walk
 e202_to_i05_turn e206_to_e742_upper e208_to_e356_parent e208_to_e371_end e354_to_e484_width e354_to_e490_anchor e356_to_e357_first e36_to_e78_old
 e72_to_e76_stop e74_to_e196_spill e76_to_e121_irr e77_to_perf_ta e84_to_zq_form e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e202_pay.
Import List lin3e201_law lin3e126_foldz.
Local Open Scope N_scope.
Lemma needed_lt t b :
 8*4^(N.of_nat (front t))+4*N.of_nat (front t)+12<=b ->
 (needed t<=N.to_nat b)%nat.
Proof.
 intro H. unfold needed, bneedG. rewrite lin3e0_fastphi.LpF_eq.
 pose proof (lin3e17_law.LpN_Z (front t-1)) as M.
 replace (S (front t-1)) with (front t) in M by (unfold front;lia).
 assert (E: Z.of_N (4^N.of_nat (front t))= (4^Z.of_nat (front t))%Z).
 { rewrite N2Z.inj_pow. f_equal. lia. }
 lia.
Qed.
Lemma actual_room rear : lin3zq_rear.rear_ok rear -> (needed 3922<=N.to_nat rear)%nat.
Proof.
 intro R. apply needed_lt. eapply N.le_trans;[|exact (lin3zq_rear.at_least rear 30000 R ltac:(lia))].
 apply N.leb_le. vm_compute. reflexivity.
Qed.
End lin3e202_pay.

Module lin3e356_stack.
Import lin3r_rules lin3r_round lin3w_wipe lin3d31_child lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e137_cnt lin3e196_short lin3e196_born
 lin3c3_marker lin3e204_room lin3e205_pair lin3e209_drop lin3e197_span lin3c9_glue lin3e203_ret lin3e204_end lin3e209_supply lin3e356_parent
 lin3e356_width lin3e356_two lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition returned_sum m (irr:bool) s L x y R (D:Z) :=
 let ka:=S m+2 in let i:=if irr then 1 else 0 in
 exists u c v, (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z /\
 birth_cost (P0K ka) c /\ c<=4 /\ (p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))))%Z /\
 ((Z.of_nat v+Z.of_nat (afterV ka i x y u c)) mod 4=D mod 4)%Z /\
 s -[tm]->+ lin3w_wipe.CHr (residual m irr L) [2;v] [Tp]
  (end_train (tsize (P0K ka)) (afterV ka i x y u c) (mk6 *> R)).
Theorem stack_sum m (irr:bool) s L x y R X n h b K c Z j :
 let ka:=S m+2 in let i:=if irr then 1 else 0 in
 4<=ka -> opening_result ka i X n h b K c x Z j -> far_enough ka y ->
 (4*power (tsize (P0K ka))<=Z.of_nat y)%Z ->
 s -[tm]->+ resume (resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr-2))))
    (c7toks (keyE h) b++K) (3+n) x y R ->
 returned_sum m irr s L x y R (Z.of_nat (atB ka i+x+pair_width ka (S (S i))+y)+1)%Z.
Proof.
 intros ka i H O Y YP A.
 assert (J:S (S (S i))<=i0K ka) by (unfold i,i0K;pose proof (Nat.div_le_mono 4 ka 2 ltac:(lia) H) as M;change (4/2) with 2 in M;destruct irr;lia).
 pose proof O as ((_ & _ & C & _) & D & _).
 destruct (room ka i c x ltac:(lia) ltac:(lia) C D) as (_ & _ & V & _).
 destruct (parent_sum ka i X n h b K c x Z j y ltac:(lia) ltac:(lia) O Y
   (resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr-2)))) R) as (u & B & U & Eq & T).
 destruct (two_sum ka i x y u ltac:(lia) J V YP (conj U B) (residual m irr L) R)
   as (d & v & M & F & RepW & Cong & P).
 exists u,d,v. split;[exact (conj U B)|]. split;[exact M|]. split;[exact F|]. split;[exact RepW|].
 split;[cbv zeta;fold ka i;clear - Eq Cong;lia|].
 eapply progress_trans;[eapply progress_evstep_trans;[exact A|exact T]|].
 unfold dead. unfold ka,i. rewrite (lin3e205_pair.next m irr). apply P.
Qed.
End lin3e356_stack.

Module lin3e356_opening.
Import lin3r_rules lin3r_round lin3k_phi lin3w_wipe lin3d27_death lin3d31_child lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind
 lin3e137_cnt lin3e17_any lin3e107_cfold lin3e136_gap lin3e196_short lin3e17_val lin3e51_wake lin3e204_room lin3e209_five lin3e197_turn
 lin3e197_bounds lin3e197_dash lin3e197_span lin3e72_ind lin3c9_glue lin3e91_irr lin3e112_cls lin3e200_touch lin3e200_gap lin3e200_size lin3e112_join
 lin3e201_law lin3e201_apply lin3e202_path lin3e203_ret lin3e203_train lin3e203_force lin3e203_parent lin3e204_end lin3e209_supply lin3e216_room
 lin3e328_base lin3e356_width lin3e356_down lin3e356_stack lin3e196_born lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition child_span p G :=
 3*(Lp p-2)+2+cl KE [1] (W1 p)+(G-upcost p)+gap1 p+
 length (trainL (dts (p-1)))+16.
Lemma span_add p G x : drop_spec p G x ->
 x+span p G=child_span p G.
Proof. unfold drop_spec,span,child_span. lia. Qed.
Definition opening_width n g (gd:Z) c :=
 let ka:=S (S n)+2 in let t:=t0 n in
 (Z.of_nat (atB ka 1+pair_width ka 3+child_span (P0K ka) (left_gap ka 1 c)+
     frozenLen t+(g-needed t))+gd+2)%Z.
Definition open_sum n g r src L (D:Z) :=
 let ka:=S (S n)+2 in
 exists x y V, (4*power (tsize (P0K ka))<=Z.of_nat y<=3*p4 (S (sizeV (t0 n))))%Z /\
  (0<=backI (PbK ka) (atV ka 1) x)%Z /\
  (0<=V<=p4 (S (sizeV (t0 n))))%Z /\
  exists B:Z, ((B+Z.of_nat (remains (sizeV (t0 n)) V (g-needed (t0 n)))) mod 4=D mod 4)%Z /\
  returned_sum (S n) true src L x y
  (end_train (sizeV (t0 n)) (remains (sizeV (t0 n)) V (g-needed (t0 n))) r) B.
Theorem opening_mass n u Fb gd g r src : Nat.even n=false ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 needed (t0 n) <= g -> roomV (t0 n) g ->
 src -[tm]->+ DthAt (S n) Fb true gd (at_B n g r) ->
 exists c, birth_cost (P0K (S (S n)+2)) c /\
 open_sum n g r src (Lres (S n) Fb) (opening_width n g (Z.of_nat gd) c).
Proof.
 intros E D F G B. set (ka:=S (S n)+2).
 destruct (exit_base (S n) true) as (Y & j & a & b & K & c & x & W & t & J & T).
 pose proof J as ((_ & _ & M & _ & BK) & Xd & Sp).
 pose proof (enabled ka 1 c ltac:(unfold ka;lia) ltac:(unfold i0K;lia) M) as P.
 pose proof (large_drop _ _ _ P Xd) as X2.
 destruct (short_run n u _ gd W t E P Sp D) as (X & m & z & ST & R).
 pose proof (two n u _ gd _ _ z E D ST) as M2. subst z.
 pose proof (T Fb gd (at_B n g r)) as U. set (L:=Lres (S n) Fb) in *.
 destruct (sizes n) as (H0 & Sz0 & Q).
 pose proof (proj2 (short_irr n u _ _ E P D)) as I.
 pose proof ST as (_ & Sx & _ & V & N0 & _). rewrite Sz0 in Sx.
 assert (O:(100*4^Z.of_nat (t0 n)<Ew X)%Z).
 { unfold t0. unfold base in I. clear - I V. lia. }
 destruct (frozen_two (t0 n) X (g-needed (t0 n)) H0 Sx O) as
   (z & Z & k & h & C & R2).
 assert (Z0:z=0) by exact (proj1 C). subst z.
 pose proof (forced_train n u _ _ _ _ _ _ E D P ST C) as A0.
 destruct (across_train _ _ _ A0) as (A & i & H & I1 & R3).
 assert (Sz: length Z + (front (t0 n)-1) + 3 = sizeV (t0 n)).
 { destruct C as (_ & _ & _ & Q0 & _). unfold sizeV,front. lia. }
 rewrite Sz in H,I1.
 set (w:=3*i+(3*k+m)).
 assert (Bill:w+cl KV [0%nat] A=span (P0K ka) (left_gap ka 1 c)+gd+frozenLen (t0 n)).
 { rewrite (frozen_mass (t0 n) (g-needed (t0 n)) X m A w),N0.
   - reflexivity.
   - intros l r0. eapply evstep_trans;[apply R2|]. apply R3. }
 assert (Charge:(Z.of_nat (w+cl KV [0%nat] A)<=p4 (S (sizeV (t0 n))))%Z).
 { rewrite (frozen_mass (t0 n) (g-needed (t0 n)) X m A w),N0.
   - apply (full_limit _ _ _ _ _ _ H0 Sz0 P Sp).
     pose proof (proj1 (facts n)). lia.
   - intros l r0. eapply evstep_trans;[apply R2|]. apply R3. }
 set (l:=resN L (List.map (lin3e78_old.chk (S (S n)+2)) (seq 3 (cntA (S n) true-2)))).
 set (topL := ls (ls l (c7toks (keyE a) b++K++[0;3+j])) [2;x]).
 destruct (down_sum (sizeV (t0 n)) _ _ (g-needed (t0 n)) w
   ltac:(unfold sizeV;lia) H I1 G Charge topL r) as (y & (YF & YU) & Sum & S1).
 assert (Y2:2<=y) by (clear - YF;pose proof (p4_Lp (sizeV (t0 n))); pose proof (lin3c1_entry.Lp_ge5 (sizeV (t0 n)) ltac:(unfold sizeV;lia));lia).
 assert (F0:far_enough (S (S n)+2) y).
 { apply far_large with (sizeV (t0 n)); [|exact YF].
   unfold wide in Sz0. unfold PbK,sizeV. clear - H0 Sz0;lia. }
 exists c. split;[exact (proj1 (proj2 (proj1 J)))|].
 unfold open_sum. cbv zeta.
 exists x,y,(outval Z (climb (t0 n) h) (front (t0 n)-1)).
 split;[exact (conj (budgetV n y YF) YU)|]. split.
 { destruct (lin3e204_room.room ka 1 c x ltac:(unfold ka;(clear;lia)) ltac:(unfold i0K;(clear - ka;lia)) M Xd)
    as (_ & _ & _ & X0).
   pose proof (lin3e213_train.four_pos (P0K ka)) as Four. clear - X0 Four. unfold ka in *. lia. }
 split.
 { destruct H as (L0 & E0). pose proof (Ew_ub A) as EA.
   rewrite L0,E0,<-p4_eq in EA. clear - I1 EA. lia. }
 exists (Z.of_nat (atB ka 1+x+pair_width ka 3+y)+1)%Z. split.
 { pose proof (span_add _ _ _ Xd) as Wd. unfold opening_width. cbv zeta. fold ka.
   fold ka in Wd. clear - Wd Sum Bill. lia. }
 apply (stack_sum (S n) true src L x y _ Y j a b K c W t ltac:(clear;lia) J F0 (budgetV n y YF)).
 eapply progress_trans;[exact B|]. eapply progress_evstep_trans;[exact U|].
 eapply evstep_trans;[apply R|].
 replace (needed (t0 n)+(g-needed (t0 n))) with g in R2 by (clear - F Q;lia).
 unfold at_B. eapply evstep_trans;[apply R2|].
 eapply evstep_trans;[apply R3|]. eapply evstep_trans; [exact S1|].
 unfold topL. rewrite lin3d27_death.CHr_ls, lin3d27_death.CHr_ls.
 unfold resume. cbv zeta. rewrite (app_assoc (c7toks (keyE a) b) K [0;3+j]).
 exact (lin3w_wipe.resume_parent l (3+j) (c7toks (keyE a) b++K) [2; y;2;x] [Tp] (end_train (sizeV (t0 n)) (remains (sizeV (t0 n)) (outval Z (climb (t0 n) h) (front (t0 n)-1)) (g-needed (t0 n))) r)
   ltac:(clear - X2 Y2;repeat constructor;lia) BK eq_refl).
Qed.
End lin3e356_opening.

Module lin3e356_blank.
Import lin3e35_kap lin3e96_ind lin3e17_val lin3e72_ind lin3e91_irr lin3e112_cls lin3e112_join lin3e202_five lin3e356_opening lin3e9_unit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition first_death :=
 gDeath 3 (seqL 2) (Fb0of 1 (aEBN 1 0%N)) (dtsN (S (qE 1))).
Definition blank_width (rear : N) :=
 opening_width 1 (N.to_nat rear) first_death (cQ (S (P0K 5))).
Lemma base_pos ka : 1<=P0K ka.
Proof. unfold P0K. lia. Qed.
End lin3e356_blank.

Module lin3e357_frozen.
Import lin3b1_jump lin3e107_cfold lin3e107_cons lin3e201_law lin3e201_apply lin3e202_five lin3e98_real lin3e35_kap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma bottom_length p : 1<=p ->
 Z.of_nat (length (fzBL p 0))=(17+6*Z.of_nat p+Z.of_N (kapG 2 p))%Z.
Proof.
 intro P. pose proof (lin3c1_entry.Lp_ge5 _ P).
 pose proof (fz_cells p ltac:(lia)) as F.
 unfold fzBL. rewrite !length_app,flat_len,!len_p1. cbn [rl rtl length] in F |- *. lia.
Qed.
Lemma frozen_low :
 (Z.of_nat (length (fzBL (front (t0 1)) 0)) mod 4=2)%Z.
Proof.
 rewrite five_t. change (front 3922) with (11765+8).
 rewrite bottom_length by (apply Nat.leb_le;vm_compute;reflexivity).
 rewrite (kapG_split 8 11765 2 ltac:(apply N.leb_le;reflexivity) ltac:(vm_compute;discriminate)).
 vm_compute. reflexivity.
Qed.
End lin3e357_frozen.

Module lin3e357_transport.
Import lin3r_rules lin3r_round lin3t_round lin3w_wipe lin3d27_death lin3d31_death lin3e16_res lin3e78_old lin3b1_jump lin3e82_word lin3e107_cfold
 lin3e106_width lin3e107_cons lin3e356_width lin3e93_sweep.
Local Open Scope nat_scope.
Lemma transport ka i A K n X :
 (forall l r,
  lin3w_wipe.CHr (resN l [lin3e78_old.chk ka i;lin3e78_old.chk ka (S i)])
    A (repeat Tp 7) (DdE *> r) -[tm]->*
  cfgR (ls l K) n (regP [0] X) (tc t1 *> r)) ->
 lsLen A+pair_width ka i+21=lsLen K+2+n+cl K1 [0] X.
Proof.
 intro R. set (J:=A++packetK (lin3e78_old.chk ka i)++packetK (lin3e78_old.chk ka (S i))).
 assert (F:forall l r,
  lf C (lsL J) ([S1;S0]++rsL (repeat Tp 7)++DdE) l r -[tm]->*
  lf C (([S0;S0]++[S1]^^n)++lsL K) ([S1;S0]++rsL (regP [0] X)++tc t1) l r).
 { intros l r. specialize (R l r).
   rewrite cfgR_lf,ls_lsL in R. rewrite <- CHr_lf. unfold J.
   destruct (lin3e78_old.chk ka i) as [a W].
   destruct (lin3e78_old.chk ka (S i)) as [b U].
   cbn [resN] in R.
   rewrite <- (pass_chunk l b _ U eq_refl),<- (pass_chunk _ a _ W eq_refl) in R.
   rewrite !lin3d27_death.CHr_ls in R. unfold packetK. cbn [fst snd].
   rewrite (app_assoc A). unfold lf in *. rewrite Str_app_assoc. exact R. }
 apply width_cons in F. unfold J in F.
 rewrite !length_app,!lsL_len,!lsLen_app,!len_p1,!rsL_len,rl_rep in F.
 change (length DdE) with 14 in F.
 change (cl K1 [0] X) with (rl (regP [0] X)+length (tc t1)).
 unfold pair_width. cbn [length] in F. lia.
Qed.
End lin3e357_transport.

Module lin3e357_path.
Import lin3r_rules lin3r_round lin3t_round lin3w_wipe lin3d26_debris lin3d31_child lin3d31_death lin3e16_res lin3e35_kap lin3e36_res lin3e78_old
 lin3e82_word lin3e196_spill lin3e196_short lin3e196_born lin3e197_bounds lin3e197_dash lin3c9_glue lin3e106_width lin3e356_width lin3e357_left
 lin3e357_transport lin3e356_opening lin3e354_birth lin3e9_unit.
Local Open Scope nat_scope.
Theorem first_span ka i : 3<=ka -> S i<=i0K ka ->
 let p:=P0K ka in
 atB ka i+child_span p (left_gap ka i (cQ (S p)))=
 lsLen (shed p)+pair_width ka i+8.
Proof.
 intros H I p. assert (P:1<=p) by (unfold p,P0K;lia).
 destruct (reaches_contact ka i H I) as (X & n & h & Stop & V & R).
 destruct (spawn ka i X n h H I Stop) as (b & L & c & Birth & C0 & T & _ & S0).
 pose proof (parent_len _ _ _ _ _ _ _ _ Stop ltac:(lia) T) as PL.
 pose proof (enabled ka i c H ltac:(lia) C0) as A.
 destruct (child_path _ _ A) as (W & j & (_ & _ & J) & E).
 destruct (E 0inf 0inf) as (x & D & _).
 set (K:=c7toks (keyE h) b++L++[0;3+n]) in *.
 assert (F:forall l r,
  lin3w_wipe.CHr (resN l [lin3e78_old.chk ka i;lin3e78_old.chk ka (S i)])
    (shed p) (repeat Tp 7) (DdE *> r) -[tm]->*
  cfgR (ls l ([2;x]++K)) j (regP [0] W) (tc t1 *> r)).
 { intros l r. destruct (E (ls l K) r) as (u & U & Run).
   assert (u=x) by (unfold drop_spec in U,D;clear - U D;lia). subst u.
   rewrite lin3d26_debris.ls_app'.
   eapply evstep_trans;[apply progress_evstep;exact (proj1 (two_chunks ka i l (DdE *> r) H ltac:(lia)))|].
   eapply evstep_trans;[apply R|]. eapply evstep_trans;[apply progress_evstep;apply S0|].
   exact (progress_evstep _ _ _ Run). }
 pose proof (transport _ _ _ _ _ _ F) as Q. rewrite lsLen_app in Q. cbn [lsLen] in Q.
 pose proof (span_add _ _ _ D) as B. fold p in B,J.
 rewrite <- (birth_round p c P Birth). clear - PL J Q B. lia.
Qed.
End lin3e357_path.

Module lin3e357_gate.
Import lin3e107_cfold lin3e196_short lin3e197_bounds lin3e200_gap lin3e201_law lin3e201_apply lin3e202_five lin3e202_pay lin3e106_width lin3e356_blank
 lin3e35_kap lin3e356_width lin3e356_size lin3e357_left lin3e357_first lin3e357_frozen lin3e357_path lin3e356_opening lin3e9_unit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma entry_total A X U V K L need (r:N) (d:Z) :
 A+X=K+U+8 -> need<=N.to_nat r ->
 (Z.of_nat K mod 4=0)%Z -> (Z.of_nat U mod 4=0)%Z ->
 (Z.of_nat V mod 4=0)%Z -> (Z.of_nat L mod 4=2)%Z ->
 (Z.of_N r mod 4=0)%Z -> (d mod 4=2)%Z ->
 ((Z.of_nat (A+V+X+(L+1+need)+(N.to_nat r-need))+d+2) mod 4=3)%Z.
Proof. intros. lia. Qed.
Theorem sweep_gate rear : lin3zq_rear.rear_ok rear -> (blank_width rear mod 4=3)%Z.
Proof.
 intro R.
 assert (Room:needed (t0 1)<=N.to_nat rear) by (rewrite five_t;exact (actual_room rear R)).
 exact (entry_total (atB 5 1)
  (child_span (P0K 5) (left_gap 5 1 (cQ (S (P0K 5))))) (pair_width 5 1) (pair_width 5 3)
  (lsLen (shed (P0K 5))) (length (fzBL (front (t0 1)) 0)) (needed (t0 1)) rear first_death
  (first_span 5 1 ltac:(lia) ltac:(change (2<=4);lia)) Room
  (shed_four _) first_width width_five frozen_low (lin3zq_rear.rear_four rear R) (gap_mod 1 0%N eq_refl)).
Qed.
End lin3e357_gate.

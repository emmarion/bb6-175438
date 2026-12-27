(* 11 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 c2_to_c9_glue c6_to_m1_ucert d0_to_e12_ret d44_to_e24_end_p1 e101_to_e121_lev e105_to_e107_skel
 e105_to_e707_train e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn e196_to_e205_collision e197_bounds_to_dash
 e197_to_e213_contact e200_edge_to_touch e202_to_i05_turn e206_to_e742_upper e208_to_e356_parent e213_to_e220_choice e22_to_e55_even e23_to_e56_k5
 e25_to_e74_c0 e331_pack_to_pack e33_to_e115_p10 e36_to_e78_old e48_to_e88_norm e54_to_e121_law e56_to_e57_ev e67_to_e72_word e708_to_e709_stage
 e72_to_e74_stk e72_to_e76_stop e74_to_e196_spill e74_to_e84_seq e76_to_e121_irr e84_to_e714_step e84_to_zq_form e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e200_gap.
Import lin3e35_kap lin3e84_seq lin3e96_ind lin3e17_val lin3e98_train lin3e93_sweep lin3e197_dash lin3e72_ind lin3e121_lev lin3e22_chk lin3e112_join
 lin3e91_irr lin3e112_cls lin3e200_touch lin3e24_coord lin3e74_c0 lin3e74_run lin3e72_join lin3e69_seq lin3e56_memo lin3e48_abse.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma sum_four q : exists k, Z.of_N (sumN (dtsN q))+2*Z.of_nat q=4*k.
Proof.
 induction q as [|q [k H]];[exists 0;reflexivity|].
 pose proof (lin3e98_train.six_mod4 q) as M.
 pose proof (N.div_mod (6*lin3e0_fastphi.LpF q) 4 ltac:(lia)).
 cbn [dtsN sumN]. exists (k + Z.of_N (6*lin3e0_fastphi.LpF q/4)+1). lia.
Qed.
Lemma sub_four n : let t:=lp (seqL (S n)) in
 exists k, EvEK t (lin3e23_seq.xqN (S (S n)+2) 0) = 4*k.
Proof.
 intros t. pose proof (memo_seq_closed (S n)) as R.
 pose proof (na_seq (S n)) as N.
 pose proof (EV0_15 (S (S n)) (seqL (S n)) ltac:(lia) R N) as U.
 destruct (EV0_bd (S (S n)) (seqL (S n)) ltac:(lia) R N) as [_ F].
 fold t in U,F.
 exists (EvEK t (lin3e23_seq.xqN (S (S n)+2) 0) / 4). lia.
Qed.
Lemma gap_mod n u : Nat.even n=false ->
 let q:=S (qE n) in let b:=Fb0of n (aEBN n u) in
 gDeath (S (S n)) (seqL (S n)) b (dtsN q) mod 4=2.
Proof.
 intros E q b. destruct (eb_far n u E) as (A & M & _). fold b in A,M.
 pose proof (N.div_mod (b-4) 4 ltac:(lia)) as B.
 destruct (sub_four n) as (w & F).
 destruct (sum_four q) as (s & D).
 destruct (Uout_mod4 (P0K (S (S n)+2))) as (t & T).
 destruct (Kd_mod4 (P0K (S (S n)+2))) as (k & K).
 pose proof (lp_S n) as L.
 destruct (memo_seq_closed (S n)) as (_ & J & H & _).
 pose proof (lev_a4 (S (S n)) (seqL (S n)) ltac:(lia) J H) as P.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in P by lia.
 unfold gDeath,Fb1I. rewrite dtsN_length,F,T,K. lia.
Qed.
Theorem two n u G gd X m h : Nat.even n=false ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 at_irr n G gd X m h -> h=2%nat.
Proof.
 intros E B (_ & _ & _ & V & _ & H). destruct (Ew4 X) as (a & A).
 pose proof (gap_mod n u E) as J. cbv zeta in J. rewrite <- B in J.
 unfold afterE in V. lia.
Qed.
Local Open Scope nat_scope.
End lin3e200_gap.

Module lin3e203_window.
Import lin3k_phi lin3e35_kap lin3e96_ind lin3e17_val lin3e197_turn lin3e197_bounds lin3e197_dash lin3e72_ind lin3e121_lev lin3e91_irr lin3e112_cls
 lin3e56_memo lin3e200_size lin3e112_join lin3e201_law lin3e201_apply lin3e48_abse.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma train_scale x i e z :
 1000000<=x -> 16*(x*x)<=i ->
 15*z=30*(16*(x*x)-1)-8*((16*(x*x))*(16*(x*x))-1) ->
 e=16*(16*(x*x)*i+z)+16 ->
 200000*(x*x)*x+100*x<e.
Proof.
 intros H I Z E.
 assert (L:1000000*x<=x*x) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (K:1000000*(x*x)<=x*x*x) by (rewrite (Z.mul_assoc 1000000);apply Z.mul_le_mono_nonneg_r;lia).
 assert (M: 16*(x*x)*(16*(x*x)) <= 16*(x*x)*i) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (N:1000000*(x*x*x) <= x*x*x*x) by (rewrite (Z.mul_assoc 1000000);apply Z.mul_le_mono_nonneg_r;lia).
 replace (16*(x*x)*(16*(x*x))) with (256*(x*x*x*x)) in M,Z by ring.
 lia.
Qed.
Theorem train_margin n Fb1 G gd :
 Nat.even n = false ->
 let p:=P0K (S (S n)+2) in let x:=base n in
 permit p G ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n Fb1)) (dtsN (S (qE n))) ->
 (12*wide p<=gd)%nat /\ Z.of_nat gd+120000*(x*x)*x+100*x<afterE p G.
Proof.
 intros E p x H B.
 destruct (facts n) as (X & L & P & Q). fold x p in X,L,P.
 destruct (eb_far n Fb1 E) as (_ & _ & _ & F).
 destruct (narrow n (Fb0of n (aEBN n Fb1)) F) as [D U]. fold x in D,U.
 rewrite <- B in D,U. clear B F Q.
 split.
 - unfold wide. pose proof (Z.mul_le_mono_nonneg_r 1 x x ltac:(lia) ltac:(lia)). lia.
 - destruct (shrink_info p G H) as (_ & R & I).
   assert (A:4^Z.of_nat (p-1)=16*(x*x)).
   { replace (p-1)%nat with (2+(lp (seqL (S n))+lp (seqL (S n))))%nat by lia.
     rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia. reflexivity. }
   rewrite A,R in I. fold (afterI p G) in I.
   pose proof (absI_dts (p-1)) as J. rewrite square,A in J.
   apply Z.le_lt_trans with (200000*(x*x)*x+100*x);[lia|].
   apply (train_scale x (afterI p G) _ (absI 0 (dtsN (p-1))) X ltac:(lia) J).
   unfold afterE. rewrite absI_aff,dtsN_length,A. reflexivity.
Qed.
Lemma train_size n :
 let x:=base n in let d:=(front (t0 n)-1)%nat in
 4^Z.of_nat d=4096*(x*x)*x /\
 6*Z.of_nat (Lp d)=32768*(x*x)*x-2 /\
 3*Z.of_nat (t0 n)+1<=x /\ 1000000<=x.
Proof.
 intros x d. destruct (facts n) as (A & L & _).
 assert (M:4^Z.of_nat d=4096*(x*x)*x).
 { replace d with (6+(t0 n+t0 n+t0 n))%nat by (unfold d,front;lia).
   rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia.
   change (4^Z.of_nat 6) with 4096. unfold x,base,t0. ring. }
 pose proof (lin3k_phi.Lp_Z d) as P. rewrite Nat2Z.inj_succ,Z.pow_succ_r in P by lia.
 split; [exact M|]. split; [lia|exact (conj L A)].
Qed.
End lin3e203_window.

Module lin3e203_force.
Import lin3k_phi lin3e35_kap lin3e96_ind lin3e17_any lin3e82_word lin3e17_val lin3e93_sweep lin3e197_turn lin3e72_ind lin3e91_irr lin3e112_cls
 lin3e200_touch lin3e200_size lin3e112_join lin3e201_law lin3e201_apply lin3e203_window lin3e203_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition climb t h := 6*Lp (front t-1)-3-h.
Lemma forced_train n u gd G X m Z h :
 Nat.even n=false ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 permit (P0K (S (S n)+2)) G ->
 at_irr n G gd X m 2 -> received (t0 n) X 0 Z h ->
 ok_train Z (climb (t0 n) h) (front (t0 n)-1).
Proof.
 intros E D P (_ & _ & _ & V & _) (_ & _ & _ & L & C & H).
 destruct (train_size n) as (A & B & T & K).
 destruct (train_margin n u G gd E P D) as [_ I].
 destruct (layout _ (proj1 (sizes n))) as (R & _).
 destruct (Ew4 Z) as (b & J).
 unfold Eh in C. cbn [hv] in C.
 split;[intro W;rewrite W in L;discriminate|].
 split;[unfold front;lia|]. unfold climb.
 set (d:=front (t0 n)-1) in *.
 split.
 - clear - B C H J R. replace (32768*(base n*base n)*base n)%Z with (32768*(base n*base n*base n))%Z in B by ring.
   assert (M:Z.of_nat (6*Lp d-3-h)= (4*(8192*(base n*base n*base n)-Ew X+b)+1)%Z) by lia.
   apply Nat2Z.inj_le. rewrite Nat2Z.inj_mod,M. change (Z.of_nat 4) with 4%Z.
   rewrite Z.add_comm, Z.mul_comm, Z.mod_add by lia. easy.
 - set (x:=base n) in *.
   assert (M:(1000000*x<=x*x)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (N:(1000000*(x*x)<=x*x*x)%Z) by (rewrite (Z.mul_assoc 1000000);apply Z.mul_le_mono_nonneg_r;lia).
   assert (Y:d=3*t0 n+6) by (unfold d,front;lia).
   clear - M N K T C I L Y V A B H R.
   lia.
Qed.
End lin3e203_force.

Module lin3e209_five.
Import lin3e35_kap lin3e17_any lin3e93_sweep lin3e197_dash lin3e201_apply lin3e203_ret lin3e203_parent lin3e209_supply.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma budgetV n y : (p4 (S (sizeV (t0 n)))<=Z.of_nat y)%Z ->
  (4*power (tsize (P0K (S (S n)+2)))<=Z.of_nat y)%Z.
Proof.
 intro H. eapply Z.le_trans;[|exact H].
 unfold power. rewrite <-p4S, p4_eq. apply Z.pow_le_mono_r;[lia|].
 destruct (sizes n) as (A & B & _). unfold tsize,sizeV,wide in *. lia.
Qed.
End lin3e209_five.

Module lin3e328_opening.
Import lin3r_rules lin3r_round lin3w_wipe lin3d27_death lin3d31_child lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e137_cnt
 lin3e17_any lin3e107_cfold lin3e136_gap lin3e196_short lin3e17_val lin3e204_room lin3e209_five lin3e212_upper lin3e212_opening lin3e197_bounds
 lin3e197_dash lin3e197_span lin3e72_ind lin3c9_glue lin3e91_irr lin3e112_cls lin3e200_touch lin3e200_gap lin3e200_size lin3e112_join lin3e201_law
 lin3e201_apply lin3e202_path lin3e203_ret lin3e203_train lin3e203_force lin3e203_parent lin3e204_end lin3e209_supply lin3e216_room lin3e328_base
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition open_at n g r src L :=
 let ka:=S (S n)+2 in
 exists x y V, (4*power (tsize (P0K ka))<=Z.of_nat y<=3*p4 (S (sizeV (t0 n))))%Z /\
  (0<=backI (PbK ka) (atV ka 1) x)%Z /\
  (0<=V<=p4 (S (sizeV (t0 n))))%Z /\
  bounded_returned (S n) true src L x y
  (end_train (sizeV (t0 n)) (remains (sizeV (t0 n)) V (g-needed (t0 n))) r).
Theorem opening_at n u Fb gd g r src : Nat.even n=false ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 needed (t0 n) <= g -> roomV (t0 n) g ->
 src -[tm]->+ DthAt (S n) Fb true gd (at_B n g r) ->
 open_at n g r src (Lres (S n) Fb).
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
 assert (Charge:(Z.of_nat (w+cl KV [0%nat] A)<=p4 (S (sizeV (t0 n))))%Z).
 { rewrite (frozen_mass (t0 n) (g-needed (t0 n)) X m A w),N0.
   - apply (full_limit _ _ _ _ _ _ H0 Sz0 P Sp).
     pose proof (proj1 (facts n)). lia.
   - intros l r0. eapply evstep_trans;[apply R2|]. apply R3. }
 set (l:=resN L (List.map (lin3e78_old.chk (S (S n)+2)) (seq 3 (cntA (S n) true-2)))).
 set (topL := ls (ls l (c7toks (keyE a) b++K++[0;3+j])) [2;x]).
 destruct (bounded_down (sizeV (t0 n)) _ _ (g-needed (t0 n)) w
   ltac:(unfold sizeV;lia) H I1 G Charge topL r) as (y & (YF & YU) & S1).
 assert (Y2:2<=y) by (pose proof (p4_Lp (sizeV (t0 n))); pose proof (lin3c1_entry.Lp_ge5 (sizeV (t0 n)) ltac:(unfold sizeV;(clear - H0;lia)));(clear - H1 H2 YF;lia)).
 assert (F0:far_enough (S (S n)+2) y).
 { apply far_large with (sizeV (t0 n)); [|exact YF].
   unfold wide in Sz0. unfold PbK,sizeV. lia. }
 unfold open_at. cbv zeta.
 exists x,y,(outval Z (climb (t0 n) h) (front (t0 n)-1)).
 split;[exact (conj (budgetV n y YF) YU)|]. split.
 { destruct (lin3e204_room.room ka 1 c x ltac:(unfold ka;(clear;lia)) ltac:(unfold i0K;(clear - ka;lia)) M Xd)
    as (_ & _ & _ & X0).
   pose proof (lin3e213_train.four_pos (P0K ka)). unfold ka in *. lia. }
 split.
 { destruct H as (L0 & E0). pose proof (Ew_ub A) as EA.
   rewrite L0,E0,<-p4_eq in EA. clear - I1 EA. lia. }
 apply (bounded_stack (S n) true src L x y _ Y j a b K c W t ltac:(lia) J F0 (budgetV n y YF)).
 eapply progress_trans;[exact B|]. eapply progress_evstep_trans;[exact U|].
 eapply evstep_trans;[apply R|].
 replace (needed (t0 n)+(g-needed (t0 n))) with g in R2 by lia.
 unfold at_B. eapply evstep_trans;[apply R2|].
 eapply evstep_trans;[apply R3|]. eapply evstep_trans; [exact S1|].
 unfold topL. rewrite lin3d27_death.CHr_ls, lin3d27_death.CHr_ls.
 unfold resume. cbv zeta. rewrite (app_assoc (c7toks (keyE a) b) K [0;3+j]).
 exact (lin3w_wipe.resume_parent l (3+j) (c7toks (keyE a) b++K) [2; y;2;x] [Tp] (end_train (sizeV (t0 n)) (remains (sizeV (t0 n)) (outval Z (climb (t0 n) h) (front (t0 n)-1)) (g-needed (t0 n))) r)
   ltac:(clear - X2 Y2;repeat constructor;lia) BK eq_refl).
Qed.
Definition bottom5 := Lres 2 (Z.to_N (Fb1I 3 (seqL 2) lin3e53_q3d.q3_Fb (dtsN 3924))).
End lin3e328_opening.

Module lin3f10_body.
Import List lin3e111_int lin3e0_fastphi lin3e35_kap lin3e17_val lin3e707_token lin3e707_train lin3e331_unit lin3e709_body lin3f10_guard lin3f10_train
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma six_series_r r k p j h js :
 rOK r -> 3<=k -> j<>KV -> Forall (fun i=>p+i<=PK k) js ->
 forall q s,64<=q -> snugR r k j h q 2 s ->
 exists d,vtrain s (map (fun i=>(6*LpF (p+i))%N) js)=Some d /\
 snugR r k j h (q+length js) 2 d.
Proof.
 intros R0 K J A. induction A as [|i js I F IH];intros q s Q H.
 - cbn [length]. rewrite Nat.add_0_r. exists s. auto.
 - destruct (six_read_r r k j h q s _ R0 K Q J H I) as (a & E & B).
   cbn [length map vtrain]. rewrite E. replace (q+S (length js)) with (S q+length js) by lia.
   exact (IH (S q) _ ltac:(lia) B).
Qed.
Lemma lean_read_r r k p t j h q s :
 rOK r -> 3<=k -> j<>KV -> 64<=q -> q+PK k+1<=ceiling k ->
 P0K k<=p<PK k -> broad k (t-2)%N -> snugR r k j h q 2 s ->
 exists d,vtrain s (fast_lean p (PK k-p-1) t++dtsN p)=Some d /\ snugR r k j h (q+PK k+1) 2 d.
Proof.
 intros R0 K J Q C P W F.
 set (js:=rev (seq 1 (PK k-p-1))).
 assert (L:length js=PK k-p-1) by (unfold js;rewrite length_rev,length_seq;reflexivity).
 assert (I:Forall (fun i=>p+i<=PK k) js).
 { apply Forall_forall. unfold js. intros i A. rewrite <-in_rev in A. apply in_seq in A. lia. }
 destruct (six_series_r r k p j h _ R0 K J I q s Q F) as (a & E & B).
 destruct (broad_train_r r k j h [(t-2)%N] _ R0 K J ltac:(constructor;[exact W|constructor])
   (inner_gap k p P) (q+length js) 2 a ltac:(lia) ltac:(cbn [length];lia) B)
   as (b & R & D).
 rewrite six_res in D. cbn [length] in D.
 destruct (units_read_r r k j h p R0 K J ltac:(lia) (q+length js+1+1) b ltac:(lia) D) as (d & V & T).
 exists d. split.
 - unfold fast_lean. fold js. rewrite vtrain_app,vtrain_app,E.
   cbn [app] in R. rewrite R. exact V.
 - replace (q+PK k+1) with (q+length js+1+1+p) by lia. exact T.
Qed.
End lin3f10_body.

Module lin3f10_stage.
Import List lin3e105_skel lin3e35_kap lin3e707_cost lin3e17_val lin3e707_token lin3e707_train lin3e708_shape lin3e331_unit lin3e709_body
 lin3e709_stage lin3f10_guard lin3f10_train lin3f10_body lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition phase_r r k (f:bool) q :=
 if f then snugR r k KE 1 q 2 else snugR r k K1 0 q 2.
Definition leaving_r r k (f:bool) q :=
 if f then snugR r k KV 1 q 1 else snugR r k KE 1 q 1.
Lemma core_read_r r k G n m o j h q s :
 rOK r -> 3<=k -> j<>KV -> 64<=q -> q+PK k+1<=ceiling k ->
 emitted k G n m o -> snugR r k j h q 2 s ->
 exists d,vtrain s (core k o)=Some d /\ snugR r k j h (q+length (core k o)) 2 d.
Proof.
 intros R0 K J Q C D F. destruct D as [g xs A B X Y|p t g xs L T A B X Y].
 - cbn [core]. rewrite dtsN_length. exact (units_read_r r k j h _ R0 K J (le_n _) _ _ Q F).
 - cbn [core]. rewrite app_length,dtsN_length.
   assert (H:length (fast_lean p (PK k-p-1) t)=PK k-p-1+2).
   { unfold fast_lean. rewrite app_length,length_map,length_rev,length_seq. reflexivity. }
   rewrite H. replace (q+(PK k-p-1+2+p)) with (q+PK k+1) by lia.
   exact (lean_read_r r _ _ _ _ _ _ _ R0 K J Q C L T F).
Qed.
Theorem word_read_r r k G n m o f q s :
 rOK r -> 3<=k -> 64<=q -> q+PK k+1<=ceiling k ->
 emitted k G n m o -> phase_r r k f q s ->
 exists d,vobj s (view k o)=Some d /\ leaving_r r k f (q+length (core k o)+tip f) d.
Proof.
 intros R0 K Q C D F.
 destruct (large_scale k K) as (P & A & B).
 destruct (emission_counts _ _ _ _ _ D) as ((L & H) & R & J & _).
 pose proof (small_cost (P0K k) (q+length (core k o)) ltac:(lia) ltac:(unfold ceiling in C;lia)) as V.
 unfold view. cbn [vobj]. destruct f;cbn [phase_r leaving_r tip] in *.
 - destruct (core_read_r r k G n m o KE 1 q s R0 K ltac:(discriminate) Q C D F) as (a & E & G1).
   rewrite E. replace (q+length (core k o)+3) with (3+(q+length (core k o))) by lia.
   replace (snugR r k KV 1 (3+(q+length (core k o))) 1) with (snugR r k KV 1 (3+(q+length (core k o))) (rN (lastG o))) by now rewrite R.
   apply (end_r r) with (k:=KE) (h:=1) (q:=q+length (core k o));try assumption;try discriminate;try lia;reflexivity.
 - destruct (core_read_r r k G n m o K1 0 q s R0 K ltac:(discriminate) Q C D F) as (a & E & G1).
   rewrite E. replace (q+length (core k o)+2) with (2+(q+length (core k o))) by lia.
   replace (snugR r k KE 1 (2+(q+length (core k o))) 1) with
     (snugR r k KE 1 (2+(q+length (core k o))) (rN (lastG o))) by now rewrite R.
   apply (end_r r) with (k:=K1) (h:=0) (q:=q+length (core k o));try assumption;try discriminate;try lia;reflexivity.
Qed.
End lin3f10_stage.

Module lin3f10_first.
Import List lin3e105_skel lin3e35_kap lin3e707_cost lin3e707_token lin3e707_train lin3e708_shape lin3e709_body lin3e709_stage lin3f10_guard
 lin3f10_stage lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem child_word r k G n m o q s :
 rOK r -> 3<=k -> 64<=q -> q+PK k+1<=ceiling k ->
 emitted k G n m o -> snugR r k K1 1 q 2 s ->
 exists d,vobj s (view k o)=Some d /\ snugR r k KE 0 (q+length (core k o)+3) 1 d.
Proof.
 intros R0 K Q C D F.
 destruct (large_scale k K) as (P & A & B).
 destruct (emission_counts _ _ _ _ _ D) as ((L & H) & R & J & _).
 pose proof (small_cost (P0K k) (q+length (core k o)) ltac:(lia) ltac:(unfold ceiling in C;lia)) as V.
 unfold view. cbn [vobj].
 destruct (core_read_r r k G n m o K1 1 q s R0 K ltac:(discriminate) Q C D F) as (a & E & G1).
 rewrite E. replace (q+length (core k o)+3) with (3+(q+length (core k o))) by lia.
 replace (snugR r k KE 0 (3+(q+length (core k o))) 1) with
   (snugR r k KE 0 (3+(q+length (core k o))) (rN (lastG o))) by now rewrite R.
 apply (end_r r) with (k:=K1) (h:=1) (q:=q+length (core k o));try assumption;try discriminate;try lia;reflexivity.
Qed.
End lin3f10_first.

Module lin3f14_child.
Import List lin3e213_pair lin3f10_guard lin3e714_reserve lin3e213_train lin3e216_room lin3e123_tg lin3e93_sweep.
Local Open Scope nat_scope.
Lemma lift_ok r a w : rOK r -> a+34+Z.to_nat (r-536870911)<=w -> lin3xs6_rel.liftR r (p4 a) w.
Proof. intros (R & _) H. exact (lin3xs6_rel.liftR_ok r a w R H). Qed.
Definition deadM r k (b:bool) q :=
 if b then margin r (p4 (sizeM k)) KE 0 q 3 else margin r (p4 (sizeM k)) KV 0 q 3.
End lin3f14_child.

Module lin3f10_cycle.
Import List lin3e105_skel lin3e35_kap lin3e37_lean lin3e707_cost lin3e707_token lin3e707_train lin3e708_shape lin3e709_body lin3e709_stage
 lin3f10_guard lin3f10_train lin3f10_stage lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma wait_train_r r k f q xs s :
 rOK r -> 3<=k -> 64<=q -> q+length xs+1<=ceiling k ->
 Forall (broad k) xs -> xs<>[] -> leaving_r r k f q s ->
 exists d,vtrain s (xs++[L6K k])=Some d /\
 phase_r r k (negb f) (q+length xs+1-(if f then 1 else 0)) d.
Proof.
 intros R0 K Q C B N L. destruct (last_gap k K) as (D & R).
 destruct f;cbn [phase_r leaving_r negb] in *.
 - destruct xs as [|x xs];[contradiction|].
   inversion B as [|? ? (U & V) T];subst.
   destruct (large_scale k K) as (A & P & H).
   pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold ceiling in C;lia)).
   destruct (unwrap_r r (p4 (PK k)) 1 q s x R0 ltac:(lia) Q L ltac:(lia) V) as (a & E & F).
   change (snugR r k K1 0 q (4+rN x mod 2) a) in F.
   cbn [app vtrain length] in C |- *. rewrite E.
   destruct (broad_train_r r k K1 0 _ _ R0 K ltac:(discriminate) T D q _ _ Q ltac:(lia) F) as (d & Y & Z).
   rewrite R in Z. replace (q+S (length xs)+1-1) with (q+length xs+1) by lia.
   exists d;auto.
 - destruct (broad_train_r r k KE 1 _ _ R0 K ltac:(discriminate) B D q _ _ Q C L) as (d & Y & Z).
   rewrite R in Z. rewrite Nat.sub_0_r. exists d;auto.
Qed.
Theorem whole_read_r r k t m o f q s :
 rOK r -> 3<=k -> 64<=q -> q+PK k+3+(t-m)<=ceiling k ->
 m+3<=t -> emitted k (L6K k) t m o -> phase_r r k f q s ->
 exists a d,vobj s (view k o)=Some a /\ vtrain a (pending o)=Some d /\
 phase_r r k (negb f) (q+PK k+2+(t-m)) d.
Proof.
 intros R0 K Q C M U F.
 destruct (word_read_r r k _ _ _ o f q s R0 K Q ltac:(lia) U F) as (a & E & A).
 destruct (emission_counts _ _ _ _ _ U) as (_ & _ & L & I & xs & Y & B).
 rewrite Y,app_length in I. cbn [length] in I.
 assert (J:2<=tip f<=3) by (unfold tip;destruct f;lia).
 assert (N:xs<>[]) by (intro W;rewrite W in I;cbn [length] in I;lia).
 destruct (wait_train_r r k f (q+length (core k o)+tip f) xs a R0 K ltac:(lia) ltac:(lia) B N A)
   as (d & V & D).
 exists a,d. rewrite Y. split;[exact E|]. split;[exact V|].
 replace (q+PK k+2+(t-m)) with
   (q+length (core k o)+tip f+length xs+1-(if f then 1 else 0))
   by (unfold tip;destruct f;lia). exact D.
Qed.
End lin3f10_cycle.

Module lin3i39_walk.
Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e35_kap lin3e707_train lin3e93_sweep lin3f10_guard lin3f10_stage lin3e714_reserve lin3e707_cost
 lin3e707_token.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma markers_Y r Y j h B xs g :
 rOK r -> (64<=Y)%Z -> j<>KV ->
 forall q b s,64<=q ->
 (forall x,q<=x<=q+length xs -> (BQ x<=B)%Z) ->
 Forall (fun g=>(B<=Z.of_N g<=64*Y)%Z) (xs++[g]) ->
 lin3e714_reserve.margin r Y j h q b s ->
 exists d,vtrain s (xs++[g])=Some d /\ lin3e714_reserve.margin r Y j h (q+length xs+1) (rN g) d.
Proof.
 intros R0 Y0 J. induction xs as [|x xs IH];intros q b s Q Bd F M.
 - cbn [length app vtrain] in *. inversion F as [|? ? (Lo & Hi) T];subst.
   assert (C:(mkGc j b q<=Z.of_N g)%Z).
   { pose proof (BQ_ge q). pose proof (Bd q ltac:(lia)). unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];(clear - H H0 Lo Q;lia). }
   destruct (marker_r r Y j h q b s g R0 Y0 Q J M C Hi) as (a & E & A).
   exists a. rewrite E. split;[reflexivity|]. replace (q+0+1) with (S q) by lia. exact A.
 - cbn [length app] in *. inversion F as [|? ? (Lo & Hi) T];subst.
   assert (C:(mkGc j b q<=Z.of_N x)%Z).
   { pose proof (BQ_ge q). pose proof (Bd q ltac:(lia)). unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];(clear - H H0 Lo Q;lia). }
   destruct (marker_r r Y j h q b s x R0 Y0 Q J M C Hi) as (a & E & A).
   destruct (IH (S q) (rN x) a ltac:(lia) ltac:(intros y Hy;apply Bd;lia) T A) as (d & V & D).
   exists d. cbn [vtrain]. rewrite E. split;[exact V|].
   replace (q+S (length xs)+1) with (S q+length xs+1) by lia. exact D.
Qed.
Definition entryR r Y (b:bool) q c :=
 if b then lin3e714_reserve.margin r Y K1 0 q c else lin3e714_reserve.margin r Y KE 1 q c.
Definition resE (b:bool) (xs:list N) (g:N) :=
 if b then match xs with []=>4+rN g mod 2 | _=>rN g end else rN g.
Theorem gap_entryR r k b w xs g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 65<=w -> w+length xs+1<=lin3e707_train.ceiling k ->
 Forall (broad k) xs -> (p4 (PK k)<=Y)%Z -> (lin3xs6_rel.liftR r (Y) w) ->
 (p4 (P0K k)<=Z.of_N g<=64*Y)%Z ->
 leaving_r r k b w s ->
 exists d,vtrain s (xs++[g])=Some d /\
 entryR (r+1) Y b (w+length xs+(if b then 0 else 1)) (resE b xs g) d.
Proof.
 intros R0 R1 K Q C Bx Yp Lf (Glo & Ghi) L.
 destruct (large_scale k K) as (A & P & H).
 assert (Y0:(64<=Y)%Z) by lia.
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 assert (Bd:forall x,x<=w+length xs+1 -> (BQ x<=p4 (P0K k))%Z).
 { intros x Hx. apply small_cost;[lia|]. unfold lin3e707_train.ceiling in C. lia. }
 assert (F:Forall (fun g=>(p4 (P0K k)<=Z.of_N g<=64*Y)%Z) (xs++[g])).
 { apply Forall_app. split.
   - revert Bx. apply Forall_impl. intros a (U & V). lia.
   - constructor;[lia|constructor]. }
 destruct b;cbn [leaving_r entryR resE] in *;unfold snugR in L.
 - pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf L) as L1.
   destruct xs as [|x xs].
   + cbn [app length vtrain] in *.
     destruct (unwrap_r (r+1) Y 1 w s g R1 Y0 ltac:(lia) L1
       ltac:(pose proof (Bd w ltac:(lia));lia) Ghi) as (a & E & M).
     exists a. rewrite E. split;[reflexivity|]. replace (w+0+0) with w by (clear;lia). exact M.
   + cbn [app length] in *. inversion F as [|? ? (Lo & Hi) T];subst.
     destruct (unwrap_r (r+1) Y 1 w s x R1 Y0 ltac:(lia) L1
       ltac:(pose proof (Bd w ltac:(lia));lia) Hi) as (a & E & M).
     change (flipH 1) with 0 in M. change (if Nat.eqb 1 1 then w else w-1) with w in M.
     destruct (markers_Y (r+1) Y K1 0 (p4 (P0K k)) xs g R1 Y0 ltac:(discriminate) w _ a ltac:(lia)
       ltac:(intros y Hy;apply Bd;lia) T M) as (d & V & D).
     exists d. cbn [vtrain]. rewrite E. split;[exact V|].
     replace (w+S (length xs)+0) with (w+length xs+1) by lia. exact D.
 - pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf L) as L1.
   destruct (markers_Y (r+1) Y KE 1 (p4 (P0K k)) xs g R1 Y0 ltac:(discriminate) w _ s ltac:(lia)
     ltac:(intros y Hy;apply Bd;lia) F L1) as (d & V & D).
   exists d;auto.
Qed.
End lin3i39_walk.

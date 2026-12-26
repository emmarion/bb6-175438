From BusyCoq Require TM.
From L3 Require lin3c1_entry lin3e213_train.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3w_wipe lin3d27_death lin3d31_child lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e137_cnt lin3e17_any lin3e107_cfold lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e17_val lin3e51_wake lin3e204_room lin3e209_five lin3e197_turn lin3e197_bounds lin3e197_dash lin3e197_span lin3e72_ind lin3c9_glue lin3e91_irr lin3e112_cls lin3e200_touch lin3e200_gap lin3e200_size lin3e112_join lin3e201_law lin3e201_apply lin3e202_path lin3e203_ret lin3e203_train lin3e203_force lin3e203_parent lin3e204_end lin3e209_supply lin3e216_room lin3e328_base lin3e356_width lin3e356_down lin3e356_stack lin3e196_born lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
   unfold wide in Sz0. unfold PbK,sizeV. lia. }
 exists c. split;[exact (proj1 (proj2 (proj1 J)))|].
 unfold open_sum. cbv zeta.
 exists x,y,(outval Z (climb (t0 n) h) (front (t0 n)-1)).
 split;[exact (conj (budgetV n y YF) YU)|]. split.
 { destruct (lin3e204_room.room ka 1 c x ltac:(unfold ka;lia) ltac:(unfold i0K;lia) M Xd)
    as (_ & _ & _ & X0).
   pose proof (lin3e213_train.four_pos (P0K ka)) as Four. clear - X0 Four. unfold ka in *. lia. }
 split.
 { destruct H as (L0 & E0). pose proof (Ew_ub A) as EA.
   rewrite L0,E0,<-p4_eq in EA. clear - I1 EA. lia. }
 exists (Z.of_nat (atB ka 1+x+pair_width ka 3+y)+1)%Z. split.
 { pose proof (span_add _ _ _ Xd) as Wd. unfold opening_width. cbv zeta. fold ka.
   fold ka in Wd. clear - Wd Sum Bill. lia. }
 apply (stack_sum (S n) true src L x y _ Y j a b K c W t ltac:(lia) J F0 (budgetV n y YF)).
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

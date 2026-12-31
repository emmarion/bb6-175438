(* 14 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e29_to_e55_aoff b2_to_d1_level2 b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e136_to_e608_balance
 e17_to_e54_endl e19_to_e29_pass e21_to_e196_balance e54_to_e90_res e93_to_e191_boundary r_to_t_count e83_to_e105_model c1_to_s8_bor lin3c1_entry
 lin3e93_sweep.
From L3 Require lin3e107_cons.
From L3 Require lin3e36_deb.
From L3 Require lin3e82_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e137_cnt.
Local Open Scope Z_scope.
Lemma pow4_lin (n : nat) : 3 * Z.of_nat n + 1 <= 4 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Import lin3k_phi.
(* The list of a level: from gap 0, or from gap 1 on a line, to the last one. *)
Definition cntA (m : nat) (irr : bool) : nat := (S (lin3e35_kap.listEnd (S m + 2)) - (if irr then 1 else 0))%nat.
Lemma cnt_long m irr : (12 * (S m + 2) + 2 <= cntA m irr)%nat.
Proof. pose proof (lin3e78_old.list_long (S m + 2) ltac:(lia)). unfold cntA. destruct irr; lia. Qed.
(* A regular entrance counts one extra visit at odd m. This leaves just
   the number of complete pairs of levels to add back to the count. *)
Lemma cnt_half m : (cntA m false + m / 2 = 92 * Lp m + 27)%nat.
Proof.
  pose proof (lin3e78_old.strip_length (S m + 2) ltac:(lia)) as K. unfold lin3e35_kap.P0K, lin3e35_kap.lK in K.
  replace (S m + 2 - 1)%nat with (S (S m)) in K by lia. rewrite !lin3s7_blk.LpN_S, lin3b1_jump.LpN_eq in K.
  rewrite lin3e78_old.even_level in K.
  unfold cntA. pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)).
  destruct (Nat.even m) eqn:E; cbn [negb] in K.
  - apply Nat.even_spec in E. destruct E as [h Eh]. lia.
  - assert (O : Nat.odd m = true) by (unfold Nat.odd; rewrite E; reflexivity).
    apply Nat.odd_spec in O. destruct O as [h Eh]. lia.
Qed.
Lemma irr_less m : cntA m false = S (cntA m true).
Proof. pose proof (cnt_long m true). unfold cntA in *. lia. Qed.
Lemma cnt_par m : Nat.even (cntA m false) = Nat.leb 2 (m mod 4).
Proof.
  pose proof (cnt_half m).
  pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)).
  pose proof (Nat.div_mod_eq m 4). pose proof (Nat.mod_upper_bound m 4 ltac:(lia)).
  symmetry. destruct (Nat.even (cntA m false)) eqn:E.
  - apply Nat.even_spec in E. destruct E as [h Eh]. apply Nat.leb_le. lia.
  - assert (O : Nat.odd (cntA m false) = true) by (unfold Nat.odd; rewrite E; reflexivity).
    apply Nat.odd_spec in O. destruct O as [h Eh]. apply Nat.leb_gt. lia.
Qed.
End lin3e137_cnt.

Module lin3e196_spill.
Import lin3k_phi lin3e35_kap lin3e36_res lin3e78_old lin3e451_pairs lin3e17_any lin3e93_sweep lin3e36_ar.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma space2 ka i : (3 <= ka)%nat -> (i <= 12 * ka)%nat ->
  65536 * ((3 * Z.of_N (lK ka) + 1) * Z.of_N (16 ^ N.of_nat i)) <= Z.of_N (WK ka).
Proof.
  intros H I. pose proof (W_sz ka H (S (S i)) (lin3e78_old.early_fits ka (S (S i)) H ltac:(lia))) as E.
  rewrite !Nat2N.inj_succ, !N.pow_succ_r' in E.
  rewrite <- (uZ ka H). lia.
Qed.
Lemma safe_range l W E A :
  21 <= l -> 1 <= E -> 5*A+1=E -> 65536*((3*l+1)*E) <= W -> let s := 2 * Gz l W E A + 6*(23*l+4) + 18 in
  64*(23*l+4)+100 <= s /\ 64*s + 1024*(23*l+4)+1024 <= W*W.
Proof.
  intros Hl He Ha HW s. unfold s, Gz, cz in *. clear s.
  assert (U : (348+120*(3*l+1))*E <= 126*((3*l+1)*E)) by nia.
  replace (2*(348+120*(3*l+1))*W*E) with (2*((348+120*(3*l+1))*E)*W) by ring.
  split; nia.
Qed.
Theorem first_room ka i : (3 <= ka)%nat -> (i <= 12 * ka)%nat ->
  64*Z.of_nat (P0K ka)+100 <= strength ka i /\
  64*strength ka i + 1024*Z.of_nat (P0K ka)+1024 <= p4 (S (P0K ka)).
Proof.
  intros H I. rewrite p4_eq, (WWZ ka H). unfold strength. rewrite (GKZ ka H), (PZ ka H).
  apply safe_range; [exact (lZ ka H)|exact (o_E1 ka i H)|exact (o_AE ka i H)|exact (space2 ka i H I)].
Qed.
Local Open Scope nat_scope.
Definition bridgeGap ka i := (strength ka i+Z.of_N (GK ka i)+3*Z.of_nat (P0K ka)+11)%Z.
Definition first_price ka i := (strength ka i+3*Z.of_nat (P0K ka)+7)%Z.
Definition farGap ka i := (6*Z.of_nat (Lp (P0K ka))-4-first_price ka i)%Z.
End lin3e196_spill.

Module lin3e484_width.
Import lin3e35_kap lin3e451_pairs lin3b1_jump lin3e196_spill lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma width_bound ka i : (3<=ka)%nat -> (i<=12*ka)%nat ->
 2*Z.of_nat (kc (chk ka i))<=p4 (S (P0K ka)).
Proof.
 intros K J. destruct (list_push ka i K (lin3e78_old.early_fits ka i K ltac:(lia))) as (_ & W & _). pose proof (first_room ka i K J).
 cbv zeta in W. unfold strength in *. lia.
Qed.
End lin3e484_width.

Module lin3e196_short.
Import lin3e83_law lin3e35_kap lin3e36_res lin3e451_pairs lin3e196_spill lin3e89_arr.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem gap_range ka i : (3 <= ka)%nat -> (i < 12 * ka)%nat ->
  12 * Z.of_nat (PbK ka) + 4 <= bridgeGap ka i /\
  4 * bridgeGap ka i + 12 * Z.of_nat (PbK ka) < strength ka (S i).
Proof.
  intros H J. unfold bridgeGap.
  pose proof (GK_S ka H i). pose proof (first_room ka i H ltac:(lia)). unfold strength, PbK in *. lia.
Qed.
Definition atV ka i := strength ka (S i) - bridgeGap ka i.
Lemma pre_value ka i : (3<=ka)%nat ->
 atV ka i=29*Z.of_N (GK ka i)+2*dZK ka-3*pK ka-11.
Proof.
 intros K. pose proof (GK_S ka K i) as A. unfold atV,bridgeGap,strength,dZK,pK. lia.
Qed.
Local Open Scope nat_scope.
(* The width of the second block with the gap in front of it. *)
Definition atB ka i := lin3b1_jump.kc (chk ka (S i)) + Z.to_nat (bridgeGap ka i) - 1.
End lin3e196_short.

Module lin3e196_born.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e13_turn lin3e35_kap lin3b1_jump lin3m2_ahalf lin3e196_spill lin3e196_short lin3e16_child
 lin3e17_any lin3e93_sweep lin3e197_turn lin3e55_aoff lin3e107_cfold lin3e82_word lin3e136_gap lin3e451_pairs.
Local Open Scope nat_scope.
Definition frame W := lin3k_phi.stk (1::dg W).
Lemma frame_safe W : Forall (le 2) (frame W).
Proof. apply lin3e19_head.stk_ge2. Qed.
Definition obstruction p y r := WOv (S p) *> [S0]^^y *> r.
Definition stored q V B U t :=
 length U=S q /\ (Ew U=4*V+4)%Z /\ t<=B.
(* A register without a head digit meets a frozen word. The word that it leaves encodes the next one, including its carry. *)
Theorem collision q V B p W G n :
 Rep (KE,[],q,V) W G -> n+cl KE [] W+N.to_nat G=B ->
 (0<V)%Z -> 1<=p ->
 exists U t, stored q V B U t /\
 forall l y r, debc p<=y ->
 cfgR l n (regP [] W) ([S0]^^(N.to_nat G) *> obstruction p y r) -[tm]->+
 launch p (ls l (frame U++[0;3+t])) (y-debc p) r.
Proof.
 intros (Nw & L & _ & E) M A P.
 assert (V0:(Eh [] W-Z.of_nat (N.to_nat G)=V)%Z) by lia.
 pose proof (push p [] W (N.to_nat G) P eq_refl Nw ltac:(cbn [length];lia)) as Q. rewrite V0 in Q.
 destruct (pushed [] _ W) as [Hd U]. destruct Q as (_ & LH & LU & EU & C & R). destruct Hd;[|discriminate LH]. cbn [app hv] in *.
 exists U,(3*lin3e93_hd0.reads (N.to_nat G/4) W+n). split.
 - unfold stored. split;[lia|]. split;[unfold Eh in EU;cbn [hv] in EU;lia|].
   rewrite cl_P in M by (discriminate || reflexivity). lia.
 - intros l y r Y. unfold launch,obstruction,frame. replace y with (debc p+(y-debc p)) at 1 by lia. rewrite lin3b1_jump.zeros_add. exact (R l n _).
Qed.
Definition opening_data ka i := stored (PbK ka) (atV ka i) (atB ka i).
(* The first block of a pair overflows. The second one wakes in front of the word that this leaves. *)
Theorem open_pair ka i : 3<=ka -> i<12*ka ->
 exists U t, opening_data ka i U t /\
 forall l G r, (p4 (S (P0K ka))<=G)%Z ->
 ready (residual ka i 2 l) ([S0]^^4 *> [S0]^^(Z.to_nat G) *> r) -[tm]->+
 launch (P0K ka) (ls l (frame U++[0;3+t])) (Z.to_nat (G-first_price ka i)) r.
Proof.
 intros H I. set (g:=Z.to_nat (bridgeGap ka i)). pose proof (first_room ka i H ltac:(lia)) as A. destruct (gap_range ka i H I) as [B1 B2].
 destruct (list_wake ka (S i) g H (lin3e78_old.early_fits ka (S i) H ltac:(lia)) ltac:(unfold g,bridgeGap,PbK in *;lia)) as (W & n & G' & _ & R & N & _ & Wake).
 destruct (collision (PbK ka) (atV ka i) (atB ka i) (P0K ka) W (N.of_nat G') n) as (U & t & D & C).
 { replace (atV ka i) with (strength ka (S i)-Z.of_nat g)%Z by (unfold atV,g;lia). exact R. }
 { unfold atB. fold g. rewrite Nat2N.id. lia. }
 { unfold atV. lia. }
 { unfold P0K. lia. }
 exists U,t. split;[exact D|]. intros l G r Bound. rewrite <-zeros_add.
 replace (4+Z.to_nat G) with (2*N.to_nat (lin3e36_res.GK ka i)+9*P0K ka+25+(4+Z.to_nat (G-first_price ka i))) by (unfold first_price,strength in *;lia).
 eapply progress_trans;[exact (list_ends ka i _ H (lin3e78_old.early_fits ka i H ltac:(lia)) _ r)|]. cbv zeta.
 replace (3*N.to_nat (lin3e36_res.GK ka i)+9*P0K ka+29) with g by (unfold g,bridgeGap,strength;lia).
 eapply evstep_progress_trans;[exact (Wake l _)|]. rewrite Nat2N.id in C.
 pose proof (lin3e36_deb.debc_K ka H) as D4. specialize (C l (4+Z.to_nat (G-first_price ka i)) r ltac:(lia)). rewrite D4 in C. replace (4+Z.to_nat (G-first_price ka i)-4) with (Z.to_nat (G-first_price ka i)) in C by lia. exact C.
Qed.
End lin3e196_born.

Module lin3e197_bounds.
Import lin3e82_word lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap lin3e196_spill lin3e93_sweep lin3e197_turn.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma first_scale p : (1<=p)%nat -> 2*Z.of_nat (gap1 p) = p4 (S p)-4.
Proof.
  destruct p; [lia|]. intros _. unfold gap1. replace (S p-1)%nat with p by lia.
  rewrite lin3e93_sweep.fourS, p4_Lp. lia.
Qed.
Definition left_gap ka i := Z.to_nat (farGap ka i).
Theorem enabled ka i : (3<=ka)%nat -> (i<=12*ka)%nat ->
  permit (P0K ka) (left_gap ka i).
Proof.
  intros H I.
  pose proof (first_room ka i H I) as B.
  pose proof (PZ ka H). pose proof (lZ ka H).
  assert (P : (2<=P0K ka)%nat) by lia.
  pose proof (first_scale _ ltac:(exact (Nat.le_trans _ _ _ (le_S _ _ (le_n 1)) P))) as J.
  pose proof (p4_Lp (P0K ka)) as A.
  pose proof (fresh_cells (P0K ka) ltac:(lia)) as T.
  destruct (fresh_word (P0K ka) ltac:(lia)) as (_ & _ & _ & _ & _ & E). rewrite <- p4_eq in E.
  unfold permit, afterI, surplus, left_gap, farGap, first_price.
  unfold PbK in *. repeat split; lia.
Qed.
Lemma shrink_info p G : permit p G ->
  Ew (wFresh p) - Z.of_nat (shrink p G) = afterI p G.
Proof.
 intros (P & _ & L & U). pose proof (first_scale p ltac:(lia)) as D.
 pose proof (fourS (p-1)) as M. replace (S (p-1)) with p in M by lia.
 unfold shrink,afterI in *. lia.
Qed.
End lin3e197_bounds.

Module lin3e197_dash.
Local Open Scope nat_scope.
Definition wide p := 2*p+1.
End lin3e197_dash.

Module lin3e204_body.
Import lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d0_closure.
Local Open Scope nat_scope.
Definition resume l A np x y r :=
 lin3t_round.cfgR l np (List.fold_left (fun w t => lin3r_round.wstep t w)
   ([2;y;2;x] ++ A) [Tp]) r.
Definition postY y r := rs (tl0 (repeat Tp (y-2)++[T1;T0])) r.
Lemma body W x y l n r : 3<=x ->
 resume l (lin3k_phi.stk (1::dg W)) n x y r =
 cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(x-2) *> mk6 *> postY y r).
Proof.
 intro X. unfold resume. rewrite fold_left_app.
 change (lin3t_round.cfgR l n
  (lin3w_episodes.fw (lin3k_phi.stk (1::dg W))
   (repeat Tp (x-2)++T1::T0::tl0 (repeat Tp (y-2)++[T1;T0]))) r = cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(x-2) *> mk6 *> postY y r)).
 replace (x-2) with (S (x-3)) by lia.
 erewrite fw_walk by (apply walk_stk; [discriminate|reflexivity]).
 cbn [tl0 repeat app inc_head].
 unfold cfgR,lin3t_round.CHr.
 rewrite rs_app,rs_repP. change (rs (T1 :: T0 :: tl0 (repeat Tp (y - 2) ++ [T1; T0])) r) with (S0 >> (mk6 *> postY y r)). rewrite lin3r_round.zeros_snoc. reflexivity.
Qed.
End lin3e204_body.

Module lin3e204_marker.
Import lin3r_round lin3c3_marker lin3e204_body.
Local Open Scope nat_scope.
Lemma post_split y r : 3<=y -> postY y r = [S0]^^(y-2) *> mk6 *> r.
Proof.
 intro H. unfold postY. replace (y-2) with (S (y-3)) by lia.
 cbn [tl0 repeat app]. rewrite rs_repP. change (rs [T1;T0] r) with (S0 >> (mk6 *> r)).
 rewrite lin3r_round.zeros_snoc. reflexivity.
Qed.
End lin3e204_marker.

Module lin3e204_room.
Local Open Scope nat_scope.
Definition debit q := 4*(passes q+1)+32*q+8.
End lin3e204_room.

Module lin3e205_turn.
Import List lin3r_rules lin3r_round lin3c3_marker lin3e451_pairs.
Local Open Scope nat_scope.
Definition input ka i u l r :=
 lin3t_round.CHr (residual ka i 2 l) [2;u] [Tp] r.
Definition wipe_to ka i u l r dst :=
 lin3e13_turn.ready (residual ka i 2 l) ([S0]^^(u-2) *> mk6 *> r) -[tm]->+ dst.
Lemma bare_rear ka i u l r dst : 3<=u -> wipe_to ka i u l r dst -> input ka i u l r -[tm]->+ dst.
Proof. intros U W. exact (evstep_progress_trans _ _ _ _ (lin3s3_ret.walk_return [2;u] (residual ka i 2 l) r ltac:(repeat constructor;lia)) W). Qed.
End lin3e205_turn.

Module lin3e204_normal.
Import List lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3e17_any lin3e82_word lin3e51_wake lin3e93_hd0 lin3e204_room lin3e93_sweep
 lin3e107_cfold lin3e107_cons lin3e55_aoff.
Local Open Scope nat_scope.
Lemma resume_word q V U t I :
 1<=q -> length U=S q -> (Ew U=4*V+4)%Z -> (0<V)%Z ->
 debit q<=t -> (I=p4 (S q)-4-2*V-Z.of_nat t)%Z -> (0<I)%Z ->
 exists W G k, Rep (KE,[0],q,I) W G /\
 3*k+cl KE [0] W+N.to_nat G<=9*S q+5+t /\
 forall l n r, cfgR l n (enc (2::dg U)) ([S0]^^t *> r) -[tm]->*
 cfgK KE [0] W l (3*k+n) ([S0]^^(N.to_nat G) *> r).
Proof.
 intros Q L E P D F H. unfold debit in D.
 destruct (row_of [] U q 1 V eq_refl Q ltac:(cbn [length];lia) (le_n 1) ltac:(cbn [length];lia) ltac:(unfold Eh;cbn [hv];lia)) as (InvU & Pot & Len & VU).
 cbn [app length] in InvU,Pot,Len,VU. rewrite L,<-p4_eq in VU.
 destruct (finish2c tE (dg U) (passes q) q (or_introl eq_refl) InvU Pot ltac:(lia) Q ltac:(lia))
   as (a & W & k & c & Ha & _ & LW & EW & C & R).
 pose proof (Ew_ub W) as B. rewrite LW,<-p4_eq in B. rewrite <-p4_eq in EW.
 assert (a=0) by (destruct a;[reflexivity|];replace a with 0 in EW by lia;lia).
 subst a. set (G:=N.of_nat (t-c)).
 assert (Run: forall l n r, cfgR l n (enc (2::dg U)) ([S0]^^t *> r) -[tm]->*
   cfgR l (3*k+n) (regP [0] W) ([S0]^^(N.to_nat G) *> r)).
 { intros l n r. unfold G. rewrite Nat2N.id. replace t with (c+(t-c)) at 1 by lia.
   rewrite zeros_add. exact (R l n _). }
 exists W,G,k. split.
 - split; [intro Z; rewrite Z in LW; cbn in LW; lia|]. split; [exact LW|]. split; [reflexivity|].
   unfold Eh,G. cbn [hv]. pose proof (p4S q) as T. rewrite <- !p4_eq in T. lia.
 - split; [|exact Run].
   pose proof (conserve_R _ _ _ _ _ _ (fun l r => Run l 0 r)) as Width.
   rewrite !len_p1 in Width. change (cl KE [0] W) with (rl (regP [0] W)+0).
   change (2::dg U) with ([2]++dg U) in Width. rewrite enc_app,rl_app,rl_dg in Width.
   change (rl (enc [2])) with 5 in Width. pose proof (lin3s9_fresh.cellsW_le U). lia.
Qed.
End lin3e204_normal.

Module lin3e209_supply.
Local Open Scope nat_scope.
Definition tsize p := 3+(S p+S (2*p+3)).
End lin3e209_supply.

Module lin3e356_width.
Import lin3k_phi lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3e107_cfold lin3c3_marker lin3e107_cons lin3e205_turn lin3e93_sweep
 lin3e484_width lin3e35_kap lin3e451_pairs.
Local Open Scope nat_scope.
Definition pair_width ka i := kc (chk ka i)+kc (chk ka (S i)).
Lemma early_width ka i : 3<=ka -> i<12*ka ->
 (Z.of_nat (pair_width ka i)<=p4 (S (P0K ka)))%Z.
Proof.
 intros H I. unfold pair_width. pose proof (width_bound ka i H ltac:(lia)).
 pose proof (width_bound ka (S i) H ltac:(lia)). lia.
Qed.
Lemma unpack_pair ka i u l r :
 input ka i u l r = lin3t_round.CHr l ([2;u]++chk ka i++chk ka (S i)) [Tp] r.
Proof.
 change (lin3t_round.CHr (lin3r_round.ls (lin3r_round.ls l (chk ka (S i))) (chk ka i)) [2;u] [Tp] r = lin3t_round.CHr l ([2;u]++chk ka i++chk ka (S i)) [Tp] r).
 rewrite !lin3d27_death.CHr_ls,<-app_assoc. reflexivity.
Qed.
Lemma arrival_width ka i u X n g :
 (forall l r, input ka i u l r -[tm]->+ cfgR l n (regP [0] X) (tc t1 *> [S0]^^g *> mk6 *> r)) ->
 n+cl K1 [0] X+g+3=u+pair_width ka i.
Proof.
 intro A.
 set (K:=[2;u]++chk ka i++chk ka (S i)).
 set (B:=tc t1++[S0]^^(g)++mk6).
 assert (R:forall l r,
  lin3t_round.CHr l K [Tp] ([] *> r) -[tm]->*
  lin3t_round.CHr l [0;n] (regP [0] X) (B *> r)).
 { intros l r. unfold K,B. rewrite !Str_app_assoc. apply progress_evstep.
   specialize (A l r). rewrite unpack_pair in A. exact A. }
 apply conserve_CHr in R. unfold K,B in R.
 rewrite !kc_app,!length_app,!len_p1 in R.
 change (rl [Tp]) with 1 in R. change (length mk6) with 6 in R.
 change (cl K1 [0] X) with (rl (regP [0] X)+length (tc t1)).
 unfold pair_width. cbn [kc length] in R. lia.
Qed.
End lin3e356_width.

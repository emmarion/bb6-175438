(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure c2_to_c9_glue c6_to_m1_ucert d0_to_e12_ret d40_to_r20_jumpc e106_to_e194_cut
 e12_to_e17_bval e131_to_e197_turn e17_to_e19_step e196_balance_to_balance e19_to_e21_chk e21_to_e36_cells e26_to_e485_digits e36_to_e78_old
 e74_to_e196_spill e93_to_e612_life m1_to_m2_reent s_collision_to_shed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e196_short.
Import lin3r_rules lin3t_round lin3k_phi lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry lin3e196_balance lin3e17_any
 lin3b1_jump lin3r20_round lin3e35_cst lin3e93_sweep lin3e107_cfold lin3m2_ahalf lin3s7_blk lin3e19_land lin3e19_can lin3r20_jumpc lin3e36_ar
 lin3e21_reg lin3e196_spill.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma value_lower p (y:N) :
  (y mod 4 = 0 -> y < 2 * 4 ^ N.of_nat (S p) ->
  y <= 3*(valW (lowW y p) + offO p (hOf p y)))%N.
Proof.
  intros M H. destruct (dec_val p y M H) as [D V].
  pose proof (T_rel (lowW y p)) as T.
  pose proof (Lp_Z p) as L. rewrite <- p4_Zr in L.
  unfold offO, offR. cbn [isOdd levF].
  unfold hvO in V. destruct D as [D|D]; rewrite D in V |- *;
   rewrite ?LpN_eq; cbn [N.eqb]; lia.
Qed.
Lemma token_bound ka i : (3 <= ka)%nat -> (i <= i0K ka)%nat ->
  2*Z.of_nat (token ka i) <= strength ka i + 18.
Proof.
  intros H I. pose proof (value_lower _ _ (divisible ka i H I) (o_lt ka i H I)) as T.
  pose proof (Lp_Z (P0K ka)) as L. rewrite (WWZ ka H) in L.
  pose proof (o_YZ ka i H I) as Y. pose proof (fresh_bounds ka i H I) as B.
  unfold token, lin3e78_old.chk; cbn [fst]. unfold nk, wk, Yk, s0N.
  rewrite (gk_GK ka H 0 i), LpN_eq. cbn [Nat.add].
  unfold strength in *. lia.
Qed.
Lemma growth ka i : (3 <= ka)%nat -> (S i <= i0K ka)%nat ->
  16 * strength ka i <= strength ka (S i).
Proof.
  intros H J. assert (I : (i <= i0K ka)%nat) by lia.
  pose proof (lZ ka H). pose proof (WuZ ka H).
  unfold strength. rewrite (o_sZ ka i H), (o_sZ ka (S i) H), Nat2N.inj_succ, N.pow_succ_r'.
  change (Ai (S i)) with (16*Ai i+3)%N.
  rewrite !N2Z.inj_add, !N2Z.inj_mul. unfold cz. lia.
Qed.
Theorem gap_range ka i : (3 <= ka)%nat -> (S i <= i0K ka)%nat ->
  12 * Z.of_nat (PbK ka) + 4 <= bridgeGap ka i /\
  4 * bridgeGap ka i + 12 * Z.of_nat (PbK ka) < strength ka (S i).
Proof.
  intros H J. assert (I : (i <= i0K ka)%nat) by lia.
  pose proof (token_bound ka i H I) as T.
  pose proof (growth ka i H J) as G.
  pose proof (fresh_bounds ka i H I) as F.
  pose proof (lin3e35_cst.cellsW_le (fresh ka i)) as L.
  rewrite (proj1 (fresh_E ka i H I)) in L.
  pose proof (Pb_val ka H). unfold bridgeGap,sent. lia.
Qed.
Import lin3e106_ea lin3e15_psi lin3e190_merge.
Local Open Scope nat_scope.
Definition stopped q (V:Z) B X n h :=
  okG X /\ length X = q /\ ~ In pBp X /\
  (Ew X - Z.of_nat h = V)%Z /\ full KE [] X n h = B /\ h < 4.
Theorem stop_at q V B W n g :
  data KE [] q V B W n g -> (0 <= V)%Z ->
  exists X m h, stopped q V B X m h /\
  forall l r, packet KE [] W l n g r -[tm]->* packet KE [] X l m h r.
Proof.
  intros (Nw & H & L & D & E & F) A.
  destruct (settle KE [] W n g H Nw D) as (Y & t & b & O & _ & M & T & U & R).
  destruct (jumpK [] (Forall_nil _) tE (or_introl eq_refl) Y (N.of_nat b)
    (ne_len W Y Nw M) ltac:(lia)) as (X & j & P & I & Q & C & J).
  rewrite Nat2N.id in J.
  set (h := N.to_nat (N.of_nat b mod 4)) in *.
  pose proof (N.mod_lt (N.of_nat b) 4 ltac:(lia)) as Ib.
  assert (Rx : forall l r, packet KE [] Y l t b r -[tm]->* packet KE [] X l (3*j+t) h r).
  { intros l r. exact (J l t r). }
  exists X,(3*j+t),h. split.
  - pose proof (conserve_K KE [] Y t ([S0]^^b) KE [] X (3*j+t) ([S0]^^h) Rx) as CX.
    rewrite !lin3e107_cons.len_p1 in CX.
    unfold stopped, full in *. split; [exact (C O)|]. unfold h in *. repeat split; auto; lia.
  - intros. eapply evstep_trans; [apply R|apply Rx].
Qed.
Definition atV ka i := (strength ka (S i) - bridgeGap ka i)%Z.
Definition atB ka i := full KE [] (fresh ka (S i)) (3+token ka (S i)) (Z.to_nat (bridgeGap ka i)).
Definition rest ka i r :=
  WOv (PbK ka) *> [S0]^^(Z.to_nat (farGap ka i)) *> trainD (P0K ka - 1) r.
Definition contact ka i X n h l r :=
  packet KE [] X l n h (rest ka i r).
Theorem reaches_contact ka i : 3 <= ka -> S i <= i0K ka ->
  exists X n h, stopped (PbK ka) (atV ka i) (atB ka i) X n h /\
  (12*Z.of_nat (PbK ka) < atV ka i)%Z /\
  forall l r, second ka i l r -[tm]->* contact ka i X n h l r.
Proof.
  intros H I. destruct (fresh_E ka (S i) H I) as [L E].
  destruct (gap_range ka i H I) as [A C].
  assert (D : data KE [] (PbK ka) (atV ka i) (atB ka i) (fresh ka (S i))
          (3+token ka (S i)) (Z.to_nat (bridgeGap ka i))).
  { split; [intro J; rewrite J in L; cbn in L; unfold PbK in L; lia|].
    split; [reflexivity|]. split; [exact L|]. split; [unfold room; lia|].
    split; [unfold atV; lia|reflexivity]. }
  destruct (stop_at _ _ _ _ _ _ D ltac:(unfold atV; lia)) as (X & n & h & Sx & R).
  exists X,n,h. split; [exact Sx|]. split; [unfold atV; lia|].
  intros. exact (R l (rest ka i r)).
Qed.
End lin3e196_short.

Module lin3e196_born.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d31_child lin3d31_death lin3e13_turn lin3e16_res lin3e35_kap lin3e36_res lin3e78_old
 lin3e96_ind lin3e137_cnt lin3e196_entry lin3e196_balance lin3b1_jump lin3r20_round lin3e35_cst lin3m2_ahalf lin3e196_spill lin3e196_short lin3c2_coll
 lin3c2_phi lin3c9_glue lin3c3_marker lin3t_lang lin3e16_child.
Lemma freeze_ok X : ~ In pBp X -> forall a K,
  exists b L, lin3s_frame.psweep (a::K) (enc (dg X ++ [0])) = Some (2::b::L).
Proof.
  induction X as [|x X IH]; intros H a K.
  - exists a,K. reflexivity.
  - assert (M : ~ In pBp X) by (intro J; apply H; right; exact J).
    destruct x; try (exfalso; apply H; left; reflexivity);
      cbn [dg pdig app enc dgt repeat lin3s_frame.psweep]; apply IH; exact M.
Qed.
Definition birth_cost p c :=
  dsweep (Vpl (S p)) tE = Some (enc (phiO p (2*Lp p-2)), tE,c).
Lemma born p : 1 <= p -> exists c, birth_cost p c /\ c <= 4.
Proof.
  intro P. destruct (child7_plain p tE P (or_introl eq_refl)) as [c D].
  exists c. split; [exact D|].
  unfold Vpl, WP in D. rewrite (WP_split p P) in D. cbn [dg pdig app] in D.
  change (1 :: 0 :: dg (blk p (Lp p - 2)) ++ [0]) with ([1;0] ++ dg (blk p (Lp p - 2)) ++ [0]) in D.
  rewrite (dsweep_dig [1;0] _ tE ltac:(discriminate) ltac:(repeat constructor) (or_introl eq_refl)) in D.
  destruct (rnd (blk p (Lp p - 2))) as [[v d] e]. destruct e; inversion D; lia.
Qed.
Lemma far_room ka i : 3 <= ka -> i <= i0K ka ->
 (3 * Z.of_nat (Lp (P0K ka)) + 4 <= farGap ka i)%Z.
Proof.
  intros H I. destruct (fresh_bounds ka i H I) as [A B].
  pose proof (proj1 (cOv_spec (PbK ka))) as F.
  pose proof (lin3e35_cst.cellsW_le (blk (PbK ka) 0)) as J. rewrite blk_len in J.
  unfold farGap, costE, lin3r20_round.gB.
  change 0%N with (N.of_nat 0) at 1. rewrite blkN_eq. pose proof (Pb_val ka H). lia.
Qed.
Definition newborn ka i l r n h b L c :=
  cfgR (ls l (c7toks (keyE h) b ++ L ++ [0; 3+n])) 2
    (enc (phiO (P0K ka) (2*Lp (P0K ka)-2)))
    ([S0]^^(Z.to_nat (farGap ka i) - c) *> trainD (P0K ka - 1) r).
Theorem spawn ka i X n h :
  3 <= ka -> S i <= i0K ka ->
  stopped (PbK ka) (atV ka i) (atB ka i) X n h ->
  exists b L c, birth_cost (P0K ka) c /\ c <= 4 /\
    lin3s_frame.psweep [3] (enc (dg X ++ [0])) = Some (2::b::L) /\
    Forall (le 2) (c7toks (keyE h) b ++ L) /\
    forall l r, contact ka i X n h l r -[tm]->+ newborn ka i l r n h b L c.
Proof.
  intros H I (_ & _ & N & _ & _ & B).
  assert (P : 1 <= P0K ka) by (unfold P0K; lia).
  destruct (born _ P) as (c & D & F).
  destruct (freeze_ok X N 3 []) as (b & L & M).
  exists b,L,c. split; [exact D|]. split; [exact F|]. split; [exact M|]. split.
  - pose proof (proj1 (psweep_eqv _ _ (le_n _) [3] (2::b::L) ltac:(repeat constructor) M)) as T.
    inversion T; subst. inversion H3; subst.
    destruct h as [|[|[|h]]]; cbn [keyE c7toks]; repeat (apply Forall_cons; [lia|]); assumption.
  - intros l r. pose proof (far_room ka i H ltac:(lia)) as A.
    unfold birth_cost in D. rewrite (Vpl_head _ P) in D.
    pose proof (lin3c2_coll7 (keyE h) l n _ _ _ _ _ _ _ _
       ([S0]^^(Z.to_nat (farGap ka i)-c) *> trainD (P0K ka - 1) r) M D) as Y.
    rewrite frozen_ls', keyE_T, keyE_g in Y by lia.
    unfold contact, rest. rewrite WOv_D7. unfold PbK. rewrite (Vpl_head _ P).
    replace (Z.to_nat (farGap ka i)) with (c + (Z.to_nat (farGap ka i)-c)) by lia.
    rewrite zeros_split. exact Y.
Qed.
Definition opening_data ka i X n h b L c :=
  stopped (PbK ka) (atV ka i) (atB ka i) X n h /\
  birth_cost (P0K ka) c /\ c <= 4 /\
  lin3s_frame.psweep [3] (enc (dg X ++ [0])) = Some (2::b::L) /\
  Forall (le 2) (c7toks (keyE h) b ++ L).
Definition opened m (irr:bool) L gd R n h b K c :=
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  newborn ka i (resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2))))
    (DdE *> [S0]^^gd *> R) n h b K c.
End lin3e196_born.

Module lin3e205_turn.
Import lin3r_rules lin3r_round lin3t_round lin3w_wipe lin3w_episodes lin3e13_turn lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry
 lin3e196_balance lin3e93_sweep lin3e136_gap lin3m2_ahalf lin3e196_spill lin3c3_marker lin3t_lang lin3e196_born lin3e197_turn.
Definition slack ka i u :=
 (Z.of_nat u - 6 - costE (PbK ka) (strength ka i))%Z.
Definition input ka i u l r :=
 lin3w_wipe.CHr (resN l [lin3e78_old.chk ka i;lin3e78_old.chk ka (S i)]) [2;u] [Tp] r.
Definition suffix ka i u r :=
 WOv (PbK ka) *> [S0]^^(Z.to_nat (slack ka i u)) *> mk6 *> r.
Definition facing ka i u l r :=
 cfgR l (3+token ka (S i)) (chX (fresh ka (S i)))
 ([S0]^^(Z.to_nat (bridgeGap ka i)) *> suffix ka i u r).
Lemma peel u r : 3<=u ->
 rs (tl0 (lin3w_episodes.fw [2;u] [Tp])) r = [S0]^^(u-2) *> mk6 *> r.
Proof.
 intro H. unfold lin3w_episodes.fw. cbn [fold_left]. unfold lin3r_round.wstep. cbn [tl0 app repeat Nat.sub].
 replace (u-2) with (S (u-3)) by lia. cbn [repeat app tl0].
 rewrite rs_repP. change (rs [T1;T0] r) with (S0 >> (mk6 *> r)).
 rewrite zeros_snoc'. reflexivity.
Qed.
Theorem turn ka i u l r :
 3<=ka -> i<=i0K ka -> (lin3e93_sweep.p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 input ka i u l r -[tm]->+ facing ka i u l r /\
 (10*lin3e93_sweep.p4 (S (P0K ka)) <= slack ka i u)%Z.
Proof.
 intros H I D.
 pose proof (p4_Lp (P0K ka)) as P. pose proof (far_room ka i H I) as F.
 unfold PbK in D. rewrite !base_scale in D.
 assert (U:6<=u) by lia.
 destruct (fresh_E ka i H I) as [L E].
 destruct (fresh_bounds ka i H I) as [A B].
 destruct (spill (PbK ka) (fresh ka i) (u-6) (base l (token ka (S i))) (chK (snd (lin3e78_old.chk ka (S i))))
   (3+token ka i) (mk6 *> r) L ltac:(unfold PbK;lia) ltac:(lia) ltac:(lia))
   as (v & g & V & G & R).
 rewrite E in V,G.
 assert (J:1<=v) by (unfold sent in V;lia).
 split;[|unfold farGap in F;unfold slack;lia].
 eapply evstep_progress_trans;[apply (chunk_walk (resL l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))))
   (token ka i) (snd (lin3e78_old.chk ka i)) [2;u] [Tp] r ltac:(repeat constructor;lia) eq_refl)|].
 rewrite peel by lia. replace (u-2) with (4+(u-6)) by lia. rewrite zeros_split.
 eapply progress_trans; [apply thaw;apply birth|].
 eapply progress_trans;[exact R|].
 eapply evstep_progress_trans; [apply (chunk_walk l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))) [] (repeat Tp (S (3+v))) _
      (Forall_nil _) eq_refl)|].
 change (lin3w_episodes.fw [] ?w) with w. rewrite rs_tl0_rep.
 replace (3+v) with (4+Z.to_nat (bridgeGap ka i)) by (unfold bridgeGap;lia).
 rewrite zeros_split. unfold facing,suffix.
 replace (Z.to_nat (slack ka i u)) with g by (unfold slack;lia).
 apply thaw. apply birth.
Qed.
End lin3e205_turn.

Module lin3e205_collision.
Import lin3r_rules lin3r_round lin3k_phi lin3d31_child lin3e13_turn lin3e35_kap lin3e36_res lin3e196_entry lin3e196_balance lin3e136_gap
 lin3e196_spill lin3e196_short lin3c2_coll lin3c2_phi lin3c9_glue lin3c3_marker lin3t_lang lin3e190_merge lin3e196_born lin3e197_turn lin3e205_turn
 lin3e93_sweep.
Lemma contact_any ka i :
 3<=ka -> S i<=i0K ka ->
 exists X n h, stopped (PbK ka) (atV ka i) (atB ka i) X n h /\
 forall u l r, facing ka i u l r -[tm]->* packet KE [] X l n h (suffix ka i u r).
Proof.
  intros H I. destruct (fresh_E ka (S i) H I) as [L E].
  destruct (gap_range ka i H I) as [A C].
  assert (D : data KE [] (PbK ka) (atV ka i) (atB ka i) (fresh ka (S i))
          (3+token ka (S i)) (Z.to_nat (bridgeGap ka i))).
  { split; [intro J; rewrite J in L; cbn in L; unfold PbK in L; lia|].
    split; [reflexivity|]. split; [exact L|]. split; [unfold room; lia|].
    split; [unfold atV; lia|reflexivity]. }
  destruct (stop_at _ _ _ _ _ _ D ltac:(unfold atV; lia)) as (X & n & h & Sx & R).
  exists X,n,h. split; [exact Sx|].
  intros. exact (R l (suffix ka i u r)).
Qed.
Definition g3 ka i u c := Z.to_nat (slack ka i u)-c.
Definition below l n h b K := ls l (c7toks (keyE h) b ++ K ++ [0;3+n]).
Theorem collision ka i u :
 3<=ka -> S i<=i0K ka -> (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists X n h b K c, opening_data ka i X n h b K c /\
  (9*p4 (S (P0K ka))<=Z.of_nat (g3 ka i u c))%Z /\
  forall l r, input ka i u l r -[tm]->+
   launch (P0K ka) (below l n h b K) (g3 ka i u c) (mk6 *> r).
Proof.
 intros H I U.
 destruct (contact_any _ _ H I) as (X & n & h & A & F).
 destruct (spawn ka i X n h H I A) as (b & K & c & C & B & M & T & _).
 exists X,n,h,b,K,c. split;[exact (conj A (conj C (conj B (conj M T))))|].
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) U)) as L.
 pose proof (p4_Lp (P0K ka)). pose proof (Lp_pos (P0K ka)).
 split;[unfold g3;lia|].
 intros l r. eapply progress_trans;[exact (proj1 (turn ka i u l r H ltac:(lia) U))|].
 eapply evstep_progress_trans;[apply F|].
 assert (P:1<=P0K ka) by (unfold P0K;lia).
 unfold birth_cost in C. rewrite (Vpl_head _ P) in C.
 pose proof (lin3c2_coll7 (keyE h) l n _ _ _ _ _ _ _ _
    ([S0]^^(g3 ka i u c) *> mk6 *> r) M C) as Y.
 destruct A as (_ & _ & _ & _ & _ & Z).
 rewrite frozen_ls',keyE_T,keyE_g in Y by lia.
 unfold suffix. rewrite WOv_D7. unfold PbK. rewrite (Vpl_head _ P).
 replace (Z.to_nat (slack ka i u)) with (c+g3 ka i u c) by (unfold g3;lia).
 rewrite zeros_split. exact Y.
Qed.
End lin3e205_collision.

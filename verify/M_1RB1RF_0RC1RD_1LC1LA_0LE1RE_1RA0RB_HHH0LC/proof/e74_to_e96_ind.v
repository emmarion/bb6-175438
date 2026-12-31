(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e12_to_e12_place b2_to_d1_level2 b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen d18_to_d26_hand d27_to_d36_late
 e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e56_to_e71_step e56_to_e84_odd e63_to_e72_lev e70_to_e84_gen e74_to_e76_ev e74_to_e91_irr
 r2_to_r6_sym r_to_t_count.
From L3 Require lin3e16_child lin3d38_level0 lin3e76_res.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e84_seq.
Import lin3e16_child lin3e84_level lin3r_rules lin3c3_marker lin3d38_level0 lin3e23_body lin3e25_body lin3e65_const lin3e69_lci lin3e56_memo
 lin3e67_step lin3e67_lock lin3e70_step lin3e72_ind lin3e72_join lin3e74_run lin3e84_odd.
Definition pinchK (n : nat) : list N := levelTail (S n) (seqL n).
Lemma lp_S n : lp (seqL (S n)) = (4 * lp (seqL n) + 10)%nat.
Proof.
  pose proof (proj1 (level_lock _ _ (seq_level n))) as A. pose proof (proj1 (level_lock _ _ (seq_level (S n)))) as B.
  cbn [lin3d16_seeds.pk lin3k_phi.Lp] in *. lia.
Qed.
Import lin3d16_seeds lin3d25_train lin3d27_death lin3e69_easy lin3e69_seq lin3e71_step lin3e84_gen.
(* THE LAST TURN of a level. The row in front of its tail pays the child and the turn (the level time, with the offset of the
   table), and the register that turns there dies on its own train for the toll. *)
Definition turnPrice (n : nat) : Z := let p := lp (seqL (S n)) in
  levelTime (S n) (seqL n) + 2 - eAz (S (S n)) + tollL p.
Lemma turn_val n : let L := LN_ (lp (seqL (S n))) in
  turnPrice n = levelTime (S n) (seqL n) + 8 * L - 3 * Z.of_nat (lp (seqL (S n))) + 178 * aL (S (S n)) + 53.
Proof.
  intro L. unfold turnPrice, eAz, tollL. cbv zeta. destruct (lev_U (S (S n)) _ ltac:(lia) (seq_level (S n))) as (_ & EU & EK).
  rewrite EU, EK. unfold L. ring.
Qed.
(* All blanks above the price stand in front of the start of the next level. *)
Theorem pinch_seq n (a g : N) (G : nat) X : Z.of_N a = turnPrice n + Z.of_N g -> Fin X ->
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  lin3e23_end.Start (lp (seqL (S n))) (map N.to_nat (lTkA (seqL (S n))))
    (Z.to_N (lin3e23_end.G0Z (lp (seqL (S n))) (S (S n) + 2))) g (mk6 *> [S0]^^G *> X).
Proof.
  intros Ha HX. rewrite (G0_seq (S n)).
  destruct (level_lock _ _ (seq_level n)) as (Ep & _).
  pose proof (seq_level (S n)) as Lk.
  set (m := S (S n)) in *. set (p := lp (seqL (S n))) in *.
  assert (M : (1 <= m)%nat) by (unfold m; lia).
  pose proof (lev_Q m _ M Lk) as EQ.
  destruct (lev_U m _ M Lk) as (_ & EU & EKd).
  destruct (lev_Gs m _ M Lk) as (HGs & EGs).
  pose proof (lev_pa m _ M Lk) as Pa. pose proof (lev_Lp m _ M Lk) as PL.
  fold p in EQ, EU, EKd, EGs, Pa, PL.
  pose proof (lvK (S n) _ Ep) as EK.
  pose proof (lvU (S n) _ Ep) as HzA.
  assert (PS : p = (4 * lp (seqL n) + 10)%nat) by apply lp_S.
  replace (4 * lp (seqL n) + 11 - 1)%nat with p in EK by lia.
  replace (4 * lp (seqL n) + 11)%nat with (pk (S m)) in HzA by lia.
  pose proof (level_tail (S n) _ ltac:(lia) (seq_level n) (seq_runs n)) as HK. change (levelTail (S n) (seqL n)) with (pinchK n) in HK.
  pose proof (level_long (S n) _ ltac:(lia) (seq_level n) (seq_runs n)) as Run. change (levelTail (S n) (seqL n)) with (pinchK n) in Run.
  pose proof (proj1 (level_time (S n) _ ltac:(lia) (seq_level n))) as Lo.
  pose proof (Z.square_nonneg (FF (2 * lp (seqL n) + 4))) as Sq.
  unfold turnPrice in Ha. set (tn := levelTime (S n) (seqL n)) in *. fold m in Run.
  destruct (paired m tn ltac:(lia)) as (HA & HB & EA & _ & Delta).
  pose proof (Run tn ltac:(lia)) as PA.
  fold p m in Ha. unfold eAz, tollL in Ha.
  assert (A0 : 0 <= aL m) by (unfold aL; lia).
  pose proof (Run (Z.of_N (a + 2)) ltac:(clear - Ha Lo PL Pa A0 Sq EU EKd; lia)) as PT.
  unfold prefixAt in PA, PT. rewrite N2Z.id in PT.
  replace (tn - tn + eAz m) with (eAk (S m)) in PA by lia.
  assert (Qp : (pk (S m) - 1)%nat = p) by lia.
  replace (Z.of_N (a + 2) - tn + eAz m) with (Kturn p + Kd p + Z.of_nat (N.to_nat g)) in PT by (unfold eAz; lia).
  rewrite <- Qp in PT. pose proof (pinch_gap m _ _ _ HK HB HA PA Delta HzA HGs a (N.to_nat g) G X PT HX) as Step.
  rewrite Qp, (N2Nat.id g) in Step.
  replace (Z.to_N (6 * LN_ p - 298 * aL m - 122)) with (N.of_nat (GsP m))
    by (rewrite <- EGs, <- nat_N_Z, N2Z.id; reflexivity).
  exact Step.
Qed.
End lin3e84_seq.

Module lin3e91_chain.
Import lin3e22_fam lin3e35_kap lin3e72_ind lin3e72_join lin3e74_cyc lin3e74_c0 lin3e56_memo lin3e84_seq.
(* THE PRICE OF A LEVEL. The start reads its own blanks, and the register that dies behind the last visit uses its toll more.
   The visits live on what the start and each other leave, so the death leaves the rest of the gap of the start. *)
Definition startPrice (n : nat) : Z :=
  let l := seqL n in let P0 := P0K (S n + 2) in
  visitV (S n) l 0 + 6 * Z.of_nat (lp l) + 24 + lin3d27_death.tollL P0.
(* A row in front of the tail of level n pays the last turn there and the next level up to its death. *)
Definition rowPrice (n : nat) : Z := turnPrice n + startPrice (S n).
Lemma start_pos n : 0 <= visitV (S n) (seqL n) 0 /\ 0 <= lin3d27_death.tollL (P0K (S n + 2)).
Proof.
  split; [|apply lin3d27_death.toll_nonneg].
  pose proof (proj1 (EV0_bd (S n) (seqL n) ltac:(lia) (seq_level n))) as V. pose proof (Z.pow_nonneg 16 (Z.of_nat (lp (seqL n))) ltac:(lia)).
  change (visitV (S n) (seqL n) 0) with (EvEOf (lp (seqL n)) (lin3e23_end.x0N (S n + 2))). lia.
Qed.
Lemma turn_pos n : 0 <= turnPrice n.
Proof.
  pose proof (proj1 (lin3e84_level.level_time (S n) _ ltac:(lia) (seq_level n))) as T. pose proof (Z.square_nonneg (lin3e16_child.FF (2 * lp (seqL n) + 4))).
  pose proof (lin3d27_death.toll_nonneg (lp (seqL (S n)))) as K.
  unfold turnPrice, lin3e67_step.eAz, lin3e65_const.aL. cbv zeta. lia.
Qed.
End lin3e91_chain.

Module lin3e91_sweep.
Import lin3e72_join lin3e84_level lin3e84_seq.
Lemma pinchK_ge2 n : Forall (le 2%nat) (map N.to_nat (pinchK n)).
Proof. exact (level_tail (S n) _ ltac:(lia) (seq_level n) (seq_runs n)). Qed.
End lin3e91_sweep.

Module lin3e96_ind.
Import lin3e74_cyc lin3c3_marker lin3e72_ind lin3e76_res lin3e36_res lin3r_round lin3t_round lin3e25_body lin3e56_memo lin3e84_seq lin3e91_chain.
Definition Lpin (n : nat) : side := ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA).
Definition Lres (m : nat) : side := stopStack (S m) (seqL m).
Definition DthAt (m : nat) (irr : bool) (gd : nat) (R : side) : Q * tape :=
  let ka := (S m + 2)%nat in let i := if irr then 1%nat else 0%nat in
  lin3t_round.CHr (lin3e451_pairs.leftFrom ka i (Lres m))
    (lin3e12_fall.frames false (lin3e35_kap.P0K ka)) (repeat Tp 7)
    (lin3d28_dd.Db *> [S0]^^gd *> R).
Import lin3r_rules lin3d38_level0 lin3e23_body lin3e74_c0 lin3e72_join lin3e76_gap lin3e35_kap.
Section Seq.
Variable n : nat.
Local Notation l := (seqL n).
Local Notation p := (lp (seqL n)).
Local Notation KAc := (map N.to_nat (lTkA (seqL n))).
Local Notation ka := (S n + 2)%nat.
Local Notation P0 := (P0K (S n + 2)).
Local Notation G0 := (Z.to_N (lin3e23_end.G0Z (lp (seqL n)) (S n + 2))).
(* Both entrances run through the same visits and stop on the same register. A regular start leaves the gap of visit zero in
   the list. An irregular start leaves only its own blanks there. *)
Theorem at_death (irr : bool) R G : Fin R ->
  lin3d27_death.tollL P0 <= Z.of_nat G ->
  exists g', Z.of_nat g' = Z.of_nat G - lin3d27_death.tollL P0 /\
    SA p KAc (Z.to_nat (lgA l)) (Z.to_nat (lgB l)) 0 (visitU (S n) l 1)
      ([S0]^^4 *> lin3e16_res.memR P0 4 (if irr then [] else [N.to_nat (GK ka 0)]) ([S0]^^G *> R)) -[tm]->+ DthAt n irr g' R.
Proof.
  intros HF Hroom. pose proof (seq_level n) as HL. set (i := if irr then 1%nat else 0%nat). set (J := listEnd ka).
  pose proof (stop_real (S n) l ltac:(lia) HL (seq_runs n) (if irr then [] else [N.to_nat (GK ka 0)]) _ (Fin_pow G _ HF)) as Stop.
  replace (map _ (rev (seq 1 (listEnd (S n + 2)))) ++ _) with (map (fun i => N.to_nat (GK ka i)) (rev (seq i (S J - i)))) in Stop.
  2: { unfold i, J. destruct irr; [rewrite app_nil_r; do 3 f_equal; lia|]. rewrite Nat.sub_0_r. cbn [seq rev]. rewrite map_app. reflexivity. }
  pose proof (lin3e12_fall.Bgap_Kd P0 : _ = lin3d27_death.tollL P0) as Need.
  assert (exists g', G = lin3e12_fall.Bgap P0 + g')%nat as [g' ->] by (exists (G - lin3e12_fall.Bgap P0)%nat; lia).
  exists g'. split; [lia|]. eapply progress_trans; [|exact (lin3e12_fall.dies false tE P0 (or_introl eq_refl) ltac:(discriminate) _ g' R)]. eapply progress_evstep_trans; [exact Stop|].
  apply lin3e451_pairs.visit_loop; [lia|unfold i; destruct irr; lia].
Qed.
Theorem start_death Fb0 R : Fin R -> startPrice n <= Z.of_N Fb0 ->
  exists g', Z.of_nat g' = Z.of_N Fb0 - startPrice n /\ lin3e23_end.Start p KAc G0 Fb0 R -[tm]->+ DthAt n false g' R.
Proof.
  intros HF Hroom. pose proof (seq_level n) as HL. destruct (start_pos n) as (V0 & U0). unfold startPrice in *. cbv zeta in *.
  set (G := Z.to_nat (Z.of_N Fb0 - visitV (S n) l 0 - 6 * Z.of_nat p - 24)).
  destruct (at_death false R G HF ltac:(lia)) as (g' & Eg & Hrun). exists g'. split; [lia|].
  pose proof (start_SA (S n) l ltac:(lia) HL (seq_runs n) (4 + G) R HF) as Run.
  replace (visitU (S n) l 0 + N.of_nat (4 + G))%N with Fb0 in Run by (unfold visitU; lia).
  rewrite (visit_free (S n) l ltac:(lia) HL 0 ltac:(lia)), lin3e23_body.SA_split, !lpow_add, !Str_app_assoc, (WOv_mem (S n) l ltac:(lia) HL) in Run.
  exact (progress_trans _ _ _ _ Run Hrun).
Qed.
End Seq.
(* A regular level from its first row to its death. *)
Theorem pinch_death n (a : N) (G : nat) X : rowPrice n <= Z.of_N a -> Fin X ->
  exists gd : nat, Z.of_nat gd = Z.of_N a - rowPrice n /\
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  DthAt (S n) false gd (mk6 *> [S0]^^G *> X).
Proof.
  intros Ha HX. destruct (start_pos (S n)) as (V0 & U0). unfold rowPrice in *.
  assert (P0 : 0 <= startPrice (S n)) by (unfold startPrice; cbv zeta; lia).
  set (g := Z.to_N (Z.of_N a - turnPrice n)). assert (Eg : Z.of_N a = turnPrice n + Z.of_N g) by lia. clearbody g.
  destruct (start_death (S n) g _ (Fin_app mk6 _ (Fin_pow G _ HX)) ltac:(lia)) as (gd & Ed & R).
  exists gd. split; [lia|]. exact (progress_trans _ _ _ _ (pinch_seq n a g G X Eg HX) R).
Qed.
End lin3e96_ind.

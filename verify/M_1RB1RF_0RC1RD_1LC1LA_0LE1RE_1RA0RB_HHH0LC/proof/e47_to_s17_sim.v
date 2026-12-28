(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim c1_to_s8_bor d18_to_d26_hand d25_to_s5_absorb d27_to_s14_ffast e0_to_e0_fastphi
 e12_to_e12_place e1b_to_e1b_sim8 e4_to_s17_fast m3_to_s6_dd r2_to_r6_sym r3_junc_to_junc r_to_t_count s14_to_zh_engine.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s14_fb.
Import Individual62 ES_v3 lin3r_rules lin3b2_rle lin3b2_sim lin3b2_shift lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove List Arith Lia NArith
 Bool ListNotations.
Definition hasNZ (LL : list run) : bool := existsb (fun r => negb (N.eqb (snd r) 0)) LL.
Lemma pop_app LL X : hasNZ LL = true -> pop (LL ++ X) = (fst (pop LL), snd (pop LL) ++ X).
Proof.
  induction LL as [|[b n] L' IH]; intro H; [discriminate|].
  cbn [hasNZ existsb snd] in H. destruct n as [|p].
  - cbn [app pop]. apply IH. exact H.
  - destruct p; reflexivity.
Qed.
Lemma pop_hasNZ LL : hasNZ (snd (pop LL)) = true -> hasNZ LL = true.
Proof.
  induction LL as [|[b n] L' IH]; intro H; [exact H|]. destruct n as [|p].
  - cbn [pop] in H. cbn [hasNZ existsb snd negb N.eqb orb]. exact (IH H).
  - unfold hasNZ. cbn [existsb snd]. reflexivity.
Qed.
Lemma takeP_hasNZ P : forall LL, hasNZ (snd (takeP P LL)) = true -> hasNZ LL = true.
Proof.
  induction P as [|P IH]; intros LL H; [exact H|]. cbn [takeP] in H.
  destruct (pop LL) as [h LL'] eqn:E. destruct (takeP P LL') as [c LL''] eqn:E2. cbn [snd] in H.
  apply pop_hasNZ. rewrite E. cbn [snd]. apply IH. rewrite E2. exact H.
Qed.
Lemma takeP_app P : forall LL X, hasNZ (snd (takeP P LL)) = true ->
  takeP P (LL ++ X) = (fst (takeP P LL), snd (takeP P LL) ++ X).
Proof.
  induction P as [|P IH]; intros LL X H; [reflexivity|]. cbn [takeP] in *.
  pose proof (takeP_hasNZ (S P) LL) as HL. cbn [takeP] in HL.
  destruct (pop LL) as [h LL'] eqn:E. destruct (takeP P LL') as [c LL''] eqn:E2. cbn [snd fst] in *.
  rewrite (pop_app LL X (HL H)), E. cbn [fst snd].
  assert (H2 : hasNZ (snd (takeP P LL')) = true) by (rewrite E2; exact H).
  rewrite (IH LL' X H2), E2. reflexivity.
Qed.
Lemma hasNZ_ne LL : hasNZ LL = true -> LL <> [].
Proof. destruct LL; [discriminate|congruence]. Qed.
Lemma step1_appL q LL s RR X c' : hasNZ LL = true -> step1 (q, LL, s, RR) = Some c' ->
  step1 (q, LL ++ X, s, RR) = Some (appL c' X).
Proof.
  intros H E. unfold step1 in *. destruct (tm (q, s)) as [[[s' []] q']|]; [| |discriminate];
    injection E as <-; cbn [appL].
  - rewrite (pop_app LL X H). reflexivity.
  - rewrite (pushn_app s' 1 LL X (hasNZ_ne _ H)). reflexivity.
Qed.
Lemma macro_appL q LL s RR X c' k : hasNZ LL = true -> macro (q, LL, s, RR) = Some (c', k) ->
  macro (q, LL ++ X, s, RR) = Some (appL c' X, k).
Proof.
  intros HNZ H. assert (HS : forall c1, step1 (q, LL, s, RR) = Some c1 -> step1 (q, LL ++ X, s, RR) = Some (appL c1 X)) by (intros c1; apply step1_appL; exact HNZ).
  destruct LL as [|[b n] L']; [discriminate|]. cbn [app] in *. unfold macro in *.
  destruct q, b, n as [|p], s;
    try (match type of H with context [step1 ?c0] => revert H; destruct (step1 c0) as [c1|] eqn:E; intro H end;
         [injection H as <- <-; rewrite (HS _ eq_refl); reflexivity|discriminate]);
    injection H as <- <-; reflexivity.
Qed.
Lemma shift_appL q LL s RR X c' k : hasNZ (snd (takeP Pwin LL)) = true -> shift (q, LL, s, RR) = Some (c', k) ->
  shift (q, LL ++ X, s, RR) = Some (appL c' X, k).
Proof.
  intros HT H. unfold shift in *. rewrite (takeP_app Pwin LL X HT).
  destruct (takeP Pwin LL) as [p L'] eqn:ET. cbn [fst snd].
  repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate end;
    try (injection H as <- <-; cbn [appL]; rewrite app_assoc; reflexivity).
Qed.
Definition m9fb0 (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  if hasNZ LL then
    if is_wc c then macro c else
    match (if hasNZ (snd (takeP Pwin LL)) then shift c else None) with
    | Some r => Some r
    | None => macro c
    end
  else None.
Theorem m9fb0_sound c c' k X : m9fb0 c = Some (c', k) -> LB (denote (appL c X)) (denote (appL c' X)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold m9fb0. destruct (hasNZ LL) eqn:HN; [|discriminate].
  assert (HM : macro (q, LL, s, RR) = Some (c', k) -> LB (denote (appL (q, LL, s, RR) X)) (denote (appL c' X)) k).
  { intro E. exists (N.to_nat k). split; [lia|]. apply macro_sound. cbn [appL]. exact (macro_appL _ _ _ _ X _ _ HN E). }
  destruct (is_wc (q, LL, s, RR)); [exact HM|].
  destruct (hasNZ (snd (takeP Pwin LL))) eqn:HT; [|exact HM].
  destruct (shift (q, LL, s, RR)) as [[c1 k1]|] eqn:E; [|exact HM].
  intro H. injection H as <- <-. exists (N.to_nat k1). split; [lia|]. apply shift_sound. cbn [appL].
  exact (shift_appL _ _ _ _ X _ _ HT E).
Qed.
Definition m9fbL (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, []), ZL) => match m9fb0 c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
  | _ => None
  end.
Theorem m9fbL_sound : LSound m9fbL.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z as [|z Z]; [|discriminate]. cbn [m9fbL].
  destruct (m9fb0 c) as [[c1 k1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <-.
  cbn [sdenL]. rewrite !sden_nil. exact (m9fb0_sound _ _ _ _ E).
Qed.
End lin3s14_fb.

Module lin3s14_rmac2.
Import Individual62 ES_v3 lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_walk lin3b2_shift lin3s10_core lin3s10_lm lin3s11_tape
 lin3s11_frame lin3s14_fb List Arith Lia NArith ZArith Bool ListNotations.
Fixpoint rlen (n : nat) (R : list run) : bool :=
  match n with O => true | S n' => match R with [] => false | _ :: R' => rlen n' R' end end.
Definition appRk (X : list run) (r : rcfg * N) : rcfg * N := (appR (fst r) X, snd r).
Lemma rlen2 R : rlen 2 R = true -> exists r1 r2 R', R = r1 :: r2 :: R'.
Proof. destruct R as [|r1 [|r2 R']]; cbn; try discriminate. intros _. eauto. Qed.
Lemma rest_take_eq R u X : rlen 2 R = true ->
  rest_take (R ++ X) u = option_map (fun R3 => R3 ++ X) (rest_take R u).
Proof.
  intro H. destruct (rlen2 R H) as (r1 & r2 & R' & ->). destruct r1 as [[] g]; cbn [app rest_take].
  - destruct (u <=? g)%N; [|reflexivity]. cbn [option_map]. f_equal.
    change (r2 :: R' ++ X) with ((r2 :: R') ++ X). apply pushn_app. discriminate.
  - destruct (u =? 0)%N; reflexivity.
Qed.
Lemma avail_app R X : rlen 2 R = true -> avail (R ++ X) = avail R.
Proof. intro H. destruct (rlen2 R H) as (r1 & r2 & R' & ->). destruct r1 as [[] g]; reflexivity. Qed.
Lemma choose8_app Fm s cs R X : rlen 2 R = true -> lin3e1b_sim8.choose8 Fm s cs (R ++ X) = lin3e1b_sim8.choose8 Fm s cs R.
Proof. intro H. unfold lin3e1b_sim8.choose8. rewrite (avail_app R X H). reflexivity. Qed.
Lemma room_ok_app R X : rlen 2 R = true -> room_ok (R ++ X) = room_ok R.
Proof. intro H. unfold room_ok. rewrite (avail_app R X H). reflexivity. Qed.
Lemma lm_out_appR L0 n Xw T R2 Y : lm_out L0 n Xw T (R2 ++ Y) = appR (lm_out L0 n Xw T R2) Y.
Proof. rewrite lm_out_app. reflexivity. Qed.
Lemma jump9_appR v X : rlen 2 (vR v) = true -> try_jump9_v (vapp v X) = option_map (appRk X) (try_jump9_v v).
Proof.
  intro H. unfold try_jump9_v, vapp. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  rewrite (room_ok_app _ X H). destruct (room_ok (vR v)); [|reflexivity].
  destruct (vdec v) as [[Fm s]|]; [|reflexivity]. cbv zeta.
  repeat (match goal with |- context [if ?b then _ else _] =>
            lazymatch b with context [vR v] => fail | _ => destruct b; [|reflexivity] end end).
  rewrite (choose8_app _ _ _ _ X H).
  destruct (lin3e1b_sim8.choose8 _ _ _ (vR v)) as [[[k PSk] u]|]; [|reflexivity].
  destruct (k <=? s)%N; [|reflexivity].
  rewrite (rest_take_eq _ u X H). destruct (rest_take (vR v) u) as [R2|]; [|reflexivity].
  cbn [option_map appRk fst snd]. rewrite lm_out_appR. reflexivity.
Qed.
Lemma round_appR n L0 Xw T R Y : rlen 2 R = true ->
  try_round n L0 Xw T (R ++ Y) = option_map (appRk Y) (try_round n L0 Xw T R).
Proof.
  intro H. unfold try_round. destruct (roundT Xw T) as [[[Yw T'] c]|]; [|reflexivity].
  rewrite (rest_take_eq _ _ Y H). destruct (rest_take R _); [|reflexivity].
  cbn [option_map appRk fst snd]. rewrite lm_out_appR. reflexivity.
Qed.
Lemma normpush_app x L Y : L <> [] -> normpush x (L ++ Y) = normpush x L ++ Y /\ normpush x L <> [].
Proof.
  intro H. destruct x as [b n]. destruct L as [|[b' m] L']; [congruence|]. unfold normpush. cbn [app].
  destruct (n =? 0)%N; [split; [reflexivity|exact H]|].
  destruct (sym_eqb b b'); split; try reflexivity; discriminate.
Qed.
Lemma normpush_hasNZ x L : hasNZ L = true -> hasNZ (normpush x L) = true.
Proof.
  intro H. destruct x as [b n]. unfold normpush. destruct (N.eqb_spec n 0) as [Hn|Hn]; [exact H|].
  destruct L as [|[b' m] L']; [unfold hasNZ; cbn; destruct (N.eqb_spec n 0); [lia|reflexivity]|].
  destruct (sym_eqb b b'); unfold hasNZ; cbn [existsb snd];
    [destruct (N.eqb_spec (n + m) 0); [lia|reflexivity]|destruct (N.eqb_spec n 0); [lia|reflexivity]].
Qed.
Lemma napp_app A L Y : L <> [] -> napp A (L ++ Y) = napp A L ++ Y /\ napp A L <> [].
Proof.
  intro H. induction A as [|x A IH]; [split; [reflexivity|exact H]|].
  cbn [napp fold_right]. fold (napp A (L ++ Y)). fold (napp A L).
  destruct IH as [E HN]. rewrite E. exact (normpush_app x _ Y HN).
Qed.
Lemma napp_hasNZ A L : hasNZ L = true -> hasNZ (napp A L) = true.
Proof.
  intro H. induction A as [|x A IH]; [exact H|]. cbn [napp fold_right]. fold (napp A L).
  apply normpush_hasNZ, IH.
Qed.
Lemma hasNZ_ne' L : hasNZ L = true -> L <> [].
Proof. destruct L; [discriminate|congruence]. Qed.
Lemma sweep_appR n L0 Xw T R Y : hasNZ R = true ->
  lin3e1b_sim8.try_sweep n L0 Xw T (R ++ Y) = option_map (appRk Y) (lin3e1b_sim8.try_sweep n L0 Xw T R).
Proof.
  intro H. unfold lin3e1b_sim8.try_sweep. destruct Xw as [|[] [|[] W]]; try reflexivity.
  destruct (sweepE [3] W) as [K1 W1|K|]; try reflexivity.
  cbn [option_map appRk fst snd]. unfold lin3e1b_sim8.sweep_out. cbv zeta.
  destruct (napp_app (rle_cells (tc T)) R Y (hasNZ_ne' _ H)) as [E _]. rewrite E.
  rewrite (pop_app _ Y (napp_hasNZ (rle_cells (tc T)) R H)). reflexivity.
Qed.
Definition atG (v : lmv) : bool := (rlen 2 (vR v) && hasNZ (vR v))%bool.
Theorem at_lm9_appR v c c2 X : atG v = true -> at_lm9_v (vapp v X) c2 = option_map (appRk X) (at_lm9_v v c).
Proof.
  intro HG. unfold atG in HG. apply andb_prop in HG as [H1 H2].
  unfold at_lm9_v. rewrite (jump9_appR v X H1). destruct (try_jump9_v v); [reflexivity|]. cbn [option_map].
  unfold vapp at 1 2 3 4 5. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  rewrite (round_appR _ _ _ _ _ X H1). destruct (try_round _ _ _ _ _); [reflexivity|]. cbn [option_map].
  unfold vapp. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. apply sweep_appR, H2.
Qed.
Lemma step1_appR q LL s RR X : hasNZ RR = true ->
  step1 (q, LL, s, RR ++ X) = option_map (fun c => appR c X) (step1 (q, LL, s, RR)).
Proof.
  intro H. unfold step1. destruct (tm (q, s)) as [[[s' []] q']|]; cbn [option_map appR]; [| |reflexivity].
  - rewrite (pushn_app s' 1 RR X (hasNZ_ne' _ H)). reflexivity.
  - rewrite (pop_app RR X H). reflexivity.
Qed.
Lemma macro_appR q LL s RR X : hasNZ RR = true ->
  macro (q, LL, s, RR ++ X) = option_map (appRk X) (macro (q, LL, s, RR)).
Proof.
  intro H. pose proof (hasNZ_ne' _ H) as HN. unfold macro.
  assert (HS : match step1 (q, LL, s, RR ++ X) with Some c' => Some (c', 1%N) | None => None end =
               option_map (appRk X) (match step1 (q, LL, s, RR) with Some c' => Some (c', 1%N) | None => None end)).
  { rewrite (step1_appR q LL s RR X H). destruct (step1 (q, LL, s, RR)); reflexivity. }
  destruct q, s; try exact HS; destruct LL as [|[[] [|p]] L']; try exact HS; cbn [option_map appRk fst snd appR];
    rewrite (pushn_app _ _ RR X HN); reflexivity.
Qed.
Fixpoint cpStop (b1 : Sym) (n1 : N) (b2 : Sym) (n2 : N) (R : list run) : bool :=
  match R with
  | (x1, m1) :: (x2, m2) :: R' =>
    if (sym_eqb x1 b1 && N.eqb m1 n1 && sym_eqb x2 b2 && N.eqb m2 n2)%bool then cpStop b1 n1 b2 n2 R' else true
  | _ => false
  end.
Lemma count_pairs_app b1 n1 b2 n2 R X : cpStop b1 n1 b2 n2 R = true ->
  count_pairs b1 n1 b2 n2 (R ++ X) = count_pairs b1 n1 b2 n2 R.
Proof.
  revert R. fix IH 1. intros R H. destruct R as [|[x1 m1] [|[x2 m2] R']]; try discriminate.
  cbn [cpStop] in H. cbn [app count_pairs].
  destruct (sym_eqb x1 b1), (N.eqb m1 n1), (sym_eqb x2 b2), (N.eqb m2 n2); cbn [andb] in H; try reflexivity.
  rewrite (IH R' H). reflexivity.
Qed.
Lemma first_block_app s RR X : rlen 2 RR = true ->
  first_block s (RR ++ X) = match first_block s RR with Some (a, b, cc, R2) => Some (a, b, cc, R2 ++ X) | None => None end.
Proof.
  intro H. destruct (rlen2 RR H) as (r1 & [b2 n2] & R' & ->). destruct r1 as [b1 n1]. cbn [app first_block].
  destruct (sym_eqb b1 s); reflexivity.
Qed.
Lemma strip_long A : forall R X, rlen (length A) R = true -> strip A R = None -> strip A (R ++ X) = None.
Proof.
  induction A as [|[b n] A IH]; intros R X HL H; [discriminate|].
  destruct R as [|[b' n'] R]; [discriminate|]. cbn [length rlen] in HL. cbn [app strip] in *.
  destruct (sym_eqb b b' && N.eqb n n')%bool; [|reflexivity]. exact (IH R X HL H).
Qed.
Definition shiftOK (c : rcfg) : bool :=
  let '(q, LL, s, RR) := c in
  (rlen 2 RR &&
  match first_block s RR with
  | Some (a, b, cc, R2) =>
    cpStop s a b cc R2 &&
    match cells_of s a ++ cells_of b cc with
    | [] => true
    | u0 :: urest =>
      match strip (rle_cells (urest ++ wpow (cells_of s a ++ cells_of b cc) (count_pairs s a b cc R2))) RR with
      | Some R'' => hasNZ R''
      | None => rlen (length (rle_cells (urest ++ wpow (cells_of s a ++ cells_of b cc) (count_pairs s a b cc R2)))) RR
      end
    end
  | None => true
  end)%bool.
Lemma shift_appR q LL s RR X : shiftOK (q, LL, s, RR) = true ->
  lin3b2_shift.shift (q, LL, s, RR ++ X) = option_map (appRk X) (lin3b2_shift.shift (q, LL, s, RR)).
Proof.
  intro H. cbn [shiftOK] in H. apply andb_prop in H as [H2 H]. unfold lin3b2_shift.shift.
  rewrite (first_block_app s RR X H2).
  destruct (first_block s RR) as [[[[a b] cc] R2]|]; [|reflexivity].
  apply andb_prop in H as [HC H]. rewrite (count_pairs_app _ _ _ _ _ X HC).
  destruct (sym_eqb b s); [reflexivity|]. destruct (64 <? a)%N; [reflexivity|]. destruct (64 <? cc)%N; [reflexivity|].
  destruct (count_pairs s a b cc R2 <? 2)%nat; [reflexivity|]. cbv zeta.
  revert H. generalize (cells_of s a ++ cells_of b cc) as U. intros U H.
  destruct U as [|u0 urest]; [reflexivity|].
  destruct (negb (sym_eqb u0 s)); [reflexivity|].
  destruct (takeP Pwin LL) as [p L'].
  destruct (lsim kmax q p u0 urest) as [[[q' Fw] k]|]; [|reflexivity].
  destruct (q_eqb q q'); [|reflexivity].
  destruct (list_eq_dec eqb_sym (firstn Pwin Fw) p); [|reflexivity].
  destruct (strip _ RR) as [R''|] eqn:ES.
  - rewrite (strip_app _ _ _ X ES). rewrite (pop_app R'' X H). reflexivity.
  - rewrite (strip_long _ RR X H ES). reflexivity.
Qed.
Lemma strip_long_eq A : forall R X k, rlen (length A + k) R = true ->
  strip A (R ++ X) = option_map (fun R' => R' ++ X) (strip A R) /\ (forall R', strip A R = Some R' -> rlen k R' = true).
Proof.
  induction A as [|[b n] A IH]; intros R X k HL.
  - split; [reflexivity|]. intros R' E. injection E as <-. exact HL.
  - destruct R as [|[b' n'] R]; [discriminate|]. cbn [length rlen Nat.add] in HL. cbn [app strip].
    destruct (sym_eqb b b' && N.eqb n n')%bool; [|split; [reflexivity|discriminate]]. exact (IH R X k HL).
Qed.
Fixpoint stripMis (A R : list run) : bool :=
  match A, R with
  | [], _ => false
  | (b, n) :: A', (b', n') :: R' => if (sym_eqb b b' && N.eqb n n')%bool then stripMis A' R' else true
  | _ :: _, [] => false
  end.
Lemma strip_mis_app A : forall R X, stripMis A R = true -> strip A R = None /\ strip A (R ++ X) = None.
Proof.
  induction A as [|[b n] A IH]; intros R X H; [discriminate|].
  destruct R as [|[b' n'] R]; [discriminate|]. cbn [stripMis] in H. cbn [app strip].
  destruct (sym_eqb b b' && N.eqb n n')%bool; [exact (IH R X H)|split; reflexivity].
Qed.
Definition childG (v : lmv) : bool :=
  match vR v with
  | [] => false
  | _ :: R1 => match vdec v with
               | Some (FE Pb _, _) =>
                 (rlen (length (rle_cells (WOvC Pb)) + 2) R1 || stripMis (rle_cells (WOvC Pb)) R1)%bool
               | _ => true
               end
  end.
Lemma child10F_v_appR fs fu fc v c c2 X : childG v = true ->
  try_child10F_v fs fu fc (vapp v X) c2 = option_map (appRk X) (try_child10F_v fs fu fc v c).
Proof.
  intro HG. unfold childG in HG. unfold try_child10F_v, vapp. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  destruct (vR v) as [|r1 R1]; [discriminate|].
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity]. cbn [app]. destruct r1 as [[] gbc]; [|reflexivity].
  apply orb_prop in HG as [HG|HM];
    [|destruct (strip_mis_app _ _ X HM) as [M1 M2]; rewrite M1, M2; reflexivity].
  destruct (strip_long_eq (rle_cells (WOvC Pb)) R1 X 2 HG) as [E1 E2]. rewrite E1.
  destruct (strip (rle_cells (WOvC Pb)) R1) as [R''|] eqn:ES; [|reflexivity].
  specialize (E2 _ eq_refl). destruct (rlen2 _ E2) as (x1 & x2 & R3 & ->). cbn [option_map app].
  destruct x1 as [[] Gr]; [|reflexivity].
  destruct (lin3s8_bor.childRun8 _ _ _ _ _ _) as [[[[[P' s'] uf] inc] cE]|]; [|reflexivity]. cbv zeta.
  destruct (_ && _)%bool; [|reflexivity]. cbn [option_map appRk fst snd].
  change (x2 :: R3 ++ X) with ((x2 :: R3) ++ X). rewrite (pushn_app S0 _ (x2 :: R3) X) by discriminate.
  rewrite lm_out_appR. reflexivity.
Qed.
Theorem child10_local : LocalV (try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG.
Proof.
  intros v c c2 c' k X HG H. rewrite (child10F_v_appR _ _ _ v c c2 X HG), H. reflexivity.
Qed.
End lin3s14_rmac2.

Module lin3s14_rsweep.
Import lin3b2_rle lin3s11_tape lin3s11_frame lin3s12_sweep lin3s4_sweep3 lin3s14_rmac2.
Lemma swp3S_unf a g R' : swp3S ((S1, a) :: (S0, g) :: R') =
  if (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool then
    let m := N.to_nat (a / 3 - 1) in
    if N.eqb g 1 then
      match R' with
      | (S1, _) :: _ => match swp3S R' with
                        | Some (ms, g2, R2) => Some (m :: ms, g2, R2)
                        | None => Some ([m], g, R') end
      | _ => Some ([m], g, R')
      end
    else if N.ltb 1 g then Some ([m], g, R') else None
  else None.
Proof. reflexivity. Qed.
Lemma swp3S_none_app h r2 R2 X : swp3S ((S1, h) :: r2 :: R2) = None -> swp3S (((S1, h) :: r2 :: R2) ++ X) = None.
Proof.
  destruct r2 as [[] g3]; [|intros _; reflexivity]. intro E. cbn [app]. rewrite swp3S_unf in E |- *.
  destruct (_ && _)%bool; [|reflexivity]. cbv zeta in E |- *.
  destruct (N.eqb g3 1); [|destruct (N.ltb 1 g3); [discriminate|reflexivity]].
  destruct R2 as [|[[] x] R3]; [exfalso; revert E; cbv iota; congruence|exfalso; revert E; cbv iota; congruence|].
  exfalso. revert E. destruct (swp3S ((S1, x) :: R3)) as [[[? ?] ?]|]; congruence.
Qed.
Lemma swp3S_app_n n : forall R ms g R' X, (length R <= n)%nat -> swp3S R = Some (ms, g, R') -> rlen 2 R' = true ->
  swp3S (R ++ X) = Some (ms, g, R' ++ X).
Proof.
  induction n as [|n IHn]; intros R ms g R' X Hn H HL; [destruct R; [discriminate|cbn in Hn; lia]|].
  destruct R as [|[[] a] [|[[] g0] R1]]; try discriminate.
  cbn [app]. rewrite swp3S_unf in H |- *.
  destruct (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool; [|discriminate]. cbv zeta in H |- *.
  destruct (N.eqb g0 1).
  - destruct R1 as [|[[] h] R2].
    + injection H as <- <- <-. discriminate.
    + injection H as <- <- <-. reflexivity.
    + change ((S1, h) :: R2 ++ X) with (((S1, h) :: R2) ++ X).
      match type of H with context [swp3S ?t] => revert H; destruct (swp3S t) as [[[ms2 g2] R3]|] eqn:E; intro H end.
      * injection H as <- <- <-. cbn in Hn. rewrite (IHn _ ms2 g2 R3 X); [reflexivity| |exact E|exact HL]; cbn in *; lia.
      * injection H as <- <- <-. destruct R2 as [|r2 R2]; [discriminate|].
        pose proof (swp3S_none_app h r2 R2 X E) as E2.
        match goal with |- context [swp3S ?t] => replace (swp3S t) with (@None (list nat * N * list run)) by (symmetry; exact E2) end.
        reflexivity.
  - destruct (N.ltb 1 g0); [|discriminate]. injection H as <- <- <-. reflexivity.
Qed.
Lemma swp3S_app R ms g R' X : swp3S R = Some (ms, g, R') -> rlen 2 R' = true -> swp3S (R ++ X) = Some (ms, g, R' ++ X).
Proof. apply (swp3S_app_n (length R)). lia. Qed.
Definition sweepR (sc : scfg) : option (scfg * N) :=
  match sc with
  | ((B, LL, S0, RR), Z) =>
    match swp3S RR with
    | Some (ms, g, R') => if rlen 2 R' then Some (((B, pushOuts ms LL, S0, pushn S0 (g - 1) R'), Z), N.of_nat (cnt ms))
                          else None
    | None => None
    end
  | _ => None
  end.
Theorem sweepR_sound : SMSound sweepR.
Proof.
  intros [[[[q LL] s] RR] Z] [c' Z'] k. destruct q, s; try discriminate. cbn [sweepR].
  destruct (swp3S RR) as [[[ms g] R']|] eqn:E; [|discriminate].
  destruct (rlen 2 R') eqn:HL; [|discriminate]. intro H. injection H as <- <- <-.
  assert (HF : try_sweep3F (B, LL, S0, RR ++ matI Z) = Some ((B, pushOuts ms LL, S0, pushn S0 (g - 1) R' ++ matI Z), N.of_nat (cnt ms))).
  { cbn [try_sweep3F]. rewrite (swp3S_app RR ms g R' (matI Z) E HL).
    destruct (rlen2 R' HL) as (r1 & r2 & R2 & ->). rewrite (pushn_app S0 (g - 1) (r1 :: r2 :: R2) (matI Z)) by discriminate.
    reflexivity. }
  rewrite try_sweep3F_eq in HF. exact (lin3s4_sweep3.try_sweep3_sound _ _ _ HF).
Qed.
End lin3s14_rsweep.

Module lin3s14_sim.
Import lin3b2_sim lin3s10_lm lin3s11_tape lin3s14_ltape lin3s14_fdesc lin3s14_ffast.
Lemma sdenL_nil' sc : sdenL (sc, []) = sden sc.
Proof. destruct sc as [c Z]. apply sdenL_nil. Qed.
Definition fdescL (sc : scfg) : option (lscfg * N) :=
  match sc with
  | (c, []) => match mklmv c with
               | Some v => match try_fdescS v c with Some (c1, ZL1) => Some (((c1, []), ZL1), 0%N) | None => None end
               | None => None
               end
  | _ => None
  end.
Lemma fdescL_sound sc y k : fdescL sc = Some (y, k) -> LB (sdenL (sc, [])) (sdenL y) k.
Proof.
  destruct sc as [c [|z Z]]; cbn [fdescL]; [|discriminate].
  destruct (mklmv c) as [v|] eqn:Hv; [|discriminate].
  destruct (try_fdescS v c) as [[c1 ZL1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <-. rewrite sdenL_nil', sden_nil. exact (try_fdescS_sound _ _ _ _ Hv E).
Qed.
End lin3s14_sim.

Module lin3s15_child.
Import lin3b2_sim lin3s10_core lin3s10_lm lin3s8_bor lin3s14_ltape lin3s14_lmove.
Local Open Scope N_scope.
Definition gC (j : nat) : N := N.shiftl 1 (N.of_nat (2 * j + 3)) - 2.
Lemma gapsC_S j : lin3s8_bor.gapsC (S j) = gC (S j) :: lin3s8_bor.gapsC j.
Proof.
  rewrite !lin3s8_bor.gapsC_eq. unfold lin3d31_child.gapsN.
  rewrite seq_S, rev_app_distr. cbn [rev app map]. unfold gC.
  rewrite lin3s9_fresh.shiftl_LpN. replace (1 + j)%nat with (S j) by lia. f_equal. lia.
Qed.
Local Close Scope N_scope.
Lemma lm_out_appL L0 n Xw T R2 Y : lm_out (L0 ++ Y) n Xw T R2 = appL (lm_out L0 n Xw T R2) Y.
Proof. reflexivity. Qed.
Theorem child10_appL fs fu fc v c c2 X :
  try_child10F_v fs fu fc (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (try_child10F_v fs fu fc v c).
Proof.
  unfold try_child10F_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _ && _ && _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] gbc] R1]; try reflexivity.
  destruct (strip (rle_cells (WOvC Pb)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  destruct (lin3s8_bor.childRun8 fs fu fc (Pb - 1) rho gbc) as [[[[[P' s'] uf] inc] cE]|]; [|reflexivity]. cbv zeta.
  destruct (_ && _)%bool; reflexivity.
Qed.
End lin3s15_child.

Module lin3s15_lift.
Import Individual62 ES_v3 lin3b2_rle lin3b2_sim lin3b2_shift lin3s4_sim lin3s10_lm lin3s11_tape lin3s11_frame lin3s13_fdacc lin3s14_ltape lin3s14_fdesc
 lin3s14_ffast lin3s14_lmove lin3s14_fb lin3s14_rfdesc lin3s14_rmac2 List Arith Lia NArith Bool ListNotations.
Definition LocalLV (g : lmv -> rcfg -> option (rcfg * N)) : Prop :=
  forall v c c2 X, g (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (g v c).
Definition liftLR (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvS c with
      | Some v => if guard v then match g v c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end else None
      | None => None
      end
    else None
  end.
Theorem liftLR_sound g guard (m : mac) : MSound m -> (forall c v, mklmv c = Some v -> g v c = m c) ->
  LocalV g guard -> LocalLV g -> LSound (liftLR g guard).
Proof.
  intros Hm Heq HR HL [[c Z] ZL] [[c' Z'] ZL'] k. destruct c as [[[q LL] s] RR]. cbn [liftLR].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmvS (q, LL, s, RR)) as [v|] eqn:E; [|discriminate].
  destruct (guard v) eqn:Eg; [|discriminate].
  destruct (g v (q, LL, s, RR)) as [[c1 k1]|] eqn:Ev; [|discriminate].
  intro H. injection H as <- <- <- <-.
  destruct (mklmvS_spec _ _ E) as [_ HX].
  pose proof (HR v _ (appR (q, LL, s, RR) (matI Z)) c1 k1 (matI Z) Eg Ev) as E1.
  pose proof (HL (vapp v (matI Z)) (appR (q, LL, s, RR) (matI Z)) (appL (appR (q, LL, s, RR) (matI Z)) (matL ZL))
                 (matL ZL)) as E2.
  rewrite E1 in E2. cbn [option_map appLk fst snd] in E2.
  pose proof (mklmv_appL q LL s (RR ++ matI Z) (vapp v (matI Z)) (matL ZL) (HX (matI Z)) H2) as E3.
  rewrite (Heq (appL (appR (q, LL, s, RR) (matI Z)) (matL ZL)) _ E3) in E2.
  pose proof (Hm _ _ _ E2) as R.
  cbn [sdenL]. unfold sden. rewrite <- !appL_appR. exact R.
Qed.
Definition m9LR : lsmac := liftLR at_lm9_v atG.
Theorem m9LR_sound : LSound m9LR.
Proof.
  apply (liftLR_sound _ _ lin3e1b_sim9.at_lm9).
  - exact lin3e1b_sim9.at_lm9_sound.
  - intros c v H. exact (at_lm9_v_eq c v H).
  - intros v c c2 c' k X Hg H. rewrite (at_lm9_appR v c c2 X Hg), H. reflexivity.
  - intros v c c2 X. apply at_lm9_appL.
Qed.
Definition fb2 (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  if (hasNZ LL && rlen 2 RR && hasNZ RR)%bool then
    if is_wc c then macro c else
    match (if (hasNZ (snd (takeP Pwin LL)) && shiftOK c)%bool then shift c else None) with
    | Some r => Some r
    | None => macro c
    end
  else None.
Theorem fb2_sound c c' k X Y : fb2 c = Some (c', k) ->
  LB (denote (appR (appL c X) Y)) (denote (appR (appL c' X) Y)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold fb2.
  destruct (hasNZ LL && rlen 2 RR && hasNZ RR)%bool eqn:HG; [|discriminate].
  apply andb_prop in HG as [HG HNR]. apply andb_prop in HG as [HNL _].
  assert (HM : macro (q, LL, s, RR) = Some (c', k) ->
               LB (denote (appR (appL (q, LL, s, RR) X) Y)) (denote (appR (appL c' X) Y)) k).
  { intro E. exists (N.to_nat k). split; [lia|]. apply macro_sound. cbn [appL appR].
    rewrite (macro_appR q (LL ++ X) s RR Y HNR), (macro_appL _ _ _ _ X _ _ HNL E). reflexivity. }
  destruct (is_wc (q, LL, s, RR)); [exact HM|].
  destruct (hasNZ (snd (takeP Pwin LL)) && shiftOK (q, LL, s, RR))%bool eqn:HT; [|exact HM].
  apply andb_prop in HT as [HT HS].
  destruct (shift (q, LL, s, RR)) as [[c1 k1]|] eqn:ES; [|exact HM].
  intro H. injection H as <- <-. exists (N.to_nat k1). split; [lia|]. apply shift_sound. cbn [appL appR].
  assert (HS2 : shiftOK (q, LL ++ X, s, RR) = true) by exact HS.
  rewrite (shift_appR q (LL ++ X) s RR Y HS2), (shift_appL _ _ _ _ X _ _ HT ES). reflexivity.
Qed.
Definition fbLR : lsmac := fun x => match x with
  | ((c, Z), ZL) => match fb2 c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end
  end.
Theorem fbLR_sound : LSound fbLR.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. cbn [fbLR]. destruct (fb2 c) as [[c1 k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <- <-. cbn [sdenL]. unfold sden.
  exact (fb2_sound _ _ _ _ _ E).
Qed.
Lemma matL_app ZL1 : forall ZL2, matL (ZL1 ++ ZL2) = matL ZL1 ++ matL ZL2.
Proof.
  induction ZL1 as [|[l|a m] ZL1 IH]; intro ZL2; [reflexivity| |]; cbn [app matL]; rewrite IH, app_assoc; reflexivity.
Qed.
Lemma fdesc12_appL v c c2 X :
  try_fdesc12_vA (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (try_fdesc12_vA v c).
Proof.
  unfold try_fdesc12_vA, fdesc_out12_vA, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  destruct (_ || _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] G] Rt].
  - destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try reflexivity.
    destruct (_ && _ && _)%bool; [|reflexivity].
    destruct (fdescA _ _ _ _ _ _ _ _) as [[[[q' s'] n'] A'] acc'].
    destruct (Nat.ltb q' q); [|reflexivity]. cbn [option_map appLk fst snd].
    rewrite app_assoc. reflexivity.
  - destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try reflexivity.
    destruct (_ && _ && _)%bool; [|reflexivity].
    destruct (fdescA _ _ _ _ _ _ _ _) as [[[[q' s'] n'] A'] acc'].
    destruct (Nat.ltb q' q); [|reflexivity]. cbn [option_map appLk fst snd].
    rewrite app_assoc. reflexivity.
  - reflexivity.
Qed.
Definition fdescLR (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvS c with
      | Some v => if len3 v then match try_fdescS v c with Some (c1, ZL1) => Some (((c1, Z), ZL1 ++ ZL), 0%N) | None => None end
                  else None
      | None => None
      end
    else None
  end.
Theorem fdescLR_sound : LSound fdescLR.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct c as [[[q LL] s] RR]. cbn [fdescLR].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmvS (q, LL, s, RR)) as [v|] eqn:Ev; [|discriminate]. destruct (len3 v) eqn:Hg; [|discriminate].
  destruct (try_fdescS v (q, LL, s, RR)) as [[c1 ZL1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <-.
  destruct (mklmvS_spec _ _ Ev) as [_ HX].
  set (Y := matI Z). set (X := matL ZL).
  pose proof (fdescF_rlocal v _ (appR (q, LL, s, RR) Y) c1 ZL1 Y Hg E) as E2.
  apply try_fdescS_spec in E2.
  pose proof (fdesc12_appL (vapp v Y) (appR (q, LL, s, RR) Y) (appL (appR (q, LL, s, RR) Y) X) X) as E3.
  rewrite E2 in E3. cbn [option_map appLk fst snd] in E3.
  pose proof (mklmv_appL q LL s (RR ++ Y) (vapp v Y) X (HX Y) H2) as E4.
  rewrite (try_fdesc12_vA_ok (appL (appR (q, LL, s, RR) Y) X) _ E4) in E3.
  pose proof (lin3s3_fdesc.try_fdesc_sound _ _ _ E3) as R.
  cbn [sdenL]. unfold sden. fold Y. rewrite matL_app. fold X. rewrite <- appL_app, <- !appL_appR.
  exact R.
Qed.
End lin3s15_lift.

Module lin3s16_abs.
Import lin3r_rules lin3t_round lin3b2_rle lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove.
Definition shortR (c : rcfg) : bool := let '(_, _, _, RR) := c in negb (len2 RR).
Definition peelL (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    if shortR c then match unfold1 Z with Some (rs, Z') => Some (((appR c rs, Z'), ZL), 0%N) | None => None end
    else None
  end.
Theorem peelL_sound : LSound peelL.
Proof.
  intros [[c Z] ZL] y k. cbn [peelL].
  destruct (shortR c); [|discriminate].
  destruct (unfold1 Z) as [[rs Z']|] eqn:E; [|discriminate].
  intro H. injection H as <- <-. apply LB_same.
  destruct c as [[[q LL] s] RR]. cbn [sdenL appL appR].
  rewrite (sden_unfold _ Z rs Z' E). reflexivity.
Qed.
End lin3s16_abs.

Module lin3s18_vdesc.
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s3_ret lin3s10_lm lin3s11_tape lin3s14_ltape lin3s15_child.
Definition vdescSP (vmin : nat) (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), []) =>
    match mklmv c with
    | Some v =>
      match vR v, vdec v with
      | [], Some (FVO P1, s0) =>
        if ((vmin <=? P1)%nat && (2 <=? P1)%nat && (s0 <=? lin3e0_fastphi.maxSNW (FVO P1))%N &&
            list_nat_eqb (vDg v) (fst (phiv (vphi v) (FVO P1) s0)) &&
            tail_eqb (vT v) (snd (phiv (vphi v) (FVO P1) s0)))%bool then
          Some (((lm_out [] 2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], []),
                 [LTok (S lin3s3_vdesc.vfin) (P1 - 2); LRuns (stackN [2%N; (6 + 3 * s0 + vn v)%N] ++ vL0 v)]), (s0 + 1)%N)
        else None
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem vdescSP_sound vmin x y k : vdescSP vmin x = Some (y, k) -> LB (sdenL x) (sdenL y) k.
Proof.
  unfold vdescSP. destruct x as [[c Z] ZL]. destruct Z; [|discriminate]. destruct ZL; [|discriminate].
  destruct (mklmv c) as [v|] eqn:Ev; [|discriminate].
  destruct (vR v) eqn:ER; [|discriminate].
  destruct (vdec v) as [[[P T'|P T'|P|P1] s0]|] eqn:ED; try discriminate.
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:Eb; [|discriminate] end.
  intro H. injection H as <- <-.
  assert (ET : try_vdesc_v v c = Some (lm_out (stackN (lin3s3_vdesc.vKN lin3s3_vdesc.vfin (P1 - 2) ++ [2%N; (6 + 3 * s0 + vn v)%N]) ++ vL0 v)
                             2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], (s0 + 1)%N)).
  { unfold try_vdesc_v. rewrite ER, ED.
    apply andb_prop in Eb as [Eb E4]. apply andb_prop in Eb as [Eb E3]. apply andb_prop in Eb as [Eb E2].
    apply andb_prop in Eb as [_ E1]. rewrite E1, E2, E3, E4. reflexivity. }
  rewrite (try_vdesc_v_eq c v Ev) in ET.
  pose proof (lin3s3_vdesc.try_vdesc_sound _ _ _ ET) as Run.
  rewrite sdenL_nil, sden_nil.
  assert (E : sdenL (((lm_out [] 2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], []),
                      [LTok (S lin3s3_vdesc.vfin) (P1 - 2); LRuns (stackN [2%N; (6 + 3 * s0 + vn v)%N] ++ vL0 v)])) =
              denote (lm_out (stackN (lin3s3_vdesc.vKN lin3s3_vdesc.vfin (P1 - 2) ++ [2%N; (6 + 3 * s0 + vn v)%N]) ++ vL0 v)
                             2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [])).
  { cbn [sdenL matL]. rewrite app_nil_r, <- lm_out_appL, sden_nil. cbn [app].
    unfold lin3s3_vdesc.vKN. rewrite stackN_app, <- app_assoc. reflexivity. }
  refine (eq_rect _ (fun z => LB (denote c) z _) Run _ (eq_sym E)).
Qed.
End lin3s18_vdesc.

Module lin3s19_end.
Import lin3r_rules lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_rmac2.
Fixpoint splitRuns (Z : list titem) : list run * list titem :=
  match Z with
  | TRun r :: Z' => let '(W, Z2) := splitRuns Z' in (r :: W, Z2)
  | _ => ([], Z)
  end.
Lemma splitRuns_spec Z : matI Z = fst (splitRuns Z) ++ matI (snd (splitRuns Z)).
Proof.
  induction Z as [|[r|p0 M] Z IH]; [reflexivity| |reflexivity].
  cbn [splitRuns]. destruct (splitRuns Z) as [W Z2]. cbn [fst snd] in *. cbn [matI app]. rewrite IH. reflexivity.
Qed.
Definition unfoldB (Z : list titem) : option (list run * list titem) :=
  match Z with
  | TRun _ :: _ => Some (splitRuns Z)
  | _ => unfold1 Z
  end.
Lemma unfoldB_spec Z rs Z' : unfoldB Z = Some (rs, Z') -> matI Z = rs ++ matI Z'.
Proof.
  destruct Z as [|[r|p0 M] Z0].
  - cbn. discriminate.
  - unfold unfoldB. cbv beta iota. pose proof (splitRuns_spec (TRun r :: Z0)) as E. revert E.
    destruct (splitRuns (TRun r :: Z0)) as [W Z2]. cbn [fst snd]. intros E H. injection H as <- <-. exact E.
  - exact (unfold1_spec _ rs Z').
Qed.
Definition needPeel (c : rcfg) : bool :=
  match c with
  | (C, _, S1, RR) => match parse7R RR with Some (_, _, rest) => negb (rlen 2 rest) | None => false end
  | _ => false
  end.
Definition peelV (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    if (needPeel c || lin3s16_abs.shortR c)%bool then
      match unfoldB Z with Some (rs, Z') => Some (((appR c rs, Z'), ZL), 0%N) | None => None end
    else None
  end.
Theorem peelV_sound : LSound peelV.
Proof.
  intros [[c Z] ZL] y k. cbn [peelV].
  destruct (needPeel c || lin3s16_abs.shortR c)%bool; [|discriminate].
  destruct (unfoldB Z) as [[rs Z']|] eqn:E; [|discriminate].
  intro H. injection H as <- <-.
  assert (EQ : sdenL (((appR c rs, Z'), ZL)) = sdenL ((c, Z), ZL)).
  { destruct c as [[[q LL] s] RR]. cbn [appR]. rewrite !sdenL_eq. rewrite (unfoldB_spec _ _ _ E), !den_app. reflexivity. }
  rewrite EQ. exists O. split; [lia|apply multistep_0].
Qed.
Definition peelSw (x : lscfg) : option (lscfg * N) :=
  match x with
  | (((B, LL, S0, RR), Z), ZL) =>
    match lin3s12_sweep.swp3S RR with
    | Some (_, _, R') =>
      if rlen 2 R' then None else
      match unfoldB Z with Some (rs, Z') => Some ((((B, LL, S0, RR ++ rs), Z'), ZL), 0%N) | None => None end
    | None => None
    end
  | _ => None
  end.
Theorem peelSw_sound : LSound peelSw.
Proof.
  intros [[c Z] ZL] y k. unfold peelSw.
  destruct c as [[[q LL] s] RR]. destruct q, s; try discriminate.
  destruct (lin3s12_sweep.swp3S RR) as [[[ms g] R']|]; [|discriminate].
  destruct (rlen 2 R'); [discriminate|].
  destruct (unfoldB Z) as [[rs Z']|] eqn:E; [|discriminate].
  intro H. injection H as <- <-.
  assert (EQ : sdenL ((((B, LL, S0, RR ++ rs), Z'), ZL)) = sdenL ((((B, LL, S0, RR), Z), ZL))).
  { rewrite !sdenL_eq. rewrite (unfoldB_spec _ _ _ E), !den_app. reflexivity. }
  rewrite EQ. exists O. split; [lia|apply multistep_0].
Qed.
End lin3s19_end.

Module lin3s20_junc.
Import lin3b2_rle lin3b2_sim lin3s10_lm lin3s11_tape lin3s14_ltape lin3t_round lin3k_phi.
Fixpoint allb1 (n : nat) (l : list nat) : bool :=
  match n, l with
  | S n', x :: l' => if (x <=? 1)%nat then allb1 n' l' else false
  | _, _ => true
  end.
Lemma allb1_eq n : forall l, allb1 n l = forallb (fun x => (x <=? 1)%nat) (firstn n l).
Proof.
  induction n as [|n IH]; intro l; [reflexivity|]. destruct l as [|x l]; [reflexivity|].
  cbn [allb1 firstn forallb]. rewrite IH. destruct (x <=? 1)%nat; reflexivity.
Qed.
Fixpoint jtry2 (cnt : nat) (Ds : list nat) (L : nat) (T : tailT) (W : list Sym) (Te : tailT)
  : option (list nat * list nat * (nat * list nat * tailT * nat * N)) :=
  match cnt with
  | O => None
  | S c =>
    let a := (length Ds - L)%nat in
    if allb1 a Ds then
      match lin3r3_junc.jres (skipn a Ds) T W Te with
      | Some x => Some (firstn a Ds, skipn a Ds, x)
      | None => if (L <? length Ds)%nat then jtry2 c Ds (L + 2) T W Te else None
      end
    else if (L <? length Ds)%nat then jtry2 c Ds (L + 2) T W Te else None
  end.
Lemma jtry2_eq cnt : forall Ds L T W Te, jtry2 cnt Ds L T W Te = lin3r3_macro.jtry cnt Ds L T W Te.
Proof.
  induction cnt as [|c IH]; intros Ds L T W Te; [reflexivity|].
  cbn [jtry2 lin3r3_macro.jtry]. cbv zeta. rewrite IH, allb1_eq.
  destruct (forallb _ _); [|reflexivity].
  destruct (lin3r3_junc.jres _ _ _ _); reflexivity.
Qed.
Definition try_junc_v2 (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vDg v with
  | 2 :: Ds =>
    match lin3r3_macro.findW (lin3r3_macro.jtab (vT v)) (vR v) with
    | Some (W, Te, R'') =>
      match jtry2 lin3r3_macro.JTRIES Ds 7 (vT v) (lin3r3_macro.rcells W) Te with
      | Some (U, _, (K, Ld', T', z, k)) =>
        match rest_take R'' (N.of_nat (K * lin3r3_junc.ZR)) with
        | Some R3 => Some (lm_out (vL0 v) (vn v + N.of_nat (3 * K)) (enc (2 :: U ++ Ld')) T' (pushn S0 (N.of_nat z) R3), k)
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end%nat.
Lemma try_junc_v2_eq v c : try_junc_v2 v c = try_junc_v v c.
Proof.
  unfold try_junc_v2, try_junc_v. destruct (vDg v) as [|[|[|[|d]]] Ds]; try reflexivity.
  destruct (lin3r3_macro.findW _ _) as [[[W Te] R'']|]; try reflexivity. rewrite jtry2_eq. reflexivity.
Qed.
Definition smallRuns (Z : list titem) : bool :=
  (match skipn 64 Z with [] => true | _ => false end) &&
  forallb (fun t => match t with TRun _ => true | TReg _ _ => false end) Z.
End lin3s20_junc.

Module lin3s21_fold.
(* In binary the gap 6 * LpN q is 2q+2 ones followed by a zero.
   Count pairs of ones from the low end, stopping at the first wrong bit. *)
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s19_end.
Fixpoint ones2 (p : positive) (q : nat) : option nat :=
  match p with
  | xI xH => Some q
  | xI (xI p') => ones2 p' (S q)
  | _ => None
  end.
Definition isLp (g : N) : option nat := match g with Npos (xO p) => ones2 p 0 | _ => None end.
Lemma ones2_spec : forall p q r, ones2 p q = Some r -> (q <= r)%nat /\ (Npos p + 1 = 4 ^ N.of_nat (S (r - q)))%N.
Proof.
  fix IH 1. intros [[p|p|]|p|] q r H; cbn [ones2] in H; try discriminate H.
  - destruct (IH p (S q) r H) as [L E]. split; [lia|].
    replace (S (r - q)) with (S (S (r - S q))) by lia. rewrite Nat2N.inj_succ, N.pow_succ_r', <- E. lia.
  - injection H as ->. split; [lia|]. rewrite Nat.sub_diag. reflexivity.
Qed.
Lemma isLp_spec g q : isLp g = Some q -> g = (6 * LpN q)%N.
Proof.
  destruct g as [|[p|p|]]; intro E; try discriminate E.
  cbn [isLp] in E. apply ones2_spec in E. destruct E as [_ E]. rewrite Nat.sub_0_r in E.
  rewrite <- lin3e0_fastphi.LpN_q in E. lia.
Qed.
Definition expT (p M : nat) (Z : list titem) : list titem := map TRun (regRuns p M) ++ Z.
Lemma expT_mat p M Z : matI (expT p M Z) = regRuns p M ++ matI Z.
Proof. unfold expT. apply matI_TRun. Qed.
Definition finT (thr : nat) (Z : list titem) : list titem :=
  match Z with
  | TReg p M :: Z' => if Nat.ltb M thr then expT p M Z' else Z
  | _ => Z
  end.
Lemma finT_mat thr Z : matI (finT thr Z) = matI Z.
Proof.
  destruct Z as [|[r|p M] Z]; try reflexivity. cbn [finT]. destruct (Nat.ltb M thr); [|reflexivity].
  rewrite expT_mat. reflexivity.
Qed.
Definition consM (thr : nat) (g : N) (Z : list titem) : list titem :=
  match isLp g with
  | Some q =>
    match Z with
    | TReg p M :: Z' => if Nat.eqb q (S p) then TReg q (S M) :: Z' else TReg q 1 :: finT thr Z
    | _ => TReg q 1 :: Z
    end
  | None => TRun (S0, g) :: TRun (S1, 6%N) :: finT thr Z
  end.
Lemma consM_mat thr g Z : matI (consM thr g Z) = (S0, g) :: (S1, 6%N) :: matI Z.
Proof.
  unfold consM. destruct (isLp g) as [q|] eqn:E.
  - apply isLp_spec in E. subst g.
    assert (H1 : forall Y, matI (TReg q 1 :: Y) = (S0, (6 * LpN q)%N) :: (S1, 6%N) :: matI Y) by reflexivity.
    destruct Z as [|[r|p M] Z]; [apply H1|apply H1|].
    destruct (Nat.eqb q (S p)) eqn:Eq.
    + apply Nat.eqb_eq in Eq. subst q. reflexivity.
    + rewrite H1, finT_mat. reflexivity.
  - cbn [matI]. rewrite finT_mat. reflexivity.
Qed.
Fixpoint foldR (thr : nat) (X : list run) (Z : list titem) {struct X} : list titem :=
  match X with
  | [] => Z
  | r :: X1 =>
    match r, X1 with
    | (S0, g), (S1, m) :: X2 =>
      if (m =? 6)%N then consM thr g (foldR thr X2 Z) else TRun r :: finT thr (foldR thr X1 Z)
    | _, _ => TRun r :: finT thr (foldR thr X1 Z)
    end
  end.
Theorem foldR_mat thr X Z : matI (foldR thr X Z) = X ++ matI Z.
Proof.
  assert (H : forall n X, (length X <= n)%nat -> matI (foldR thr X Z) = X ++ matI Z).
  { induction n as [|n IH]; intros X0 HL.
    - destruct X0; [reflexivity|cbn in HL; lia].
    - destruct X0 as [|r X1]; [reflexivity|]. cbn [length] in HL.
      assert (D : matI (TRun r :: finT thr (foldR thr X1 Z)) = (r :: X1) ++ matI Z).
      { cbn [matI app]. rewrite finT_mat, IH by lia. reflexivity. }
      destruct r as [[|] g]; cbn [foldR]; [|exact D].
      destruct X1 as [|[[|] m] X2]; try exact D.
      destruct (m =? 6)%N eqn:Em; [|exact D].
      apply N.eqb_eq in Em. subst m. rewrite consM_mat, IH by (cbn [length] in HL; lia). reflexivity. }
  exact (H (length X) X (le_n _)).
Qed.
(* Only try a fold after seeing enough separators. The fold itself
   checks the gap before each separator and the order of the gaps. *)
Fixpoint separators (thr k : nat) (X : list run) : bool :=
  match X with
  | [] => false
  | (S1, 6%N) :: t => match k with O => true | S n => separators thr n t end
  | (S1, _) :: t => separators thr thr t
  | _ :: t => separators thr k t
  end.
(* Pack the regular trains directly. The expansion of the folded tape
   is the original tape, including where a train meets an earlier fold. *)
Definition foldC (thr : nat) (sc : scfg) : scfg :=
  let '((q, LL, s, RR), Z) := sc in
  if separators (Nat.pred thr) (Nat.pred thr) RR then
    let '(R', Z') := splitRuns (finT thr (foldR thr RR Z)) in ((q, LL, s, R'), Z')
  else sc.
Definition foldL (thr : nat) (x : lscfg) : lscfg := let '(sc, ZL) := x in (foldC thr sc, ZL).
Theorem foldL_den thr x : sdenL (foldL thr x) = sdenL x.
Proof.
  destruct x as [[[[[q LL] s] RR] Z] ZL]. unfold foldL, foldC. destruct (separators _ _ RR); [|reflexivity].
  pose proof (splitRuns_spec (finT thr (foldR thr RR Z))) as E.
  destruct (splitRuns (finT thr (foldR thr RR Z))) as [R' Z']. cbn [fst snd] in E.
  rewrite finT_mat, foldR_mat in E.
  rewrite !sdenL_eq. rewrite <- !den_app, E. reflexivity.
Qed.
Definition naRun : nat := 24.
Definition naReg : nat := 4.
Fixpoint lenUpTo (k : nat) (X : list run) : nat :=
  match k, X with
  | S k', _ :: X' => S (lenUpTo k' X')
  | _, _ => O
  end.
Fixpoint peelRuns (fuel have : nat) (Z : list titem) : list run * list titem :=
  match fuel with
  | O => ([], Z)
  | S f =>
    match Z with
    | TRun _ :: _ =>
      if Nat.ltb have naRun then
        let '(W, Z2) := splitRuns Z in
        let '(rs2, Z3) := peelRuns f (have + lenUpTo naRun W) Z2 in (W ++ rs2, Z3)
      else ([], Z)
    | TReg _ _ :: _ =>
      if Nat.ltb have naReg then
        match unfold1 Z with
        | Some (rs, Z') => let '(rs2, Z3) := peelRuns f (have + length rs) Z' in (rs ++ rs2, Z3)
        | None => ([], Z)
        end
      else ([], Z)
    | [] => ([], Z)
    end
  end.
Lemma peelRuns_spec fuel : forall have Z, matI Z = fst (peelRuns fuel have Z) ++ matI (snd (peelRuns fuel have Z)).
Proof.
  induction fuel as [|f IH]; intros have Z; [reflexivity|].
  cbn [peelRuns]. destruct Z as [|[r|p M] Z0]; [reflexivity| |].
  - destruct (Nat.ltb have naRun); [|reflexivity].
    pose proof (splitRuns_spec (TRun r :: Z0)) as E. destruct (splitRuns (TRun r :: Z0)) as [W Z2]. cbn [fst snd] in E.
    specialize (IH (have + lenUpTo naRun W)%nat Z2). destruct (peelRuns f (have + lenUpTo naRun W) Z2) as [rs2 Z3].
    cbn [fst snd] in *. rewrite E, IH, app_assoc. reflexivity.
  - destruct (Nat.ltb have naReg); [|reflexivity].
    destruct (unfold1 (TReg p M :: Z0)) as [[rs Z']|] eqn:E; [|reflexivity].
    apply unfold1_spec in E. specialize (IH (have + length rs)%nat Z'). destruct (peelRuns f (have + length rs) Z') as [rs2 Z3].
    cbn [fst snd] in *. rewrite E, IH, app_assoc. reflexivity.
Qed.
Definition peelA (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    match Z with
    | [] => None
    | _ :: _ =>
      match c with
      | (C, _, S1, RR) =>
        match parse7R RR with
        | Some (_, _, rest) =>
          let have := lenUpTo naRun rest in
          if Nat.ltb have naRun then
            match peelRuns naRun have Z with
            | ([], _) => None
            | (rs, Z') => Some (((appR c rs, Z'), ZL), 0%N)
            end
          else None
        | None => None
        end
      | _ => None
      end
    end
  end.
Lemma peelA_den x y k : peelA x = Some (y, k) -> sdenL y = sdenL x /\ k = 0%N.
Proof.
  destruct x as [[c Z] ZL]. unfold peelA. destruct Z as [|z0 Z0]; [discriminate|].
  destruct c as [[[q LL] s] RR]. destruct q, s; try discriminate.
  destruct (parse7R RR) as [[[a b] rest]|]; [|discriminate].
  destruct (Nat.ltb (lenUpTo naRun rest) naRun); [|discriminate].
  pose proof (peelRuns_spec naRun (lenUpTo naRun rest) (z0 :: Z0)) as E.
  destruct (peelRuns naRun (lenUpTo naRun rest) (z0 :: Z0)) as [rs Z']. cbn [fst snd] in E.
  destruct rs as [|r rs]; [discriminate|].
  intro H. injection H as <- <-. split; [|reflexivity]. cbn [appR].
  rewrite !sdenL_eq. rewrite E, !den_app. reflexivity.
Qed.
Theorem peelA_sound : LSound peelA.
Proof. intros x y k H. destruct (peelA_den _ _ _ H) as [D ->]. apply LB_same. exact D. Qed.
Definition foldMin : nat := 1024.
End lin3s21_fold.

Module lin3e47_frame.
Import lin3s14_fdesc lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s19_end lin3s20_junc lin3s21_fold lin3s10_lm
 lin3s14_rmac2 lin3s14_rsweep lin3s14_rfdesc lin3s14_fb lin3s14_sim lin3s18_vdesc lin3b2_fast lin3s13_fdacc lin3s14_ffast.
Definition orF (m1 m2 : lsmac) : lsmac := fun x => match m1 x with Some r => Some r | None => m2 x end.
Lemma orF_sound m1 m2 : LSound m1 -> LSound m2 -> LSound (orF m1 m2).
Proof. intros H1 H2 x y k. unfold orF. destruct (m1 x) as [[y1 k1]|] eqn:E; [intro H; injection H as <- <-; exact (H1 _ _ _ E)|apply H2]. Qed.
Definition fo (m : lsmac) : lsmac := fun x => match m x with Some (y, k) => Some (foldL foldMin y, k) | None => None end.
Lemma fo_sound m : LSound m -> LSound (fo m).
Proof. intros H x y k. unfold fo. destruct (m x) as [[y1 k1]|] eqn:E; [|discriminate]. intro H1. injection H1 as <- <-. rewrite foldL_den. exact (H _ _ _ E). Qed.
Ltac dm := repeat match goal with |- context [match ?x with _ => _ end] => destruct x end.
Lemma mklmvS_appL' q LL s RR v X : mklmvS (q, LL, s, RR) = Some v -> len2 LL = true ->
  mklmvS (appL (q, LL, s, RR) X) = Some (setL0 v (vL0 v ++ X)).
Proof.
  intros H HL. apply len2_spec in HL. cbn [appL]. destruct q, s; cbn [mklmvS] in *; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E; [|discriminate]. rewrite (left_split_app _ _ _ X E HL).
  destruct (parse7R RR) as [[[Dg T] [|r1 [|r2 R2]]]|]; try discriminate.
  destruct (strip _ RR) as [R'|]; [|discriminate]. injection H as <-. reflexivity.
Qed.
Lemma sweep_left c c' k X : lin3s12_sweep.try_sweep3F c = Some (c', k) -> LB (denote (appL c X)) (denote (appL c' X)) k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; try discriminate. cbn [lin3s12_sweep.try_sweep3F].
  destruct (lin3s12_sweep.swp3S RR) as [[[ms g] R']|] eqn:E; [|discriminate]. intro H. injection H as <- <-.
  assert (H : lin3s12_sweep.try_sweep3F (B, LL ++ X, S0, RR) =
              Some ((B, lin3s4_sweep3.pushOuts ms (LL ++ X), S0, pushn S0 (g - 1) R'), N.of_nat (lin3s4_sweep3.cnt ms)))
    by (cbn [lin3s12_sweep.try_sweep3F]; rewrite E; reflexivity).
  pose proof (lin3e4_loc.try_sweep3F_sound _ _ _ H) as R. cbn [appL].
  eapply LB_eq; [reflexivity| |exact R].
  rewrite !denote_eq, den_app, !lin3s4_sweep3.pushOuts_den, den_app. reflexivity.
Qed.
Definition sweepT (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) => match lin3s12_sweep.try_sweep3F c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
  | _ => None
  end.
Lemma sweepT_sound : LSound sweepT.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z as [|z Z]; [|discriminate]. cbn [sweepT].
  destruct (lin3s12_sweep.try_sweep3F c) as [[c1 k1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <-.
  cbn [sdenL]. rewrite !sden_nil. exact (sweep_left _ _ _ _ E).
Qed.
Definition vdescT (vmin : nat) (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
    match mklmv c with
    | Some v =>
      match vR v, vdec v with
      | [], Some (FVO P1, s0) =>
        if ((vmin <=? P1)%nat && (2 <=? P1)%nat && (s0 <=? lin3e0_fastphi.maxSNW (FVO P1))%N &&
            list_nat_eqb (vDg v) (fst (phiv (vphi v) (FVO P1) s0)) &&
            tail_eqb (vT v) (snd (phiv (vphi v) (FVO P1) s0)))%bool then
          Some (((lm_out [] 2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], []),
                 LTok (S lin3s3_vdesc.vfin) (P1 - 2) :: LRuns (lin3s3_ret.stackN [2%N; (6 + 3 * s0 + vn v)%N] ++ vL0 v) :: ZL), (s0 + 1)%N)
        else None
      | _, _ => None
      end
    | None => None
    end
    else None
  | _ => None
  end.
Lemma vdescT_sound vmin : LSound (vdescT vmin).
Proof.
  intros [[c Z] ZL] y k. destruct Z as [|z Z]; [|discriminate]. destruct c as [[[q LL] s] RR]. cbn [vdescT].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmv (q, LL, s, RR)) as [v|] eqn:Ev; [|discriminate].
  destruct (vR v) eqn:ER; [|discriminate].
  destruct (vdec v) as [[[P T'|P T'|P|P1] s0]|] eqn:ED; try discriminate.
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:Eb; [|discriminate] end.
  intro H. injection H as <- <-.
  pose proof (mklmv_appL _ _ _ _ _ (matL ZL) Ev H2) as Ev2.
  assert (E : vdescSP vmin ((appL (q, LL, s, RR) (matL ZL), []), []) =
              Some (((lm_out [] 2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], []),
                     [LTok (S lin3s3_vdesc.vfin) (P1 - 2); LRuns (lin3s3_ret.stackN [2%N; (6 + 3 * s0 + vn v)%N] ++ vL0 v ++ matL ZL)]), (s0 + 1)%N)).
  { unfold vdescSP. rewrite Ev2. unfold setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. rewrite ER, ED, Eb. reflexivity. }
  pose proof (vdescSP_sound _ _ _ _ E) as R.
  eapply LB_eq; [| |exact R].
  - cbn [sdenL matL appL]. rewrite ?app_nil_r. reflexivity.
  - cbn [sdenL matL]. rewrite ?app_nil_r, <- ?app_assoc. reflexivity.
Qed.
Definition peelT : lsmac := orF lin3s21_fold.peelA (fo (orF peelV (orF peelSw lin3s16_abs.peelL))).
Definition LocalLS (g : lmv -> smac) : Prop :=
  forall v c c2 Z X, g (setL0 v (vL0 v ++ X)) (c2, Z) =
    match g v (c, Z) with Some ((c', Z'), k) => Some ((appL c' X, Z'), k) | None => None end.
Definition liftSLv (g : lmv -> smac) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvS c with
      | Some v => match g v (c, Z) with Some ((c', Z'), k) => Some (((c', Z'), ZL), k) | None => None end
      | None => None
      end
    else None
  end.
Theorem liftSLv_sound g (f : smac) : SMSound f -> (forall c Z v, mklmvS c = Some v -> g v (c, Z) = f (c, Z)) ->
  LocalLS g -> LSound (liftSLv g).
Proof.
  intros Hf Heq HL [[c Z] ZL] [[c' Z'] ZL'] k. destruct c as [[[q LL] s] RR]. cbn [liftSLv].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmvS (q, LL, s, RR)) as [v|] eqn:Ev; [|discriminate].
  destruct (g v _) as [[[c1 Z1] k1]|] eqn:Eg; [|discriminate]. intro H. injection H as <- <- <- <-.
  pose proof (mklmvS_appL' _ _ _ _ _ (matL ZL) Ev H2) as Ev2.
  pose proof (HL v (q, LL, s, RR) (appL (q, LL, s, RR) (matL ZL)) Z (matL ZL)) as E2. rewrite Eg in E2.
  rewrite (Heq _ _ _ Ev2) in E2. exact (Hf _ _ _ E2).
Qed.
Lemma junc2_appL : lin3s15_lift.LocalLV try_junc_v2.
Proof.
  intros v c c2 X. unfold try_junc_v2, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. dm; reflexivity.
Qed.
Definition juncT (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    if smallRuns Z then
      let c2 := appR c (matI Z) in
      let '(_, LL, _, _) := c in
      if len2 LL then
        match mklmv c2 with
        | Some v => match try_junc_v2 v c2 with Some (c', k) => Some (((c', []), ZL), k) | None => None end
        | None => None
        end
      else None
    else None
  end.
Lemma juncT_sound : LSound juncT.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct c as [[[q LL] s] RR]. cbn [juncT].
  destruct (smallRuns Z); [|discriminate]. cbv zeta. destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmv (appR (q, LL, s, RR) (matI Z))) as [v|] eqn:Ev; [|discriminate].
  destruct (try_junc_v2 v (appR (q, LL, s, RR) (matI Z))) as [[c1 k1]|] eqn:EJ; [|discriminate].
  intro H. injection H as <- <- <- <-.
  cbn [appR] in Ev. pose proof (mklmv_appL _ _ _ _ _ (matL ZL) Ev H2) as Ev2.
  pose proof (junc2_appL v (appR (q, LL, s, RR) (matI Z)) (appL (q, LL, s, RR ++ matI Z) (matL ZL)) (matL ZL)) as E2.
  rewrite EJ in E2. cbn [option_map appLk fst snd] in E2.
  rewrite try_junc_v2_eq, (try_junc_v_eq _ _ Ev2) in E2.
  pose proof (lin3r3_macro.try_junc_sound _ _ _ E2) as R.
  cbn [sdenL]. unfold sden. cbn [matI]. rewrite appR_nil. exact R.
Qed.
Definition addLR (ZL1 : list litem) (X : list run) : list litem :=
  match ZL1 with [t; LRuns l] => [t; LRuns (l ++ X)] | _ => ZL1 end.
Lemma fdescF_appL v c c2 X : try_fdescS (setL0 v (vL0 v ++ X)) c2 =
  match try_fdescS v c with Some (c1, ZL1) => Some (c1, addLR ZL1 X) | None => None end.
Proof.
  unfold try_fdescS, fdesc_outS, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  dm; cbn [addLR]; rewrite <- ?app_assoc; reflexivity.
Qed.
Definition fdescBl (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmv c with
      | Some v => match try_fdescS v c with
                  | Some (c1, [t; LRuns l]) => Some (((c1, []), t :: LRuns l :: ZL), 0%N)
                  | _ => None
                  end
      | None => None
      end
    else None
  | _ => None
  end.
Lemma fdescBl_sound : LSound fdescBl.
Proof.
  intros [[c Z] ZL] y k. destruct Z as [|z Z]; [|discriminate]. destruct c as [[[q LL] s] RR]. cbn [fdescBl].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmv (q, LL, s, RR)) as [v|] eqn:Ev; [|discriminate].
  destruct (try_fdescS v (q, LL, s, RR)) as [[c1 [|t [|[l|a m] [|z3 ZL3]]]]|] eqn:E; try discriminate.
  intro H. injection H as <- <-.
  pose proof (mklmv_appL _ _ _ _ _ (matL ZL) Ev H2) as Ev2.
  pose proof (fdescF_appL v (q, LL, s, RR) (appL (q, LL, s, RR) (matL ZL)) (matL ZL)) as E2. rewrite E in E2. cbn [addLR] in E2.
  assert (EF : fdescL (appL (q, LL, s, RR) (matL ZL), []) = Some (((c1, []), [t; LRuns (l ++ matL ZL)]), 0%N)).
  { unfold fdescL. rewrite Ev2, E2. reflexivity. }
  pose proof (fdescL_sound _ _ _ EF) as R.
  eapply LB_eq; [| |exact R].
  - cbn [sdenL matL appL]. rewrite ?app_nil_r. reflexivity.
  - destruct t as [lt|at0 mt]; cbn [sdenL matL]; rewrite ?app_nil_r, <- ?app_assoc; reflexivity.
Qed.
Lemma fdescB_appL v c c2 X : try_fdescB_v (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (try_fdescB_v v c).
Proof.
  unfold try_fdescB_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  dm; try reflexivity. unfold lm_out, appLk. cbn [option_map fst snd appL app]. rewrite <- ?app_assoc. reflexivity.
Qed.
Lemma fdesc13_appL : lin3s15_lift.LocalLV try_fdesc13_vA.
Proof.
  intros v c c2 X. unfold try_fdesc13_vA. rewrite (lin3s15_lift.fdesc12_appL v c c2 X), (fdescB_appL v c c2 X).
  destruct (try_fdescB_v v c); reflexivity.
Qed.
Definition fd13T : lsmac := lin3s15_lift.liftLR try_fdesc13_vA len3.
Lemma fd13T_sound : LSound fd13T.
Proof.
  apply (lin3s15_lift.liftLR_sound _ _ lin3s9_flev.try_fdesc13).
  - exact lin3s9_flev.try_fdesc13_sound.
  - exact try_fdesc13_vA_ok.
  - exact fdesc13_local.
  - exact fdesc13_appL.
Qed.
Lemma ddj_appL : lin3s15_lift.LocalLV try_ddj_v.
Proof.
  intros v c c2 X. unfold try_ddj_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. dm; reflexivity.
Qed.
Definition ddjT : lsmac := lin3s15_lift.liftLR try_ddj_v ddjG.
Lemma ddjT_sound : LSound ddjT.
Proof.
  apply (lin3s15_lift.liftLR_sound _ _ lin3s6_dd.try_ddj).
  - exact lin3s6_dd.try_ddj_sound.
  - intros c v H. exact (try_ddj_v_eq c v H).
  - exact ddj_local.
  - exact ddj_appL.
Qed.
Definition sweepRT (x : lscfg) : option (lscfg * N) :=
  match x with ((c, Z), ZL) => match sweepR (c, Z) with Some ((c', Z'), k) => Some (((c', Z'), ZL), k) | None => None end end.
Lemma sweepRT_sound : LSound sweepRT.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. cbn [sweepRT]. destruct (sweepR (c, Z)) as [[[c1 Z1] k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <- <-.
  destruct c as [[[q LL] s] RR]. destruct q, s; try discriminate. cbn [sweepR] in E.
  destruct (lin3s12_sweep.swp3S RR) as [[[ms g] R']|] eqn:E1; [|discriminate].
  destruct (lin3s14_rmac2.rlen 2 R') eqn:HL; [|discriminate]. injection E as <- <- <-.
  assert (H : sweepR ((B, LL ++ matL ZL, S0, RR), Z) =
              Some (((B, lin3s4_sweep3.pushOuts ms (LL ++ matL ZL), S0, pushn S0 (g - 1) R'), Z), N.of_nat (lin3s4_sweep3.cnt ms)))
    by (cbn [sweepR]; rewrite E1, HL; reflexivity).
  pose proof (sweepR_sound _ _ _ H) as R. cbn [sdenL appL].
  eapply LB_eq; [reflexivity| |exact R].
  unfold sden. cbn [appR]. rewrite !denote_eq. repeat rewrite den_app. rewrite !lin3s4_sweep3.pushOuts_den. repeat rewrite den_app. reflexivity.
Qed.
Definition e_fb : lsmac := orF lin3s15_lift.fbLR m9fbL.
Definition e_loc : lsmac := framedMove.
Lemma e_fb_sound : LSound e_fb.   Proof. apply orF_sound; [exact lin3s15_lift.fbLR_sound|exact m9fbL_sound]. Qed.
Lemma e_loc_sound : LSound e_loc. Proof. exact framedMove_sound. Qed.
Lemma peelT_sound : LSound peelT.
Proof.
  apply orF_sound; [exact lin3s21_fold.peelA_sound|]. apply fo_sound. repeat apply orF_sound;
    [exact peelV_sound|exact peelSw_sound|exact lin3s16_abs.peelL_sound].
Qed.
Lemma e_sw_sound : LSound (orF sweepRT sweepT).
Proof. apply orF_sound; [exact sweepRT_sound|exact sweepT_sound]. Qed.
End lin3e47_frame.

Module lin3s17_place.
Import lin3r_rules lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_ret lin3c3_marker lin3d25_train lin3d27_death lin3e12_place lin3s11_tape lin3s14_ltape
 lin3s17_cross.
Lemma dtr_train p : forall w, trainR (dtr (S p)) (mk6 *> w) = mk6 *> trainS p p w.
Proof.
  induction p as [|p IH]; intro w; [reflexivity|].
  rewrite dtr_S. cbn [trainR trainS Nat.pred]. rewrite IH.
  replace (N.to_nat (6 * LpN (S p))) with (6 * Lp (S p))%nat by (rewrite LpN_eq; lia). reflexivity.
Qed.
(* Each marker determines the next by removing two binary digits. *)
Definition dn (x:N) : N := match x with Npos (xO (xI (xI r))) => Npos (xO r) | _ => x end.
Lemma dn_ok p : dn (6*LpN p) = (6*LpN (Nat.pred p))%N.
Proof.
 destruct p as [|p];[reflexivity|]. pose proof (lin3s7_blk.LpN_pos p) as H. cbn [Nat.pred LpN]. destruct (LpN p) as [|q];[lia|].
 replace (6*(4*N.pos q+1))%N with (Npos (xO (xI (xI (3*q))))) by lia. cbn [dn]. lia.
Qed.
Fixpoint regF (x:N) (M:nat) : list run := match M with O => [] | S m => (S0,x)::(S1,6%N)::regF (dn x) m end.
Lemma regF_ok M : forall p, regF (6*LpN p) M = regRuns p M.
Proof. induction M as [|M IH];intro p;[reflexivity|]. cbn [regF regRuns]. rewrite dn_ok, IH. reflexivity. Qed.
Definition placeRuns (P : nat) (g : N) (Rt : list run) : list run :=
  (S0, (6 * LpN P + 2)%N) :: (S1, 6%N) ::
  regF (6*LpN (P-1)) (P-1) ++ [(S0, 6%N); (S1, 12%N); (S0, 1%N); (S1, 2%N); (S0, g)] ++ Rt.
Lemma placeRuns_den P g Rt z : (1 <= P)%nat ->
  den (placeRuns P g Rt) z =
  [S0]^^(6 * Lp P + 2) *> trainR (dtr P) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(N.to_nat g) *> den Rt z).
Proof.
  intro HP. destruct P as [|p]; [lia|]. rewrite dtr_train. unfold placeRuns. rewrite regF_ok.
  replace (S p - 1)%nat with p by lia.
  cbn [den]. rewrite den_app, regRuns_den.
  replace (N.to_nat (6 * LpN (S p) + 2)) with (6 * Lp (S p) + 2)%nat by (rewrite LpN_eq; lia).
  reflexivity.
Qed.
Lemma place_reaches x P s n G L0 Rt Z g :
 canonArrS x=Some (S P,s,n,G,L0,Rt,Z) -> (1<=P)%nat -> placeB P s G=Some g ->
 sdenL x -[tm]->* sdenL (((C,stackN [2;6+3*s+n]%N++L0,S1,placeRuns P g Rt),Z),[]).
Proof.
  intros EA HP EP.
  pose proof (e12_placeB P s n G g (den L0 0inf) (den Rt (den (matI Z) 0inf)) HP EP) as Run.
  rewrite (canonArrS_den _ _ _ _ _ _ _ _ EA).
  rewrite sdenL_eq. cbn [matL]. rewrite stackN_den, (placeRuns_den P g Rt _ HP). cbn [map den].
  replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia.
  apply progress_evstep. exact Run.
Qed.
End lin3s17_place.

Module lin3s17_sim.
Import lin3r_rules lin3b2_sim.
Lemma ev_LB a b : a -[tm]->* b -> LB a b 0.
Proof. intro H. apply multistep_evstep_iff in H as (t & R). exists t. split; [cbn; lia|exact R]. Qed.
End lin3s17_sim.

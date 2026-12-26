From BusyCoq Require BB62.
From L3 Require lin3d25_window lin3e1b_fastphi2 lin3e1b_sim8 lin3e1b_sim9 lin3m2_rcfg lin3m3_ovf lin3s13_resume lin3s5_child lin3s5_resume lin3s9_child lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3b2_walk lin3b2_shift lin3e0_sim7 lin3s10_core lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_fb.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Fixpoint rlen (n : nat) (R : list run) : bool :=
  match n with O => true | S n' => match R with [] => false | _ :: R' => rlen n' R' end end.
Definition appRk (X : list run) (r : rcfg * N) : rcfg * N := (appR (fst r) X, snd r).
Lemma rlen2 R : rlen 2 R = true -> exists r1 r2 R', R = r1 :: r2 :: R'.
Proof. destruct R as [|r1 [|r2 R']]; cbn; try discriminate. intros _. eauto. Qed.
Lemma pushn_ne b n R : R <> [] -> pushn b n R <> [].
Proof.
  intro H. destruct n as [|p]; [exact H|]. destruct R as [|[b' k] R]; [congruence|]. cbn.
  destruct (sym_eqb b b'); discriminate.
Qed.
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
Lemma choose8C_app Fm s cs R X : rlen 2 R = true -> choose8C Fm s cs (R ++ X) = choose8C Fm s cs R.
Proof. intro H. unfold choose8C. rewrite (avail_app R X H). reflexivity. Qed.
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
  rewrite (choose8C_app _ _ _ _ X H).
  destruct (choose8C _ _ _ (vR v)) as [[[k PSk] u]|]; [|reflexivity].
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
Lemma walk_move_appR q LL s RR X : rlen 2 RR = true ->
  walk_move (q, LL, s, RR ++ X) = option_map (appRk X) (walk_move (q, LL, s, RR)).
Proof.
  intro H. destruct (rlen2 RR H) as (r1 & r2 & R' & ->).
  destruct q, s; try reflexivity. destruct r1 as [[] a]; try reflexivity. cbn [app walk_move].
  destruct (2 <=? a)%N; [|reflexivity].
  destruct (parse_stack LL) as [|t K]; [reflexivity|].
  destruct (strip (stack_runs (t :: K)) LL) as [Lrest|]; [|reflexivity].
  destruct (lin3w_wipe.walk2 (t :: K) [Tp]) as [K' W'].
  cbn [option_map appRk fst snd appR]. f_equal. f_equal. f_equal.
  change (r2 :: R' ++ X) with ((r2 :: R') ++ X).
  rewrite (pushn_app S0 (a - 2) (r2 :: R') X) by discriminate.
  destruct (napp_app (rle_cells (S0 :: flat W')) (pushn S0 (a - 2) (r2 :: R')) X) as [E _];
    [apply pushn_ne; discriminate|]. rewrite E. reflexivity.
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
Definition m9X (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if atG v then
    match at_lm9_v v c with
    | Some r => Some r
    | None =>
      let '(_, _, _, RR) := c in
      if (rlen 2 RR && hasNZ RR)%bool then
        match walk_move c with
        | Some r => Some r
        | None => if is_wc c then macro c else
                  if shiftOK c then match lin3b2_shift.shift c with Some r => Some r | None => macro c end else None
        end
      else None
    end
  else None.
Theorem m9X_spec v c c' k X : m9X v c = Some (c', k) ->
  move9_v v c = Some (c', k) /\ move9_v (vapp v X) (appR c X) = Some (appR c' X, k).
Proof.
  unfold m9X, move9_v. destruct (atG v) eqn:HG; [|discriminate].
  rewrite (at_lm9_appR v c (appR c X) X HG).
  destruct (at_lm9_v v c) as [r|]; [intro H; injection H as ->; split; reflexivity|]. cbn [option_map].
  destruct c as [[[q LL] s] RR]. cbn [appR].
  destruct (rlen 2 RR && hasNZ RR)%bool eqn:HR; [|discriminate]. apply andb_prop in HR as [HR1 HR2].
  rewrite (walk_move_appR q LL s RR X HR1).
  destruct (walk_move (q, LL, s, RR)) as [r|]; [intro H; injection H as ->; split; reflexivity|]. cbn [option_map].
  assert (Ewc : lin3b2_shift.is_wc (q, LL, s, RR ++ X) = lin3b2_shift.is_wc (q, LL, s, RR)) by reflexivity.
  rewrite Ewc. destruct (lin3b2_shift.is_wc (q, LL, s, RR)).
  - intro H. split; [exact H|]. rewrite (macro_appR q LL s RR X HR2), H. reflexivity.
  - destruct (shiftOK (q, LL, s, RR)) eqn:HS; [|discriminate].
    rewrite (shift_appR q LL s RR X HS).
    destruct (lin3b2_shift.shift (q, LL, s, RR)) as [r|]; [intro H; injection H as ->; split; reflexivity|]. cbn [option_map].
    intro H. split; [exact H|]. rewrite (macro_appR q LL s RR X HR2), H. reflexivity.
Qed.
Definition try_m9_s : smac := fun sc => let '(c, Z) := sc in
  match mklmvS c with
  | Some v => match m9X v c with Some (c', k) => Some ((c', Z), k) | None => None end
  | None => None
  end.
Theorem try_m9_s_sound : SMSound try_m9_s.
Proof.
  intros [c Z] [c' Z'] k. cbn [try_m9_s].
  destruct (mklmvS c) as [v|] eqn:E; [|discriminate].
  destruct (m9X v c) as [[c1 k1]|] eqn:Em; [|discriminate]. intro H. injection H as <- <- <-.
  destruct (mklmvS_spec _ _ E) as [_ HX].
  destruct (m9X_spec v c c1 k1 (matI Z) Em) as [_ H2].
  rewrite (move9_v_eq _ _ (HX (matI Z))) in H2. exact (lin3e1b_sim9.move9_sound _ _ _ H2).
Qed.
Lemma bcovf_v_appR v c c2 X : rlen 2 (vR v) = true ->
  try_bcovf_v (vapp v X) c2 = option_map (appRk X) (try_bcovf_v v c).
Proof.
  intro H. destruct (rlen2 _ H) as (r1 & r2 & R' & ER).
  unfold try_bcovf_v, vapp. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. rewrite ER.
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity]. cbn [app lin3m3_ovf.blankfix].
  destruct r1 as [[] G0]; [|reflexivity]. destruct (usedOvC Pb rho <=? G0)%N; [|reflexivity].
  cbn [option_map appRk fst snd appR]. change (r2 :: R' ++ X) with ((r2 :: R') ++ X).
  rewrite (pushn_app S0 _ (r2 :: R') X) by discriminate. rewrite app_comm_cons, app_assoc. reflexivity.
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
  destruct (lin3s9_child.childRun9 _ _ _ _ _ _) as [[[[[P' s'] uf] inc] cE]|]; [|reflexivity]. cbv zeta.
  destruct (_ && _)%bool; [|reflexivity]. cbn [option_map appRk fst snd].
  change (x2 :: R3 ++ X) with ((x2 :: R3) ++ X). rewrite (pushn_app S0 _ (x2 :: R3) X) by discriminate.
  rewrite lm_out_appR. reflexivity.
Qed.
Definition child2_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (lin3e1b_fastphi2.phiENW2 Pb rho) &&
        Nat.leb 3 Pb)%bool then
    match vR v with
    | (S0, gbc) :: R1 =>
      match strip (rle_cells (WOvC Pb)) R1 with
      | Some ((S0, Gr) :: Rt) =>
        match lin3s5_child.childRun2 lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC (Pb - 1) rho gbc with
        | Some (P', s', uf, inc, cE) =>
          let U := (lin3d25_window.UoN (Pb - 1) + lin3m2_rcfg.KdF (Pb - 1) + Z.of_nat uf)%Z in
          if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
            Some (lm_out (vL0 v) (inc + vn v) (enc (phiON P' s')) t1
                    (pushn S0 (Z.to_N (Z.of_N Gr - Z.of_nat cE - U)) Rt), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end.
Lemma child2_v_eq c v : mklmv c = Some v -> child2_v v c = lin3s5_child.try_child2 c.
Proof.
  intro H. lmopen H. unfold child2_v, lin3s5_child.try_child2, lin3s5_child.try_child2F. lmred. lmrw.
  destruct (decodeW Dg T) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity. rewrite WOvC_eq. reflexivity.
Qed.
Lemma child2_v_appR v c c2 X : childG v = true -> child2_v (vapp v X) c2 = option_map (appRk X) (child2_v v c).
Proof.
  intro HG. unfold childG in HG. unfold child2_v, vapp. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  destruct (vR v) as [|r1 R1]; [discriminate|].
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity]. cbn [app]. destruct r1 as [[] gbc]; [|reflexivity].
  apply orb_prop in HG as [HG|HM];
    [|destruct (strip_mis_app _ _ X HM) as [M1 M2]; rewrite M1, M2; reflexivity].
  destruct (strip_long_eq (rle_cells (WOvC Pb)) R1 X 2 HG) as [E1 E2]. rewrite E1.
  destruct (strip (rle_cells (WOvC Pb)) R1) as [R''|] eqn:ES; [|reflexivity].
  specialize (E2 _ eq_refl). destruct (rlen2 _ E2) as (x1 & x2 & R3 & ->). cbn [option_map app].
  destruct x1 as [[] Gr]; [|reflexivity].
  destruct (lin3s5_child.childRun2 _ _ _ _ _ _) as [[[[[P' s'] uf] inc] cE]|]; [|reflexivity]. cbv zeta.
  destruct (_ && _)%bool; [|reflexivity]. cbn [option_map appRk fst snd].
  change (x2 :: R3 ++ X) with ((x2 :: R3) ++ X). rewrite (pushn_app S0 _ (x2 :: R3) X) by discriminate.
  rewrite lm_out_appR. reflexivity.
Qed.
Lemma post_appR c v X : mklmvS c = Some v -> rlen 2 (vR v) = true -> childG v = true ->
  lin3s5_resume.orM lin3m3_ovf.try_bcovf (lin3s5_resume.orM lin3s9_child.try_child10 lin3s5_child.try_child2) (appR c X) =
  option_map (appRk X)
    (lin3s5_resume.orM lin3m3_ovf.try_bcovf (lin3s5_resume.orM lin3s9_child.try_child10 lin3s5_child.try_child2) c).
Proof.
  intros E H2 HG. destruct (mklmvS_spec _ _ E) as [Hm HX]. specialize (HX X).
  unfold lin3s5_resume.orM, lin3s9_child.try_child10.
  rewrite <- (try_bcovf_v_eq _ _ HX), <- (try_bcovf_v_eq _ _ Hm), (bcovf_v_appR v c _ X H2).
  destruct (try_bcovf_v v c) as [r|]; [reflexivity|]. cbn [option_map].
  rewrite <- (try_child10F_v_eq _ _ _ _ _ HX), <- (try_child10F_v_eq _ _ _ _ _ Hm), (child10F_v_appR _ _ _ v c _ X HG).
  destruct (try_child10F_v _ _ _ v c) as [r|]; [reflexivity|]. cbn [option_map].
  rewrite <- (child2_v_eq _ _ HX), <- (child2_v_eq _ _ Hm). apply (child2_v_appR v c _ X HG).
Qed.
Definition res13X (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if resumeGuard_v v then
    match m9X v c with
    | Some (c1, k1) =>
      match mklmvS c1 with
      | Some v1 =>
        if (rlen 2 (vR v1) && childG v1)%bool then
          match lin3s5_resume.orM lin3m3_ovf.try_bcovf
                  (lin3s5_resume.orM lin3s9_child.try_child10 lin3s5_child.try_child2) c1 with
          | Some (c2, k2) => Some (c2, (k1 + k2)%N)
          | None => None
          end
        else None
      | None => None
      end
    | None => None
    end
  else None.
Theorem res13X_spec v c c' k X : res13X v c = Some (c', k) ->
  lin3s13_resume.try_resume13 (vapp v X) (appR c X) = Some (appR c' X, k).
Proof.
  unfold res13X, lin3s13_resume.try_resume13.
  replace (resumeGuard_v (vapp v X)) with (resumeGuard_v v) by reflexivity.
  destruct (resumeGuard_v v); [|discriminate].
  destruct (m9X v c) as [[c1 k1]|] eqn:E1; [|discriminate].
  destruct (m9X_spec v c c1 k1 X E1) as [_ M]. unfold lin3s5_resume.seqM. rewrite M.
  destruct (mklmvS c1) as [v1|] eqn:E2; [|discriminate].
  destruct (rlen 2 (vR v1) && childG v1)%bool eqn:HG; [|discriminate]. apply andb_prop in HG as [H2 HC].
  rewrite (post_appR c1 v1 X E2 H2 HC).
  destruct (lin3s5_resume.orM _ _ c1) as [[c2 k2]|]; [|discriminate].
  intro H. injection H as <- <-. reflexivity.
Qed.
Definition try_resume13_s : smac := fun sc => let '(c, Z) := sc in
  match mklmvS c with
  | Some v => match res13X v c with Some (c', k) => Some ((c', Z), k) | None => None end
  | None => None
  end.
Theorem try_resume13_s_sound : SMSound try_resume13_s.
Proof.
  intros [c Z] [c' Z'] k. cbn [try_resume13_s].
  destruct (mklmvS c) as [v|] eqn:E; [|discriminate].
  destruct (res13X v c) as [[c1 k1]|] eqn:Em; [|discriminate]. intro H. injection H as <- <- <-.
  destruct (mklmvS_spec _ _ E) as [_ HX].
  exact (lin3s13_resume.try_resume13_sound _ _ _ _ (HX (matI Z)) (res13X_spec v c c1 k1 (matI Z) Em)).
Qed.
Theorem child10_local : LocalV (try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG.
Proof.
  intros v c c2 c' k X HG H. rewrite (child10F_v_appR _ _ _ v c c2 X HG), H. reflexivity.
Qed.
Definition try_child10_s : smac := liftV (try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG.
Theorem try_child10_s_sound : SMSound try_child10_s.
Proof.
  apply (liftV_sound _ _ lin3s9_child.try_child10).
  - exact lin3s9_child.try_child10_sound.
  - intros c v H. exact (try_child10F_v_eq _ _ _ c v H).
  - exact child10_local.
Qed.

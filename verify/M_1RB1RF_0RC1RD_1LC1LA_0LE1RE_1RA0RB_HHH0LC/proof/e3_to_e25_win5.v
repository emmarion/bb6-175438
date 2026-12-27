(* 12 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim d27_to_e65_tail d40_to_r20_jumpc d42_to_e55_reent
 e16_to_e16_chk e17_to_e19_step e4_to_scout1_wlift r13_to_r13_tlaw r17_to_r17_abs r3_junc_to_macro s2_f1_to_f1 s5_to_s6_dd s9_to_s10_phi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e3_memo.
Import Individual62 lin3b2_rle lin3b2_sim lin3s4_sim List Arith Lia NArith ZArith Bool ListNotations.
Record ecert : Type := ECert {
  eq_ : Q; eL : list run; es : Sym; eW : list run; eg : N;
  eq' : Q; eL' : list run; es' : Sym; eW' : list run; eg' : N; ek : N }.
Definition q_eqb (a b : Q) : bool :=
  match a, b with A, A | B, B | C, C | D, D | E, E | F, F => true | _, _ => false end.
Lemma q_eqb_true a b : q_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.
Definition run_eqb (x y : run) : bool := (sym_eqb (fst x) (fst y) && N.eqb (snd x) (snd y))%bool.
Lemma run_eqb_true x y : run_eqb x y = true -> x = y.
Proof.
  destruct x as [b n], y as [b' n']. unfold run_eqb. cbn [fst snd].
  destruct (sym_eqb b b') eqn:E1; [|discriminate]. intro H. apply N.eqb_eq in H. apply sym_eqb_true in E1. congruence.
Qed.
Fixpoint runs_eqb (x y : list run) : bool :=
  match x, y with
  | [], [] => true
  | a :: x', b :: y' => (run_eqb a b && runs_eqb x' y')%bool
  | _, _ => false
  end.
Lemma runs_eqb_true x : forall y, runs_eqb x y = true -> x = y.
Proof.
  induction x as [|a x IH]; intros [|b y] H; cbn in H; try discriminate; [reflexivity|].
  destruct (run_eqb a b) eqn:Hm; [|discriminate]. rewrite (run_eqb_true _ _ Hm), (IH _ H). reflexivity.
Qed.
Fixpoint stripW (W R : list run) : option (N * list run) :=
  match W, R with
  | [], (S0, G) :: rest => Some (G, rest)
  | a :: W', b :: R' => if run_eqb a b then stripW W' R' else None
  | _, _ => None
  end.
Lemma stripW_spec W : forall R G rest, stripW W R = Some (G, rest) -> R = W ++ (S0, G) :: rest.
Proof.
  induction W as [|a W IH]; intros R G rest H.
  - destruct R as [|[[] G'] R']; cbn in H; try discriminate. injection H as <- <-. reflexivity.
  - destruct R as [|b R']; cbn in H; [discriminate|].
    destruct (run_eqb a b) eqn:Hm; [|discriminate]. rewrite (run_eqb_true _ _ Hm), (IH _ _ _ H). reflexivity.
Qed.
Definition try_memoE (e : ecert) : mac := fun c =>
  let '(q, LL, s, RR) := c in
  if (q_eqb q (eq_ e) && sym_eqb s (es e) && runs_eqb LL (eL e))%bool then
    match stripW (eW e) RR with
    | Some (G, rest) =>
      if N.leb (eg e) G then Some ((eq' e, eL' e, es' e, eW' e ++ (S0, (eg' e + (G - eg e))%N) :: rest), ek e)
      else None
    | None => None
    end
  else None.
Lemma den_split W g h rest : den (W ++ (S0, g) :: (S0, h) :: rest) 0inf = den (W ++ (S0, (g + h)%N) :: rest) 0inf.
Proof.
  rewrite !den_app. f_equal. cbn [den]. rewrite N2Nat.inj_add, app_lpow_add. reflexivity.
Qed.
Fixpoint memoL (es0 : list ecert) : mac := fun c =>
  match es0 with
  | [] => None
  | e :: es' => match try_memoE e c with Some r => Some r | None => memoL es' c end
  end.
End lin3e3_memo.

Module lin3e4_memo.
Import Individual62 lin3b2_rle lin3b2_sim lin3s4_sim lin3s10_lm lin3s11_tape lin3s11_frame lin3s12_sweep lin3s13_konst lin3s13_reent lin3s13_fdacc
 lin3e4_loc List Arith Lia NArith ZArith Bool lin3e3_memo ListNotations.
Definition MemoOK (e : ecert) : Prop :=
  forall X, LB (denote (eq_ e, eL e, es e, eW e ++ (S0, eg e) :: X)) (denote (eq' e, eL' e, es' e, eW' e ++ (S0, eg' e) :: X)) (ek e).
Fixpoint dropZ (R : list run) : list run :=
  match R with
  | (S0, n) :: R' => if N.eqb n 0 then dropZ R' else R
  | _ => R
  end.
Lemma dropZ_spec R : exists m, R = repeat (S0, 0%N) m ++ dropZ R.
Proof.
  induction R as [|[[] n] R [m IH]].
  - exists O. reflexivity.
  - cbn [dropZ]. destruct (N.eqb_spec n 0) as [->|]; [|exists O; reflexivity].
    exists (S m). cbn [repeat app]. rewrite <- IH. reflexivity.
  - exists O. reflexivity.
Qed.
Lemma den_zeros m Y r : den (repeat (S0, 0%N) m ++ Y) r = den Y r.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [repeat app den]. rewrite IH. reflexivity. Qed.
Definition splitGap (R : list run) : option (list run * N) :=
  match dropZ (rev R) with (S0, g) :: rW => Some (rev rW, g) | _ => None end.
Lemma splitGap_spec R W g : splitGap R = Some (W, g) -> forall Y, den (R ++ Y) 0inf = den (W ++ (S0, g) :: Y) 0inf.
Proof.
  unfold splitGap. destruct (dropZ_spec (rev R)) as [m Hm].
  destruct (dropZ (rev R)) as [|[[] g'] rW] eqn:E; try discriminate.
  intro H. injection H as <- <-. intro Y.
  rewrite <- (rev_involutive R), Hm, rev_app_distr. cbn [rev].
  rewrite rev_repeat, <- !app_assoc, den_app, den_app. cbn [app]. rewrite den_zeros, den_app. reflexivity.
Qed.
Theorem memo_wloc e : MemoOK e -> WLoc (try_memoE e).
Proof.
  intros He [[[q LL] s] RR] c' k H Y. unfold try_memoE in H.
  destruct (q_eqb q (eq_ e) && sym_eqb s (es e) && runs_eqb LL (eL e))%bool eqn:E1; [|discriminate].
  apply andb_prop in E1 as [E1 E3]. apply andb_prop in E1 as [E1 E2].
  apply q_eqb_true in E1. apply sym_eqb_true in E2. apply runs_eqb_true in E3.
  destruct (stripW (eW e) RR) as [[G rest]|] eqn:E4; [|discriminate].
  destruct (N.leb_spec (eg e) G) as [E5|]; [|discriminate].
  injection H as <- <-. apply stripW_spec in E4. subst q s LL RR.
  pose proof (He ((S0, (G - eg e)%N) :: rest ++ Y)) as HX.
  cbn [appR]. rewrite <- !app_assoc. cbn [app].
  rewrite !denote_eq in HX |- *. rewrite !den_split in HX.
  replace (eg e + (G - eg e))%N with G in HX by lia. exact HX.
Qed.
Theorem memoL_wloc tbl : Forall MemoOK tbl -> WLoc (memoL tbl).
Proof.
  induction 1 as [|e tbl He _ IH]; intros c c' k H; cbn [memoL] in H; [discriminate|].
  destruct (try_memoE e c) as [[c1 k1]|] eqn:Em.
  - injection H as <- <-. exact (memo_wloc e He _ _ _ Em).
  - exact (IH _ _ _ H).
Qed.
End lin3e4_memo.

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

Module lin3s14_rsim.
Import lin3b2_rle lin3b2_sim lin3b2_walk lin3b2_shift lin3s10_lm lin3s11_tape lin3s11_frame lin3s11_chain lin3s14_ltape lin3s14_lmove lin3s14_fb
 lin3s14_sim lin3s14_rfdesc lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep.
Definition liftS (f : smac) : lsmac :=
  fun x => match x with (sc, []) => match f sc with Some (sc', k) => Some ((sc', []), k) | None => None end | _ => None end.
Lemma liftS_sound f : SMSound f -> LSound (liftS f).
Proof.
  intros Hf [sc ZL] [sc' ZL'] k. destruct ZL as [|z ZL]; [|discriminate]. cbn [liftS].
  destruct (f sc) as [[sc1 k1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <-.
  rewrite !sdenL_nil'. exact (Hf _ _ _ E).
Qed.
End lin3s14_rsim.

Module lin3s16_abs.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s10_phi lin3s10_core lin3s10_lm lin3s11_tape
 lin3s11_frame lin3s14_rmac1 lin3s14_ltape lin3s14_lmove.
Definition shortR (c : rcfg) : bool := let '(_, _, _, RR) := c in negb (lenGe 2 RR).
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
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s3_ret lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_sim lin3s15_child.
Lemma vKN_toks k : forall p, lin3s3_vdesc.vKN p k = toksN (S p) k.
Proof.
  induction k as [|k IH]; intro p; [reflexivity|].
  cbn [lin3s3_vdesc.vKN toksN]. rewrite IH, tok_eq, lin3e0_fastphi.LpF_eq. reflexivity.
Qed.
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
    rewrite vKN_toks, stackN_app, <- app_assoc. reflexivity. }
  refine (eq_rect _ (fun z => LB (denote c) z _) Run _ (eq_sym E)).
Qed.
End lin3s18_vdesc.

Module lin3s19_end.
Import lin3r_rules lin3b2_rle lin3b2_sim lin3b2_walk lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_fb lin3s14_rfdesc
 lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rsim lin3s18_vdesc lin3s11_chain lin3s2_level0 lin3s3_ret.
Definition noneL : lsmac := fun _ => None.
Lemma noneL_sound : LSound noneL.
Proof. intros x y k H. discriminate. Qed.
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
Import lin3b2_rle lin3b2_sim lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_rfdesc lin3s14_rsim lin3s19_end lin3t_round lin3k_phi.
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
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s19_end lin3s20_junc.
Definition isLp (g : N) : option nat :=
  let e := N.log2 (g + 2) in
  if ((N.shiftl 1 e =? g + 2) && N.odd e && (3 <=? e))%N then Some (N.to_nat (N.div2 (e - 3))) else None.
Lemma isLp_spec g q : isLp g = Some q -> g = (6 * LpN q)%N.
Proof.
  unfold isLp. set (e := N.log2 (g + 2)).
  destruct ((N.shiftl 1 e =? g + 2) && N.odd e && (3 <=? e))%N eqn:H; [|discriminate].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply N.eqb_eq in H1. apply N.leb_le in H3. rewrite N.shiftl_1_l in H1.
  intro Hq. injection Hq as Hq.
  pose proof (gap_pow q) as G.
  assert (Ee : N.of_nat (2 * q + 3) = e).
  { rewrite <- Hq. rewrite N.div2_spec, N.shiftr_div_pow2. change (2 ^ 1)%N with 2%N.
    destruct (N.odd_spec e) as [Ho _]. specialize (Ho H2). destruct Ho as [m Hm].
    assert (E3 : (e - 3 = 2 * (m - 1))%N) by lia.
    rewrite E3. rewrite (N.mul_comm 2 (m - 1)), N.div_mul by lia. lia. }
  rewrite Ee in G. lia.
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
Definition isSomeN (o : option nat) : bool := match o with Some _ => true | None => false end.
Fixpoint hasT (thr : nat) (prev : N) (len : nat) (X : list run) {struct X} : bool :=
  match X with
  | [] => false
  | r :: X1 =>
    match r, X1 with
    | (S0, g), (S1, m) :: X2 =>
      if (m =? 6)%N then
        let len' := if (Nat.ltb 0 len && (N.log2 prev =? N.log2 g + 2)%N && (4 * g + 6 =? prev)%N)%bool then S len else 1%nat in
        if (Nat.leb thr len' && isSomeN (isLp g))%bool then true else hasT thr g len' X2
      else hasT thr 0 0 X1
    | _, _ => hasT thr 0 0 X1
    end
  end.
Definition foldC (thr : nat) (sc : scfg) : scfg :=
  let '((q, LL, s, RR), Z) := sc in
  if hasT thr 0 0 RR then
    let '(R', Z') := splitRuns (finT thr (foldR thr RR Z)) in ((q, LL, s, R'), Z')
  else sc.
Definition foldL (thr : nat) (x : lscfg) : lscfg := let '(sc, ZL) := x in (foldC thr sc, ZL).
Theorem foldL_den thr x : sdenL (foldL thr x) = sdenL x.
Proof.
  destruct x as [[[[[q LL] s] RR] Z] ZL]. unfold foldL, foldC. destruct (hasT thr 0 0 RR); [|reflexivity].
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

Module lin3s22_ident.
Import lin3s19_end lin3s20_junc lin3s21_fold lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s10_lm lin3s11_frame lin3s14_ltape lin3s14_lmove
 lin3s14_rfdesc lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rsim lin3s18_vdesc lin3s11_chain lin3t_round lin3k_phi.
Definition try_identC (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some Rt =>
          match lin3s4_ident.wtakeC 64 Rt [] with
          | Some ([], _, _) => None
          | Some (w, h, R') =>
            let cells := tc T ++ w in
            match lin3m3_chain.tokz cells 0 [] with
            | Some (Y, T') =>
              if lin3m3_chain.sym_list_eqb (flat Y ++ tc T') cells then
                match lin3s10_core.itlC lin3s4_iter.maxIter (enc Dg ++ Y) T' h 0 0 with
                | (Z, T'', k, u) =>
                  if Nat.leb 1 k then
                    Some (lm_out L0 (n + 3 * N.of_nat k) Z T'' (pushn S0 (h - N.of_nat u) R'), N.of_nat k)
                  else None
                end
              else None
            | None => None
            end
          | None => None
          end
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma try_identC_eq c : try_identC c = lin3s4_ident.try_ident c.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_identC lin3s4_ident.try_ident];
    try (match goal with |- None = None => reflexivity end).
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  destruct (strip _ RR) as [Rt|]; [|reflexivity].
  destruct (lin3s4_ident.wtakeC 64 Rt []) as [[[w h] R']|]; [|reflexivity].
  destruct w as [|w0 w1]; [reflexivity|]. cbv zeta.
  destruct (lin3m3_chain.tokz _ 0 []) as [[Y T']|]; [|reflexivity].
  destruct (lin3m3_chain.sym_list_eqb _ _); [|reflexivity].
  rewrite lin3s10_core.itlC_eq. reflexivity.
Qed.
Definition wl19 : lsmac := liftS (scout1_wlift.liftW (lin3e4_loc.ifM lin3e4_loc.identG try_identC)).
Lemma wl19_sound : LSound wl19.
Proof.
  apply liftS_sound, scout1_wlift.liftW_sound. intros c c' k H. apply (lin3e4_loc.ident_wloc c c' k).
  unfold lin3e4_loc.ifM in *. rewrite try_identC_eq in H. exact H.
Qed.
End lin3s22_ident.

Module lin3e46_kern.
Import lin3b2_rle lin3b2_sim lin3e0_sim lin3s4_sim lin3s10_lm lin3s11_tape lin3s14_ltape lin3s14_sim lin3s14_rsim lin3s18_vdesc lin3s19_end
 lin3s20_junc lin3s21_fold lin3s22_ident.
Fixpoint parseToksS (LL : list run) : list N * list run :=
  match LL with
  | (S0, o) :: (S1, t) :: L' =>
    if (N.eqb o 1 && N.leb 2 t)%bool then let '(Tk, Lr) := parseToksS L' in (t :: Tk, Lr) else ([], LL)
  | _ => ([], LL)
  end.
Fixpoint parseTopS (LL : list run) : option (list N) :=
  if runs_eqb LL lin3s3_ret.KAR then Some [] else
  match LL with
  | (S0, o) :: (S1, t) :: L' =>
    if (N.eqb o 1 && N.leb 2 t)%bool then match parseTopS L' with Some Tk => Some (t :: Tk) | None => None end else None
  | _ => None
  end.
Definition shortLL (LL : list run) : bool := (N.of_nat (length LL) <? 1099511627776)%N.
Definition pTp (LL : list run) : option (list N) :=
  if shortLL LL then parseTopS LL else lin3s3_ret.parseTop (Nat.pow 2 40) LL.
Definition try_ret2K : rcfg -> option (rcfg * N) :=
fun c : rcfg =>
let (p, l) := c in
let (p0, s) := p in
let (q, LL) := p0 in
match q with
| C =>
    match s with
    | 0 => None
    | 1 =>
        match l with
        | (0, a) :: Rr =>
            if (2 <=? a)%N
            then
             match pTp LL with
             | Some Tk => Some (C, lin3s2_level0.LL0, 1, lin3s2_level0.preB ++ lin3s3_ret.retV Tk (lin3s2_level0.pushm 0 (a - 2) Rr), 0%N)
             | None => None
             end
            else None
        | _ => None
        end
    end
| _ => None
end.
Lemma parseToksS_eq : forall fu LL, length LL <= fu -> lin3s3_walk.parseToks fu LL = parseToksS LL.
Proof.
  induction fu as [|f IH]; intros LL H.
  - destruct LL; [reflexivity|cbn [length] in H; lia].
  - destruct LL as [|[[] o] [|[[] t] L']]; try reflexivity.
    cbn [lin3s3_walk.parseToks parseToksS]. rewrite IH by (cbn [length] in H; lia). reflexivity.
Qed.
Lemma parseTopS_eq : forall fu LL, length LL <= fu -> lin3s3_ret.parseTop fu LL = parseTopS LL.
Proof.
  induction fu as [|f IH]; intros LL H.
  - destruct LL; [reflexivity|cbn [length] in H; lia].
  - destruct LL as [|[[] o] [|[[] t] L']]; try reflexivity.
    cbn [lin3s3_ret.parseTop parseTopS]. rewrite IH by (cbn [length] in H; lia). reflexivity.
Qed.
Lemma bigF_def : Nat.pow 2 40 = lin3s4_ret2.bigF.
Proof. unfold lin3s4_ret2.bigF. reflexivity. Qed.
Lemma shortLL_le LL : shortLL LL = true -> length LL <= Nat.pow 2 40.
Proof.
  unfold shortLL. intro H. apply N.ltb_lt in H.
  assert (E : N.of_nat (Nat.pow 2 40) = 1099511627776%N) by (rewrite Nat2N.inj_pow; reflexivity).
  revert H E. generalize (Nat.pow 2 40). generalize (length LL). clear. intros a b H E. lia.
Qed.
Lemma pTp_eq LL : pTp LL = lin3s3_ret.parseTop lin3s4_ret2.bigF LL.
Proof.
  unfold pTp. rewrite <- bigF_def. destruct (shortLL LL) eqn:E; [|reflexivity]. symmetry. apply parseTopS_eq, shortLL_le, E.
Qed.
Ltac dvars := repeat (cbv beta iota; match goal with |- context [match ?v with _ => _ end] => is_var v; destruct v end).
Lemma try_ret2K_eq c : try_ret2K c = lin3s4_ret2.try_ret2 c.
Proof. unfold try_ret2K, lin3s4_ret2.try_ret2. dvars; rewrite ?pTp_eq; reflexivity. Qed.
Definition Rt (p q : nat * mac) : Prop := fst p = fst q /\ forall x, snd p x = snd q x.
End lin3e46_kern.

Module lin3e25_win5.
Import Individual62 ES_v3 lin3r_rules lin3b2_rle lin3b2_sim lin3s11_tape lin3e4_loc lin3e4_memo List Arith Lia NArith ZArith Bool ListNotations.
Section Gen.
(* a script: a list of rule codes, each rule window local *)
Variable stp : N -> rcfg -> option (rcfg * N).
Hypothesis Hstp : forall j, WLoc (stp j).
Fixpoint wrunG (sc : list N) (c : rcfg) : option rcfg :=
  match sc with
  | [] => Some c
  | j :: sc' => match stp j c with Some (c', _) => wrunG sc' c' | None => None end
  end.
Lemma wrunG_sound sc : forall c c', wrunG sc c = Some c' ->
  forall X, denote (appR c X) -[tm]->* denote (appR c' X).
Proof using Hstp.
  induction sc as [|j sc IH]; intros c c' H X; cbn [wrunG] in H.
  - injection H as <-. apply evstep_refl.
  - destruct (stp j c) as [[c1 k1]|] eqn:E; [|discriminate].
    destruct (Hstp j c c1 k1 E X) as (t & _ & Ht).
    eapply evstep_trans; [apply multistep_evstep_iff; exists t; exact Ht | exact (IH _ _ H X)].
Qed.
Definition winG (sc : list N) (nz : nat) (g : N) (q : Q) (LL : list run) (s : Sym) (W : list run)
  (q' : Q) (L' : list run) (s' : Sym) (W' : list run) (g' : N) : bool :=
  match wrunG sc (q, LL, s, W ++ (S0, g) :: repeat (S0, 0%N) nz) with
  | Some (q1, L1, s1, R1) =>
    match splitGap R1 with
    | Some (W1, g1) => lin3e3_memo.q_eqb q1 q' && lin3e3_memo.runs_eqb L1 L' && sym_eqb s1 s' &&
                       lin3e3_memo.runs_eqb W1 W' && N.eqb g1 g'
    | None => false
    end
  | None => false
  end.
Theorem win_runG sc nz g q LL s W q' L' s' W' g' : winG sc nz g q LL s W q' L' s' W' g' = true ->
  forall G X, (g <= G)%N ->
  denote (q, LL, s, W ++ (S0, G) :: X) -[tm]->* denote (q', L', s', W' ++ (S0, (g' + (G - g))%N) :: X).
Proof using Hstp.
  unfold winG. destruct (wrunG sc _) as [[[[q1 L1] s1] R1]|] eqn:Ew; [|discriminate].
  destruct (splitGap R1) as [[W1 g1]|] eqn:Es; [|discriminate].
  intro H. repeat (apply andb_prop in H as [H ?]).
  apply lin3e3_memo.q_eqb_true in H. apply N.eqb_eq in H0.
  repeat match goal with
  | Hx : lin3e3_memo.runs_eqb _ _ = true |- _ => apply lin3e3_memo.runs_eqb_true in Hx
  | Hx : sym_eqb _ _ = true |- _ => apply sym_eqb_true in Hx
  end.
  subst q1 L1 s1 W1 g1.
  assert (HM : forall X, (q, (den LL 0inf, s, den (W ++ (S0, g) :: X) 0inf)) -[tm]->*
                         (q', (den L' 0inf, s', den (W' ++ (S0, g') :: X) 0inf))).
  { intro X. pose proof (wrunG_sound _ _ _ Ew X) as HL.
    cbn [appR] in HL. rewrite !denote_eq in HL.
    rewrite (splitGap_spec _ _ _ Es X) in HL.
    rewrite <- app_assoc, den_app in HL. cbn [app den] in HL. rewrite den_zeros in HL.
    rewrite den_app. cbn [den]. exact HL. }
  intros G X HG. specialize (HM ((S0, (G - g)%N) :: X)).
  rewrite !lin3e3_memo.den_split in HM.
  replace (g + (G - g))%N with G in HM by lia.
  rewrite !denote_eq. exact HM.
Qed.
End Gen.
End lin3e25_win5.

From BusyCoq Require BB62 TM.
From L3 Require lin3e4_memo lin3r17_abs lin3s12_sweep lin3s16_abs lin3s3_walk lin3s4_ret2 scout1_wlift.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3b2_sim lin3b2_walk lin3s10_lm lin3s11_tape lin3s11_frame lin3s11_sim lin3s14_ltape lin3s14_lmove lin3s14_chain lin3s14_fb lin3s14_rfdesc lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rsim lin3s16_sim lin3s18_vdesc lin3s11_chain lin3s13_ms48 lin3s15_sim lin3s2_level0 lin3s3_ret.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Fixpoint firstLz (ms : list (nat * lsmac)) (x : lscfg) : option (nat * (lscfg * N)) :=
  match ms with
  | [] => None
  | (i, f) :: ms' => match f x with Some r => Some (i, r) | None => firstLz ms' x end
  end.
Lemma firstLz_sound ms : Forall (fun p => LSound (snd p)) ms ->
  forall x j y k, firstLz ms x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  induction 1 as [|[i f] ms Hf _ IH]; intros x j y k H; cbn [firstLz] in H; [discriminate|].
  destruct (f x) as [[y1 k1]|] eqn:E.
  - injection H as _ <- <-. exact (Hf _ _ _ E).
  - exact (IH _ _ _ _ H).
Qed.
Definition macC (c : rcfg) : option (rcfg * N) :=
  let '(_, _, _, RR) := c in
  if (rlen 2 RR && hasNZ RR)%bool then
    match walk_move c with Some r => Some r | None => macro c end
  else None.
Theorem macC_sound c c' k X : macC c = Some (c', k) -> LB (denote (appR c X)) (denote (appR c' X)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold macC.
  destruct (rlen 2 RR && hasNZ RR)%bool eqn:HR; [|discriminate]. apply andb_prop in HR as [HR1 HR2].
  destruct (walk_move (q, LL, s, RR)) as [[c1 k1]|] eqn:EW.
  - intro H. injection H as <- <-. apply walk_move_sound. cbn [appR].
    rewrite (walk_move_appR q LL s RR X HR1), EW. reflexivity.
  - intro E. exists (N.to_nat k). split; [lia|]. apply macro_sound. cbn [appR].
    rewrite (macro_appR q LL s RR X HR2), E. reflexivity.
Qed.
Definition macS : smac := fun sc => let '(c, Z) := sc in
  match macC c with Some (c', k) => Some ((c', Z), k) | None => None end.
Theorem macS_sound : SMSound macS.
Proof.
  intros [c Z] [c' Z'] k. cbn [macS]. destruct (macC c) as [[c1 k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <-. exact (macC_sound _ _ _ _ E).
Qed.
Definition bigE (RR : list run) : bool :=
  match RR with
  | (_, n1) :: (_, n2) :: _ => ((65536 <=? n1) || (65536 <=? n2))%N%bool
  | [(_, n1)] => (65536 <=? n1)%N
  | [] => false
  end.
Definition fbE : smac := fun sc => let '((_, _, _, RR), _) := sc in if bigE RR then macS sc else fbS sc.
Theorem fbE_sound : SMSound fbE.
Proof.
  intros [[[[q LL] s] RR] Z] c' k. cbn [fbE]. destruct (bigE RR); [apply macS_sound|apply fbS_sound].
Qed.
Definition chainUs : smac := fun sc => let '((_, _, _, RR), _) := sc in if rlen 16 RR then None else chainU sc.
Theorem chainUs_sound : SMSound chainUs.
Proof.
  intros [[[[q LL] s] RR] Z] c' k. cbn [chainUs]. destruct (rlen 16 RR); [discriminate|apply chainU_sound].
Qed.
Definition noLM (x : lscfg) : bool :=
  match x with
  | ((c, Z), []) => (negb (match Z with [] => true | _ => smallZ Z end) && isNoneO (mklmvS c))%bool
  | _ => false
  end.
Definition bigEx (x : lscfg) : bool := let '((c, _), _) := x in let '(_, _, _, RR) := c in bigE RR.
Definition wl (j : nat) : lsmac := liftS (scout1_wlift.liftW (lin3e4_memo.lookM j lin3e4_memo.locTab)).
Lemma wl_sound j : LSound (wl j).
Proof. apply liftS_sound, scout1_wlift.liftW_sound, lin3e4_memo.lookM_wloc, lin3e4_memo.locTab_ok. Qed.
Definition msN : list (nat * lsmac) :=
  [ (600, wl 0); (402, walkS); (610, wl 10); (611, wl 11); (612, wl 12); (619, wl 19);
    (420, liftS sweepR); (427, locB); (498, liftS fbE); (417, liftS chainUs) ].
Lemma msN_sound : Forall (fun p => LSound (snd p)) msN.
Proof.
  repeat constructor; cbn [snd]; try apply wl_sound; try apply liftS_sound.
  - exact walkS_sound.
  - exact sweepR_sound.
  - exact locB_sound.
  - exact fbE_sound.
  - exact chainUs_sound.
Qed.
Definition noneL : lsmac := fun _ => None.
Lemma noneL_sound : LSound noneL.
Proof. intros x y k H. discriminate. Qed.
Definition bigDg (v : lmv) : bool := match skipn 200000 (vDg v) with [] => false | _ => true end.
Definition wlv (v : lmv) (j : nat) : lsmac := if bigDg v then noneL else wl j.
Lemma wlv_sound v j : LSound (wlv v j).
Proof. unfold wlv. destruct (bigDg v); [exact noneL_sound|apply wl_sound]. Qed.
Definition msR17z (v : lmv) : list (nat * lsmac) :=
  [ (600, wl 0); (402, walkS); (403, liftS try_child10_s); (404, liftS try_bcovf_s); (605, wlv v 5); (606, wlv v 6);
    (407, liftS try_chainS); (417, if rlen 16 (vR v) then noneL else liftS chainU);
    (408, liftS try_death3_s); (609, wlv v 9); (610, wl 10); (611, wl 11); (612, wl 12); (613, wlv v 13);
    (415, liftS try_fdesc13_s); (416, liftS try_contact_s); (418, liftS try_iterV_s); (619, wl 19);
    (420, liftS sweepR); (421, liftS try_absorb_s); (437, liftS lin3r17_abs.try_absorbS); (436, liftS lin3s16_abs.absS);
    (422, liftS try_resume13_s); (424, liftS try_ddj_s); (426, liftS try_win_s); (427, locR); (499, liftS try_m9_s) ].
Lemma msR17z_sound v : Forall (fun p => LSound (snd p)) (msR17z v).
Proof.
  unfold msR17z. destruct (rlen 16 (vR v)).
  all: repeat (apply Forall_cons; [cbn [snd]|]); try apply Forall_nil.
  all: match goal with |- LSound (wlv _ _) => apply wlv_sound | |- LSound (wl _) => apply wl_sound | |- LSound (liftS _) => apply liftS_sound | |- LSound noneL => exact noneL_sound | |- _ => idtac end.
  all: first [ exact walkS_sound | exact try_child10_s_sound | exact try_bcovf_s_sound | exact try_chainS_sound
             | exact chainU_sound | exact try_death3_s_sound | exact try_fdesc13_s_sound | exact try_contact_s_sound
             | exact try_iterV_s_sound | exact sweepR_sound | exact try_absorb_s_sound
             | exact lin3r17_abs.try_absorbS_sound | exact lin3s16_abs.absS_sound | exact try_resume13_s_sound
             | exact try_ddj_s_sound | exact try_win_s_sound | exact locR_sound | exact try_m9_s_sound ].
Qed.
Definition pre17z (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match x with
  | ((c, Z), []) =>
    if isBigCH c then None else
    if (match Z with [] => true | _ => smallZ Z end) then None else
    match mklmvS c with
    | Some v => if guardLA lim v then None else firstLz (msR17z v) x
    | None => None
    end
  | _ => None
  end.
Lemma pre17z_sound lim x j y k : pre17z lim x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  destruct x as [[c Z] ZL]. unfold pre17z. destruct ZL; [|discriminate].
  destruct (isBigCH c); [discriminate|]. destruct (match Z with [] => true | _ => smallZ Z end); [discriminate|].
  destruct (mklmvS c) as [v|]; [|discriminate]. destruct (guardLA lim v); [discriminate|].
  apply (firstLz_sound _ (msR17z_sound v)).
Qed.
Definition tail20 (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match moveL17 lim x with
  | Some r => Some r
  | None => match pre19 x with Some (j, r) => Some ((3000 + j)%nat, r) | None => None end
  end.
Lemma tail20_sound lim x j y k : tail20 lim x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  unfold tail20. destruct (moveL17 lim x) as [[j1 [y1 k1]]|] eqn:E1.
  { intro H. injection H as <- <- <-. exact (moveL17_sound _ _ _ _ _ E1). }
  destruct (pre19 x) as [[j1 [y1 k1]]|] eqn:E2; [|discriminate].
  intro H. injection H as _ <- <-. exact (pre19_sound _ _ _ _ E2).
Qed.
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
Definition retN (x : lscfg) : option (lscfg * N) :=
  match x with
  | (((C, LL, S1, (S0, a) :: Rr), Z), [LTok b m; LRuns L2]) =>
    if ((2 <=? a)%N && Nat.leb 1 m)%bool then
      let '(Tk1, Lr1) := lin3s3_walk.parseToks lin3s4_ret2.bigF LL in
      match Lr1 with
      | [] =>
        match lin3s3_ret.parseTop lin3s4_ret2.bigF L2 with
        | Some Tk2 =>
          Some ((((C, lin3s2_level0.LL0, S1, lin3s2_level0.preB ++ lin3s3_ret.retV Tk2 []),
                  TReg (b + m - 1) m :: map TRun (lin3s3_ret.retV Tk1 (pushm S0 (a - 2) Rr)) ++ Z), []), 0%N)
        | None => None
        end
      | _ => None
      end
    else None
  | _ => None
  end.
Lemma retN_right Tk1 b m Tk2 V z :
  den (lin3s3_ret.retV Tk2 []) (den (regRuns (b + m - 1) m) (den (lin3s3_ret.retV Tk1 V) z)) =
  den (lin3s3_ret.retV (Tk1 ++ toksN b m ++ Tk2) V) z.
Proof.
  rewrite !retV_app.
  rewrite (retV_den_gen Tk2 (lin3s3_ret.retV (toksN b m) (lin3s3_ret.retV Tk1 V))). f_equal.
  rewrite (retV_den_gen (toksN b m)), retV_toks, regRuns_den. reflexivity.
Qed.
Lemma retN_aux (PB L00 : list run) :
  (forall Tk a Rr, Forall (le 2) (map N.to_nat Tk) -> (2 <= a)%N ->
     denote (C, stackN Tk ++ lin3s3_ret.KAR, S1, (S0, a) :: Rr) -[tm]->+
     denote (C, L00, S1, PB ++ lin3s3_ret.retV Tk (pushm S0 (a - 2) Rr))) ->
  forall Tk1 b m Tk2 a Rr Z, Forall (le 2) (map N.to_nat Tk1) -> Forall (le 2) (map N.to_nat Tk2) -> (2 <= a)%N ->
  LB (sdenL (((C, stackN Tk1 ++ [], S1, (S0, a) :: Rr), Z), [LTok b m; LRuns (stackN Tk2 ++ lin3s3_ret.KAR)]))
     (sdenL ((((C, L00, S1, PB ++ lin3s3_ret.retV Tk2 []),
               TReg (b + m - 1) m :: map TRun (lin3s3_ret.retV Tk1 (pushm S0 (a - 2) Rr)) ++ Z), []))) 0.
Proof.
  intros Hret Tk1 b m Tk2 a Rr Z HF1 HF2 Ha.
  set (Tk := Tk1 ++ toksN b m ++ Tk2).
  assert (HF : Forall (le 2) (map N.to_nat Tk)).
  { unfold Tk. rewrite !map_app. apply Forall_app'; [exact HF1|]. apply Forall_app'; [apply toksN_ge2|exact HF2]. }
  eapply LB_eq; [| |apply lin3s2_level0.LB_of_progress, (Hret Tk a (Rr ++ matI Z) HF Ha)].
  - rewrite sdenL_eq, denote_eq. cbn [matL]. unfold Tk. rewrite !stackN_app, !app_nil_r, !den_app.
    cbn [den]. rewrite !den_app. reflexivity.
  - rewrite sdenL_eq, denote_eq.
    change (matI (TReg (b + m - 1) m :: map TRun (lin3s3_ret.retV Tk1 (pushm S0 (a - 2) Rr)) ++ Z))
      with (regRuns (b + m - 1) m ++ matI (map TRun (lin3s3_ret.retV Tk1 (pushm S0 (a - 2) Rr)) ++ Z)).
    change (matL []) with (@nil run).
    rewrite matI_TRun, !den_app, retV_pushm_app, retN_right. reflexivity.
Qed.
Theorem retN_sound : LSound retN.
Proof.
  intros [[c Z] ZL] y k. unfold retN.
  destruct c as [[[q LL] s] RR]. destruct q, s; try discriminate.
  destruct RR as [|[[] a] Rr]; try discriminate.
  destruct ZL as [|[L|b m] [|[L2|b2 m2] [|z3 ZL3]]]; try discriminate.
  destruct ((2 <=? a)%N && Nat.leb 1 m)%bool eqn:EG; [|discriminate].
  apply andb_prop in EG as [Ha Hm]. apply N.leb_le in Ha.
  destruct (lin3s3_walk.parseToks lin3s4_ret2.bigF LL) as [Tk1 Lr1] eqn:EP1.
  destruct (lin3s3_walk.parseToks_spec _ _ _ _ EP1) as [EL1 HF1].
  destruct Lr1 as [|r1 Lr1']; [|discriminate].
  destruct (lin3s3_ret.parseTop lin3s4_ret2.bigF L2) as [Tk2|] eqn:EP2; [|discriminate].
  destruct (lin3s3_ret.parseTop_spec _ _ _ EP2) as [EL2 HF2].
  intro H. injection H as <- <-. subst LL L2.
  exact (retN_aux lin3s2_level0.preB lin3s2_level0.LL0 lin3s3_ret.ret_run Tk1 b m Tk2 a Rr Z HF1 HF2 Ha).
Qed.

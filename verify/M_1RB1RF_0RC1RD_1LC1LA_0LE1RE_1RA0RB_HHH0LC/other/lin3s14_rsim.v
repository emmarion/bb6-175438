From L3 Require lin3r4_loc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3b2_sim lin3b2_walk lin3b2_shift lin3s10_lm lin3s11_tape lin3s11_frame lin3s11_chain lin3s11_sim lin3s13_ms48 lin3s14_ltape lin3s14_lmove lin3s14_chain lin3s14_fb lin3s14_sim lin3s14_rfdesc lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition liftS (f : smac) : lsmac :=
  fun x => match x with (sc, []) => match f sc with Some (sc', k) => Some ((sc', []), k) | None => None end | _ => None end.
Lemma liftS_sound f : SMSound f -> LSound (liftS f).
Proof.
  intros Hf [sc ZL] [sc' ZL'] k. destruct ZL as [|z ZL]; [|discriminate]. cbn [liftS].
  destruct (f sc) as [[sc1 k1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <-.
  rewrite !sdenL_nil'. exact (Hf _ _ _ E).
Qed.
Definition fbC0 (c : rcfg) : option (rcfg * N) :=
  let '(_, _, _, RR) := c in
  if (rlen 2 RR && hasNZ RR)%bool then
    match walk_move c with
    | Some r => Some r
    | None => if is_wc c then macro c else
              match (if shiftOK c then shift c else None) with Some r => Some r | None => macro c end
    end
  else None.
Theorem fbC0_sound c c' k X : fbC0 c = Some (c', k) -> LB (denote (appR c X)) (denote (appR c' X)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold fbC0.
  destruct (rlen 2 RR && hasNZ RR)%bool eqn:HR; [|discriminate]. apply andb_prop in HR as [HR1 HR2].
  assert (HM : macro (q, LL, s, RR) = Some (c', k) -> LB (denote (appR (q, LL, s, RR) X)) (denote (appR c' X)) k).
  { intro E. exists (N.to_nat k). split; [lia|]. apply macro_sound. cbn [appR].
    rewrite (macro_appR q LL s RR X HR2), E. reflexivity. }
  destruct (walk_move (q, LL, s, RR)) as [[c1 k1]|] eqn:EW.
  - intro H. injection H as <- <-. apply walk_move_sound. cbn [appR].
    rewrite (walk_move_appR q LL s RR X HR1), EW. reflexivity.
  - destruct (is_wc (q, LL, s, RR)); [exact HM|].
    destruct (shiftOK (q, LL, s, RR)) eqn:HS; [|exact HM].
    destruct (shift (q, LL, s, RR)) as [[c1 k1]|] eqn:ES; [|exact HM].
    intro H. injection H as <- <-. exists (N.to_nat k1). split; [lia|]. apply shift_sound. cbn [appR].
    rewrite (shift_appR q LL s RR X HS), ES. reflexivity.
Qed.
Definition fbS : smac := fun sc => let '(c, Z) := sc in
  match fbC0 c with Some (c', k) => Some ((c', Z), k) | None => None end.
Theorem fbS_sound : SMSound fbS.
Proof.
  intros [c Z] [c' Z'] k. cbn [fbS]. destruct (fbC0 c) as [[c1 k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <-. exact (fbC0_sound _ _ _ _ E).
Qed.
Definition isSomeM (o : option (rcfg * N)) : bool := match o with Some _ => true | None => false end.
Definition locR (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, _), _) =>
    match mklmvS c with
    | Some v => if (lin3r4_loc.chshape c && (isSomeM (at_lm9_v v c) || isSomeM (walk_move c)))%bool then None else locB x
    | None => locB x
    end
  end.
Lemma locR_sound : LSound locR.
Proof.
  intros [[c Z] ZL] y k. unfold locR. destruct (mklmvS c) as [v|]; [|apply locB_sound].
  destruct (_ && _)%bool; [discriminate|apply locB_sound].
Qed.
Definition msR : list (nat * lsmac) :=
  [ (402, walkS); (403, liftS try_child10_s); (404, liftS try_bcovf_s); (407, liftS try_chainS); (417, liftS chainU);
    (408, liftS try_death3_s); (415, liftS try_fdesc13_s); (416, liftS try_contact_s); (418, liftS try_iterV_s); (420, liftS sweepR); (421, liftS try_absorb_s);
    (422, liftS try_resume13_s); (424, liftS try_ddj_s); (426, liftS try_win_s); (427, locR); (499, liftS try_m9_s) ].
Lemma msR_sound : Forall (fun p => LSound (snd p)) msR.
Proof.
  repeat constructor; cbn [snd]; try apply liftS_sound.
  - exact walkS_sound.
  - exact try_child10_s_sound.
  - exact try_bcovf_s_sound.
  - exact try_chainS_sound.
  - exact chainU_sound.
  - exact try_death3_s_sound.
  - exact try_fdesc13_s_sound.
  - exact try_contact_s_sound.
  - exact try_iterV_s_sound.
  - exact sweepR_sound.
  - exact try_absorb_s_sound.
  - exact try_resume13_s_sound.
  - exact try_ddj_s_sound.
  - exact try_win_s_sound.
  - exact locR_sound.
  - exact try_m9_s_sound.
Qed.
Definition msRn : list (nat * lsmac) := [ (402, walkS); (417, liftS chainU); (420, liftS sweepR); (427, locB); (498, liftS fbS) ].
Lemma msRn_sound : Forall (fun p => LSound (snd p)) msRn.
Proof.
  repeat constructor; cbn [snd]; try apply liftS_sound.
  - exact walkS_sound.
  - exact chainU_sound.
  - exact sweepR_sound.
  - exact locB_sound.
  - exact fbS_sound.
Qed.
Definition moveL15 (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match x with
  | ((c, Z), []) =>
    if (match Z with [] => true | _ => smallZ Z end) then moveL14 lim x else
    match mklmvS c with
    | Some v => if guardLA lim v then match fdescRN x with Some r => Some (300, r) | None => None end
                else firstLS msR x
    | None => firstLS msRn x
    end
  | _ => moveL14 lim x
  end.
Theorem moveL15_sound lim x j y k : moveL15 lim x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  destruct x as [[c Z] ZL]. unfold moveL15.
  destruct ZL as [|z ZL]; [|apply moveL14_sound].
  destruct (match Z with [] => true | _ => smallZ Z end); [apply moveL14_sound|].
  destruct (mklmvS c) as [v|].
  - destruct (guardLA lim v).
    + destruct (fdescRN _) as [[y1 k1]|] eqn:E; [|discriminate]. intro H. injection H as _ <- <-.
      exact (fdescRN_sound _ _ _ E).
    + apply (firstLS_sound _ msR_sound).
  - apply (firstLS_sound _ msRn_sound).
Qed.

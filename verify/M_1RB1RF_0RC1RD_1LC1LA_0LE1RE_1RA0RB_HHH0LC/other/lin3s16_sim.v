From L3 Require lin3e4_loc lin3e5_bloc lin3r17_abs scout1_wlift.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3b2_sim lin3b2_walk lin3b2_shift lin3s10_lm lin3s11_frame lin3s11_chain lin3s11_sim lin3s13_ms48 lin3s14_ltape lin3s14_lmove lin3s14_chain lin3s14_sim lin3s14_rfdesc lin3s14_rmac1 lin3s14_rmac2 lin3s14_rsweep lin3s14_rsim lin3s15_sim lin3s16_abs lin3s16_ctrain.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition msR17 : list (nat * lsmac) :=
  [ (402, walkS); (403, liftS try_child10_s); (404, liftS try_bcovf_s); (407, liftS try_chainS); (417, liftS chainU);
    (408, liftS try_death3_s); (415, liftS try_fdesc13_s); (416, liftS try_contact_s); (418, liftS try_iterV_s);
    (420, liftS sweepR); (421, liftS try_absorb_s); (437, liftS lin3r17_abs.try_absorbS); (436, liftS absS);
    (422, liftS try_resume13_s); (424, liftS try_ddj_s); (426, liftS try_win_s); (427, locR); (499, liftS try_m9_s) ].
Lemma msR17_sound : Forall (fun p => LSound (snd p)) msR17.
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
  - exact lin3r17_abs.try_absorbS_sound.
  - exact absS_sound.
  - exact try_resume13_s_sound.
  - exact try_ddj_s_sound.
  - exact try_win_s_sound.
  - exact locR_sound.
  - exact try_m9_s_sound.
Qed.
Definition pre17 (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match x with
  | ((c, Z), []) =>
    if isBigCH c then None else
    if (match Z with [] => true | _ => smallZ Z end) then None else
    match mklmvS c with
    | Some v => if guardLA lim v then None else firstLS msR17 x
    | None => None
    end
  | _ => None
  end.
Lemma pre17_sound lim x j y k : pre17 lim x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  destruct x as [[c Z] ZL]. unfold pre17. destruct ZL; [|discriminate].
  destruct (isBigCH c); [discriminate|]. destruct (match Z with [] => true | _ => smallZ Z end); [discriminate|].
  destruct (mklmvS c) as [v|]; [|discriminate]. destruct (guardLA lim v); [discriminate|].
  apply (firstLS_sound _ msR17_sound).
Qed.
Definition big62 (RR : list run) : bool :=
  match RR with
  | (_, n1) :: (_, n2) :: _ => ((2 ^ 62 <=? n1) || (2 ^ 62 <=? n2))%N%bool
  | [(_, n1)] => (2 ^ 62 <=? n1)%N
  | [] => false
  end.
Definition isNoneO {A : Type} (o : option A) : bool := match o with None => true | Some _ => false end.
Definition danger (x : lscfg) : bool :=
  let '((c, _), _) := x in
  let '(_, _, _, RR) := c in
  (big62 RR && isNoneO (mklmvS c) && isNoneO (walk_move c) && negb (is_wc c))%bool.
Definition msSafe : list (nat * lsmac) := [ (402, walkS); (417, liftS chainU); (420, liftS sweepR); (427, locB) ].
Lemma msSafe_sound : Forall (fun p => LSound (snd p)) msSafe.
Proof.
  repeat constructor; cbn [snd]; try apply liftS_sound.
  - exact walkS_sound.
  - exact chainU_sound.
  - exact sweepR_sound.
  - exact locB_sound.
Qed.
Definition deathB : lsmac :=
  scout1_wlift.liftB (lin3e4_loc.ifM lin3e5_bloc.lgood (lin3e4_loc.gV try_death3_v lin3e4_loc.deathG)).
Lemma deathB_sound : LSound deathB.
Proof. apply scout1_wlift.liftB_sound, lin3e5_bloc.death_bloc. Qed.
Definition hasLeftNode (x : lscfg) : bool := match x with (_, _ :: _) => true | _ => false end.
Definition moveL17 (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match (if hasLeftNode x then deathB x else None) with Some r => Some (338, r) | None =>
  if danger x then firstLS msSafe x else
  match childLRT 4 x with Some r => Some (336, r) | None =>
  match pre17 lim x with
  | Some r => Some r
  | None => match moveL16 lim x with
            | Some r => Some r
            | None => match peelL x with Some r => Some (340, r) | None => None end
            end
  end end end.
Theorem moveL17_sound lim x j y k : moveL17 lim x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  unfold moveL17.
  destruct (if hasLeftNode x then deathB x else None) as [[y0 k0]|] eqn:ED.
  { destruct (hasLeftNode x); [|discriminate]. intro H. injection H as <- <- <-. exact (deathB_sound _ _ _ ED). }
  destruct (danger x); [apply (firstLS_sound _ msSafe_sound)|].
  destruct (childLRT 4 x) as [[y0 k0]|] eqn:E0.
  { intro H. injection H as <- <- <-. exact (childLRT_sound 4 _ _ _ E0). }
  destruct (pre17 lim x) as [[j1 [y1 k1]]|] eqn:E1.
  - intro H. injection H as <- <- <-. exact (pre17_sound _ _ _ _ _ E1).
  - destruct (moveL16 lim x) as [[j1 [y1 k1]]|] eqn:E2.
    + intro H. injection H as <- <- <-. exact (moveL16_sound _ _ _ _ _ E2).
    + destruct (peelL x) as [[y1 k1]|] eqn:E3; [|discriminate].
      intro H. injection H as <- <- <-. exact (peelL_sound _ _ _ E3).
Qed.

From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3s10_lm lin3s11_tape lin3s13_ms48 lin3s14_ltape lin3s14_fdesc lin3s14_ffast lin3s14_lmove lin3s14_chain lin3s14_fb.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Fixpoint lenGe (n : nat) (L : list run) : bool :=
  match n with O => true | S n' => match L with [] => false | _ :: L' => lenGe n' L' end end.
Definition firstLS (ms : list (nat * lsmac)) (x : lscfg) : option (nat * (lscfg * N)) :=
  fold_right (fun '(i, f) acc => match f x with Some r => Some (i, r) | None => acc end) None ms.
Lemma firstLS_sound ms : Forall (fun p => LSound (snd p)) ms ->
  forall x j y k, firstLS ms x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  induction 1 as [|[i f] ms Hf _ IH]; intros x j y k H; cbn [firstLS fold_right] in H; [discriminate|].
  destruct (f x) as [[y1 k1]|] eqn:E.
  - injection H as _ <- <-. exact (Hf _ _ _ E).
  - exact (IH _ _ _ _ H).
Qed.
Lemma sdenL_nil' sc : sdenL (sc, []) = sden sc.
Proof. destruct sc as [c Z]. apply sdenL_nil. Qed.
Definition lmacs : list (nat * lsmac) := [(301, walkS); (302, m9L); (303, locL); (308, m9fbL)].
Lemma lmacs_sound : Forall (fun p => LSound (snd p)) lmacs.
Proof. repeat constructor; [exact walkS_sound|exact m9L_sound|exact locL_sound|exact m9fbL_sound]. Qed.
Definition fdescL (sc : scfg) : option (lscfg * N) :=
  match sc with
  | (c, []) => match mklmv c with
               | Some v => match try_fdescF v c with Some (c1, ZL1) => Some (((c1, []), ZL1), 0%N) | None => None end
               | None => None
               end
  | _ => None
  end.
Lemma fdescL_sound sc y k : fdescL sc = Some (y, k) -> LB (sdenL (sc, [])) (sdenL y) k.
Proof.
  destruct sc as [c [|z Z]]; cbn [fdescL]; [|discriminate].
  destruct (mklmv c) as [v|] eqn:Hv; [|discriminate].
  rewrite try_fdescF_eq. destruct (try_fdescS v c) as [[c1 ZL1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <-. rewrite sdenL_nil', sden_nil. exact (try_fdescS_sound _ _ _ _ Hv E).
Qed.
Definition moveL14 (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  let '(sc, ZL) := x in
  match ZL with
  | [] =>
    match moveSLA lim sc with
    | Some (j, (sc', k)) => Some (j, ((sc', []), k))
    | None => match fdescL sc with
              | Some r => Some (300, r)
              | None => match chainU sc with Some (sc', k) => Some (307, ((sc', []), k)) | None => None end
              end
    end
  | LRuns _ :: _ | LTok _ O :: _ => match unfoldL x with Some r => Some (304, r) | None => None end
  | _ =>
    match firstLS lmacs x with
    | Some r => Some r
    | None =>
      let '((c, _), _) := x in
      let '(_, LL, _, _) := c in
      if lenGe 24 LL then None else match unfoldL x with Some r => Some (306, r) | None => None end
    end
  end.
Theorem moveL14_sound lim x j y k : moveL14 lim x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  destruct x as [sc ZL]. unfold moveL14.
  destruct ZL as [|[Lx|a [|m]] ZL1].
  - destruct (moveSLA lim sc) as [[j1 [sc1 k1]]|] eqn:E.
    + intro H. injection H as _ <- <-. rewrite !sdenL_nil'. exact (moveSLA_sound _ _ _ _ _ E).
    + destruct (fdescL sc) as [[y1 k1]|] eqn:E2.
      * intro H. injection H as _ <- <-. exact (fdescL_sound _ _ _ E2).
      * destruct (chainU sc) as [[sc1 k1]|] eqn:E3; [|discriminate].
        intro H. injection H as _ <- <-. rewrite !sdenL_nil'. exact (chainU_sound _ _ _ E3).
  - destruct (unfoldL _) as [[y1 k1]|] eqn:E; [|discriminate]. intro H. injection H as _ <- <-. exact (unfoldL_sound _ _ _ E).
  - destruct (unfoldL _) as [[y1 k1]|] eqn:E; [|discriminate]. intro H. injection H as _ <- <-. exact (unfoldL_sound _ _ _ E).
  - destruct (firstLS lmacs _) as [[j1 [y1 k1]]|] eqn:E.
    + intro H. injection H as <- <- <-. exact (firstLS_sound _ lmacs_sound _ _ _ _ E).
    + destruct sc as [[[[q LL] s] RR] Z]. destruct (lenGe 24 LL); [discriminate|].
      destruct (unfoldL _) as [[y1 k1]|] eqn:E2; [|discriminate]. intro H. injection H as _ <- <-.
      exact (unfoldL_sound _ _ _ E2).
Qed.

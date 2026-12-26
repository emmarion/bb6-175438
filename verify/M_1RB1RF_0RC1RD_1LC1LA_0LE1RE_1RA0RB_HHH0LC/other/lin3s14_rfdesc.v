From L3 Require lin3s9_flev.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3s10_lm lin3s11_tape lin3s11_frame lin3s13_fdacc lin3s14_ltape lin3s14_fdesc lin3s14_ffast lin3s14_lmove lin3r4_loc.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition len3 (v : lmv) : bool := match vR v with _ :: _ :: _ :: _ => true | _ => false end.
Lemma len3_tail v : len3 v = true -> exists r1 Rt, vR v = r1 :: Rt /\ Rt <> [].
Proof. unfold len3. destruct (vR v) as [|r1 [|r2 [|r3 Rt]]]; try discriminate. intros _. exists r1, (r2 :: r3 :: Rt). split; congruence. Qed.
Lemma fdesc_out12_vA_app v G Rt X c' k : Rt <> [] -> fdesc_out12_vA v G (Some Rt) = Some (c', k) ->
  fdesc_out12_vA (vapp v X) G (Some (Rt ++ X)) = Some (appR c' X, k).
Proof.
  intros HR H. unfold fdesc_out12_vA in *. cbn [vapp vdec vDg vphi vT vn vL0].
  destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate].
  destruct (fdescA q q (vT v) s (vn v) G 0%N []) as [[[[q' s'] n'] A'] acc'].
  destruct (Nat.ltb q' q); [|discriminate]. injection H as <- <-.
  rewrite lm_out_app, pushn_app by exact HR. reflexivity.
Qed.
Theorem fdesc13_local : LocalV try_fdesc13_vA len3.
Proof.
  intros v c c2 c' k X Hg H. destruct (len3_tail v Hg) as (r1 & Rt & Ev & HR).
  unfold try_fdesc13_vA, try_fdescB_v, try_fdesc12_vA in *. cbn [vapp vT vR] in *. rewrite Ev in *. cbn [app].
  destruct (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct r1 as [[] G]; [|discriminate]. exact (fdesc_out12_vA_app v G Rt X c' k HR H).
Qed.
Definition try_fdesc13_s : smac := liftV try_fdesc13_vA len3.
Theorem try_fdesc13_s_sound : SMSound try_fdesc13_s.
Proof.
  apply (liftV_sound _ _ lin3s9_flev.try_fdesc13).
  - exact lin3s9_flev.try_fdesc13_sound.
  - intros c v Hv. rewrite try_fdesc13_vA_eq. exact (try_fdesc13_v_eq c v Hv).
  - exact fdesc13_local.
Qed.
Lemma fdesc_outF_app v G Rt X c1 ZL : Rt <> [] -> fdesc_outF v G (Some Rt) = Some (c1, ZL) ->
  fdesc_outF (vapp v X) G (Some (Rt ++ X)) = Some (appR c1 X, ZL).
Proof.
  intros HR H. unfold fdesc_outF in *. cbn [vapp vdec vDg vphi vT vn vL0].
  destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate].
  destruct (fdescF q q (vT v) s (vn v) G 0%N) as [[[q' s'] n'] A'].
  destruct (Nat.leb (q' + 3) q); [|discriminate]. injection H as <- <-.
  rewrite lm_out_app, pushn_app by exact HR. reflexivity.
Qed.
Theorem fdescF_rlocal v c c2 c1 ZL X : len3 v = true -> try_fdescF v c = Some (c1, ZL) ->
  try_fdescF (vapp v X) c2 = Some (appR c1 X, ZL).
Proof.
  intros Hg H. destruct (len3_tail v Hg) as (r1 & Rt & Ev & HR).
  unfold try_fdescF in *. cbn [vapp vT vR] in *. rewrite Ev in *. cbn [app].
  destruct (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct r1 as [[] G]; [|discriminate]. exact (fdesc_outF_app v G Rt X c1 ZL HR H).
Qed.
Lemma appR_nil c : appR c [] = c.
Proof. destruct c as [[[q LL] s] RR]. cbn [appR]. rewrite app_nil_r. reflexivity. Qed.
Lemma appL_appR c X Y : appL (appR c Y) X = appR (appL c X) Y.
Proof. destruct c as [[[q LL] s] RR]. reflexivity. Qed.
Definition fdescRN (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, Z), []) =>
    match mklmvS c with
    | Some v => if len3 v then match try_fdescF v c with Some (c1, ZL1) => Some (((c1, Z), ZL1), 0%N) | None => None end
                else None
    | None => None
    end
  | _ => None
  end.
Theorem fdescRN_sound : LSound fdescRN.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct ZL as [|z ZL]; [|discriminate]. cbn [fdescRN].
  destruct (mklmvS c) as [v|] eqn:Ev; [|discriminate]. destruct (len3 v) eqn:Hg; [|discriminate].
  destruct (try_fdescF v c) as [[c1 ZL1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <-.
  destruct (mklmvS_spec _ _ Ev) as [_ HX].
  pose proof (fdescF_rlocal v c (appR c (matI Z)) c1 ZL1 (matI Z) Hg E) as E2.
  rewrite try_fdescF_eq in E2.
  pose proof (try_fdescS_sound _ _ _ _ (HX (matI Z)) E2) as R.
  cbn [sdenL matL] in R |- *. unfold sden in R |- *. cbn [matI] in R.
  rewrite appR_nil, appL_appR in R. rewrite appL_nil. exact R.
Qed.
Definition locB0 (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  let '(lw, Lr) := takeW NRW LL in
  let '(rw, Rr) := takeW NRW RR in
  match Lr, Rr with
  | _ :: _, _ :: _ =>
    match lsearch LFUEL (q, lw, s, rw) 0 None with
    | Some (S n) =>
      match wsteps (S n) (q, lw, s, rw) with
      | Some (q', lw', s', rw') => Some ((q', pushL lw' Lr, s', pushL rw' Rr), N.of_nat (S n))
      | None => None
      end
    | _ => None
    end
  | _, _ => None
  end.
Theorem locB0_sound c c' k X Y : locB0 c = Some (c', k) ->
  LB (denote (appR (appL c X) Y)) (denote (appR (appL c' X) Y)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold locB0.
  destruct (takeW NRW LL) as [lw Lr] eqn:EL. destruct (takeW NRW RR) as [rw Rr] eqn:ER.
  destruct Lr as [|l0 Lr0]; [discriminate|]. destruct Rr as [|r0 Rr0]; [discriminate|].
  destruct (lsearch LFUEL (q, lw, s, rw) 0 None) as [[|n]|]; try discriminate.
  destruct (wsteps (S n) (q, lw, s, rw)) as [[[[q' lw'] s'] rw']|] eqn:Ew; [|discriminate].
  intro H. injection H as <- <-.
  pose proof (takeW_app _ _ _ _ X EL ltac:(discriminate)) as EL2.
  pose proof (takeW_app _ _ _ _ Y ER ltac:(discriminate)) as ER2.
  pose proof (wsteps_sound (den ((l0 :: Lr0) ++ X) 0inf) (den ((r0 :: Rr0) ++ Y) 0inf) _ _ _ Ew) as Hm.
  exists (S n). split; [lia|]. cbn [appL appR].
  destruct (pushL_app lw' (l0 :: Lr0) X ltac:(discriminate)) as [EP _].
  destruct (pushL_app rw' (r0 :: Rr0) Y ltac:(discriminate)) as [EQ _].
  rewrite !denote_eq, <- EP, <- EQ, !pushL_den, (takeW_den _ _ _ _ EL2), (takeW_den _ _ _ _ ER2). exact Hm.
Qed.
Definition locB (x : lscfg) : option (lscfg * N) :=
  match x with ((c, Z), ZL) => match locB0 c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end end.
Theorem locB_sound : LSound locB.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. cbn [locB]. destruct (locB0 c) as [[c1 k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <- <-. cbn [sdenL]. unfold sden. exact (locB0_sound _ _ _ _ _ E).
Qed.

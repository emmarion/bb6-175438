From BusyCoq Require BB62.
From L3 Require lin3e1b_fastphi2 lin3s14_rfdesc lin3s15_lift.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s5_vdesc lin3c4_cvd lin3e47_frame lin3c7_eng2 lin3z04_vdsum lin3z04_fbfast lin3s14_rsim.
From Coq Require Import List Arith NArith Bool.
Import ListNotations.
Definition vdesc_outF (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (G : N) (Rt : option (list run)) : option (rcfg * N) :=
  match decodeW Dg T with
  | Some (FVO q, s) =>
    if (Nat.leb 2 q && N.leb s (2 * LpN q) && list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiVONW2 q s)) &&
        tail_eqb T (snd (lin3e1b_fastphi2.phiVONW2 q s)))%bool then
      match vdescF q q s n G 0%N [] with
      | (q', s', n', A', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (stackN acc' ++ L0) n' (XVF q' s') (TVF q' s')
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Lemma vdesc_outF_eq n L0 Dg T G Rt : vdesc_outF n L0 Dg T G Rt = vdesc_outT n L0 Dg T G Rt.
Proof.
  unfold vdesc_outF, vdesc_outT. destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try reflexivity.
  rewrite vdescF_eq. reflexivity.
Qed.
Definition vd2S (x : lscfg) : option (lscfg * N) :=
  match x with
  | (((C, LL, S1, RR), Z), []) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: r :: Rt) =>
          match vdesc_outF n L0 Dg T G (Some (r :: Rt)) with Some (c, k) => Some (((c, Z), []), k) | None => None end
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma vdesc_outT_app n L0 Dg T G r Rt X c k : vdesc_outT n L0 Dg T G (Some (r :: Rt)) = Some (c, k) ->
  vdesc_outT n L0 Dg T G (Some ((r :: Rt) ++ X)) = Some (appR c X, k).
Proof.
  unfold vdesc_outT. destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate].
  destruct (lin3c4_cvd.vdescT q q s n G 0%N []) as [[[[q' s'] n'] A'] acc']. destruct (Nat.ltb q' q); [|discriminate].
  intro H. injection H as <- <-. rewrite lm_out_app, <- pushn_app by discriminate. reflexivity.
Qed.
Theorem vd2S_sound : LSound vd2S.
Proof.
  intros x y k. destruct x as [[[[[q LL] s] RR] Z] ZL]. destruct q, s; cbn [vd2S]; try discriminate; destruct ZL; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:E2; [|discriminate].
  destruct R' as [|[[] G] [|r Rt]]; try discriminate.
  rewrite vdesc_outF_eq. destruct (vdesc_outT n L0 Dg T G (Some (r :: Rt))) as [[c1 k1]|] eqn:E3; [|discriminate].
  intro H. injection H as <- <-.
  apply (vdesc_outT_app _ _ _ _ _ _ _ (matI Z)) in E3. rewrite vdesc_outT_eq in E3.
  pose proof (vdesc_out_sound n L0 Dg T G _ _ _ ((S0, G) :: (r :: Rt) ++ matI Z) E3 eq_refl) as R.
  rewrite !sdenL_nil. change (LB (denote (C, LL, S1, RR ++ matI Z)) (denote (appR c1 (matI Z))) k1).
  rewrite (lm_in LL (RR ++ matI Z) n L0 (enc Dg) T _ E1 (strip_app _ _ _ (matI Z) E2)). exact R.
Qed.
Definition fd13S : lsmac := lin3s15_lift.liftLR fd13F lin3s14_rfdesc.len3.
Lemma fd13S_eq x : fd13S x = fd13T x.
Proof. unfold fd13S, fd13T, lin3s15_lift.liftLR. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR].
  destruct (len2 LL); [|reflexivity]. destruct (mklmvS _) as [v|]; [|reflexivity]. rewrite fd13F_eq. reflexivity. Qed.
Lemma fd13S_sound : LSound fd13S.
Proof. intros x y k. rewrite fd13S_eq. apply fd13T_sound. Qed.
Definition entE (j : N) : lsmac := if (j =? 323)%N then fo vd2S else if (j =? 415)%N then fo fd13S else if (j =? 498)%N then fo (liftS fbL) else entS8 j.
Lemma entE_sound j : LSound (entE j).
Proof. unfold entE. destruct (j =? 323)%N; [exact (fo_sound _ vd2S_sound)|]. destruct (j =? 415)%N; [exact (fo_sound _ fd13S_sound)|].
  destruct (j =? 498)%N; [exact (fo_sound _ (liftS_sound _ fbL_sound))|apply entS8_sound]. Qed.

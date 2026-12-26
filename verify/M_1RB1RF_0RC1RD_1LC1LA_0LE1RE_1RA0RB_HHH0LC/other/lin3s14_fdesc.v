From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3s9_flev lin3s9_tok.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_phi lin3s10_lm lin3s13_fdacc lin3s3_ret lin3s11_tape lin3s14_ltape.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Fixpoint fdescS (fuel q : nat) (T : tailT) (s n G0 A : N) {struct fuel} : nat * N * N * N :=
  match fuel with
  | O => (q, s, n, A)
  | S f =>
    if Nat.leb 2 q then
      match flevelB10 q T s with
      | Some b => if (A + b <=? G0)%N then
                    fdescS f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N G0 (A + b)%N
                  else (q, s, n, A)
      | None => (q, s, n, A)
      end
    else (q, s, n, A)
  end.
Lemma tokT_fresh q : lin3s9_tok.tokT q (2 * lin3e0_fastphi.LpF q - 2) 2 = tok q.
Proof. unfold lin3s9_tok.tokT. rewrite N.eqb_refl, N.eqb_refl. reflexivity. Qed.
Theorem fdescS_fresh fuel : forall q T G0 A acc q' s' n' A',
  fdescS fuel q T (2 * lin3e0_fastphi.LpF q - 2) 2 G0 A = (q', s', n', A') ->
  fdescA fuel q T (2 * lin3e0_fastphi.LpF q - 2) 2 G0 A acc = (q', s', n', A', toksN (S q') (q - q') ++ acc) /\ (q' <= q)%nat.
Proof.
  induction fuel as [|f IH]; intros q T G0 A acc q' s' n' A' H; cbn [fdescS fdescA] in *.
  - injection H as <- <- <- <-. rewrite Nat.sub_diag. split; reflexivity.
  - destruct (Nat.leb_spec 2 q) as [Hq|Hq].
    + destruct (flevelB10 q T _) as [b|].
      * destruct (A + b <=? G0)%N.
        -- destruct (IH _ _ _ _ (2%N :: lin3s9_tok.tokT q (2 * lin3e0_fastphi.LpF q - 2) 2 :: acc) _ _ _ _ H) as [E Hle].
           rewrite E. split; [|lia]. rewrite tokT_fresh. f_equal.
           replace (q - q')%nat with ((q - 1 - q') + 1)%nat by lia. rewrite toksN_add, <- app_assoc.
           replace (S q' + (q - 1 - q'))%nat with q by lia. reflexivity.
        -- injection H as <- <- <- <-. rewrite Nat.sub_diag. split; reflexivity.
      * injection H as <- <- <- <-. rewrite Nat.sub_diag. split; reflexivity.
    + injection H as <- <- <- <-. rewrite Nat.sub_diag. split; reflexivity.
Qed.
Theorem fdescS_gen f q T s n G0 A acc q' s' n' A' :
  fdescS (S f) q T s n G0 A = (q', s', n', A') -> (q' < q)%nat ->
  fdescA (S f) q T s n G0 A acc = (q', s', n', A', toksN (S q') (q - 1 - q') ++ 2%N :: lin3s9_tok.tokT q s n :: acc).
Proof.
  intros H Hlt. cbn [fdescS fdescA] in *.
  destruct (Nat.leb_spec 2 q) as [Hq|Hq]; [|injection H as <- _ _ _; lia].
  destruct (flevelB10 q T s) as [b|]; [|injection H as <- _ _ _; lia].
  destruct (A + b <=? G0)%N; [|injection H as <- _ _ _; lia].
  destruct (fdescS_fresh f (q - 1) T G0 (A + b) (2%N :: lin3s9_tok.tokT q s n :: acc) _ _ _ _ H) as [E _].
  exact E.
Qed.
Definition fdesc_outS (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * list litem) :=
  match vdec v with
  | Some (FO q Tq, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q Tq) s)))%bool then
      match fdescS q q (vT v) s (vn v) G 0%N with
      | (q', s', n', A') =>
        if Nat.leb (q' + 3) q then
          Some (lm_out (stackN (toksN (S q') 1)) n' (enc (phiONC q' s')) (vT v)
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end),
                [LTok (S (S q')) (q - 2 - q'); LRuns (stackN [2%N; lin3s9_tok.tokT q s (vn v)] ++ vL0 v)])
        else None
      end
    else None
  | _ => None
  end.
Lemma lm_out_appL L0 n X T R2 Y : appL (lm_out L0 n X T R2) Y = lm_out (L0 ++ Y) n X T R2.
Proof. reflexivity. Qed.
Theorem fdesc_outS_spec v G Rt c1 ZL : fdesc_outS v G Rt = Some (c1, ZL) ->
  fdesc_out12_vA v G Rt = Some (appL c1 (matL ZL), 0%N).
Proof.
  unfold fdesc_outS, fdesc_out12_vA. destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try discriminate.
  destruct (_ && _)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb _]. apply andb_prop in Eb as [Eq _]. apply Nat.leb_le in Eq.
  destruct (fdescS q q (vT v) s (vn v) G 0%N) as [[[q' s'] n'] A'] eqn:E.
  destruct (Nat.leb_spec (q' + 3) q) as [Hl|]; [|discriminate].
  intro H. injection H as <- <-.
  destruct q as [|f]; [lia|].
  rewrite (fdescS_gen f (S f) (vT v) s (vn v) G 0%N [] q' s' n' A' E ltac:(lia)).
  replace (Nat.ltb q' (S f)) with true by (symmetry; apply Nat.ltb_lt; lia).
  rewrite lm_out_appL. f_equal. f_equal. f_equal.
  cbn [matL]. rewrite app_nil_r, !stackN_app.
  replace (S f - 1 - q')%nat with (1 + (S f - 2 - q'))%nat by lia.
  rewrite toksN_add, stackN_app, <- !app_assoc. replace (S q' + 1)%nat with (S (S q')) by lia. reflexivity.
Qed.
Definition try_fdescS (v : lmv) (c : rcfg) : option (rcfg * list litem) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt => fdesc_outS v G (Some Rt)
  | [] => fdesc_outS v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | _ => None
  end
  else None.
Theorem try_fdescS_spec v c c1 ZL : try_fdescS v c = Some (c1, ZL) -> try_fdesc12_vA v c = Some (appL c1 (matL ZL), 0%N).
Proof.
  unfold try_fdescS, try_fdesc12_vA. destruct (_ || _)%bool; [|discriminate].
  destruct (vR v) as [|[[] G] Rt]; try discriminate; apply fdesc_outS_spec.
Qed.
Theorem try_fdescS_sound c v c1 ZL : mklmv c = Some v -> try_fdescS v c = Some (c1, ZL) ->
  LB (denote c) (sdenL ((c1, []), ZL)) 0.
Proof.
  intros Hv H. apply try_fdescS_spec in H.
  rewrite try_fdesc12_vA_eq, (try_fdesc12_v_eq c v Hv), lin3s9_flev.try_fdesc12_eq in H.
  cbn [sdenL]. rewrite sden_nil. exact (lin3s9_tok.try_fdesc10_sound _ _ _ H).
Qed.

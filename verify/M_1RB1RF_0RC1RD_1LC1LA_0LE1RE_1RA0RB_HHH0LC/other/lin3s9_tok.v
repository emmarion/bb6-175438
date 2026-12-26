From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s3_fdesc lin3s7_blk lin3s9_fresh.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma tok_fresh q : 6 + 3 * (2 * LpN q - 2) + 2 = N.shiftl 1 (N.of_nat (2 * q + 3)).
Proof. rewrite shiftl_LpN. pose proof (LpN_pos q). lia. Qed.
Definition tokT (q : nat) (s n : N) : N :=
  if ((n =? 2) && (s =? 2 * lin3e0_fastphi.LpF q - 2))%bool then N.shiftl 1 (N.of_nat (2 * q + 3)) else 6 + 3 * s + n.
Lemma tokT_eq q s n : tokT q s n = 6 + 3 * s + n.
Proof.
  unfold tokT. destruct (N.eqb_spec n 2); destruct (N.eqb_spec s (2 * lin3e0_fastphi.LpF q - 2)); cbn [andb];
    try reflexivity.
  subst. rewrite lin3e0_fastphi.LpF_eq. rewrite <- tok_fresh. reflexivity.
Qed.
Fixpoint fdesc10 (fuel q : nat) (T : tailT) (s n G : N) (acc : list N) : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, G, acc)
  | S f =>
    if Nat.leb 2 q then
      match flevel9 q T s G with
      | Some b => fdesc10 f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2) 2 (G - b) (2 :: tokT q s n :: acc)
      | None => (q, s, n, G, acc)
      end
    else (q, s, n, G, acc)
  end.
Lemma fdesc10_eq fuel : forall q T s n G acc, fdesc10 fuel q T s n G acc = fdesc9 fuel q T s n G acc.
Proof.
  induction fuel as [|f IH]; intros; [reflexivity|]. cbn [fdesc10 fdesc9]. rewrite tokT_eq.
  destruct (Nat.leb 2 q); [|reflexivity]. destruct (flevel9 q T s G); [apply IH|reflexivity].
Qed.
Definition fdesc_out10 (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (G : N) (Rt : option (list run))
  : option (rcfg * N) :=
  match decodeW Dg T with
  | Some (FO q Tq, s) =>
    if (Nat.leb 2 q && N.leb s (2 * lin3e0_fastphi.LpF q) && list_nat_eqb Dg (phiOF q s))%bool then
      match fdesc10 q q T s n G [] with
      | (q', s', n', G', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (stackN acc' ++ L0) n' (enc (phiOF q' s')) T
                  (match Rt with Some Rr => pushn S0 G' Rr | None => [] end), 0)
        else None
      end
    else None
  | _ => None
  end.
Lemma fdesc_out10_eq n L0 Dg T G Rt : fdesc_out10 n L0 Dg T G Rt = fdesc_out9 n L0 Dg T G Rt.
Proof.
  unfold fdesc_out10, fdesc_out9. destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try reflexivity.
  rewrite fdesc10_eq. reflexivity.
Qed.
Definition try_fdesc10 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        if (tail_eqb T tE || tail_eqb T t1)%bool then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) => fdesc_out10 n L0 Dg T G (Some Rt)
        | Some [] => fdesc_out10 n L0 Dg T (N.shiftl 1 (N.of_nat (2 * length Dg + 8))) None
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma try_fdesc10_eq c : try_fdesc10 c = try_fdesc9 c.
Proof.
  unfold try_fdesc10, try_fdesc9. destruct c as [[[q LL] s] RR]. destruct q, s; try reflexivity.
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  destruct (tail_eqb T tE || tail_eqb T t1)%bool; [|reflexivity].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [[|[[] G] Rt]|]; try reflexivity;
    apply fdesc_out10_eq.
Qed.
Theorem try_fdesc10_sound c c' k : try_fdesc10 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof. rewrite try_fdesc10_eq. apply try_fdesc9_sound. Qed.

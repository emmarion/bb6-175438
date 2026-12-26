From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2 lin3s5_fdesc3 lin3s5_vdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s3_fdesc.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition usedEndF6 (q : nat) (T : tailT) : nat :=
  cdiff (enc (phiOF q 0)) T
        (enc (1 :: 0 :: dg (lin3e1b_fastphi2.blkW2 q (lin3e0_fastphi.LpF q - 1)) ++ [0])%nat) T.
Lemma usedEndF6_eq q T : usedEndF6 q T = usedEndF q T.
Proof. unfold usedEndF6, usedEndF. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast. reflexivity. Qed.
Definition flevel6 (q : nat) (T : tailT) (s G : N) : option N :=
  match roundT (enc (phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) T with
  | Some (_, _, c) =>
    let b := (lin3s5_vdesc.usedWQ (FO q T) s s + N.of_nat (usedEndF6 q T) + N.of_nat c)%N in
    if (b <=? G)%N then Some b else None
  | None => None
  end.
Lemma flevel6_eq q T s G : flevel6 q T s G = lin3s5_fdesc3.flevel3 q T s G.
Proof. unfold flevel6, lin3s5_fdesc3.flevel3. rewrite usedEndF6_eq. reflexivity. Qed.
Fixpoint fdesc6 (fuel q : nat) (T : tailT) (s n G : N) (acc : list N) : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, G, acc)
  | S f =>
    if Nat.leb 2 q then
      match flevel6 q T s G with
      | Some b => fdesc6 f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N (G - b)%N
                        (2%N :: (6 + 3 * s + n)%N :: acc)
      | None => (q, s, n, G, acc)
      end
    else (q, s, n, G, acc)
  end.
Lemma fdesc6_eq fuel : forall q T s n G acc, fdesc6 fuel q T s n G acc = lin3s5_fdesc3.fdesc3 fuel q T s n G acc.
Proof.
  induction fuel as [|f IH]; intros; [reflexivity|]. cbn [fdesc6 lin3s5_fdesc3.fdesc3]. rewrite flevel6_eq.
  destruct (Nat.leb 2 q); [|reflexivity]. destruct (lin3s5_fdesc3.flevel3 q T s G); [apply IH|reflexivity].
Qed.
Definition fdesc_out6 (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (G : N) (Rt : option (list run))
  : option (rcfg * N) :=
  match decodeW Dg T with
  | Some (FO q Tq, s) =>
    if (Nat.leb 2 q && N.leb s (2 * lin3e0_fastphi.LpF q) && list_nat_eqb Dg (phiOF q s))%bool then
      match fdesc6 q q T s n G [] with
      | (q', s', n', G', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (stackN acc' ++ L0) n' (enc (phiOF q' s')) T
                  (match Rt with Some Rr => pushn S0 G' Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Lemma fdesc_out6_eq n L0 Dg T G Rt : fdesc_out6 n L0 Dg T G Rt = lin3s5_fdesc3.fdesc_out3 n L0 Dg T G Rt.
Proof.
  unfold fdesc_out6, lin3s5_fdesc3.fdesc_out3. destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try reflexivity.
  rewrite fdesc6_eq, lin3e0_fastphi.LpF_eq. reflexivity.
Qed.
Definition try_fdesc6 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        if (tail_eqb T tE || tail_eqb T t1)%bool then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) => fdesc_out6 n L0 Dg T G (Some Rt)
        | Some [] => fdesc_out6 n L0 Dg T (N.shiftl 1 (N.of_nat (2 * length Dg + 8))) None
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma try_fdesc6_eq c : try_fdesc6 c = lin3s5_fdesc3.try_fdesc3 c.
Proof.
  unfold try_fdesc6, lin3s5_fdesc3.try_fdesc3. destruct c as [[[q LL] s] RR]. destruct q, s; try reflexivity.
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  destruct (tail_eqb T tE || tail_eqb T t1)%bool; [|reflexivity].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [[|[[] G] Rt]|]; try reflexivity;
    apply fdesc_out6_eq.
Qed.
Theorem try_fdesc6_sound c c' k : try_fdesc6 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof. rewrite try_fdesc6_eq. apply lin3s5_fdesc3.try_fdesc3_sound. Qed.

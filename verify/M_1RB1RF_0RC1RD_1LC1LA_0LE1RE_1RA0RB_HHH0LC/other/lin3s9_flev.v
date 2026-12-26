From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3s5_vdesc lin3s6_fdesc lin3s9_fdb lin3s9_tok.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s3_fdesc lin3s9_fresh.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition cF (q p : nat) : N :=
  if snd (rnd (blkN p (LpN p - (2 + N.of_nat (q - 1 - p))))) then 4 else 0.
Theorem flevel6_fast q T s G p : (T = tE \/ T = t1) -> findp 64 1 q = Some p ->
  lin3s6_fdesc.flevel6 q T s G =
  (let b := lin3s5_vdesc.usedWQ (FO q T) s s + cF q p in if b <=? G then Some b else None).
Proof.
  intros HT Hp. destruct (findp_spec 64 1 q p Hp) as (Hp1 & Hpq & HL).
  unfold lin3s6_fdesc.flevel6.
  destruct (round_fresh (q - 1) T HT ltac:(lia)) as (Y & T' & ER). rewrite ER, usedEnd0.
  assert (Eq1 : (q - 1)%nat = ((q - 1 - p) + p)%nat) by lia.
  pose proof (blk_top (q - 1 - p) p 2 ltac:(lia)) as EC. rewrite <- Eq1 in EC.
  rewrite EC, rnd_top_end. unfold cF.
  destruct (snd (rnd (blkN p (LpN p - (2 + N.of_nat (q - 1 - p)))))); cbv zeta;
    [replace (lin3s5_vdesc.usedWQ (FO q T) s s + N.of_nat 0 + N.of_nat 4) with (lin3s5_vdesc.usedWQ (FO q T) s s + 4) by lia
    |replace (lin3s5_vdesc.usedWQ (FO q T) s s + N.of_nat 0 + N.of_nat 0) with (lin3s5_vdesc.usedWQ (FO q T) s s + 0) by lia];
    reflexivity.
Qed.
Definition flevel10 (q : nat) (T : tailT) (s G : N) : option N :=
  if (tail_eqb T tE || tail_eqb T t1)%bool then
    match findp 64 1 q with
    | Some p =>
      if s =? 2 * lin3e0_fastphi.LpF q - 2 then (let b := freshB q p in if b <=? G then Some b else None)
      else let b := lin3s5_vdesc.usedWQ (FO q T) s s + cF q p in if b <=? G then Some b else None
    | None => lin3s6_fdesc.flevel6 q T s G
    end
  else lin3s6_fdesc.flevel6 q T s G.
Theorem flevel10_eq q T s G : flevel10 q T s G = lin3s6_fdesc.flevel6 q T s G.
Proof.
  unfold flevel10. destruct (tail_eqb T tE || tail_eqb T t1)%bool eqn:ET; [|reflexivity].
  destruct (findp 64 1 q) as [p|] eqn:Hp; [|reflexivity].
  pose proof (tail_or T ET) as HT.
  destruct (N.eqb_spec s (2 * lin3e0_fastphi.LpF q - 2)) as [Es|_].
  - rewrite lin3e0_fastphi.LpF_eq in Es. subst s. symmetry. apply (freshB_eq q T p G HT Hp).
  - symmetry. apply (flevel6_fast q T s G p HT Hp).
Qed.
Fixpoint fdesc11 (fuel q : nat) (T : tailT) (s n G : N) (acc : list N) : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, G, acc)
  | S f =>
    if Nat.leb 2 q then
      match flevel10 q T s G with
      | Some b => fdesc11 f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2) 2 (G - b)
                    (2 :: lin3s9_tok.tokT q s n :: acc)
      | None => (q, s, n, G, acc)
      end
    else (q, s, n, G, acc)
  end.
Lemma fdesc11_eq fuel : forall q T s n G acc, fdesc11 fuel q T s n G acc = lin3s9_tok.fdesc10 fuel q T s n G acc.
Proof.
  induction fuel as [|f IH]; intros; [reflexivity|]. cbn [fdesc11 lin3s9_tok.fdesc10].
  rewrite flevel10_eq, <- flevel9_eq.
  destruct (Nat.leb 2 q); [|reflexivity]. destruct (flevel9 q T s G); [apply IH|reflexivity].
Qed.
Definition fdesc_out12 (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (G : N) (Rt : option (list run))
  : option (rcfg * N) :=
  match decodeW Dg T with
  | Some (FO q Tq, s) =>
    if (Nat.leb 2 q && N.leb s (2 * lin3e0_fastphi.LpF q) && list_nat_eqb Dg (phiOF q s))%bool then
      match fdesc11 q q T s n G [] with
      | (q', s', n', G', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (stackN acc' ++ L0) n' (enc (phiOF q' s')) T
                  (match Rt with Some Rr => pushn S0 G' Rr | None => [] end), 0)
        else None
      end
    else None
  | _ => None
  end.
Lemma fdesc_out12_eq n L0 Dg T G Rt : fdesc_out12 n L0 Dg T G Rt = lin3s9_tok.fdesc_out10 n L0 Dg T G Rt.
Proof.
  unfold fdesc_out12, lin3s9_tok.fdesc_out10. destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try reflexivity.
  rewrite fdesc11_eq. reflexivity.
Qed.
Definition try_fdesc12 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        if (tail_eqb T tE || tail_eqb T t1)%bool then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) => fdesc_out12 n L0 Dg T G (Some Rt)
        | Some [] => fdesc_out12 n L0 Dg T (N.shiftl 1 (N.of_nat (2 * length Dg + 8))) None
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma try_fdesc12_eq c : try_fdesc12 c = lin3s9_tok.try_fdesc10 c.
Proof.
  unfold try_fdesc12, lin3s9_tok.try_fdesc10. destruct c as [[[q LL] s] RR]. destruct q, s; try reflexivity.
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  destruct (tail_eqb T tE || tail_eqb T t1)%bool; [|reflexivity].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [[|[[] G] Rt]|]; try reflexivity;
    apply fdesc_out12_eq.
Qed.
Definition try_fdesc13 (c : rcfg) : option (rcfg * N) :=
  match lin3s9_fdb.try_fdescB c with Some r => Some r | None => try_fdesc12 c end.
Theorem try_fdesc13_sound c c' k : try_fdesc13 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  unfold try_fdesc13. destruct (lin3s9_fdb.try_fdescB c) as [r|] eqn:E.
  - intro H. injection H as H. subst r. exact (lin3s9_fdb.try_fdescB_sound c c' k E).
  - rewrite try_fdesc12_eq. apply lin3s9_tok.try_fdesc10_sound.
Qed.

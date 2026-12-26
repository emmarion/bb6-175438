From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3r6_desc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s3_fdesc.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition dtrainN (q : nat) : list N :=
  flat_map (fun p => [2%N; N.shiftl 1 (N.of_nat (2 * p + 3))]) (seq 2 (q - 2)).
Lemma map_dtrainN q : map N.to_nat (dtrainN q) = lin3r6_desc.dtrain q.
Proof.
  unfold dtrainN, lin3r6_desc.dtrain. generalize (seq 2 (q - 2)) as l.
  induction l as [|p l IH]; [reflexivity|]. cbn [flat_map map app]. rewrite IH. f_equal. f_equal.
  rewrite lin3r6_desc.tok_pow, N.shiftl_1_l, N2Nat.inj_pow, Nat2N.id. reflexivity.
Qed.
Definition try_fdescB (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        if (tail_eqb T tE || tail_eqb T t1)%bool then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some [] =>
          match decodeW Dg T with
          | Some (FO q _, s) =>
            if (Nat.leb 2 q && N.leb s (2 * lin3e0_fastphi.LpF q) && list_nat_eqb Dg (phiOF q s))%bool then
              Some (lm_out (stackN (dtrainN q ++ [2%N; (6 + 3 * s + n)%N]) ++ L0) 2%N (enc (phiOF 1 8%N)) T [], 0%N)
            else None
          | _ => None
          end
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_fdescB_sound c c' k : try_fdescB c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] sy] RR]. destruct q0, sy; cbn [try_fdescB]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (tail_eqb T tE || tail_eqb T t1)%bool eqn:ET; [|discriminate].
  assert (HT : T = tE \/ T = t1).
  { apply orb_prop in ET as [E|E]; apply tail_eqb_eq in E; [left|right]; exact E. }
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [[|x R']|] eqn:E2; try discriminate.
  destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try discriminate.
  destruct (Nat.leb 2 q && N.leb s (2 * lin3e0_fastphi.LpF q) && list_nat_eqb Dg (phiOF q s))%bool eqn:EC;
    [|discriminate].
  apply andb_prop in EC as [EC E5]. apply andb_prop in EC as [E3 E4].
  apply Nat.leb_le in E3. apply N.leb_le in E4. apply list_nat_eqb_eq in E5.
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq in E4.
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) T [] E1 E2)).
  rewrite lm_out_den, stackN_den, map_app, map_dtrainN. cbn [map den].
  rewrite E5, <- (N2Nat.id s), phiOF_eq. change 8%N with (N.of_nat 8). rewrite phiOF_eq.
  pose proof (lin3r6_desc.fdesc_free q T (N.to_nat s) (N.to_nat n) (den L0 0inf) HT E3 ltac:(lia)) as R.
  replace (2 * Lp 1 - 2) with 8 in R by reflexivity.
  replace (N.to_nat (6 + 3 * N.of_nat (N.to_nat s) + n)) with (6 + 3 * N.to_nat s + N.to_nat n) by lia.
  apply multistep_evstep_iff in R. destruct R as [t Ht]. exists t. split; [lia|]. exact Ht.
Qed.

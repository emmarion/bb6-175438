From BusyCoq Require BB62.
From L3 Require lin3m3_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Fixpoint itl (fuel : nat) (X : list rt) (T : tailT) (G : N) (k u : nat) : list rt * tailT * nat * nat :=
  match fuel with
  | O => (X, T, k, u)
  | S f =>
    match roundT X T with
    | Some (Y, T', c) =>
      if N.leb (N.of_nat (u + c)) G then
        match (if (Nat.ltb k 4 || Nat.eqb (Nat.modulo k 32) 0)%bool then lin3m3_chain.canonF Y T' else None) with
        | Some _ => (Y, T', S k, u + c)
        | None => itl f Y T' G (S k) (u + c)
        end
      else (X, T, k, u)
    | None => (X, T, k, u)
    end
  end.
Lemma itl_spec fuel : forall X T G k u X' T' k' u', itl fuel X T G k u = (X', T', k', u') ->
  (u' <= N.to_nat G \/ u' = u) /\
  exists j uj, k' = k + j /\ u' = u + uj /\ iterC j X T = Some (X', T', uj).
Proof.
  induction fuel as [|f IH]; intros X T G k u X' T' k' u' H; cbn [itl] in H.
  - injection H as <- <- <- <-. split; [right; reflexivity|]. exists 0%nat, 0%nat. repeat split; lia.
  - destruct (roundT X T) as [[[Y T1] c]|] eqn:ER;
      [|injection H as <- <- <- <-; split; [right; reflexivity|]; exists 0%nat, 0%nat; repeat split; lia].
    destruct (N.leb_spec (N.of_nat (u + c)) G) as [HG|HG];
      [|injection H as <- <- <- <-; split; [right; reflexivity|]; exists 0%nat, 0%nat; repeat split; lia].
    destruct (if (Nat.ltb k 4 || Nat.eqb (Nat.modulo k 32) 0)%bool then lin3m3_chain.canonF Y T1 else None) as [?|].
    + injection H as <- <- <- <-. split; [left; lia|]. exists 1%nat, c. repeat split; try lia.
      cbn [iterC]. rewrite ER. rewrite Nat.add_0_r. reflexivity.
    + destruct (IH _ _ _ _ _ _ _ _ _ H) as [Hu (j & uj & Ek & Eu & HI)].
      split; [destruct Hu; [left; exact H0|left; lia]|].
      exists (S j), (c + uj). repeat split; try lia.
      cbn [iterC]. rewrite ER, HI. reflexivity.
Qed.
Definition maxIter : nat := 20000.
Definition try_iter (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) =>
          match itl maxIter (enc Dg) T G 0 0 with
          | (Z, T', k, u) =>
            if Nat.leb 2 k then
              Some (lm_out L0 (n + 3 * N.of_nat k) Z T' (pushn S0 (G - N.of_nat u) Rt), N.of_nat k)
            else None
          end
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_iter_sound c c' k : try_iter c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_iter]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [[|[[] G] Rt]|] eqn:E2; try discriminate.
  destruct (itl maxIter (enc Dg) T G 0 0) as [[[Z T'] k0] u] eqn:EI.
  destruct (Nat.leb_spec 2 k0) as [Hk|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  destruct (itl_spec _ _ _ _ _ _ _ _ _ _ EI) as [Hu (j & uj & Ek & Eu & HI)].
  cbn [plus] in Ek, Eu. subst j uj.
  assert (HuG : u <= N.to_nat G) by (destruct Hu; lia).
  pose proof (lm_in LL RR n L0 (enc Dg) T _ E1 E2) as HE.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ HE). cbn [den].
  rewrite lm_out_den, pushn_den.
  destruct (iterC_steps k0 (enc Dg) T Z T' u (den L0 0inf) (N.to_nat n) (N.to_nat G - u) (den Rt 0inf) HI)
    as (t & Ht & Hrun).
  replace (u + (N.to_nat G - u)) with (N.to_nat G) in Hrun by lia.
  exists t. split; [lia|].
  replace (N.to_nat (n + 3 * N.of_nat k0)) with (3 * k0 + N.to_nat n) by lia.
  replace (N.to_nat (G - N.of_nat u)) with (N.to_nat G - u) by lia.
  exact Hrun.
Qed.

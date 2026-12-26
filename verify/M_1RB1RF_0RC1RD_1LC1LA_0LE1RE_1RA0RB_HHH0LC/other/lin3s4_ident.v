From BusyCoq Require BB62 Helper.
From L3 Require lin3m3_chain lin3s4_iter.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Fixpoint wtakeC (n : nat) (R : list run) (acc : list Sym) : option (list Sym * N * list run) :=
  match n with
  | O => None
  | S n' =>
    match R with
    | (S0, h) :: R' => if (8 <? h)%N then Some (acc, h, R')
                       else if (h =? 0)%N then None else wtakeC n' R' (acc ++ repeat S0 (N.to_nat h))
    | (S1, h) :: R' => if (64 <? h)%N then None else if (h =? 0)%N then None else wtakeC n' R' (acc ++ repeat S1 (N.to_nat h))
    | [] => None
    end
  end.
Lemma wtakeC_spec n : forall R acc w h R', wtakeC n R acc = Some (w, h, R') ->
  acc *> den R 0inf = w *> [S0]^^(N.to_nat h) *> den R' 0inf.
Proof.
  induction n as [|n IH]; intros R acc w h R' Hw; [discriminate|].
  destruct R as [|[b h0] R]; cbn [wtakeC] in Hw; [discriminate|].
  destruct b.
  - destruct (8 <? h0)%N.
    + injection Hw as <- <- <-. reflexivity.
    + destruct (h0 =? 0)%N; [discriminate|]. rewrite <- (IH _ _ _ _ _ Hw). cbn [den].
      rewrite Str_app_assoc, lin3m3_chain.repeat_lpow. reflexivity.
  - destruct (64 <? h0)%N; [discriminate|]. destruct (h0 =? 0)%N; [discriminate|].
    rewrite <- (IH _ _ _ _ _ Hw). cbn [den]. rewrite Str_app_assoc, lin3m3_chain.repeat_lpow. reflexivity.
Qed.
Definition try_ident (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some Rt =>
          match wtakeC 64 Rt [] with
          | Some ([], _, _) => None
          | Some (w, h, R') =>
            let cells := tc T ++ w in
            match lin3m3_chain.tokz cells 0 [] with
            | Some (Y, T') =>
              if lin3m3_chain.sym_list_eqb (flat Y ++ tc T') cells then
                match lin3s4_iter.itl lin3s4_iter.maxIter (enc Dg ++ Y) T' h 0 0 with
                | (Z, T'', k, u) =>
                  if Nat.leb 1 k then
                    Some (lm_out L0 (n + 3 * N.of_nat k) Z T'' (pushn S0 (h - N.of_nat u) R'), N.of_nat k)
                  else None
                end
              else None
            | None => None
            end
          | None => None
          end
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_ident_sound c c' k : try_ident c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_ident]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [Rt|] eqn:E2; [|discriminate].
  destruct (wtakeC 64 Rt []) as [[[w h] R']|] eqn:Ew; [|discriminate].
  destruct w as [|w0 w1]; [discriminate|]. set (w := w0 :: w1) in *.
  destruct (lin3m3_chain.tokz (tc T ++ w) 0 []) as [[Y T']|]; [|discriminate].
  destruct (lin3m3_chain.sym_list_eqb (flat Y ++ tc T') (tc T ++ w)) eqn:Ec; [|discriminate].
  apply lin3m3_chain.sym_list_eqb_eq in Ec.
  destruct (lin3s4_iter.itl lin3s4_iter.maxIter (enc Dg ++ Y) T' h 0 0) as [[[Z T''] k0] u] eqn:EI.
  destruct (Nat.leb_spec 1 k0) as [Hk|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  destruct (lin3s4_iter.itl_spec _ _ _ _ _ _ _ _ _ _ EI) as [Hu (j & uj & Ek & Eu & HI)].
  cbn [plus] in Ek, Eu. subst j uj.
  assert (HuG : u <= N.to_nat h) by (destruct Hu; lia).
  pose proof (lm_in LL RR n L0 (enc Dg) T _ E1 E2) as HE.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ HE).
  pose proof (wtakeC_spec 64 Rt [] w h R' Ew) as EW. cbn [Str_app] in EW. rewrite EW.
  rewrite (lin3m3_chain.ident_cfg _ _ _ Y T T' w _ Ec).
  rewrite lm_out_den, pushn_den.
  destruct (iterC_steps k0 (enc Dg ++ Y) T' Z T'' u (den L0 0inf) (N.to_nat n) (N.to_nat h - u) (den R' 0inf) HI)
    as (t & Ht & Hrun).
  replace (u + (N.to_nat h - u)) with (N.to_nat h) in Hrun by lia.
  exists t. split; [lia|].
  replace (N.to_nat (n + 3 * N.of_nat k0)) with (3 * k0 + N.to_nat n) by lia.
  replace (N.to_nat (h - N.of_nat u)) with (N.to_nat h - u) by lia.
  exact Hrun.
Qed.

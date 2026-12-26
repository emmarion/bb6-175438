From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b2_rle lin3b2_sim lin3k_phi lin3b1_jump lin3c3_marker lin3e0_sim7.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition try_contact (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, g) :: (S1, m) :: (S0, H) :: Rt) =>
          if (N.eqb m 6 && N.leb g 8)%bool then
            match mcontact (enc Dg) T (N.to_nat g) with
            | Some (Y, T', cc) =>
              if (N.of_nat cc <=? H)%N then Some (lm_out L0 (n + 3) Y T' (pushn S0 (H - N.of_nat cc) Rt), 0%N)
              else None
            | None => None
            end
          else None
        | _ => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_contact_sound c c' k : try_contact c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] sy] RR]. destruct q, sy; cbn [try_contact]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:E2; [|discriminate].
  destruct R' as [|[[] g] [|[[] m] [|[[] H] Rt]]]; try discriminate.
  destruct (N.eqb m 6 && N.leb g 8)%bool eqn:EC; [|discriminate].
  apply andb_prop in EC as [Em _]. apply N.eqb_eq in Em. subst m.
  destruct (mcontact (enc Dg) T (N.to_nat g)) as [[[Y T'] cc]|] eqn:EM; [|discriminate].
  destruct (N.leb_spec (N.of_nat cc) H) as [Hc|]; [|discriminate].
  intro Hs. apply Some_pair_inj in Hs. destruct Hs as [<- <-].
  pose proof (lm_in LL RR n L0 (enc Dg) T _ E1 E2) as HE.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ HE). rewrite lm_out_den, pushn_den. cbn [den].
  pose proof (mcontact_sound (enc Dg) T (N.to_nat g) Y T' cc (den L0 0inf) (N.to_nat n)
                ([S0]^^(N.to_nat (H - N.of_nat cc)) *> den Rt 0inf) EM) as R.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|].
  replace (N.to_nat 6) with 6 by reflexivity. change ([S1]^^6) with mk6.
  replace (N.to_nat H) with (cc + N.to_nat (H - N.of_nat cc)) by lia. rewrite <- app_lpow_add.
  replace (N.to_nat (n + 3)) with (3 + N.to_nat n) by lia. exact Ht.
Qed.

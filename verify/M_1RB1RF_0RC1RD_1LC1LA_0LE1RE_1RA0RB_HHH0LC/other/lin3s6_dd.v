From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b2_rle lin3b2_sim lin3k_phi lin3b1_jump lin3e0_sim7 lin3d28_dd.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition try_ddj (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        if tail_eqb T t1 then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, g) :: (S1, a) :: (S0, b) :: (S1, d) :: (S0, H) :: Rt) =>
          if (N.eqb g 2 && N.eqb a 12 && N.eqb b 1 && N.eqb d 2 && N.leb 4 H)%bool then
            match ddcontact (enc Dg) with
            | Some Y => Some (lm_out L0 (n + 3) Y tE (pushn S0 (H - 4) Rt), 0%N)
            | None => None
            end
          else None
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_ddj_sound c c' k : try_ddj c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] sy] RR]. destruct q, sy; cbn [try_ddj]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (tail_eqb T t1) eqn:ET; [|discriminate]. apply tail_eqb_eq in ET. subst T.
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc t1)) RR) as [R'|] eqn:E2; [|discriminate].
  destruct R' as [|[[] g] [|[[] a] [|[[] b] [|[[] d] [|[[] H] Rt]]]]]; try discriminate.
  destruct (N.eqb g 2 && N.eqb a 12 && N.eqb b 1 && N.eqb d 2 && N.leb 4 H)%bool eqn:EC; [|discriminate].
  repeat match type of EC with (_ && _)%bool = true => apply andb_prop in EC as [EC ?] end.
  repeat match goal with Hb : N.eqb _ _ = true |- _ => apply N.eqb_eq in Hb; subst end.
  match goal with Hb : N.leb 4 H = true |- _ => apply N.leb_le in Hb; rename Hb into HH end.
  destruct (ddcontact (enc Dg)) as [Y|] eqn:ED; [|discriminate].
  intro Hs. apply Some_pair_inj in Hs. destruct Hs as [<- <-].
  pose proof (lm_in LL RR n L0 (enc Dg) t1 _ E1 E2) as HE.
  assert (Hx : forall a0 b0 c2 k2, a0 = b0 -> LB b0 c2 k2 -> LB a0 c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ HE). rewrite lm_out_den, pushn_den. cbn [den].
  pose proof (dd_sound (enc Dg) Y (den L0 0inf) (N.to_nat n)
                ([S0]^^(N.to_nat (H - 4)) *> den Rt 0inf) ED) as R.
  apply progress_evstep in R. apply multistep_evstep_iff in R. destruct R as [t Ht].
  exists t. split; [lia|].
  replace (N.to_nat H) with (4 + N.to_nat (H - 4)) by lia. rewrite <- app_lpow_add.
  replace (N.to_nat (n + 3)) with (3 + N.to_nat n) by lia.
  cbn [tc] in *. exact Ht.
Qed.

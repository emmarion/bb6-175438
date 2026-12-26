From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s4_sim lin3r3_win lin3r3_junc lin3r3_macro.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Fixpoint wfind (f k : nat) (Lc : list Sym) : option nat :=
  let ok := match cparse Lc with Some (Ds, T, _) => canonL Ds T T && (1 <=? k) | None => false end in
  if ok then Some k else
  match f with
  | O => None
  | S f' => match lwin Lc ZR with Some (Lc', _) => wfind f' (S k) Lc' | None => None end
  end.
Definition wres (Ld : list nat) (T : tailT) (W : list Sym) : option (nat * list nat * tailT * nat * N) :=
  let Lc0 := flat (enc Ld) ++ tc T ++ W in
  match wfind KMAX 0 Lc0 with
  | None => None
  | Some K =>
    match lwinK K ZR Lc0 with
    | None => None
    | Some (Lc, k) =>
      match cparse Lc with
      | None => None
      | Some (Ld', T', z) =>
        if syml_eqb (flat (enc Ld') ++ tc T' ++ repeat S0 z) Lc && canonL Ld' T' T'
        then Some (K, Ld', T', z, k) else None
      end
    end
  end.
Theorem wres_sound U Ld T W K Ld' T' z k l0 n r :
  Forall (fun x => x <= 1) U -> wres Ld T W = Some (K, Ld', T', z, k) ->
  LBw (cfgR l0 n (enc (2 :: U ++ Ld)) (tc T *> W *> [S0]^^(K * ZR) *> r))
      (cfgR l0 (3 * K + n) (enc (2 :: U ++ Ld')) (tc T' *> [S0]^^z *> r)) k.
Proof.
  intros HU H. unfold wres in H.
  destruct (wfind KMAX 0 (flat (enc Ld) ++ tc T ++ W)) as [K0|]; [|discriminate].
  destruct (lwinK K0 ZR (flat (enc Ld) ++ tc T ++ W)) as [[Lc k0]|] eqn:HK; [|discriminate].
  destruct (cparse Lc) as [[[Ld0 T0] z0]|]; [|discriminate].
  destruct (syml_eqb (flat (enc Ld0) ++ tc T0 ++ repeat S0 z0) Lc && canonL Ld0 T0 T0) eqn:Hc; [|discriminate].
  injection H as <- <- <- <- <-. apply andb_prop in Hc as [Hc _]. apply syml_eqb_eq in Hc.
  pose proof (win_rounds U K0 ZR _ _ _ l0 n r HU HK) as W0.
  rewrite <- Hc in W0. rewrite <- !app_assoc in W0.
  change (2 :: U ++ Ld) with ((2 :: U) ++ Ld). change (2 :: U ++ Ld0) with ((2 :: U) ++ Ld0).
  rewrite !enc_app, !cfgR_cells_l. rewrite <- !repeat_lpow0, <- !Str_app_assoc.
  rewrite <- !app_assoc. exact W0.
Qed.
Fixpoint wtry (cnt : nat) (Ds : list nat) (L : nat) (T : tailT) (W : list Sym)
  : option (list nat * list nat * (nat * list nat * tailT * nat * N)) :=
  match cnt with
  | O => None
  | S c =>
    let a := length Ds - L in
    let U := firstn a Ds in
    let Ld := skipn a Ds in
    let next := if L <? length Ds then wtry c Ds (L + 2) T W else None in
    if forallb (fun x => x <=? 1) U then
      match wres Ld T W with Some x => Some (U, Ld, x) | None => next end
    else next
  end.
Lemma wtry_spec cnt : forall Ds L T W U Ld x, wtry cnt Ds L T W = Some (U, Ld, x) ->
  Ds = U ++ Ld /\ Forall (fun d => d <= 1) U /\ wres Ld T W = Some x.
Proof.
  induction cnt as [|c IH]; intros Ds L T W U Ld x H; cbn [wtry] in H; [discriminate|].
  destruct (forallb (fun x => x <=? 1) (firstn (length Ds - L) Ds)) eqn:Hf.
  - destruct (wres (skipn (length Ds - L) Ds) T W) eqn:Hj.
    + injection H as <- <- <-. split; [symmetry; apply firstn_skipn|]. split; [|exact Hj].
      apply Forall_forall. intros d Hd. rewrite forallb_forall in Hf. apply Nat.leb_le, Hf, Hd.
    + destruct (L <? length Ds); [|discriminate]. exact (IH _ _ _ _ _ _ _ H).
  - destruct (L <? length Ds); [|discriminate]. exact (IH _ _ _ _ _ _ _ H).
Qed.
Definition WROOM : N := 64.
Definition WRUNS : nat := 24.
Fixpoint wordW (cnt : nat) (R : list run) : option (list run) :=
  match R with
  | [] => Some []
  | (S0, z) :: R' => if (WROOM <=? z)%N then Some [] else
                     match cnt with O => None | S c => option_map (cons (S0, z)) (wordW c R') end
  | x :: R' => match cnt with O => None | S c => option_map (cons x) (wordW c R') end
  end.
Definition wguard (W : list run) (Dg : list nat) (T : tailT) : bool :=
  match W with
  | [] => match decodeW Dg T with None => true | Some _ => false end
  | _ => true
  end.
Definition try_win (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | None => None
    | Some (n, L0) =>
      match parse7 RR with
      | None => None
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | None => None
        | Some R' =>
          match Dg with
          | 2 :: Ds =>
            match wordW WRUNS R' with
            | None => None
            | Some W =>
              if wguard W Dg T then
              match strip W R' with
              | None => None
              | Some R'' =>
                match wtry JTRIES Ds 7 T (rcells W) with
                | None => None
                | Some (U, Ld, (K, Ld', T', z, k)) =>
                  match rest_take R'' (N.of_nat (K * ZR)) with
                  | None => None
                  | Some R3 => Some (lm_out L0 (n + N.of_nat (3 * K)) (enc (2 :: U ++ Ld')) T' (pushn S0 (N.of_nat z) R3), k)
                  end
                end
              end
              else None
            end
          | _ => None
          end
        end
      end
    end
  | _ => None
  end.
Theorem try_win_sound : MSound try_win.
Proof.
  intros c c' k H. destruct c as [[[q LL] s] RR]. destruct q; try discriminate. destruct s; try discriminate.
  cbn [try_win] in H.
  destruct (left_split LL) as [[n L0]|] eqn:HL; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:HS; [|discriminate].
  destruct Dg as [|[|[|[|d]]] Ds]; try discriminate.
  destruct (wordW WRUNS R') as [W|]; [|discriminate].
  destruct (wguard W _ T); [|discriminate].
  destruct (strip W R') as [R''|] eqn:HW; [|discriminate].
  destruct (wtry JTRIES Ds 7 T (rcells W)) as [[[U Ld] [[[[K Ld'] T'] z] k0]]|] eqn:HJ; [|discriminate].
  destruct (rest_take R'' (N.of_nat (K * ZR))) as [R3|] eqn:HR; [|discriminate].
  injection H as <- <-.
  apply wtry_spec in HJ as (-> & HU & Hj).
  pose proof (lm_in _ _ _ _ _ _ _ HL HS) as E0.
  match goal with |- LB (denote ?x) _ _ =>
    assert (E1 : denote x = cfgR (den L0 0inf) (N.to_nat n) (enc (2 :: U ++ Ld)) (tc T *> den R' 0inf)) by exact E0;
    rewrite E1 end.
  unfold LB. rewrite lm_out_den.
  rewrite (strip_spec _ _ _ HW), den_app, (den_rcells W), (rest_take_spec _ _ _ HR), pushn_den.
  rewrite !Nat2N.id.
  match goal with |- context [N.to_nat (n + N.of_nat ?x)] => replace (N.to_nat (n + N.of_nat x)) with (3 * K + N.to_nat n) by lia end.
  pose proof (wres_sound U Ld T (rcells W) K Ld' T' z k0 (den L0 0inf) (N.to_nat n) (den R3 0inf) HU Hj) as J.
  destruct J as [t [Ht Hm]]. exists t. split; [exact Ht|exact Hm].
Qed.

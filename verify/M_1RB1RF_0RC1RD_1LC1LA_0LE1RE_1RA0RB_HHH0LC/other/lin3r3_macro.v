From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s4_sim lin3r3_junc.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition Epr : list run := [(S1,6%N);(S0,1%N);(S1,7%N)].
Definition Elr : list run := [(S1,12%N);(S0,1%N);(S1,2%N)].
Definition Evr : list run := [(S1,3%N);(S0,1%N);(S1,6%N)].
Definition WEr (E : list run) : list run := (S0,30%N) :: (S1,6%N) :: (S0,6%N) :: E.
Definition W1r (E : list run) : list run := (S0,2%N) :: E.
Definition rcells (W : list run) : list Sym := cellsR (map (fun '(b, k) => (b, N.to_nat k)) W).
Lemma repeat_lpowb (b : Sym) k : repeat b k = [b]^^k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat lpow]. rewrite IH. reflexivity. Qed.
Lemma den_rcells W r : den W r = rcells W *> r.
Proof.
  induction W as [|[b k] W IH]; [reflexivity|]. cbn [den rcells map cellsR flat_map].
  rewrite IH. unfold rcells, cellsR. rewrite Str_app_assoc, repeat_lpowb. reflexivity.
Qed.
Definition jtab (T : tailT) : list (list run * tailT) :=
  match T with
  | tE => [(WEr Epr, t1); (WEr Elr, t011); (WEr Evr, tE)]
  | t1 => [(W1r Epr, t0011); (W1r Elr, tE); (W1r Evr, t1)]
  | _ => []
  end.
Fixpoint findW (tab : list (list run * tailT)) (R' : list run) : option (list run * tailT * list run) :=
  match tab with
  | [] => None
  | (W, Te) :: tab' => match strip W R' with Some R'' => Some (W, Te, R'') | None => findW tab' R' end
  end.
Lemma findW_spec tab R' W Te R'' : findW tab R' = Some (W, Te, R'') -> R' = W ++ R''.
Proof.
  induction tab as [|[W0 T0] tab IH]; cbn [findW]; [discriminate|].
  destruct (strip W0 R') eqn:Hs.
  - intro H. injection H as <- <- <-. apply strip_spec. exact Hs.
  - exact IH.
Qed.
Fixpoint jtry (cnt : nat) (Ds : list nat) (L : nat) (T : tailT) (W : list Sym) (Te : tailT)
  : option (list nat * list nat * (nat * list nat * tailT * nat * N)) :=
  match cnt with
  | O => None
  | S c =>
    let a := length Ds - L in
    let U := firstn a Ds in
    let Ld := skipn a Ds in
    let next := if L <? length Ds then jtry c Ds (L + 2) T W Te else None in
    if forallb (fun x => x <=? 1) U then
      match jres Ld T W Te with Some x => Some (U, Ld, x) | None => next end
    else next
  end.
Lemma jtry_spec cnt : forall Ds L T W Te U Ld x, jtry cnt Ds L T W Te = Some (U, Ld, x) ->
  Ds = U ++ Ld /\ Forall (fun d => d <= 1) U /\ jres Ld T W Te = Some x.
Proof.
  induction cnt as [|c IH]; intros Ds L T W Te U Ld x H; cbn [jtry] in H; [discriminate|].
  destruct (forallb (fun x => x <=? 1) (firstn (length Ds - L) Ds)) eqn:Hf.
  - destruct (jres (skipn (length Ds - L) Ds) T W Te) eqn:Hj.
    + injection H as <- <- <-. split; [symmetry; apply firstn_skipn|]. split; [|exact Hj].
      apply Forall_forall. intros d Hd. rewrite forallb_forall in Hf. apply Nat.leb_le, Hf, Hd.
    + destruct (L <? length Ds); [|discriminate]. exact (IH _ _ _ _ _ _ _ _ H).
  - destruct (L <? length Ds); [|discriminate]. exact (IH _ _ _ _ _ _ _ _ H).
Qed.
Definition JTRIES : nat := 24.
Definition try_junc (c : rcfg) : option (rcfg * N) :=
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
            match findW (jtab T) R' with
            | None => None
            | Some (W, Te, R'') =>
              match jtry JTRIES Ds 7 T (rcells W) Te with
              | None => None
              | Some (U, Ld, (K, Ld', T', z, k)) =>
                match rest_take R'' (N.of_nat (K * ZR)) with
                | None => None
                | Some R3 => Some (lm_out L0 (n + N.of_nat (3 * K)) (enc (2 :: U ++ Ld')) T' (pushn S0 (N.of_nat z) R3), k)
                end
              end
            end
          | _ => None
          end
        end
      end
    end
  | _ => None
  end.
Theorem try_junc_sound : MSound try_junc.
Proof.
  intros c c' k H. destruct c as [[[q LL] s] RR]. destruct q; try discriminate. destruct s; try discriminate.
  cbn [try_junc] in H.
  destruct (left_split LL) as [[n L0]|] eqn:HL; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [R'|] eqn:HS; [|discriminate].
  destruct Dg as [|[|[|[|d]]] Ds]; try discriminate.
  destruct (findW (jtab T) R') as [[[W Te] R'']|] eqn:HW; [|discriminate].
  destruct (jtry JTRIES Ds 7 T (rcells W) Te) as [[[U Ld] [[[[K Ld'] T'] z] k0]]|] eqn:HJ; [|discriminate].
  destruct (rest_take R'' (N.of_nat (K * ZR))) as [R3|] eqn:HR; [|discriminate].
  injection H as <- <-.
  apply jtry_spec in HJ as (-> & HU & Hj).
  pose proof (lm_in _ _ _ _ _ _ _ HL HS) as E0.
  match goal with |- LB (denote ?x) _ _ =>
    assert (E1 : denote x = cfgR (den L0 0inf) (N.to_nat n) (enc (2 :: U ++ Ld)) (tc T *> den R' 0inf)) by exact E0;
    rewrite E1 end.
  unfold LB. rewrite lm_out_den.
  rewrite (findW_spec _ _ _ _ _ HW), den_app, (den_rcells W), (rest_take_spec _ _ _ HR), pushn_den.
  rewrite !Nat2N.id.
  match goal with |- context [N.to_nat (n + N.of_nat ?x)] => replace (N.to_nat (n + N.of_nat x)) with (3 * K + N.to_nat n) by lia end.
  pose proof (jres_sound U Ld T (rcells W) Te K Ld' T' z k0 (den L0 0inf) (N.to_nat n) (den R3 0inf) HU Hj) as J.
  destruct J as [t [Ht Hm]]. exists t. split; [exact Ht|exact Hm].
Qed.

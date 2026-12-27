(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith Lia.
From BusyCoq Require BB62 Helper.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure.
From L3 Require lin3r3_win lin3s7_blk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3r3_junc.
Import Individual62 ES_v3 lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3b2_rle lin3r3_win List Arith Lia NArith Bool ListNotations.
Local Open Scope nat_scope.
Definition cellsR (L : list (Sym * nat)) : list Sym := flat_map (fun '(b, k) => repeat b k) L.
Fixpoint zrun (c : list Sym) (d : nat) : nat * list Sym :=
  match c with S0 :: c' => zrun c' (S d) | _ => (d, c) end.
Fixpoint cdig (fuel : nat) (cs : list Sym) (acc : list nat) : list nat * list Sym :=
  match fuel with
  | O => (rev acc, cs)
  | S f => let '(d, c1) := zrun cs 0 in
           match c1 with S1 :: S1 :: S1 :: c2 => cdig f c2 (d :: acc) | _ => (rev acc, cs) end
  end.
Fixpoint zcount (c : list Sym) : option nat :=
  match c with [] => Some 0 | S0 :: c' => option_map S (zcount c') | _ => None end.
Definition tailz (c : list Sym) : option (tailT * nat) :=
  let mk T c' := match zcount c' with Some z => Some (T, z) | None => None end in
  match c with
  | S1 :: S1 :: c' => mk t11 c'
  | S1 :: c' => mk t1 c'
  | S0 :: S1 :: S1 :: c' => mk t011 c'
  | S0 :: S0 :: S1 :: S1 :: c' => mk t0011 c'
  | c' => mk tE c'
  end.
Definition cparse (c : list Sym) : option (list nat * tailT * nat) :=
  let '(Ds, rest) := cdig (length c) c [] in
  match tailz rest with Some (T, z) => Some (Ds, T, z) | None => None end.
Fixpoint syml_eqb (a b : list Sym) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => sym_eqb x y && syml_eqb a' b'
  | _, _ => false
  end.
Lemma syml_eqb_eq a : forall b, syml_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply sym_eqb_true in H1. subst. f_equal. apply IH, H2.
Qed.
Definition tps (a b : nat) : option ps :=
  match a, b with
  | 1, 0 => Some pA | 1, 1 => Some pB | 1, 2 => Some pBp
  | 0, 0 => Some pC | 0, 1 => Some pD | 0, 2 => Some pDp | _, _ => None end.
Fixpoint topairs (Ds : list nat) : option (list ps) :=
  match Ds with
  | [] => Some []
  | a :: b :: Ds' => match tps a b, topairs Ds' with Some x, Some w => Some (x :: w) | _, _ => None end
  | _ => None
  end.
Fixpoint okWb (w : list ps) : bool :=
  match w with
  | [] => true
  | x :: v => okWb v && match x with
                       | pDp | pBp => match v with [] => true | _ => false end
                       | pA => (valW v + 2 <=? LpN (length v))%N
                       | _ => true end
  end.
Definition tlo (T : tailT) : option nat := match T with t11 => Some 0 | t011 => Some 1 | t0011 => Some 2 | _ => None end.
Definition lpw (Ds : list nat) (T : tailT) : option (list nat * list ps) :=
  let core := match tlo T with
              | Some lo => Some (Ds ++ [lo])
              | None => match rev Ds with 0 :: Rr => Some (rev Rr) | _ => None end end in
  match core with
  | None => None
  | Some c => if Nat.even (length c) then match topairs c with Some w => Some ([], w) | None => None end
              else match c with x :: c' => match topairs c' with Some w => Some ([x], w) | None => None end
                                | [] => None end
  end.
Definition tEq (a b : tailT) : bool :=
  match a, b with tE, tE | t1, t1 | t11, t11 | t011, t011 | t0011, t0011 => true | _, _ => false end.
Definition canonL (Ds : list nat) (T Texp : tailT) : bool :=
  tEq T Texp && match lpw Ds T with
                | Some (xs, w) => forallb (fun x => x <=? 1) xs && okWb w
                | None => false end.
Definition ZR : nat := 8.
Fixpoint jfind (f k : nat) (Texp : tailT) (Lc : list Sym) : option nat :=
  let ok := match cparse Lc with Some (Ds, T, _) => canonL Ds T Texp && (1 <=? k) | None => false end in
  if ok then Some k else
  match f with
  | O => None
  | S f' => match lwin Lc ZR with Some (Lc', _) => jfind f' (S k) Texp Lc' | None => None end
  end.
Definition KMAX : nat := 64.
Definition jres (Ld : list nat) (T : tailT) (W : list Sym) (Texp : tailT) : option (nat * list nat * tailT * nat * N) :=
  let Lc0 := flat (enc Ld) ++ tc T ++ W in
  match jfind KMAX 0 Texp Lc0 with
  | None => None
  | Some K =>
    match lwinK K ZR Lc0 with
    | None => None
    | Some (Lc, k) =>
      match cparse Lc with
      | None => None
      | Some (Ld', T', z) =>
        if syml_eqb (flat (enc Ld') ++ tc T' ++ repeat S0 z) Lc && canonL Ld' T' Texp
        then Some (K, Ld', T', z, k) else None
      end
    end
  end.
Lemma repeat_lpow0 k : repeat S0 k = [S0]^^k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat lpow]. rewrite IH. reflexivity. Qed.
Theorem jres_sound U Ld T W Texp K Ld' T' z k l0 n r :
  Forall (fun x => x <= 1) U -> jres Ld T W Texp = Some (K, Ld', T', z, k) ->
  LBw (cfgR l0 n (enc (2 :: U ++ Ld)) (tc T *> W *> [S0]^^(K * ZR) *> r))
      (cfgR l0 (3 * K + n) (enc (2 :: U ++ Ld')) (tc T' *> [S0]^^z *> r)) k.
Proof.
  intros HU H. unfold jres in H.
  destruct (jfind KMAX 0 Texp (flat (enc Ld) ++ tc T ++ W)) as [K0|]; [|discriminate].
  destruct (lwinK K0 ZR (flat (enc Ld) ++ tc T ++ W)) as [[Lc k0]|] eqn:HK; [|discriminate].
  destruct (cparse Lc) as [[[Ld0 T0] z0]|]; [|discriminate].
  destruct (syml_eqb (flat (enc Ld0) ++ tc T0 ++ repeat S0 z0) Lc && canonL Ld0 T0 Texp) eqn:Hc; [|discriminate].
  injection H as <- <- <- <- <-. apply andb_prop in Hc as [Hc _]. apply syml_eqb_eq in Hc.
  pose proof (win_rounds U K0 ZR _ _ _ l0 n r HU HK) as W0.
  rewrite <- Hc in W0. rewrite <- !app_assoc in W0.
  change (2 :: U ++ Ld) with ((2 :: U) ++ Ld). change (2 :: U ++ Ld0) with ((2 :: U) ++ Ld0).
  rewrite !enc_app, !cfgR_cells_l. rewrite <- !repeat_lpow0, <- !Str_app_assoc.
  rewrite <- !app_assoc. exact W0.
Qed.
End lin3r3_junc.

Module lin3r3_macro.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s4_sim lin3r3_junc.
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
End lin3r3_macro.

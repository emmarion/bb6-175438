From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3b2_rle lin3r3_win.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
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

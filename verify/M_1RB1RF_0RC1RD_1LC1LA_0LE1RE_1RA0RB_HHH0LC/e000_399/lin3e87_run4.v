From BusyCoq Require BB62.
From L3 Require lin3e1b_fastphi2 lin3s2_level0.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b2_rle lin3b1_jump lin3d24_leftend.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e50_sweep lin3b2_sim lin3s14_ltape lin3e50_link lin3s11_tape lin3s3_ret lin3c7_h2 lin3e87_run.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Definition viewE4 (z : lscfg) (Fm : fam) (s n : N) (Kp : list nat) (np : N) (K : list N) : bool :=
  match z with
  | (((C, LL, S1, RR), []), []) =>
    match left_split LL with
    | Some (n', L0) =>
        let k := (2 * length Kp)%nat in
        (n' =? n) && lin3s2_level0.runs_eqb (firstn k L0) (stackN (map N.of_nat Kp)) &&
        match left_split (skipn k L0) with
        | Some (np', L2) => (np' =? np) && lin3s2_level0.runs_eqb L2 (stackN K ++ KAR)
        | None => false
        end &&
        (let ph := phiFNH2 Fm s in
         match strip (rle_cells (S0 :: flat (enc (fst ph)) ++ tc (snd ph))) RR with Some R' => blankR R' | None => false end)
    | None => false
    end
  | _ => false
  end.
Lemma map_to_of (Kp : list nat) : map N.to_nat (map N.of_nat Kp) = Kp.
Proof. rewrite map_map. rewrite <- (map_id Kp) at 2. apply map_ext. intro a. apply Nat2N.id. Qed.
Theorem viewE4_ok z Fm s n Kp np K : viewE4 z Fm s n Kp np K = true ->
  sdenL z = rden (Fm, s, n) (ls (ls 0inf (map N.to_nat K ++ lin3d24_leftend.KA)) (Kp ++ [O; N.to_nat np])) 0inf.
Proof.
  destruct z as [[[[[q LL] hs] RR] Z] ZL]. unfold viewE4.
  destruct q; try discriminate. destruct hs; try discriminate. destruct Z; try discriminate. destruct ZL; try discriminate.
  destruct (left_split LL) as [[n' L0]|] eqn:E1; [|discriminate].
  cbv zeta. rewrite phiFNH2_eq, lin3e1b_fastphi2.phiFNW2_eq.
  destruct (left_split (skipn (2 * length Kp) L0)) as [[np' L2]|] eqn:E3; [|rewrite andb_false_r; discriminate].
  destruct (strip _ RR) as [R'|] eqn:E2; [|rewrite andb_false_r; discriminate].
  intro H. apply andb_prop in H as [H HB]. apply andb_prop in H as [H H3]. apply andb_prop in H as [Hn HL].
  apply andb_prop in H3 as [Hnp HL2].
  apply N.eqb_eq in Hn, Hnp. apply lin3s2_level0.runs_eqb_eq in HL, HL2. subst n' np' L2.
  rewrite (reg_in _ _ _ _ _ _ _ _ _ E1 E2). cbn [matL matI den].
  rewrite (blankR_den _ HB).
  rewrite <- (firstn_skipn (2 * length Kp) L0), HL, stackN_den, map_to_of.
  rewrite (left_split_gen _ _ _ _ E3), stackN_den, KAR_den, <- ls_app3.
  rewrite (ls_app3 _ Kp). reflexivity.
Qed.

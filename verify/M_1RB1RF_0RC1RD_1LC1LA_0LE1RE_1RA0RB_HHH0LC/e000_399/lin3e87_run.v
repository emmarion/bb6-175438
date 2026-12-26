From BusyCoq Require BB62.
From L3 Require lin3e1b_fastphi2 lin3s2_level0.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b2_rle lin3b1_jump lin3d24_leftend.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e50_sweep lin3b2_sim lin3s14_ltape lin3e50_link lin3s11_tape lin3s3_ret.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Fixpoint blankR (R : list run) : bool := match R with [] => true | (S0, _) :: R' => blankR R' | _ => false end.
Lemma blankR_den R : blankR R = true -> den R 0inf = 0inf.
Proof.
  induction R as [|[b a] R IH]; [reflexivity|]. destruct b; cbn [blankR]; [|discriminate].
  intro H. cbn [den]. rewrite (IH H). apply lin3b2_rle.zeros_inf.
Qed.
Definition viewE (z : lscfg) (Fm : fam) (s n : N) (K : list N) : bool :=
  match z with
  | (((C, LL, S1, RR), []), []) =>
    match left_split LL with
    | Some (n', L0) =>
        (n' =? n) && lin3s2_level0.runs_eqb L0 (stackN K ++ KAR) &&
        (let ph := lin3e1b_fastphi2.phiFNW2 Fm s in
         match strip (rle_cells (S0 :: flat (enc (fst ph)) ++ tc (snd ph))) RR with Some R' => blankR R' | None => false end)
    | None => false
    end
  | _ => false
  end.
Theorem viewE_ok z Fm s n K : viewE z Fm s n K = true ->
  sdenL z = rden (Fm, s, n) (ls 0inf (map N.to_nat K ++ lin3d24_leftend.KA)) 0inf.
Proof.
  destruct z as [[[[[q LL] hs] RR] Z] ZL]. unfold viewE.
  destruct q; try discriminate. destruct hs; try discriminate. destruct Z; try discriminate. destruct ZL; try discriminate.
  destruct (left_split LL) as [[n' L0]|] eqn:E1; [|discriminate].
  cbv zeta. rewrite lin3e1b_fastphi2.phiFNW2_eq.
  destruct (strip _ RR) as [R'|] eqn:E2; [|rewrite andb_false_r; discriminate].
  intro H. apply andb_prop in H as [H HB]. apply andb_prop in H as [Hn HL].
  apply N.eqb_eq in Hn. apply lin3s2_level0.runs_eqb_eq in HL. subst n' L0.
  rewrite (reg_in _ _ _ _ _ _ _ _ _ E1 E2). cbn [matL matI den].
  rewrite (blankR_den _ HB), stackN_den, KAR_den, <- ls_app3. reflexivity.
Qed.

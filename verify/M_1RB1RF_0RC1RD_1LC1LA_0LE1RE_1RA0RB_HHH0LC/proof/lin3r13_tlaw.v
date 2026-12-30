From L3 Require Import b2_to_s3_walk c1_to_s8_bor e0_to_e0_fastphi.
From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk.
Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s7_child lin3s8_bor.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Theorem fastStep8_facts P rho D b G k1 rho2 D2 : InvB P rho D b -> fastStep8 P rho D b G = Some (k1, rho2, D2) ->
  D <= 3 * rho /\ D2 <= 3 * rho2 /\ G + 2 <= 3 * rho - D + bD b /\
  3 * rho2 - D2 = 4 * (3 * rho - D + bD b - (G + 2)) /\
  D + 2 <= D2 + bD b /\ 3 * k1 + D2 + bD b = G + 2 + D.
Proof.
  intros HI. unfold fastStep8.
  destruct (regularGap G) as [[Lg e]|] eqn:Eg; [|discriminate].
  destruct (N.shiftr _ _) as [|p] eqn:Et; [discriminate|]. cbv zeta.
  destruct (critb8 _ _); [|discriminate].
  intro E. apply lin3b2_rle.Some_pair_inj in E as [E <-]. apply pair_equal_spec in E as [<- <-].
  destruct (loan_words _ _ _ _ _ _ _ _ HI Eg Et) as
    (W & W' & _ & _ & _ & _ & _ & Hv' & HD' & _ & _ & _ & E & H).
  destruct HI as (w & _ & _ & _ & Hv & HD & _).
  pose proof (T_rel (w ++ [b])) as T. rewrite Hv, HD in T.
  pose proof (T_rel W') as T'. rewrite HD' in T'. repeat split; lia.
Qed.
Fixpoint fsRun (P : nat) (rho D : N) (b : ps) (gs : list N) : option (N * N * N) :=
  match gs with
  | [] => Some (0, rho, D)
  | G :: gs' =>
    match fastStep8 P rho D b G with
    | Some (k1, rho2, D2) =>
      match fsRun (S P) rho2 D2 pDp gs' with
      | Some (k, rho', D') => Some (k1 + k, rho', D')
      | None => None
      end
    | None => None
    end
  end.
Local Open Scope Z_scope.
Fixpoint regGaps (p0 m : nat) : list N :=
  match m with O => [] | S m' => (6 * LpN p0)%N :: regGaps (Nat.pred p0) m' end.
Lemma LpN_Z p : 6 * Z.of_N (LpN p) + 2 = 2 * 4 ^ Z.of_nat (S p).
Proof.
  pose proof (LpN_q p) as H. apply (f_equal Z.of_N) in H. rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow in H.
  rewrite nat_N_Z in H. change (Z.of_N 3) with 3%Z in H. change (Z.of_N 1) with 1%Z in H.
  change (Z.of_N 4) with 4%Z in H. lia.
Qed.
Local Close Scope Z_scope.

(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk e0_to_e0_fastphi e15_to_e17_bval e17_to_e54_endl r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e50_sweep.
Import lin3t_round lin3k_phi lin3b1_jump.
Definition rst : Type := (fam * N * N)%type.
Definition rden (st : rst) (l r : side) : Q * tape :=
  let '(Fm, s, n) := st in cfgR l (N.to_nat n) (enc (fst (phiFN Fm s))) (tc (snd (phiFN Fm s)) *> r).
End lin3e50_sweep.

Module lin3e58_eb.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3s7_blk lin3e15_psi lin3e15_cross
 lin3e50_sweep lin3e51_wakef.
Local Open Scope nat_scope.
Definition cOvn (Pb : nat) : nat := if snd (rnd (blk Pb 0)) then 4 else 0.
Lemma cOvn_spec Pb : roundT (enc (phiE Pb 0)) t1 = Some (enc (3 :: dg (blk Pb (Lp Pb - 1)) ++ [0]), t1, cOvn Pb).
Proof.
  destruct (rnd_blk Pb 0 (Lp_pos Pb)) as [e He].
  pose proof (bridge [] (blk Pb 0) t1 (Forall_nil _) (or_intror eq_refl)) as HB. rewrite He in HB. cbn [app] in HB.
  unfold cOvn. rewrite He. cbn [snd]. unfold phiE. exact HB.
Qed.
Lemma wov_fzB p r : 1 <= p ->
  [S1;S1;S1;S1;S1;S1;S1] *> rs (enc (dg (blk (S p) (Lp (S p) - 1)) ++ [0])) r = fzB p r.
Proof.
  intro Hp. unfold fzB. pose proof (fzr_eq p) as E. pose proof (lin3c1_entry.Lp_ge5 p Hp) as H5.
  unfold phiO in E.
  replace (2 * Lp p - 1 =? 0) with false in E by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 1 <=? Lp p) with false in E by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) in E by lia.
  cbn [enc dt repeat app] in E. injection E as E.
  cbn [Lp]. rewrite (lin3k_phi.blkS_A p (4 * Lp p + 1 - 1)) by lia.
  replace (4 * Lp p + 1 - 1 - 3 * Lp p - 2) with (Lp p - 2) by lia.
  cbn [dg pdig app enc dt repeat]. rewrite E. reflexivity.
Qed.
Local Open Scope N_scope.
Definition cOvN (Pb : nat) : N := if snd (rnd (blkFast Pb 0)) then 4 else 0.
Lemma cOvN_eq Pb : cOvN Pb = N.of_nat (cOvn Pb).
Proof.
  unfold cOvN, cOvn. rewrite blkFast_eq. change 0 with (N.of_nat 0). rewrite blkN_eq.
  destruct (snd (rnd (blk Pb 0))); reflexivity.
Qed.
Theorem ovf1 Pb rho l K n g r : (1 <= Pb)%nat -> rho < LpN (S Pb) ->
  cfgR (ls l K) (N.to_nat n) (enc (fst (phiFN (FE (S Pb) t1) rho)))
       (tc t1 *> [S0]^^(N.to_nat (usedFN (FE (S Pb) t1) rho rho + cOvN (S Pb) + g)) *> r) -[tm]->+
  CHr l K (repeat Tp (N.to_nat (3 * rho + n + 4))) (fzB Pb ([S1] *> [S0]^^(N.to_nat g) *> r)).
Proof.
  intros Hp Hr. set (F := FE (S Pb) t1).
  assert (HF : famOK F) by (right; reflexivity).
  destruct (phi_jump_N F rho rho (usedFN F rho rho + cOvN (S Pb) + g) (ls l K) (N.to_nat n) r HF
              ltac:(cbn [maxSN F]; lia) ltac:(lia) ltac:(lia)) as (t & _ & Rj).
  replace (rho - rho) with (N.of_nat 0) in Rj by lia. rewrite phiFN_eq in Rj. cbn [phiF fst snd] in Rj.
  replace (usedFN F rho rho + cOvN (S Pb) + g - usedFN F rho rho) with (cOvN (S Pb) + g) in Rj by lia.
  eapply evstep_progress_trans; [exact (without_counter _ _ _ _ Rj)|].
  rewrite cOvN_eq. replace (N.to_nat (N.of_nat (cOvn (S Pb)) + g)) with (cOvn (S Pb) + N.to_nat g)%nat by lia.
  rewrite lpow_add, Str_app_assoc.
  eapply progress_trans; [exact (roundT_sound _ _ _ _ _ (ls l K) (3 * N.to_nat rho + N.to_nat n)%nat _ (cOvn_spec (S Pb)))|].
  change (enc (3 :: dg (blk (S Pb) (Lp (S Pb) - 1)) ++ [0])%nat) with (Tp :: Tp :: T1 :: enc (dg (blk (S Pb) (Lp (S Pb) - 1)) ++ [0])%nat).
  rewrite cfgR_is_cfgr_w.
  pose proof (lin3w_episodes.ovf_pp_wipe l K (3 + (3 * N.to_nat rho + N.to_nat n))%nat
                (enc (dg (blk (S Pb) (Lp (S Pb) - 1)) ++ [0])%nat) (tc t1 *> [S0]^^(N.to_nat g) *> r)) as R.
  rewrite (wov_fzB Pb _ Hp) in R.
  replace (N.to_nat (3 * rho + n + 4)) with (S (3 + (3 * N.to_nat rho + N.to_nat n)))%nat by lia. exact R.
Qed.
End lin3e58_eb.

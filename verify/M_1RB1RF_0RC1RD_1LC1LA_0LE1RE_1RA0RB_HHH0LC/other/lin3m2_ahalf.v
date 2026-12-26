From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3c3_marker lin3d28_aend.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Lemma len_flat X : length (flat X) = rl X.
Proof.
  induction X as [|x X IH]; [reflexivity|]. unfold flat in *. cbn [flat_map rl].
  rewrite length_app, rl_rc, IH. reflexivity.
Qed.
Definition cOv (Pb : nat) : nat := match roundT (enc (phiE Pb 0)) tE with Some (_, _, c) => c | None => 0 end.
Definition WOv (Pb : nat) : list Sym := [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (blk Pb (Lp Pb - 1)) ++ [0])).
Lemma cOv_spec Pb : cOv Pb <= 4 /\
  roundT (enc (phiE Pb 0)) tE = Some (enc (3 :: dg (blk Pb (Lp Pb - 1)) ++ [0]), tE, cOv Pb).
Proof. destruct (ovfE4 Pb tE (or_introl eq_refl)) as (c & Hc & HO). unfold cOv. rewrite HO. auto. Qed.
Theorem bc_ovf_x Pb rho l K n g r : rho < Lp Pb ->
  cfgR (ls l K) n (enc (phiE Pb rho)) (tc tE *> [S0]^^(usedF (FE Pb tE) rho rho + cOv Pb + g) *> r) -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + n)))) (WOv Pb *> [S0]^^g *> r).
Proof.
  intro Hr. destruct (cOv_spec Pb) as (Hc & HO).
  assert (HF : famOK (FE Pb tE)) by (left; reflexivity).
  destruct (phi_jump (FE Pb tE) rho rho (cOv Pb + g) (ls l K) n r HF ltac:(cbn [maxS]; lia) (le_n rho)) as [t [_ Ht]].
  replace (rho - rho) with 0 in Ht by lia. cbn [phiF fst snd] in Ht.
  rewrite <- Nat.add_assoc.
  eapply evstep_progress_trans; [apply (without_counter _ _ _ _ Ht)|].
  rewrite (zeros_split (cOv Pb)).
  eapply progress_trans; [exact (roundT_sound _ _ _ _ _ (ls l K) (3 * rho + n) ([S0]^^g *> r) HO)|].
  change (enc (3 :: dg (blk Pb (Lp Pb - 1)) ++ [0])) with (Tp :: Tp :: T1 :: enc (dg (blk Pb (Lp Pb - 1)) ++ [0])).
  rewrite cfgR_is_cfgr_w. unfold WOv. rewrite Str_app_assoc, <- rs_flat.
  exact (lin3w_episodes.ovf_pp_wipe l K (3 + (3 * rho + n)) _ ([S0]^^g *> r)).
Qed.

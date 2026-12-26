From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3w_wipe lin3w_episodes lin3d26_debris lin3d26_walk lin3d27_death lin3d31_child lin3e13_turn lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e78_old.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e19_can lin3r20_jumpc lin3d38_level0.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fresh ka i := Bk (P0K ka) (dK ka) (GK ka 0) i.
Lemma birth ka i : rnd (snd (lin3e78_old.chk ka i)) = (fresh ka i,false,true).
Proof.
  unfold lin3e78_old.chk, fresh, Bk, Wk. cbn [snd].
  apply rnd_chW; [apply NF_lowW|unfold hk, lin3e19_can.hOf; match goal with |- N.to_nat (1 - ?x)%N <= _ => destruct x as [|[]]; repeat constructor end].
Qed.
Lemma thaw W B l n r : rnd W = (B,false,true) ->
  cfgR l n (chX W) ([S0]^^4 *> r) -[tm]->+ cfgR l (3+n) (chX B) r.
Proof.
  intro H. pose proof (bridge [] W tE (Forall_nil _) (or_introl eq_refl)) as T.
  rewrite H in T. cbn [app addLast] in T. exact (roundT_sound _ _ _ _ _ l n r T).
Qed.
Definition trainD p r := trainR (dgaps p ++ [6]) r.
Lemma open_gap p r :
  rs (tl0 (fw (dstk (Mdeath (S p) 2)) (repeat Tp 7))) r =
    [S0]^^4 *> [S0]^^(6 * Lp (S p) - 4) *> trainD p r.
Proof.
  pose proof (rs_tl0r (fw (dstk (Mdeath (S p) 2)) (repeat Tp 7)) r
     (startsPO'_fw _ (repeat Tp 7) eq_refl)) as H.
  rewrite Mdeath_cons, fw_dstk_rs, map_S_Mdeath in H.
  change (tl0 (repeat Tp 7)) with (repeat Tp 6) in H.
  rewrite rs_rep_nil in H. unfold trainD. rewrite trainR_app.
  pose proof (Lp_pos (S p)) as P.
  replace (2 + (3 + (3 * (2 * Lp (S p) - 2) + 2))) with (S (4 + (6 * Lp (S p) - 4))) in H by lia.
  rewrite Mdeath_cons. exact (f_equal (@Streams.tl Sym) (eq_sym H)).
Qed.
Definition atFirst ka i l r :=
  cfgR l (3 + fst (lin3e78_old.chk ka i)) (chX (fresh ka i))
     ([S0]^^(6 * Lp (P0K ka) - 4) *> trainD (P0K ka - 1) r).
Theorem open_chunk ka i l r :
  CHr (resL l (fst (lin3e78_old.chk ka i)) (snd (lin3e78_old.chk ka i)))
    (dstk (Mdeath (P0K ka) 2)) (repeat Tp 7) r -[tm]->+ atFirst ka i l r.
Proof.
  unfold atFirst.
  eapply evstep_progress_trans; [apply chunk_walk; [apply dstk_ge2|reflexivity]|].
  assert (H : 1 <= P0K ka) by (unfold P0K; lia).
  destruct (P0K ka) as [|p]; [lia|].
  rewrite open_gap; replace (S p - 1) with p by lia. apply thaw. apply birth.
Qed.

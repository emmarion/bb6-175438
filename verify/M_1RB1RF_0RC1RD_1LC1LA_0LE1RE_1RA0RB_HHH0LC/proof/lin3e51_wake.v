From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c3_to_d28_climb e48_to_e88_norm.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3r6_desc lin3c2_coll lin3e50_btrain lin3e51_blife.
From Coq Require Import List Arith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint wtl (q : nat) : list rt :=
  match q with O => repeat Tp 5 ++ [T1; T0; T1; T0] | S q' => repeat Tp (6 * Lp (S q') - 1) ++ T1 :: T0 :: wtl q' end.
Fixpoint dts (q : nat) : list nat := match q with O => [] | S q' => 6 * Lp q' :: dts q' end.
Lemma walk_dstk q : walk (dstk q) [T1] = Some (Tp :: wtl q).
Proof.
  induction q as [|q IH]; [reflexivity|].
  cbn [dstk]. rewrite walk_app, IH. pose proof (Lp_pos (S q)) as HL.
  assert (G2 : 2 <= gtok (S q)) by (unfold gtok; lia).
  cbn [walk nz andb]. replace (2 <=? gtok (S q)) with true by (symmetry; apply Nat.leb_le; exact G2).
  cbn [Nat.leb andb]. unfold wstep. cbn [Nat.sub repeat app tl0 nz wtl].
  replace (gtok (S q) - 2) with (S (6 * Lp (S q) - 1)) by (unfold gtok; lia). reflexivity.
Qed.
Lemma zeros_S k (x : side) : [S0]^^k *> S0 >> x = [S0]^^(S k) *> x.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [lpow Str_app app] in *. rewrite IH. reflexivity. Qed.
Lemma rs_wtl q r : rs (wtl q) ([S1] *> r) = [S0]^^(6 * Lp q) *> trainR (dts q) (Db *> r).
Proof.
  induction q as [|q IH]; [reflexivity|].
  cbn [wtl dts trainR]. rewrite rs_repP. cbn [rs rc]. rewrite IH. pose proof (Lp_pos (S q)) as HL.
  change ([S0; S1; S1; S1] *> [S1; S1; S1] *> [S0]^^(6 * Lp q) *> trainR (dts q) (Db *> r))
    with (S0 >> mk6 *> [S0]^^(6 * Lp q) *> trainR (dts q) (Db *> r)).
  rewrite zeros_S. replace (S (6 * Lp (S q) - 1)) with (6 * Lp (S q)) by lia. reflexivity.
Qed.
Section WK.
Variable U : list nat.
Hypothesis HU : Forall (fun x => x <= 1) U.
Definition rgw (w : list ps) : list rt := enc ((2 :: U) ++ dg w ++ [0]).
Lemma sweep_word X w1 c1 e1 l n r : ~ In pBp X -> rndc false X = (w1, c1, e1) ->
  cfgR l n (rgw X) r -[tm]->+ CBr (base l (3 + n)) (stk ((addLast c1 (1 :: U) ++ dg w1) ++ [0])) [] r.
Proof.
  intros Hb E. unfold rgw.
  change (enc ((2 :: U) ++ dg X ++ [0])) with (Tp :: T1 :: enc (U ++ dg X ++ [0])).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  apply sweepE_end. rewrite !enc_app. change [3] with (stk [1]). rewrite sw01 by exact HU. cbn [app].
  rewrite (sw_pairs X (1 :: U) _) by (discriminate || exact Hb). rewrite E.
  cbn [enc dt app sweepE]. rewrite stk_snoc. reflexivity.
Qed.
Section Life.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)).
Variables (N g : nat).
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12.
Lemma life_walk D l m r : D <> [] ->
  CBr (base l m) (stk D) [] ([S0] *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [1]))) ([S0]^^(6 * Lp p) *> trainR (dts p) (Db *> [S0]^^g *> r)).
Proof.
  intro HD.
  eapply evstep_trans; [exact (Blife p Y Hp EY (base l m) (stk D) N g r HN)|].
  assert (HW : walk (dstk p ++ 3 :: stk D) [T1] = Some (enc (inc_head (D ++ [1])) ++ wtl p)).
  { rewrite walk_app, walk_dstk. change (3 :: stk D) with ((1 + 2) :: stk D). rewrite <- stk_snoc.
    rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ [] (or_introl eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app, rs_wtl. apply evstep_refl.
Qed.
End Life.
End WK.

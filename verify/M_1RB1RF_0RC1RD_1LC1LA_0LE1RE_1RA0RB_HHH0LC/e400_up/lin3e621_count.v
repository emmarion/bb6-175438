From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_frzv.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma count_preV_core D0 B lo g m : Forall (fun x => x <= 1) D0 -> lo <= 2 -> 1 <= g <= 3 -> Inv (B ++ [lo; 0]) -> potD 1 (B ++ [lo; 0]) <= m ->
  exists j l K1c B' lo', j <= m /\ l <= 1 /\ AK (0 :: l :: K1c) /\ st (0 :: l :: K1c) = fin (B ++ [lo; 0]) /\ length K1c = length B /\
    potD 1 (rev (0 :: l :: K1c)) <= m /\
    mcontact (enc (2 :: D0 ++ B')) (tailOf lo') g = Some (enc (2 :: D0 ++ rev K1c ++ vdg l g), vT g, vc g) /\
    forall l0 n r, cfgR l0 n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: D0 ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros H0 Hlo Hg HI Hm.
  assert (Hne : B ++ [lo; 0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT D0 m (B ++ [lo; 0]) Hm HI Hne) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_V D0 H0 _ _ _ P0 _ _ eq_refl Hlo) as (B' & lo' & EB & Hl' & R).
  assert (E' : dsc [] ((D0 ++ B') ++ [lo'; 0]) = DEnd (K1 ++ rev D0)).
  { rewrite <- app_assoc, <- EB, (dsc_push D0 H0 [] D'), app_nil_r. exact P5. }
  assert (LD : length D' = length B + 2) by (rewrite P3, length_app; cbn [length]; lia).
  destruct (vend _ _ _ g Hl' E') as (l & Kc & Ks & EK & Hl & HS & HM).
  destruct K1 as [|k [|k2 K1c]]; [cbn [length] in P8; lia|cbn [length] in P8; lia|].
  cbn [app] in EK. injection EK as -> -> EK.
  exists j, l, K1c, B', lo'. split; [exact Hj|]. split; [exact Hl|]. split; [exact P6|]. split; [congruence|].
  split; [cbn [length] in P8; lia|]. split; [lia|]. split; [|exact R].
  change (enc (2 :: D0 ++ B')) with (Tp :: T1 :: enc (D0 ++ B')). cbn [mcontact]. rewrite HS, HM, (v2W_walk l g Kc Hl Hg).
  rewrite <- EK, rev_app_distr, rev_involutive, <- app_assoc. reflexivity.
Qed.
Lemma count_preV00 B m : Inv (B ++ [0; 0]) -> potD 1 (B ++ [0; 0]) <= m ->
  exists j K1c B' lo', j <= m /\ AK (0 :: 0 :: K1c) /\ st (0 :: 0 :: K1c) = fin (B ++ [0; 0]) /\ length K1c = length B /\
    potD 1 (rev (0 :: 0 :: K1c)) <= m /\
    mcontact (enc (2 :: B')) (tailOf lo') 1 = Some (enc (2 :: rev K1c ++ [2]), t1, 0) /\
    forall l0 n r, cfgR l0 n (enc (2 :: B)) (tc t11 *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: B')) (tc (tailOf lo') *> r).
Proof.
  intros HI Hm.
  assert (Hne : B ++ [0; 0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT [] m (B ++ [0; 0]) Hm HI Hne) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_V [] ltac:(constructor) _ _ _ P0 _ _ eq_refl ltac:(lia)) as (B' & lo' & EB & Hl' & R).
  destruct (tch_last00 [] _ _ _ P0 B eq_refl) as (B2 & EB2).
  cbn [rev] in P5. rewrite app_nil_r in P5.
  assert (E' : dsc [] (B' ++ [lo'; 0]) = DEnd K1) by (rewrite <- EB; exact P5).
  assert (LD : length D' = length B + 2) by (rewrite P3, length_app; cbn [length]; lia).
  destruct (vend _ _ _ 1 Hl' E') as (l & Kc & Ks & EK & Hl & HS & HM).
  assert (E2 : exists K', K1 = 0 :: 0 :: K') by (rewrite EB2 in P5; exact (dsc_end00 _ _ _ P5)).
  destruct E2 as (K' & EK2). rewrite EK2 in EK. injection EK as <- <-.
  subst K1.
  exists j, K', B', lo'. split; [exact Hj|]. split; [exact P6|]. split; [congruence|].
  split; [cbn [length] in P8; lia|]. split; [lia|]. split; [|exact R].
  change (enc (2 :: B')) with (Tp :: T1 :: enc B'). cbn [mcontact]. rewrite HS, HM, (v2W_walk 0 1 K' ltac:(lia) ltac:(lia)).
  reflexivity.
Qed.
Lemma count_preP2 B m T : Inv (B ++ [2]) -> potD 1 (B ++ [2]) <= m ->
  exists j K3 D', j <= m /\ AK (0 :: K3) /\ st (0 :: K3) = fin (B ++ [2]) /\ length K3 = length B /\ potD 1 (rev (0 :: K3)) <= m /\
    sweepE [3] (enc D') = End (stkL (0 :: K3)) /\
    forall l n r, cfgR l n (enc (2 :: B ++ [2])) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D')) (tc T *> r).
Proof.
  intros HI Hm. assert (Hne : B ++ [2] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT [] m (B ++ [2]) Hm HI Hne) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_last2 [] _ _ _ P0 B 2 eq_refl (or_intror eq_refl)) as (B' & x' & EB & Hx). cbn [rev] in P5. rewrite app_nil_r in P5.
  assert (LD : length D' = length B + 1) by (rewrite P3, length_app; cbn [length]; lia).
  destruct K1 as [|k K2]; [cbn [length] in P8; lia|].
  assert (k = 0).
  { rewrite EB in P5. destruct Hx as [-> | ->]; [destruct (dsc_end0 _ _ _ P5) as (K' & EK)|destruct (dsc_end2 _ _ _ P5) as (K' & EK)]; congruence. }
  subst k. exists j, K2, D'. split; [exact Hj|]. split; [exact P6|]. split; [congruence|]. split; [cbn [length] in P8; lia|]. split; [lia|].
  split; [exact (sweep_end _ _ P5)|]. intros l n r. exact (tch_P [] T ltac:(constructor) _ _ _ P0 l n r).
Qed.
Theorem count_finish T Hd Dn m q : T = tE \/ T = t1 -> hok Hd = true -> Inv Dn -> potD 1 Dn <= m -> length Dn = 2 * q + 1 -> 1 <= q ->
  (4 * (Z.of_nat m + 1) + 12 * Z.of_nat q <= 2 * fs Dn)%Z ->
  exists Z k c, k <= m + 1 + 3*q /\ okG Z /\ (1 <= idx Z)%N /\ length Z = q /\ (Ew Z = 2 * fs Dn - Z.of_nat c)%Z /\ c <= 4 * (m + 1) + 12 * q /\
    forall l n r, cfgR l n (enc (2 :: Hd ++ Dn)) (tc T *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc T *> r).
Proof.
  intros HT HH HI Hm HL Hq HF.
  destruct (gnorm T Hd HT (hok_le Hd HH) m Dn Hm HI ltac:(lia)) as (k1 & c1 & D' & Hk & Hc & P1 & P2 & P3 & P4 & R).
  destruct (PF_form D' P1) as (Hd2 & W & -> & L1 & L2).
  assert (Hd2 = []) by (destruct Hd2 as [|h [|h2 Hd2]]; cbn [length] in *; [reflexivity|lia|lia]). subst Hd2. cbn [app length] in *.
  assert (LW : length W = q) by lia.
  destruct (fin_dg0 W) as [A _]. fold (fs (dg W ++ [0])) in A.
  assert (HWne : W <> []) by (intro E; subst W; cbn in LW; lia).
  destruct (norm_run false T Hd W) with (l := const s0) (n := 0) (r := const s0) as (_ & A1 & A2 & A3 & A4 & A5 & A6 & _);
    [exact HH|exact HT|exact HWne|lia|].
  set (k := tnorm (3 * length W) W) in *. set (Z := itw k W) in *.
  exists Z, (k1 + k), (c1 + ckW W Z). split.
  { pose proof (tnorm_le (3 * length W) W). unfold k. lia. }
  split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros l n r. rewrite zsplit. eapply evstep_trans; [apply progress_evstep; apply R|].
  destruct (norm_run false T Hd W l (3 * k1 + n) r HH HT HWne ltac:(lia)) as (R2 & _). cbn [rin tin] in R2.
  fold k in R2. fold Z in R2. replace (3 * (k1 + k) + n) with (3 * k + (3 * k1 + n)) by lia. exact R2.
Qed.

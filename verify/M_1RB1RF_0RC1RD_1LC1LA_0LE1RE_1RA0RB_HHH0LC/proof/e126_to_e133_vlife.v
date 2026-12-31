(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand e17_to_e54_endl e54_to_e90_res r2_to_r6_sym r_to_t_count lin3d14_kappa.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e126_dv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e17_any lin3e82_word lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endw
 lin3e90_endd lin3e93_hd0 lin3zg_core lin3d28_dd.
Lemma c_k12dv : forall l r, l {{B}}> [S1; S1;S1;S1;S0;S1;S1;S1;S1;S1;S1; S0;S0;S0;S0] *> r -[tm]->*
                            l {{C}}> [S1;S0; S0;S0;S0;S1;S1;S1; S1;S1;S1; S1;S1;S1; S1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma k12dv_contact l K r : CBr l K [] ([S1] *> Dv *> [S0]^^4 *> r) -[tm]->* CHr l K [Tp; Tp; T1; T0; T0] ([S1] *> r).
Proof. unfold CBr, CHr, Dv. cbn [ls rs rc lpow Str_app app]. exact (c_k12dv (ls l K) r). Qed.
Definition aftV (K : list nat) : list nat := match K with [] => [] | b :: K3 => rev (S b :: K3) ++ [1; 2; 0; 0] end.
Lemma down_V : Down 1 aftV 4 1 18.
Proof.
  intros [|b K] P NE LK; [congruence|]. intros (_ & HB & HA) H1 H2 HP. cbn [st aftV length] in *. pose proof (hf_spec b). pose proof (hf_spec (S b)).
  grows K (S b :: K) [1; 2; 0; 0].
Qed.
Lemma touch_V N : Touches t1 t1 aftV (fun r => [S0]^^2 *> Dv *> [S0]^^(4 + N) *> r) (fun r => r) N.
Proof.
  intros D K l n r NE HS. rewrite lin3b1_jump.zeros_add. rewrite <- (app_nil_r K) in HS.
  pose proof (even_touch 1 K [] D (fun r => Dv *> [S0]^^4 *> r) (Str_app (tc t1)) [1] 2 [0; 0] (le_n 1) (fun _ => NE) HS (fun L l r => k12dv_contact l _ r) l n ([S0]^^N *> r)) as E.
  destruct K as [|b K]; [congruence|]. exact E.
Qed.
Theorem endword_t1_Dv_g2_law Hd X : hok Hd = true -> 1 <= length X + length Hd -> (8 <= Ew X)%Z ->
  (8 * Ew X + 4 * (Z.of_nat (passes (length X)) + 1) + 12 * Z.of_nat (length X) + 24 <= 32 * 4 ^ Z.of_nat (length X) * (hv Hd + 1))%Z ->
  Turned t1 t1 Hd X (fun r => [S0]^^2 *> Dv *> r) 1 (-8 * (Eh Hd X - 2) + 8 + 16 * 4 ^ Z.of_nat (length X) * (1 + Z.of_nat (length Hd)))
    (4 * (passes (length X) + 1) + 12 * length X + 28).
Proof. word_law Hd X t1 t1 down_V touch_V. Qed.
Lemma dv_cells Hd X g l n r : g <= 3 ->
  cfgR l n (regP Hd X) (tc tE *> [S0]^^g *> Dv *> r) = cfgR l n (enc (2 :: (Hd ++ dg X ++ [0]) ++ [g; 1; 0])) (tc tE *> r).
Proof.
  intro Hg. unfold regP. change (2 :: (Hd ++ dg X ++ [0]) ++ [g; 1; 0]) with (((2 :: Hd) ++ dg X ++ [0]) ++ [g; 1; 0]).
  rewrite (enc_app _ [g; 1; 0]). unfold cfgR, CHr. rewrite rs_app. do 3 f_equal.
  destruct g as [|[|[|[|g]]]]; [reflexivity|reflexivity|reflexivity|reflexivity|lia].
Qed.
Theorem endword_tE_Dv_law g Hd X : g <= 3 -> hok Hd = true -> 1 <= length X + length Hd -> (2 <= Ew X)%Z ->
  (8 * Ew X + 4 * (Z.of_nat (passes (length X)) + 1) + 12 * Z.of_nat (length X) + 40 <= 32 * 4 ^ Z.of_nat (length X) * (hv Hd + 1))%Z ->
  Turned tE tE Hd X (fun r => [S0]^^g *> Dv *> r) 1 (-8 * (Eh Hd X - Z.of_nat g) - 16 + 16 * 4 ^ Z.of_nat (length X) * (1 + Z.of_nat (length Hd)))
    (4 * (passes (length X) + 1) + 12 * length X + 24).
Proof.
  intros Hg HH LX HE HS. destruct (head_string Hd X HH ltac:(lia)) as (S1 & S2 & S3 & S4).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU. pose proof (p4pos (length X)) as PX. assert (LH : length Hd <= 1) by (clear - HH; heads3 Hd HH; lia).
  destruct (digits_app (Hd ++ dg X ++ [0]) [g; 1; 0] S1) as [I1 I2].
  { cbn [AD]. unfold step. pose proof (hf_spec g). change (hf 1) with 0%Z. change (hf 0) with 0%Z. cbn [fst snd]. heads3 Hd HH; repeat split; lia. }
  cbn [stD] in I2. unfold step in I2. cbn [fst snd] in I2.
  destruct (finish_head tE ((Hd ++ dg X ++ [0]) ++ [g; 1; 0]) (passes (length X)) (1 + length X + length Hd) (1 - length Hd) (or_introl eq_refl) I1 ltac:(count)
              ltac:(rewrite !length_app, lin3d14_kappa.dg_len'; cbn [length]; (clear - LH;lia)) ltac:(clear;lia) ltac:(clear;lia) ltac:(clear - HS I2 S4 HH; heads3 Hd HH; lia))
    as (Hd' & Z & k & c & A0 & A1 & A2 & A4 & A5 & A6 & R).
  exists Hd', Z, k, c. split; [exact A0|]. split; [lia|]. split; [exact A2|]. split; [exact A4|].
  split; [rewrite A5, I2; unfold Eh; rewrite !p4S; clear - S4 HH; heads3 Hd HH; rewrite ?Nat.add_0_r, ?p4S; lia|]. split; [lia|].
  intros l n r. rewrite (dv_cells Hd X g l n _ Hg). apply R.
Qed.
End lin3e126_dv.

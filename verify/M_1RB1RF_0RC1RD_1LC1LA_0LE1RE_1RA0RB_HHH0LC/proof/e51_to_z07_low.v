(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand e17_to_e54_endl e54_to_e90_res r_to_t_count lin3c1_entry.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e98_train.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e49_te lin3d28_dd lin3s7_blk lin3e17_val lin3e17_any
 lin3e48_abse lin3e82_word lin3e51_wake lin3e51_vseg.
Local Open Scope Z_scope.
Lemma Ew_pb X b : (b <= 2)%N -> Ew (X ++ [pb b]) = 4 * Ew X + 4 - 4 * Z.of_N b.
Proof.
  intro H. rewrite Ew_app. cbn [length]. change (4 ^ Z.of_nat 1) with 4.
  destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; lia.
Qed.
Section TE.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Lemma jumpS T (HT : T = tE \/ T = t1) w G : w <> [] -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  exists X j, length X = length w /\ Ew X = Ew w - Z.of_N G + Z.of_N (G mod 4) /\ ~ In pBp X /\
    forall l n rr, cfgR l n (regP U w) (tc T *> [S0]^^(N.to_nat G) *> rr) -[tm]->* cfgR l (3 * j + n) (regP U X) (tc T *> [S0]^^(N.to_nat (G mod 4)) *> rr).
Proof.
  intros Hne H0.
  set (m := N.to_nat (G / 4)).
  destruct (lin3e93_hd0.jump_any false T U m w HU HT Hne ltac:(unfold m; lia)) as (j & E & L & Hb & _ & R).
  exists (itw j w), j. unfold m in *. split; [exact L|]. split; [lia|]. split; [exact Hb|].
  intros l n rr. replace (N.to_nat G) with (4 * N.to_nat (G / 4) + N.to_nat (G mod 4))%nat by lia.
  rewrite zeros_add. exact (R l n _).
Qed.
Lemma markC w G : w <> [] -> (G mod 4 <= 2)%N -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  exists Z j, length Z = S (length w) /\ Ew Z = 4 * (Ew w - Z.of_N G) + 4 /\
    forall l n rr, cfgR l n (regP U w) (tc tE *> [S0]^^(N.to_nat G) *> mk6 *> rr) -[tm]->* cfgR l (3 * j + n) (regP U Z) (tc tE *> rr).
Proof.
  intros Hne Hb H0.
  destruct (jumpS tE (or_introl eq_refl) w G Hne H0) as (X & j & L & E & _ & R).
  exists (X ++ [pb (G mod 4)]), j. split; [rewrite length_app; cbn [length]; lia|].
  split; [rewrite (Ew_pb X _ Hb), E; lia|].
  intros l n rr.
  pose proof (ident_m U X (G mod 4) l (3 * j + n) rr Hb) as EI. unfold regP in *. rewrite <- EI. apply R.
Qed.
End TE.
Lemma six_mod4 j : ((6 * lin3b1_jump.LpN j) mod 4 = 2)%N.
Proof.
  destruct j as [|j]; [reflexivity|]. rewrite LpN_S.
  replace (6 * (4 * LpN j + 1))%N with (2 + (6 * LpN j + 1) * 4)%N by lia. rewrite N.Div0.mod_add. reflexivity.
Qed.
(* Read one marker at a time, including the two in Db. The output word
   need not be normalized until a consumer requests its index. *)
Theorem db_train U w G p : hok U = true -> w <> [] -> (G mod 4 <= 2)%N ->
  4 ^ Z.of_nat p <= Ew w - Z.of_N G ->
  exists X k, length X = (length w + p + 2)%nat /\
    Ew X = 16 * absI (Ew w - Z.of_N G) (dtsN p) + 16 /\
    forall l n r, cfgR l n (regP U w) ([S0]^^(N.to_nat G) *> trainR (dts p) (Db *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP U X) (tc t1 *> r).
Proof.
  intro HU. apply hok_le in HU. rewrite <- dts_dtsN.
  revert w G. induction p as [|p IH]; intros w G Hne Hb HI.
  - destruct (markC U HU w G Hne Hb ltac:(lia)) as (Y & j & LY & EY & RY).
    destruct (markC U HU Y 1%N ltac:(intro E; rewrite E in LY; discriminate) ltac:(cbn; lia) ltac:(lia))
      as (X & k & LX & EX & RX).
    exists X, (k + j)%nat. cbn [dtsN absI]. split; [lia|]. split; [lia|].
    intros l n r. eapply evstep_trans; [exact (RY l n ([S0]^^1 *> mk6 *> tc t1 *> r))|].
    replace (3 * (k + j) + n)%nat with (3 * k + (3 * j + n))%nat by lia. exact (RX l _ (tc t1 *> r)).
  - rewrite p4S in HI. pose proof (six_LZ p) as E6.
    destruct (markC U HU w G Hne Hb ltac:(lia)) as (Y & j & LY & EY & RY).
    destruct (IH Y (6 * lin3b1_jump.LpN p)%N ltac:(intro E; rewrite E in LY; discriminate) ltac:(rewrite six_mod4; lia) ltac:(lia))
      as (X & k & LX & EX & RX).
    exists X, (k + j)%nat. cbn [dtsN absI map trainR]. split; [lia|].
    split; [rewrite EX, EY; reflexivity|].
    intros l n r. eapply evstep_trans; [apply RY|].
    replace (3 * (k + j) + n)%nat with (3 * k + (3 * j + n))%nat by lia. apply RX.
Qed.
End lin3e98_train.

Module lin3e98_case.
Import lin3k_phi lin3r_rules lin3t_round lin3s7_blk lin3e17_any lin3e82_word lin3e90_endw lin3e98_train lin3c3_marker.
Local Open Scope Z_scope.
Theorem win_law Z G (h : nat) : Z <> [] -> (G mod 4 = 1)%N ->
  let q := length Z in let I := Ew Z - Z.of_N G in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  exists Z1 k c, okG Z1 /\ length Z1 = S q /\ Ew Z1 + Z.of_nat c = 4 * I + 28 /\ (c <= 32 * q + 28)%nat /\
    (exists m, c = 4 * m)%nat /\
    forall l n r, cfgR l n (regP [] Z) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^h *> r) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z1) (tc t1 *> [S0]^^(h - c) *> r).
Proof.
  intros Hne HG q I H1 H2 Hh.
  destruct (jumpS [] (Forall_nil _) t1 (or_intror eq_refl) Z G Hne ltac:(rewrite HG; fold I; lia)) as (X & j0 & LX & EX & _ & R0).
  rewrite HG in EX, R0. fold I in EX. change (Z.of_N 1) with 1 in EX. change (N.to_nat 1) with 1%nat in R0.
  destruct (marker_t1_odd 0 [] X (Nat.le_0_l _) eq_refl ltac:(rewrite LX, EX; fold q; lia) ltac:(rewrite LX, EX; fold q; lia))
    as (Z1 & k1 & c & A1 & A3 & A4 & A5 & R1).
  rewrite LX in A3, A5. fold q in A3, A5. unfold Eh in A4. cbn [hv] in A4. rewrite EX in A4.
  destruct (lin3c1_entry.Ew_mod4 Z1) as [m1 E1].
  exists Z1, (k1 + j0)%nat, c. split; [exact A1|]. split; [exact A3|]. split; [lia|]. split; [exact A5|].
  split; [exists (Z.to_nat (I + 7 - m1)); lia|].
  intros l n r. eapply evstep_trans; [apply R0|].
  assert (ES : [S0]^^h *> r = [S0]^^c *> [S0]^^(h - c) *> r).
  { rewrite <- Str_app_assoc, <- lpow_add. f_equal. f_equal. lia. }
  rewrite ES. replace (3 * (k1 + j0) + n)%nat with (3 * k1 + (3 * j0 + n))%nat by (clear;lia). apply R1.
Qed.
End lin3e98_case.

Module lin3e131_frzv3.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e17_any lin3e51_blife lin3e51_wake lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_endw
 lin3e93_hd0 lin3zg_touch.
Lemma c_f11_2 : forall l r, l {{B}}> [1;1;0;0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_f11_3 : forall l r, l {{B}}> [1;1;0;0;0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_f011_2 : forall l r, l {{B}}> [0;1;1;0;0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_f011_3 : forall l r, l {{B}}> [0;1;1;0;0;0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Local Open Scope nat_scope.
Lemma fcontact l gg L K Y r : l <= 1 -> 2 <= gg <= 3 ->
  CBr L K [] (tc (tailOf l) *> [S0]^^gg *> [S1]^^7 *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls L ((l + gg + 4) :: K)) 2) [3] Y r.
Proof.
  intros Hl Hg. eapply evstep_trans; [|apply st_T1r].
  assert (C : (l = 0 \/ l = 1) /\ (gg = 2 \/ gg = 3)) by lia. destruct C as [[-> | ->] [-> | ->]];
    unfold CBr, base; cbn [tailOf tc rs rc ls lpow Str_app app Nat.add].
  - exact (c_f11_2 (ls L K) ([S1;S1;S1] *> rs Y r)).
  - exact (c_f11_3 (ls L K) ([S1;S1;S1] *> rs Y r)).
  - exact (c_f011_2 (ls L K) ([S1;S1;S1] *> rs Y r)).
  - exact (c_f011_3 (ls L K) ([S1;S1;S1] *> rs Y r)).
Qed.
Lemma dn_v3 l gg K1c : 2 <= gg <= 3 -> AK (0 :: l :: K1c) -> (12 <= fst (st (0%nat :: l :: K1c)))%Z ->
  Inv (rev K1c ++ [l + gg + 2]) /\ (2 * fs (rev K1c ++ [(l + gg + 2)%nat]) = snd (st (0%nat :: l :: K1c)) + 2 * Z.of_nat gg + 3)%Z.
Proof. intros Hg HA H1. pose proof (hf_spec (l + gg + 2)). dig K1c K1c [l + gg + 2]. Qed.
(* Any object that a V register wakes behind 2 or 3 blanks (stack); the three words are instances *)
Section ObjV.
Variables (obj beh : side -> side) (N : nat).
Hypothesis STACK : forall l gg D L m r, l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> obj r) -[tm]->* cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^N *> beh r).
Lemma objV_core q B0 lo gg : lo <= 2 -> 2 <= gg <= 3 -> Inv (B0 ++ [lo; 0]) -> ds (B0 ++ [lo; 0]) <= 3 * q + 1 -> length B0 <= 2 * q ->
  (12 <= fst (fin (B0 ++ [lo; 0%nat])))%Z ->
  Vstep (fun (_ : unit) r => [S0]^^gg *> obj r) (fun _ => beh) (fun _ => N) tE (2 * Z.of_nat gg + 3) (passes q) B0 lo.
Proof.
  intros Hlo Hg HS1 HS2 LB HS3.
  destruct (preV_end [] B0 lo ltac:(constructor) Hlo HS1) as (j & l & K1c & B' & lo' & Ks & [Hl _] & B1 & B2 & B3 & B4 & _ & B5 & B6 & R1).
  cbn [app rev] in B5, B6, R1. rewrite app_nil_r in B6. rewrite <- B2 in HS3.
  destruct (dn_v3 l gg K1c Hg B1 HS3) as (I1 & I2).
  exists (1 + j), (rev K1c ++ [l + gg + 2]). split; [exact I1|]. split; [rewrite I2, B2; lia|].
  split; [rewrite length_app, length_rev; cbn [length]; lia|]. split; [count|].
  intros _ l0 n r. eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep, st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ B5)|].
  eapply evstep_trans; [apply (vend_s _ _ _ _ _ _ B6)|].
  rewrite stkL_stk.
  eapply evstep_trans; [apply (STACK l gg (1 :: rev K1c) l0 (3 + (3 * j + n)) r Hl Hg); discriminate|].
  cbn [inc_head app]. replace (3 * (1 + j) + n) with (3 + (3 * j + n)) by lia. apply evstep_refl.
Qed.
Theorem objV_g23 gg : 2 <= gg <= 3 -> VLaws (fun r => [S0]^^gg *> obj r) beh N 24 (2 * Z.of_nat gg + 3).
Proof. intro Hg. apply V_laws; [lia|]. intros. apply objV_core; lia || assumption. Qed.
End ObjV.
Lemma life_stack Y far beh N l gg D L m r : OneLife Y far beh N -> l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> [S1]^^7 *> rs (T1 :: Y) (far r)) -[tm]->*
  cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^N *> beh r).
Proof.
  intros (K & W & z & Life & Res) Hl Hg HD.
  eapply evstep_trans; [apply (fcontact l gg (base L m) (stk D) _ _ Hl Hg)|].
  eapply evstep_trans; [apply Life|]. exact (result_extra _ _ _ _ (base L m) D (l + gg) (Res r) HD).
Qed.
End lin3e131_frzv3.

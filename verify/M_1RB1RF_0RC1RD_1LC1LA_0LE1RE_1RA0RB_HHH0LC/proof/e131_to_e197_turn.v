(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret
 d28_to_d44_partial d40_to_r20_jumpc e126_to_e402_gate e12_to_e17_bval e26_to_e485_digits e27_to_xv8_fall e48_to_e88_norm e51_to_e93_frz e52_to_e53_q3
 e54_to_e121_law e82_to_e90_run e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e131_frzv3.
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec
 lin3c1_entry lin3c2_coll lin3e51_blife lin3e51_wake lin3e51_wakef lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair lin3e90_mark lin3e90_v1
 lin3e90_endd lin3e93_hd0 lin3e93_frz List Arith NArith ZArith Bool ListNotations.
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
Lemma ls_appL l A B : ls l (A ++ B) = ls (ls l B) A.
Proof. induction A as [|t A IH]; [reflexivity|]. cbn [app ls]. rewrite IH. reflexivity. Qed.
Lemma BlifeT p Y l gg : 1 <= p -> Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)) -> l <= 1 -> 2 <= gg <= 3 ->
  forall L K N g r, N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12 ->
  CBr L K [] (tc (tailOf l) *> [S0]^^gg *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  CHr L (dstk p ++ (l + gg + 4) :: K) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  intros Hp EY Hl Hg L K N g r HN. pose proof (Lp_pos p) as HL.
  destruct (conjO p (2 * Lp p - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. cbn [tlen tc length] in C1. rewrite <- EY in C1, Hc.
  pose proof (clO_le p (2 * Lp p - 2)) as BD. pose proof (Lp_ge p) as HG. unfold clO in BD.
  set (D := N - c).
  assert (EN : N = c + D) by (unfold D; lia).
  replace (N + g) with (c + (D + g)) by lia. rewrite (zeros_add c (D + g)).
  eapply evstep_trans; [apply (fcontact l gg L K Y _ Hl Hg)|].
  eapply evstep_trans; [exact (after_gadget (base (ls L ((l + gg + 4) :: K)) 2) Y tE _ tE c ([S0]^^(D + g) *> r) Hc)|].
  eapply evstep_trans; [exact (Bdesc p Hp (ls L ((l + gg + 4) :: K)) D g r ltac:(unfold clO, D; lia))|].
  unfold CHr. rewrite ls_appL. apply evstep_refl.
Qed.
Lemma vendS B lo Kf : lo <= 2 -> dsc [] (B ++ [lo; 0]) = DEnd Kf ->
  exists l Kc Ks, Kf = 0 :: l :: Kc /\ l <= 1 /\ sweepE [3] (enc B) = End Ks /\
    forall L R, CBr L Ks [] (tc (tailOf lo) *> R) -[tm]->* CBr L (stkL Kc) [] (tc (tailOf l) *> R).
Proof.
  intros Hl H. rewrite dsc_app in H. destruct (dsc [] B) as [Dt|Kb|] eqn:EB; try discriminate.
  pose proof (sweep_end B Kb EB) as HS.
  destruct lo as [|[|[|lo]]]; [| | |lia].
  - cbn in H. injection H as <-. exists 0, Kb, (stkL Kb). repeat split; try lia; try assumption. intros; apply evstep_refl.
  - cbn in H. injection H as <-. exists 1, Kb, (stkL Kb). repeat split; try lia; try assumption. intros; apply evstep_refl.
  - cbn [dsc Nat.leb] in H. destruct Kb as [|[|p] K']; try discriminate. destruct K' as [|pp K'']; try discriminate.
    cbn in H. injection H as <-. exists 0, (1 :: S pp :: K''), (stkL (0 :: pp :: K'')). repeat split; try lia; try assumption.
    intros L R. change (tc (tailOf 2) *> R) with ([S0;S0] *> (tc (tailOf 0) *> R)).
    change (stkL (0 :: pp :: K'')) with (2 :: (2 + pp) :: stkL K''). apply st_merge_end.
Qed.
Lemma preV_S B lo m : lo <= 2 -> Inv (B ++ [lo; 0]) -> potD 1 (B ++ [lo; 0]) <= m ->
  exists j l K1c B' lo' Ks, l <= 1 /\ AK (0 :: l :: K1c) /\ st (0 :: l :: K1c) = fin (B ++ [lo; 0]) /\ length K1c = length B /\
    potD 1 (rev (0 :: l :: K1c)) <= m /\ sweepE [3] (enc B') = End Ks /\
    (forall L R, CBr L Ks [] (tc (tailOf lo') *> R) -[tm]->* CBr L (stkL K1c) [] (tc (tailOf l) *> R)) /\
    forall l0 n r, cfgR l0 n (enc (2 :: B)) (tc (tailOf lo) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: B')) (tc (tailOf lo') *> r).
Proof.
  intros Hlo HI Hm.
  assert (Hne : B ++ [lo; 0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT [] m (B ++ [lo; 0]) Hm HI Hne) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_V [] ltac:(constructor) _ _ _ P0 _ _ eq_refl Hlo) as (B' & lo' & EB & Hl' & R).
  cbn [rev] in P5. rewrite app_nil_r in P5.
  assert (E' : dsc [] (B' ++ [lo'; 0]) = DEnd K1) by (rewrite <- EB; exact P5).
  destruct (vendS _ _ _ Hl' E') as (l & Kc & Ks & EK & Hl & HS & HM).
  assert (LD : length D' = length B + 2) by (rewrite P3, length_app; cbn [length]; lia).
  subst K1. cbn [length] in P8.
  exists j, l, Kc, B', lo', Ks. split; [exact Hl|]. split; [exact P6|]. split; [congruence|].
  split; [lia|]. split; [lia|]. split; [exact HS|]. split; [exact HM|exact R].
Qed.
Definition mv3 (n P : nat) : nat := 2 * (n + 1) * (P + 6).
Lemma dn_v3 l gg K1c P : l <= 1 -> 2 <= gg <= 3 -> AK (0 :: l :: K1c) -> (12 <= fst (st (0%nat :: l :: K1c)))%Z ->
  potD 1 (rev (0 :: l :: K1c)) <= P ->
  Inv (rev K1c ++ [l + gg + 2]) /\ (2 * fs (rev K1c ++ [(l + gg + 2)%nat]) = snd (st (0%nat :: l :: K1c)) + 2 * Z.of_nat gg + 3)%Z /\
  potD 1 (rev K1c ++ [l + gg + 2]) <= mv3 (length K1c) P.
Proof.
  intros Hl Hg. cbn [AK st]. intros (_ & _ & HA). destruct (st K1c) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 HP.
  pose proof (hf_spec (l + gg + 2)).
  assert (HJ : J K1c [l + gg + 2]).
  { split; [exact HA|]. rewrite ES. cbn [AD fst]. split; [lia|exact I]. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - change (rev K1c ++ [l + gg + 2]) with (rev ((l + gg + 2) :: K1c)). rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length] in HP.
    pose proof (potK_exs K1c false) as Q1. pose proof (exs_potK K1c true) as Q2. unfold mv3.
    assert (Q3 : 2 * length K1c * exs K1c <= 2 * length K1c * P) by (apply Nat.mul_le_mono_l; lia).
    nia.
Qed.
(* Any object that a V register wakes behind 2 or 3 blanks (stack); the three words are instances *)
Section ObjV.
Variables (obj beh : side -> side) (N : nat).
Hypothesis STACK : forall l gg D L m r, l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> obj r) -[tm]->* cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^N *> beh r).
Lemma objV_core B0 lo P0 gg : lo <= 2 -> 2 <= gg <= 3 -> Inv (B0 ++ [lo; 0]) -> potD 1 (B0 ++ [lo; 0]) <= P0 ->
  (12 <= fst (fin (B0 ++ [lo; 0%nat])))%Z ->
  exists j Dn, Inv Dn /\ (2 * fs Dn = snd (fin (B0 ++ [lo; 0%nat])) + 2 * Z.of_nat gg + 3)%Z /\ length Dn = length B0 + 1 /\
    potD 1 Dn <= mv3 (length B0) P0 /\
    forall l n r, cfgR l n (enc (2 :: B0)) (tc (tailOf lo) *> [S0]^^gg *> obj r) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: Dn)) ([S0]^^(N) *> beh r).
Proof.
  intros Hlo Hg HS1 HS2 HS3.
  destruct (preV_S B0 lo P0 Hlo HS1 HS2) as (j & l & K1c & B' & lo' & Ks & Hl & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  rewrite <- B2 in HS3.
  destruct (dn_v3 l gg K1c P0 Hl Hg B1 HS3 B4) as (I1 & I2 & I3).
  exists (1 + j), (rev K1c ++ [l + gg + 2]). split; [exact I1|]. split; [rewrite I2, B2; reflexivity|].
  split; [rewrite length_app, length_rev; cbn [length]; lia|]. split; [rewrite <- B3; exact I3|].
  intros l0 n r. eapply evstep_trans; [apply R1|].
  change (enc (2 :: B')) with (Tp :: T1 :: enc B').
  eapply evstep_trans; [apply progress_evstep, st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ B5)|].
  eapply evstep_trans; [apply B6|].
  rewrite stkL_stk.
  eapply evstep_trans; [apply (STACK l gg (1 :: rev K1c) l0 (3 + (3 * j + n)) r Hl Hg); discriminate|].
  cbn [inc_head app]. replace (3 * (1 + j) + n) with (3 + (3 * j + n)) by lia. apply evstep_refl.
Qed.
Theorem objV_g23_hd gg h X : 2 <= gg <= 3 -> h <= 1 -> X <> [] -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^gg *> obj r) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof.
  intros Hg Hh HX HE HS HR. destruct (snoc_ex X HX) as (u & y & EX).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4).
  assert (ED : [h] ++ dg X ++ [0] = ([h] ++ dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4. pose proof (p4pos (length X)) as HP4.
  assert (LB : length ([h] ++ dg u ++ [phi_ y]) = 2 * length X).
  { rewrite EX, !length_app, dg_len. cbn [length]. lia. }
  destruct (objV_core ([h] ++ dg u ++ [phi_ y]) (plo y) (length X) gg (plo_le y) Hg S1 S2
              ltac:(h01 h; lia)) as (j & Dn & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct (finish tE [] Dn (mv3 (2 * length X) (length X)) (length X) (or_introl eq_refl) eq_refl F1 F4
              ltac:(lia) LX ltac:(h01 h; lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + j), c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; (clear - A4 F2 S3 S4;lia)|]. split; [lia|].
  intros l0 n r. rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (N) with (c + (N - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
Theorem objV_g23_nil gg X : 2 <= gg <= 3 -> 2 <= length X -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X - 1) (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X <= N ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 2 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^gg *> obj r) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof.
  intros Hg LX HE HS HR. assert (HX : X <> []) by (intro E; subst X; cbn in LX; lia). destruct (snoc_ex X HX) as (u & y & EX).
  pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  assert (ED : dg X ++ [0] = (dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4. pose proof (p4pos (length X)) as HP4.
  assert (LB : length (dg u ++ [phi_ y]) = 2 * length X - 1).
  { rewrite EX, !length_app, dg_len. cbn [length]. lia. }
  destruct (objV_core (dg u ++ [phi_ y]) (plo y) (length X) gg (plo_le y) Hg S1 S2 ltac:(clear - HE S3;lia)) as (j & Dn & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct X as [|x0 X']; [congruence|]. cbn [length] in *. rewrite p4S in *.
  destruct (finish2c tE Dn (mv3 (2 * S (length X') - 1) (S (length X'))) (length X') (or_introl eq_refl) F1 F4
              ltac:(clear - F2 F3 LX S3 S4;lia) ltac:(clear - LX;lia) ltac:(clear - F2 HS Hg S4;lia)) as (h & Z & k & c & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + j), c. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [lia|].
  split; [unfold Eh, hv; rewrite A3; cbn [length]; rewrite !p4S; h01 h; lia|]. split; [lia|].
  intros l0 n r. rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (N) with (c + (N - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
End ObjV.
Section FrzV3.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Lemma v3_stack l gg D L m r : l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
  cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^(6 * Lp p) *> fbehind p g r).
Proof.
  intros Hl Hg HD. unfold fzB.
  eapply evstep_trans; [exact (BlifeT p (fzr p) l gg Hp (fzr_eq p) Hl Hg (base L m) (stk D) N g r HN)|].
  assert (HW : walk (dstk p ++ (l + gg + 4) :: stk D) [T1] = Some (enc (inc_head D ++ [l + gg + 2]) ++ wtl p)).
  { rewrite walk_app, walk_dstk.
    assert (C : l + gg = 2 \/ l + gg = 3 \/ l + gg = 4) by lia.
    replace (l + gg + 4) with (l + gg + 4 + 0) by lia. replace (l + gg + 2) with (l + gg + 2 + 0) by lia.
    destruct C as [-> | [-> | ->]]; cbn [Nat.add walk Nat.leb nz andb]; unfold wstep; cbn [Nat.sub tl0 repeat app];
      (rewrite walk_stk by (try exact HD; reflexivity)); rewrite enc_app, <- app_assoc; reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ _ _ HW (ex_intro _ [] (or_introl eq_refl)))|].
  unfold cfgR, CHr, fbehind. rewrite rs_app, rs_wtl. apply evstep_refl.
Qed.
Theorem frozen_V_g23_law_hd gg h X : 2 <= gg <= 3 -> h <= 1 -> X <> [] -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^gg *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof. exact (objV_g23_hd _ _ _ v3_stack gg h X). Qed.
Theorem frozen_V_g23_law_nil gg X : 2 <= gg <= 3 -> 2 <= length X -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X - 1) (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 2 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^gg *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof. exact (objV_g23_nil _ _ _ v3_stack gg X). Qed.
End FrzV3.
End lin3e131_frzv3.

Module lin3e136_dv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3s7_blk lin3e82_word lin3c1_entry lin3e51_blife lin3e51_wake
 lin3e93_sweep lin3e107_cfold lin3s3_vdesc lin3s5_vdesc lin3e133_vlife lin3e126_dv lin3e136_gap.
Local Open Scope nat_scope.
Lemma cfgK_V Hd W l n r : cfgK KV Hd W l n r = cfgR l n (regV Hd W) (tc (vtail W) *> r).
Proof. reflexivity. Qed.
Lemma cl_V Hd W : hok Hd = true -> W <> [] -> cl KV Hd W = 6 * length W + N.to_nat (cellsW W) + 4 + hc Hd.
Proof. intros HH Hne. unfold cl. cbn [isV kT rin tin]. exact (rl_regV Hd W HH Hne). Qed.
Theorem backoffV h q Iv W G : 2 <= q -> Rep (KV, [h], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * p4 (S q))%Z -> 12 * q <= N.to_nat G ->
  (Iv + Z.of_nat h * p4 (S q) + bk q h <= 0)%Z ->
  let G' := Z.to_nat (- (Iv + Z.of_nat h * p4 (S q) + bk q h)) in
  Rep (KV, [0], q - 1, (Iv + 5 * p4 q)%Z) (W0 (q - 1)) (N.of_nat G') /\
  forall l n r, exists X,
    cfgK KV [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK KV [0] (W0 (q - 1)) (ls l [2; X]) 2 ([S0]^^G' *> r) /\
    (Z.of_nat X = Z.of_nat (n + cl KV [h] W) + Iv + Z.of_N G + p4 (S q) - 4 * Z.of_nat q + 1)%Z /\
    (X + 4) + 2 + cl KV [0] (W0 (q - 1)) + G' = n + cl KV [h] W + N.to_nat G.
Proof.
  intros Hq HR HL HG HB G'.
  destruct (canon_gap KV [h] q Iv W G HR ltac:(cbn [hv]; exact HL) HG) as (Z & c & A & B & C & D & E & R).
  cbn [hv] in D.
  destruct (can_blk Z q A C B) as (rho & EZ & H1 & H2 & E3).
  destruct HR as (Hne & LW & HH & HE). pose proof HH as Hh. cbn [hok] in Hh. apply Nat.leb_le in Hh.
  set (s := sof q h rho). pose proof (sof_le q h rho H2) as Hs. fold s in Hs.
  set (p := q - 1). assert (Eq : q = S p) by (unfold p; lia). assert (Hp : 1 <= p) by lia.
  pose proof (Lp_ge5 p Hp) as H5.
  assert (HZne : Z <> []) by (intro E0; rewrite E0 in C; cbn in C; lia).
  pose proof (level_costV_s p s Hp ltac:(rewrite <- Eq; exact Hs)) as LC. rewrite <- Eq in LC.
  destruct (W0_facts p Hp) as (Hok0 & HL0 & Hne0 & _ & EP0 & EV0).
  assert (EXs : XV q s = regV [h] Z /\ TV q s = vtail Z).
  { unfold XV, TV, s. rewrite (phiVO_sof q h rho Hh H1 H2), EZ. split; reflexivity. }
  assert (EX0 : XV p (2 * Lp p - 2) = regV [0] (W0 p) /\ TV p (2 * Lp p - 2) = vtail (W0 p)).
  { unfold XV, TV. rewrite EP0. split; reflexivity. }
  destruct EXs as [EXa EXb]. destruct EX0 as [EX0a EX0b].
  unfold clV in LC. rewrite EXa, EXb, EX0a, EX0b in LC.
  rewrite (rl_regV [h] Z HH HZne), (rl_regV [0] (W0 p) eq_refl Hne0), C, HL0 in LC. cbn [hc] in LC.
  pose proof (sof_off q h rho) as ES. fold s in ES. pose proof (offh3 q h Hh) as EO.
  fold p in HB, G'. unfold bk in HB, G'. fold p in HB, G'.
  assert (EP4 : (p4 (S q) = 4 * p4 q)%Z) by (rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r; lia).
  rewrite <- Eq in EV0.
  set (b := usedF (FVO q) s s + usedEnd (FVO q) + cV p) in *.
  split.
  - split; [exact Hne0|]. split; [exact HL0|]. split; [reflexivity|].
    unfold Eh. cbn [hv]. rewrite HL0. unfold G'. lia.
  - intros l n r. destruct (R l n r) as (n' & Rn & Qn).
    pose proof (fstepV p s n' (N.to_nat G - c) l r _ _ (cV p) Hp ltac:(rewrite <- Eq; exact Hs) (cV_eq p Hp) ltac:(rewrite <- Eq; fold b; lia)) as Run.
    rewrite <- Eq in Run. fold b in Run.
    exists (6 + 3 * s + n'). split; [|split].
    + eapply evstep_trans; [exact Rn|]. rewrite !cfgK_V. rewrite <- EXa, <- EXb, <- EX0a, <- EX0b.
      replace G' with (N.to_nat G - c - b) by (unfold G'; (clear - D E E3 ES HG Hq LC b p s;lia)). exact Run.
    + rewrite (cl_V [h] Z HH HZne) in Qn. cbn [hc] in Qn. clear - C D E3 EO ES Hq Qn s;lia.
    + rewrite (cl_V [h] Z HH HZne) in Qn. rewrite (cl_V [0] (W0 p) eq_refl Hne0). cbn [hc] in *. unfold G'. clear - C D E3 ES HB HL0 Hq Qn p s;lia.
Qed.
Theorem death_V h q Iv W G : 2 <= q -> Rep (KV, [h], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * p4 (S q))%Z -> 12 * q <= N.to_nat G -> (0 <= gdead q Iv)%Z ->
  forall l n r, exists X,
    cfgK KV [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Dv *> [S0]^^(Z.to_nat (gdead q Iv)) *> r) /\
    (Z.of_nat X = Z.of_nat (n + cl KV [h] W) + Iv + Z.of_N G + p4 (S q) - 4 * Z.of_nat q + 1)%Z.
Proof.
  intros Hq HR HL HG Hg l n r.
  pose proof HR as (_ & _ & HH & _). cbn [hok] in HH. apply Nat.leb_le in HH.
  destruct (gdead_bk h q Iv Hq HH Hg) as (HB & EG).
  destruct (backoffV h q Iv W G Hq HR HL HG HB) as (_ & F).
  destruct (F l n r) as (X & R1 & EX & _).
  exists X. split; [|exact EX].
  eapply evstep_trans; [exact R1|].
  set (p := q - 1) in *. assert (Hp : 1 <= p) by (unfold p; lia).
  destruct (W0_facts p Hp) as (_ & HL0 & Hne0 & _ & EP0 & _).
  rewrite cfgK_V.
  assert (EX0 : regV [0] (W0 p) = XV p (2 * Lp p - 2) /\ vtail (W0 p) = TV p (2 * Lp p - 2)).
  { unfold XV, TV. rewrite EP0. split; reflexivity. }
  destruct EX0 as [EX0a EX0b]. rewrite EX0a, EX0b.
  pose proof (DV_closed p Hp) as ED. unfold clV in ED. rewrite <- EX0a, <- EX0b, (rl_regV [0] (W0 p) eq_refl Hne0), HL0 in ED. cbn [hc] in ED.
  pose proof (cw0_le p Hp) as HC. pose proof (Lp_ge p) as HLp.
  set (g := Z.to_nat (gdead q Iv)).
  replace (Z.to_nat (- (Iv + Z.of_nat h * p4 (S q) + bk q h))) with (DV p + g) by (unfold g; lia).
  eapply evstep_trans; [exact (Vdesc p Hp (ls l [2; X]) g r)|].
  eapply evstep_trans; [exact (walk_soundr _ _ _ (ls l [2; X]) _ (walk_dstkV p Hp) sPO_WdV)|].
  unfold CHr. cbn [ls rs rc]. rewrite (rs_wtlV p _ Hp). apply evstep_refl.
Qed.
End lin3e136_dv.

Module lin3e136_frz.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e82_word lin3e51_wakef lin3e93_sweep lin3e107_cfold lin3e52_even
 lin3e136_gap lin3e136_dv.
Local Open Scope nat_scope.
Definition cwx (q : nat) : Z := Z.of_N (cellsW (blk q (Lp q - 1))).
Definition gfrz (q : nat) (Iv : Z) : Z := (- Iv - 2 * Z.of_nat q - 4 - cwx q)%Z.
Theorem freeze_P k q Iv W G : k <> KV -> 2 <= q -> Rep (k, [], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G)%Z -> 12 * q <= N.to_nat G -> (0 <= gfrz q Iv)%Z ->
  forall l K n r, exists Zc,
    cfgK k [] W (ls l K) n ([S0]^^(N.to_nat G) *> r) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (fzB (q - 1) (tc (kT k) *> [S0]^^(Z.to_nat (gfrz q Iv)) *> r)) /\
    (Z.of_nat Zc = Z.of_nat (n + cl k [] W) + Iv + Z.of_N G - 4 * Z.of_nat q - 4 - Z.of_nat (tlen (kT k)))%Z.
Proof.
  intros Hk Hq HR HL HG Hg l K n r.
  destruct (canon_gap k [] q Iv W G HR ltac:(cbn [hv]; lia) HG) as (Z & c & A & B & C & D & E & R).
  cbn [hv] in D.
  destruct (can_blk Z q A C B) as (rho & EZ & H1 & H2 & E3).
  pose proof (kT_ok k) as HT. set (T := kT k) in *.
  set (F := FE q T). assert (HF : famOK F) by exact HT.
  assert (Hs : rho <= maxS F) by (cbn [maxS F]; lia).
  pose proof (usedF_eq F rho rho HF Hs (le_n _)) as U. rewrite Nat.sub_diag in U.
  destruct (phiF_end F HF) as [c0 Hc0]. pose proof (roundT_c _ _ _ _ _ Hc0) as UE. fold (usedEnd F) in UE.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C2.
  unfold cellsF, encF in U. cbn [F phiF endF fst snd] in U, C2.
  assert (EPs : enc (phiE q rho) = regP [] Z) by (rewrite EZ; reflexivity).
  rewrite EPs, (rl_regP [] Z eq_refl), C in U. cbn [hc] in U.
  set (wx := blk q (Lp q - 1)) in *.
  assert (Ex : rl (enc (3 :: dg wx ++ [0])) = 6 * q + N.to_nat (cellsW wx) + 9).
  { pose proof (rl_regP [] wx eq_refl) as RX. unfold regP in RX. cbn [app hc] in RX. assert (BL : length wx = q) by apply blk_len. rewrite BL in RX.
    rewrite !rl_enc in *. cbn [dsum length] in *. lia. }
  rewrite Ex in C2.
  destruct (R (ls l K) n r) as (n' & Rn & Qn).
  rewrite (cl_P k [] Z Hk eq_refl), C in Qn. cbn [hc] in Qn. fold T in Qn.
  assert (Hneed : usedF F rho rho + usedEnd F <= N.to_nat G - c) by (unfold gfrz, cwx in Hg; fold wx in Hg; lia).
  pose proof (lin3c4_gap.gap_ovf_debris q T rho (N.to_nat G - c) l K n' r HT ltac:(lia) Hneed) as RO.
  exists (S (3 * S rho + n')). split.
  - eapply evstep_progress_trans; [exact Rn|]. rewrite cfgK_P by exact Hk. fold T. rewrite <- EPs.
    replace (Z.to_nat (gfrz q Iv)) with (N.to_nat G - c - usedF (FE q T) rho rho - usedEnd (FE q T))
      by (fold F; unfold gfrz, cwx; fold wx; (clear - C2 D E E3 F HL Hneed T U UE wx;lia)).
    replace q with (S (q - 1)) at 5 by lia.
    rewrite <- (lin3e58_eb.wov_fzB (q - 1) _ ltac:(lia)). replace (S (q - 1)) with q by lia. exact RO.
  - fold T. lia.
Qed.
Theorem freeze_V q Iv W G : 1 <= q -> Rep (KV, [], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G)%Z -> 12 * q <= N.to_nat G -> (0 <= gfrz q Iv)%Z ->
  forall l K n r, exists Zc,
    cfgK KV [] W (ls l K) n ([S0]^^(N.to_nat G) *> r) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (lin3e52_even.fzV q ([S0]^^(Z.to_nat (gfrz q Iv)) *> r)) /\
    (Z.of_nat Zc = Z.of_nat (n + cl KV [] W) + Iv + Z.of_N G - 4 * Z.of_nat q)%Z.
Proof.
  intros Hq HR HL HG Hg l K n r.
  destruct (canon_gap KV [] q Iv W G HR ltac:(cbn [hv]; lia) HG) as (Z & c & A & B & C & D & E & R).
  cbn [hv] in D.
  destruct (can_blk Z q A C B) as (rho & EZ & H1 & H2 & E3).
  assert (HZne : Z <> []) by (intro E0; rewrite E0 in C; cbn in C; lia).
  set (F := FVE q). assert (HF : famOK F) by exact Hq.
  assert (Hs : rho <= maxS F) by (cbn [maxS F]; lia).
  pose proof (usedF_eq F rho rho HF Hs (le_n _)) as U. rewrite Nat.sub_diag in U.
  destruct (phiF_end F HF) as [c0 Hc0]. pose proof (roundT_c _ _ _ _ _ Hc0) as UE. fold (usedEnd F) in UE.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C2.
  unfold cellsF, encF in U. cbn [F phiF endF fst snd] in U, C2. unfold phiVE in U, C2. cbn [fst snd] in U, C2.
  assert (EPs : enc (vbody [] (blk q rho)) = regV [] Z /\ vtail (blk q rho) = vtail Z) by (rewrite EZ; split; reflexivity).
  destruct EPs as [EPa EPb].
  rewrite EPa, EPb, (rl_regV [] Z eq_refl HZne), C in U. cbn [hc] in U.
  set (wx := blk q (Lp q - 1)) in *.
  assert (Hwx : wx <> []) by (intro E0; pose proof (blk_len q (Lp q - 1)) as BL; fold wx in BL; rewrite E0 in BL; cbn in BL; lia).
  assert (Ex : rl (enc (vbodyc true [] wx)) + tlen (vtail wx) = 6 * q + N.to_nat (cellsW wx) + 5).
  { pose proof (rl_regV [] wx eq_refl Hwx) as RX. unfold regV, vbody in RX. cbn [app hc] in RX. assert (BL : length wx = q) by apply blk_len. rewrite BL in RX.
    unfold vbodyc. change (addLast true [2]) with [3]. cbn [app]. rewrite !rl_enc in *. cbn [dsum length] in *. lia. }
  destruct (R (ls l K) n r) as (n' & Rn & Qn).
  rewrite (cl_V [] Z eq_refl HZne), C in Qn. cbn [hc] in Qn.
  assert (Hneed : usedF F rho rho + usedEnd F <= N.to_nat G - c) by (unfold gfrz, cwx in Hg; fold wx in Hg; lia).
  destruct (lin3c4_gap.gap_end F rho (N.to_nat G - c) (ls l K) n' r HF Hs Hneed) as (t & _ & RE).
  apply without_counter in RE. unfold lin3c4_gap.phiX, lin3c4_gap.phiT in RE. cbn [F phiF endF fst snd] in RE. unfold phiVE in RE. cbn [fst snd] in RE.
  exists (S (3 * S rho + n')). split.
  - eapply evstep_progress_trans; [exact Rn|]. rewrite cfgK_V. rewrite <- EPa, <- EPb.
    eapply evstep_progress_trans; [exact RE|].
    replace (Z.to_nat (gfrz q Iv)) with (N.to_nat G - c - usedF (FVE q) rho rho - usedEnd (FVE q))
      by (fold F; unfold gfrz, cwx; fold wx; (clear - C2 D E E3 Ex F HL Hneed U UE wx;lia)).
    exact (lin3c4_gap.ovf_pp_wipe' l K (3 * S rho + n') _ _).
  - lia.
Qed.
End lin3e136_frz.

Module lin3e136_ev.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e93_sweep
 lin3e107_cfold lin3e52_even lin3e126_dv lin3e136_gap lin3e136_dv lin3e136_frz.
Local Open Scope nat_scope.
Lemma after_step s obj len k Hd q F0 (g2 : nat) : StepOKC s obj len (k, Hd, q, F0) ->
  forall W G, Rep s W G -> forall l n r, exists W' G' n',
    Rep (k, Hd, q, (F0 - Z.of_nat g2)%Z) W' G' /\ g2 <= N.to_nat G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->* cfgK k Hd W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + cl k Hd W' + N.to_nat G' = n + clS s W + N.to_nat G + len + g2.
Proof.
  intros HS W G HR l n r. destruct (HS W G HR l n ([S0]^^g2 *> r)) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  exists W1, (G1 + N.of_nat g2)%N, n1. cbn [cfgS clS] in *.
  destruct HR1 as (A & B & C & D).
  split; [split; [exact A|]; split; [exact B|]; split; [exact C|]; lia|].
  split; [lia|]. split; [|lia].
  replace (N.to_nat (G1 + N.of_nat g2)) with (N.to_nat G1 + g2) by lia. rewrite zeros_add. exact R1.
Qed.
Section After.
Variables (s : sst) (obj : side -> side) (len : nat) (q : nat) (F0 : Z) (g2 : nat).
Hypothesis Hq : 2 <= q.
Hypothesis Hg2 : 12 * q <= g2.
Theorem death_E_after h : StepOKC s obj len (KE, [h], q, F0) ->
  (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z -> (0 <= gdead q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l n r, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Db *> [S0]^^(Z.to_nat (gdead q (F0 - Z.of_nat g2))) *> r) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q - 3)%Z.
Proof.
  intros HS HL Hg W G HR l n r.
  destruct (after_step s obj len KE [h] q F0 g2 HS W G HR l n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (death_E h q _ W' G' Hq HR' ltac:(lia) ltac:(lia) Hg l n' r) as (X & R2 & EX).
  exists X. split; [eapply evstep_trans; [exact R1|exact R2]|lia].
Qed.
Theorem death_1_after h : StepOKC s obj len (K1, [h], q, F0) ->
  (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z -> (0 <= gdead q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l n r, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->+
    ls l [2; X] {{C}}> [S1] *> [S0]^^(6 * Lp (q - 1) + 2) *>
      trainR (lin3e12_place.dtr (q - 1)) (mk6 *> [S0]^^6 *> lin3d27_death.Ddeath *> [S0]^^(Z.to_nat (gdead q (F0 - Z.of_nat g2))) *> r) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q - 4)%Z.
Proof.
  intros HS HL Hg W G HR l n r.
  destruct (after_step s obj len K1 [h] q F0 g2 HS W G HR l n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (lin3e136_d1.death_1 h q _ W' G' Hq HR' ltac:(lia) ltac:(lia) Hg l n' r) as (X & R2 & EX).
  exists X. split; [eapply evstep_progress_trans; [exact R1|exact R2]|lia].
Qed.
Theorem death_V_after h : StepOKC s obj len (KV, [h], q, F0) ->
  (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z -> (0 <= gdead q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l n r, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Dv *> [S0]^^(Z.to_nat (gdead q (F0 - Z.of_nat g2))) *> r) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q + 1)%Z.
Proof.
  intros HS HL Hg W G HR l n r.
  destruct (after_step s obj len KV [h] q F0 g2 HS W G HR l n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (death_V h q _ W' G' Hq HR' ltac:(lia) ltac:(lia) Hg l n' r) as (X & R2 & EX).
  exists X. split; [eapply evstep_trans; [exact R1|exact R2]|lia].
Qed.
Theorem freeze_P_after k : k <> KV -> StepOKC s obj len (k, [], q, F0) ->
  (12 * Z.of_nat q <= F0)%Z -> (0 <= gfrz q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l K n r, exists Zc,
    cfgS s W (ls l K) n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (fzB (q - 1) (tc (kT k) *> [S0]^^(Z.to_nat (gfrz q (F0 - Z.of_nat g2))) *> r)) /\
    (Z.of_nat Zc = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 - 4 * Z.of_nat q - 4 - Z.of_nat (tlen (kT k)))%Z.
Proof.
  intros Hk HS HL Hg W G HR l K n r.
  destruct (after_step s obj len k [] q F0 g2 HS W G HR (ls l K) n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (freeze_P k q _ W' G' Hk Hq HR' ltac:(lia) ltac:(lia) Hg l K n' r) as (Zc & R2 & EX).
  exists Zc. split; [eapply evstep_progress_trans; [exact R1|exact R2]|lia].
Qed.
Theorem freeze_V_after : StepOKC s obj len (KV, [], q, F0) ->
  (12 * Z.of_nat q <= F0)%Z -> (0 <= gfrz q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l K n r, exists Zc,
    cfgS s W (ls l K) n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (lin3e52_even.fzV q ([S0]^^(Z.to_nat (gfrz q (F0 - Z.of_nat g2))) *> r)) /\
    (Z.of_nat Zc = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 - 4 * Z.of_nat q)%Z.
Proof.
  intros HS HL Hg W G HR l K n r.
  destruct (after_step s obj len KV [] q F0 g2 HS W G HR (ls l K) n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (freeze_V q _ W' G' ltac:(lia) HR' ltac:(lia) ltac:(lia) Hg l K n' r) as (Zc & R2 & EX).
  exists Zc. split; [eapply evstep_progress_trans; [exact R1|exact R2]|lia].
Qed.
Definition gback (h : nat) : nat := Z.to_nat (- (F0 - Z.of_nat g2 + Z.of_nat h * p4 (S q) + bk q h)).
Theorem backoff_after k h : k <> KV -> StepOKC s obj len (k, [h], q, F0) ->
  (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z -> (F0 - Z.of_nat g2 + Z.of_nat h * p4 (S q) + bk q h <= 0)%Z ->
  forall W G, Rep s W G -> forall l n r, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->* cfgK k [0] (W0 (q - 1)) (ls l [2; X]) 2 ([S0]^^(gback h) *> r) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q - 3 - Z.of_nat (tlen (kT k)))%Z /\
    (X + 4) + 2 + cl k [0] (W0 (q - 1)) + gback h = n + clS s W + N.to_nat G + len + g2.
Proof.
  intros Hk HS HL HB W G HR l n r.
  destruct (after_step s obj len k [h] q F0 g2 HS W G HR l n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (backoff k h q _ W' G' Hk Hq HR' ltac:(lia) ltac:(lia) HB) as (_ & F).
  destruct (F l n' r) as (X & R2 & EX & QX).
  exists X. split; [eapply evstep_trans; [exact R1|exact R2]|]. split; [lia|]. unfold gback. lia.
Qed.
End After.
End lin3e136_ev.

Module lin3e136_fs.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e93_sweep
 lin3e107_cfold lin3e52_even lin3e126_dv lin3e136_gap lin3e136_frz lin3e136_ev.
Local Open Scope nat_scope.
Lemma zinf n : [S0]^^n *> const s0 = const s0.
Proof. induction n as [|n IH]; [reflexivity|]. cbn. rewrite IH. symmetry. apply const_unfold. Qed.
Section Blank.
Variables (s : sst) (obj : side -> side) (len : nat) (q : nat) (F0 : Z).
Hypothesis Hq : 2 <= q.
Theorem freeze_P_blank k : k <> KV -> StepOKC s obj len (k, [], q, F0) -> (12 * Z.of_nat q <= F0)%Z ->
  forall W G, Rep s W G -> forall l K n, exists Zc,
    cfgS s W (ls l K) n ([S0]^^(N.to_nat G) *> obj (const s0)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (fzB (q - 1) (tc (kT k) *> const s0)) /\
    (Z.of_nat Zc = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 - 4 * Z.of_nat q - 4 - Z.of_nat (tlen (kT k)))%Z.
Proof.
  intros Hk HS HL W G HR l K n. set (g2 := Z.to_nat (F0 + 2 * Z.of_nat q + 4 + cwx q) + 12 * q).
  assert (Hc : (0 <= cwx q)%Z) by (unfold cwx; lia).
  destruct (freeze_P_after s obj len q F0 g2 Hq ltac:(unfold g2; lia) k Hk HS HL ltac:(unfold gfrz, g2; lia) W G HR l K n (const s0)) as (Zc & R & E).
  exists Zc. rewrite !zinf in R. split; [exact R|exact E].
Qed.
Theorem freeze_V_blank : StepOKC s obj len (KV, [], q, F0) -> (12 * Z.of_nat q <= F0)%Z ->
  forall W G, Rep s W G -> forall l K n, exists Zc,
    cfgS s W (ls l K) n ([S0]^^(N.to_nat G) *> obj (const s0)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (lin3e52_even.fzV q (const s0)) /\
    (Z.of_nat Zc = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 - 4 * Z.of_nat q)%Z.
Proof.
  intros HS HL W G HR l K n. set (g2 := Z.to_nat (F0 + 2 * Z.of_nat q + 4 + cwx q) + 12 * q).
  assert (Hc : (0 <= cwx q)%Z) by (unfold cwx; lia).
  destruct (freeze_V_after s obj len q F0 g2 Hq ltac:(unfold g2; lia) HS HL ltac:(unfold gfrz, g2; lia) W G HR l K n (const s0)) as (Zc & R & E).
  exists Zc. rewrite !zinf in R. split; [exact R|exact E].
Qed.
Theorem death_E_blank h : StepOKC s obj len (KE, [h], q, F0) -> (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z ->
  forall W G, Rep s W G -> forall l n, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj (const s0)) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Db *> const s0) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q - 3)%Z.
Proof.
  intros HS HL W G HR l n. set (g2 := Z.to_nat (F0 + p4 (S q) + 8 * Z.of_nat (Lp (q - 1)) + 8) + 12 * q).
  destruct (death_E_after s obj len q F0 g2 Hq ltac:(unfold g2; lia) h HS HL ltac:(unfold gdead, g2; lia) W G HR l n (const s0)) as (X & R & E).
  exists X. rewrite !zinf in R. split; [exact R|exact E].
Qed.
Theorem death_V_blank h : StepOKC s obj len (KV, [h], q, F0) -> (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z ->
  forall W G, Rep s W G -> forall l n, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj (const s0)) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Dv *> const s0) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q + 1)%Z.
Proof.
  intros HS HL W G HR l n. set (g2 := Z.to_nat (F0 + p4 (S q) + 8 * Z.of_nat (Lp (q - 1)) + 8) + 12 * q).
  destruct (death_V_after s obj len q F0 g2 Hq ltac:(unfold g2; lia) h HS HL ltac:(unfold gdead, g2; lia) W G HR l n (const s0)) as (X & R & E).
  exists X. rewrite !zinf in R. split; [exact R|exact E].
Qed.
Theorem death_1_blank h : StepOKC s obj len (K1, [h], q, F0) -> (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z ->
  forall W G, Rep s W G -> forall l n, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj (const s0)) -[tm]->+
    ls l [2; X] {{C}}> [S1] *> [S0]^^(6 * Lp (q - 1) + 2) *>
      trainR (lin3e12_place.dtr (q - 1)) (mk6 *> [S0]^^6 *> lin3d27_death.Ddeath *> const s0) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q - 4)%Z.
Proof.
  intros HS HL W G HR l n. set (g2 := Z.to_nat (F0 + p4 (S q) + 8 * Z.of_nat (Lp (q - 1)) + 8) + 12 * q).
  destruct (death_1_after s obj len q F0 g2 Hq ltac:(unfold g2; lia) h HS HL ltac:(unfold gdead, g2; lia) W G HR l n (const s0)) as (X & R & E).
  exists X. rewrite !zinf in R. split; [exact R|exact E].
Qed.
End Blank.
Definition tofs (k : kd) : Z := match k with KE => (-3)%Z | K1 => (-4)%Z | KV => 1%Z end.
End lin3e136_fs.

Module lin3e138_life1.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d26_walk lin3d27_death lin3d40_hp lin3m1_shed
 lin3d44_partial lin3s7_blk lin3e12_place lin3e82_word lin3e136_gap.
Local Open Scope nat_scope.
Definition fbehind1 (p g : nat) (r : side) : side := trainR (dtr p) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> r).
Lemma Blife1T p l gg : 1 <= p -> l <= 1 -> 2 <= gg <= 3 ->
  forall L K N g r, Forall (le 2) K -> N + rl (Tp :: T1 :: lin3e51_wakef.fzr p) = 8 * Lp p + 4 * p + 12 ->
  CBr L K [] (tc (tailOf l) *> [S0]^^gg *> [S1]^^7 *> rs (T1 :: lin3e51_wakef.fzr p) ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
  L {{C}}> [S1;S0] *> rs (fw ((l + gg + 4) :: K) (repeat Tp (6 * Lp p))) ([S0] *> fbehind1 p g r).
Proof.
  intros Hp Hl Hg L K N g r HK HN. pose proof (Lp_pos p) as HL.
  pose proof (lin3e51_wakef.fzr_eq p) as EY. set (Y := lin3e51_wakef.fzr p) in *.
  destruct (conjO p (2 * Lp p - 1) t1 (or_intror eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. rewrite <- EY in C1, Hc.
  destruct (W0_facts p Hp) as (_ & HL0 & _ & EP0 & _).
  assert (Ecl : rl (enc (phiO p (2 * Lp p - 2))) = 6 * p + N.to_nat (cellsW (W0 p)) + 11).
  { assert (EP0' : regP [0] (W0 p) = enc (phiO p (2 * Lp p - 2))) by (rewrite EP0; reflexivity).
    rewrite <- EP0', (rl_regP [0] (W0 p) eq_refl), HL0. cbn [hc]. lia. }
  pose proof (lin3e136_d1.UKg_W0 p Hp) as EU. unfold lin3e108_end.UKg in EU.
  pose proof (lin3e136_gap.cw0_le p Hp) as HC. pose proof (lin3e51_blife.Lp_ge p) as HLp.
  set (D := N - c).
  assert (EN : N = c + D) by (unfold D; lia).
  replace (N + g) with (c + (D + g)) by lia. rewrite (zeros_add c (D + g)).
  eapply evstep_trans; [apply (lin3e131_frzv3.fcontact l gg L K Y _ Hl Hg)|].
  eapply evstep_trans; [exact (lin3c1_entry.after_gadget (base (ls L ((l + gg + 4) :: K)) 2) Y t1 _ t1 c ([S0]^^(D + g) *> r) Hc)|].
  pose proof (train_free_x p (Kd p + Z.of_nat g) (D + g) L ((l + gg + 4) :: K) [] 2 r Hp
                ltac:(constructor; [lia|exact HK]) ltac:(unfold D; lia) ltac:(lia)) as T.
  change (fresh p) with (2 * Lp p - 2) in T. rewrite app_nil_r in T.
  unfold wlist in T. cbn [app] in T. rewrite (Mdeath_hd p Hp) in T.
  change (tl0 (repeat Tp 7)) with (repeat Tp 6) in T.
  rewrite (rs_rep 6) in T. fold (dtr p) in T.
  replace (S (6 * Lp p - 1)) with (6 * Lp p) in T by lia.
  replace (Z.to_nat (Kd p + Z.of_nat g - Kd p)) with g in T by lia.
  apply progress_evstep. exact T.
Qed.
Lemma stk_ge2 D : Forall (le 2) (stk D).
Proof. unfold stk. apply Forall_rev. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (y & <- & _). lia. Qed.
Lemma fw_token t D M : 6 <= t <= 8 -> D <> [] -> fw (t :: stk D) (repeat Tp (S M)) = enc (inc_head D ++ [t - 2]) ++ repeat Tp M.
Proof.
  intros Ht HD. unfold fw. apply lin3d0_closure.fw_walk.
  assert (C : t = 6 \/ t = 7 \/ t = 8) by lia.
  destruct C as [-> | [-> | ->]]; cbn [walk Nat.leb nz repeat andb]; unfold wstep; cbn [Nat.sub tl0 repeat app];
    (rewrite walk_stk by (try exact HD; reflexivity)); rewrite enc_app, <- app_assoc; reflexivity.
Qed.
Theorem v3_stack1 p N g l gg D L m r : 1 <= p -> N + rl (Tp :: T1 :: lin3e51_wakef.fzr p) = 8 * Lp p + 4 * p + 12 ->
  l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> lin3e51_wakef.fzB p ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
  cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^(6 * Lp p) *> fbehind1 p g r).
Proof.
  intros Hp HN Hl Hg HD. unfold lin3e51_wakef.fzB. pose proof (Lp_pos p) as HL.
  pose proof (Blife1T p l gg Hp Hl Hg (base L m) (stk D) N g r (stk_ge2 D) HN) as R.
  replace (6 * Lp p) with (S (6 * Lp p - 1)) in R by lia.
  rewrite (fw_token (l + gg + 4) D (6 * Lp p - 1) ltac:(lia) HD) in R.
  replace (l + gg + 4 - 2) with (l + gg + 2) in R by lia.
  rewrite rs_app, rs_rep, zeros_r in R.
  replace (S (6 * Lp p - 1)) with (6 * Lp p) in R by lia.
  exact R.
Qed.
End lin3e138_life1.

Module lin3e138_frz1c.
Import lin3c3_marker lin3e51_wakef lin3e107_cfold lin3e138_life1.
Local Open Scope nat_scope.
Definition fz1L (p x : nat) : list sym := fzBL p 0 ++ [S1] ++ [S0]^^x.
Lemma fz1_L p x r : fzB p ([S1] *> [S0]^^x *> r) = fz1L p x *> r.
Proof. unfold fz1L. rewrite !Str_app_assoc. exact (fzB_L p 0 ([S1] *> [S0]^^x *> r)). Qed.
Definition fb1L (p g : nat) : list sym := trainL (lin3e12_place.dtr p) ++ mk6 ++ [S0]^^6 ++ lin3d27_death.Ddeath ++ [S0]^^g.
Lemma fb1_L p g r : fbehind1 p g r = fb1L p g *> r.
Proof. unfold fbehind1, fb1L. rewrite trainR_L, !Str_app_assoc. reflexivity. Qed.
End lin3e138_frz1c.

Module lin3e197_turn.
Import Individual62 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e17_any lin3b1_jump lin3e26_step lin3e82_word lin3e107_cfold lin3e136_gap
 lin3e15_psi lin3e136_ev lin3c3_marker lin3t_lang lin3s7_blk lin3e93_sweep.
Local Open Scope nat_scope.
Definition W1 p := blk p (Lp p - 1).
Lemma high p : 1 <= p -> length (W1 p) = p /\
  phiO p (Lp p) = (2 :: [1]) ++ dg (W1 p) ++ [0] /\
  (Ew (W1 p) + Z.of_N (cellsW (W1 p)) = p4 (S p) - 2 * Z.of_nat p - 4)%Z.
Proof.
  intro Hp. pose proof (Lp_pos p). unfold W1.
  assert (HN : (N.of_nat (Lp p - 1) < LpN p)%N) by (rewrite LpN_eq; lia).
  assert (Hok : okG (blk p (Lp p - 1))) by (rewrite <- blkN_eq; apply blk_okG; exact HN).
  split; [apply blk_len|]. split.
  - unfold phiO. rewrite Nat.leb_refl. destruct (Lp p =? 0) eqn:D; [apply Nat.eqb_eq in D; lia|reflexivity].
  - destruct (okG_blk _ Hok) as (Hf & _ & _). pose proof (idx3 _ Hf) as E.
    rewrite Ew_Ev, blk_len in E. rewrite <- blkN_eq in E at 1. rewrite idx_blkN in E by exact HN.
    rewrite p4_Lp. lia.
Qed.
Definition upcost p := usedF (FO p tE) (2*Lp p-2) (Lp p-2).
Definition launch p l G r := cfgR l 2 (enc (phiO p (2*Lp p-2))) ([S0]^^G *> r).
Definition surplus p G :=
  (2*p4 (S p) - 2*Z.of_nat p - 10 - Z.of_N (cellsW (W0 p)) - Z.of_nat G)%Z.
Lemma lift_cost p : 1<=p ->
  (Z.of_nat (upcost p) = 3*Z.of_nat (Lp p) - 5
    + Z.of_N (cellsW (W1 p)) - Z.of_N (cellsW (W0 p)))%Z.
Proof.
  intro P. pose proof (lin3c1_entry.Lp_ge5 p P) as A.
  destruct (W0_facts p P) as (_ & L & _ & X & _).
  destruct (high p P) as (M & Y & _).
  pose proof (usedF_eq (FO p tE) (2*Lp p-2) (Lp p-2) (or_introl eq_refl)
    ltac:(cbn [maxS]; lia) ltac:(lia)) as U. fold (upcost p) in U.
  replace (2*Lp p-2-(Lp p-2)) with (Lp p) in U by lia.
  unfold cellsF, encF in U. cbn [phiF fst snd] in U. rewrite X,Y in U.
  change (enc ((2 :: [0]) ++ dg (W0 p) ++ [0])) with (regP [0] (W0 p)) in U.
  change (enc ((2 :: [1]) ++ dg (W1 p) ++ [0])) with (regP [1] (W1 p)) in U.
  rewrite !rl_regP, L,M in U by reflexivity. cbn [hc] in U. lia.
Qed.
Lemma cross p G : 1<=p -> 4*Lp p <= G ->
  Rep (KE,[1],p,(surplus p G - p4 (S p))%Z) (W1 p) (N.of_nat (G-upcost p)) /\
  forall l r, launch p l G r -[tm]->+
   cfgK KE [1] (W1 p) l (3*(Lp p-2)+2) ([S0]^^(G-upcost p) *> r).
Proof.
  intros P B. pose proof (lin3c1_entry.Lp_ge5 p P) as A.
  pose proof (usedF_le4 (FO p tE) (2*Lp p-2) (or_introl eq_refl) ltac:(cbn [maxS];lia)
    (Lp p-2) ltac:(lia)) as T. fold (upcost p) in T.
  destruct (high p P) as (L & Y & E).
  split.
  - split; [intro J; rewrite J in L; cbn in L; lia|]. split; [exact L|]. split; [reflexivity|].
    unfold Eh. rewrite L, <- p4_eq. cbn [hv]. unfold surplus.
    pose proof (lift_cost p P). rewrite p4_Lp in *. lia.
  - intros l r.
    destruct (phi_jump (FO p tE) (2*Lp p-2) (Lp p-2) (G-upcost p) l 2 r
      (or_introl eq_refl) ltac:(cbn [maxS]; lia) ltac:(lia)) as (t & H & R).
    fold (upcost p) in R.
    replace (upcost p+(G-upcost p)) with G in R by lia.
    replace (2*Lp p-2-(Lp p-2)) with (Lp p) in R by lia.
    cbn [phiF fst snd] in R. rewrite Y in R.
    destruct t; [lia|eapply multistep_progress; exact R].
Qed.
Definition gap1 p := 6 * Lp (p-1).
Definition shrink p G := Z.to_nat
  (Z.of_nat (gap1 p) - 4*surplus p G - 4 - bk (S p) 1).
Lemma base_scale p : p4 (S (S p)) = (4 * p4 (S p))%Z.
Proof. rewrite !p4_eq, p4S. reflexivity. Qed.
Lemma small_bk p : 1<=p -> (bk (S p) 1 + Ew (W0 p) = p4 (S p))%Z.
Proof.
  intro P. destruct (W0_facts p P) as (_ & _ & _ & _ & _ & E).
  unfold bk,offh. replace (S p - 1) with p by lia. cbn [Nat.eqb]. lia.
Qed.
Definition permit p G :=
  2<=p /\ 4*Lp p <= G /\
  (16*Z.of_nat p + 24 <= surplus p G /\
   4*surplus p G + 4 + bk (S p) 1 <= Z.of_nat (gap1 p))%Z.
Theorem one_descent p G : permit p G -> forall l r, exists X,
  launch p l G (mk6 *> [S0]^^(gap1 p) *> r) -[tm]->+
  launch p (ls l [2;X]) (shrink p G) r /\
  X + 6 + cl KE [0] (W0 p) + shrink p G =
  3*(Lp p-2)+2 + cl KE [1] (W1 p) + (G-upcost p) + 6 + gap1 p.
Proof.
  intros (P & B & L & U) l r.
  destruct (cross p G ltac:(lia) B) as (HR & R).
  set (a := 16*p+24). set (b := gap1 p - a).
  assert (H : 12*S p <= b /\ a + b = gap1 p).
  { unfold b,a. pose proof (small_bk p ltac:(lia)) as K.
    destruct (W0_facts p ltac:(lia)) as (_&_&_&_&_&E). lia. }
  set (I := (surplus p G - p4 (S p))%Z).
  set (F := (4*I+4-Z.of_nat a)%Z).
  set (s := (KE,[1],p,I)).
  assert (M : vmk s (N.of_nat a) = Some (KE,[1],S p,F)).
  { unfold vmk,s. cbv zeta. unfold F. rewrite nat_N_Z.
    assert (J : (16*Z.of_nat p+24 <= lval [1%nat] p I)%Z).
    { unfold lval,I. cbn [hv]. lia. }
    destruct (bres I) as [|[|[|[|j]]]]; repeat rewrite Z.leb_le;
      repeat match goal with |- context [Z.leb ?x ?y] =>
        rewrite (proj2 (Z.leb_le x y) ltac:(unfold a; (clear - I J P;lia))) end; reflexivity. }
  pose proof (StepOKC_mk _ _ _ M) as Y. rewrite Nat2N.id in Y.
  pose proof (base_scale p) as Sc.
  destruct (backoff_after s _ _ (S p) F b ltac:(lia) (proj1 H) KE 1 ltac:(discriminate) Y
    ltac:(unfold F,I; lia) ltac:(unfold F,I; lia)
    _ _ HR l (3*(Lp p-2)+2) r) as (X & T & _ & C).
  assert (E : gback (S p) F b 1 = shrink p G).
  { unfold gback,shrink,F,I. f_equal. clear - H P Sc a b;lia. }
  rewrite Nat2N.id, E in T,C.
  replace (S p-1) with p in T,C by lia.
  exists X. split; [|unfold s in C; cbn [clS] in C; lia].
  eapply progress_evstep_trans; [apply R|].
  unfold launch. rewrite (proj1 (proj2 (proj2 (proj2 (W0_facts p ltac:(clear - P;lia)))))).
  rewrite <- (proj2 H), (zeros_split a b). exact T.
Qed.
End lin3e197_turn.

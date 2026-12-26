From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3c1_entry lin3c2_coll lin3e51_blife lin3e51_wake lin3e51_wakef lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_frz.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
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
Lemma frzV3_core B0 lo P0 gg : lo <= 2 -> 2 <= gg <= 3 -> Inv (B0 ++ [lo; 0]) -> potD 1 (B0 ++ [lo; 0]) <= P0 ->
  (12 <= fst (fin (B0 ++ [lo; 0%nat])))%Z ->
  exists j Dn, Inv Dn /\ (2 * fs Dn = snd (fin (B0 ++ [lo; 0%nat])) + 2 * Z.of_nat gg + 3)%Z /\ length Dn = length B0 + 1 /\
    potD 1 Dn <= mv3 (length B0) P0 /\
    forall l n r, cfgR l n (enc (2 :: B0)) (tc (tailOf lo) *> [S0]^^gg *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: Dn)) ([S0]^^(6 * Lp p) *> fbehind p g r).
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
  eapply evstep_trans; [apply (v3_stack l gg (1 :: rev K1c) l0 (3 + (3 * j + n)) r Hl Hg); discriminate|].
  cbn [inc_head app]. replace (3 * (1 + j) + n) with (3 + (3 * j + n)) by lia. apply evstep_refl.
Qed.
Theorem frozen_V_g23_law_hd gg h X : 2 <= gg <= 3 -> h <= 1 -> X <> [] -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^gg *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof.
  intros Hg Hh HX HE HS HR. destruct (snoc_ex X HX) as (u & y & EX).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4).
  assert (ED : [h] ++ dg X ++ [0] = ([h] ++ dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4. pose proof (p4pos (length X)) as HP4.
  assert (LB : length ([h] ++ dg u ++ [phi_ y]) = 2 * length X).
  { rewrite EX, !length_app, dg_len. cbn [length]. lia. }
  destruct (frzV3_core ([h] ++ dg u ++ [phi_ y]) (plo y) (length X) gg (plo_le y) Hg S1 S2
              ltac:(h01 h; lia)) as (j & Dn & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct (finish tE [] Dn (mv3 (2 * length X) (length X)) (length X) (or_introl eq_refl) eq_refl F1 F4
              ltac:(lia) LX ltac:(h01 h; lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + j), c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l0 n r. rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (6 * Lp p) with (c + (6 * Lp p - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
Theorem frozen_V_g23_law_nil gg X : 2 <= gg <= 3 -> 2 <= length X -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X - 1) (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 2 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^gg *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof.
  intros Hg LX HE HS HR. assert (HX : X <> []) by (intro E; subst X; cbn in LX; lia). destruct (snoc_ex X HX) as (u & y & EX).
  pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  assert (ED : dg X ++ [0] = (dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4. pose proof (p4pos (length X)) as HP4.
  assert (LB : length (dg u ++ [phi_ y]) = 2 * length X - 1).
  { rewrite EX, !length_app, dg_len. cbn [length]. lia. }
  destruct (frzV3_core (dg u ++ [phi_ y]) (plo y) (length X) gg (plo_le y) Hg S1 S2 ltac:(lia)) as (j & Dn & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct X as [|x0 X']; [congruence|]. cbn [length] in *. rewrite p4S in *.
  destruct (finish2c tE Dn (mv3 (2 * S (length X') - 1) (S (length X'))) (length X') (or_introl eq_refl) F1 F4
              ltac:(lia) ltac:(lia) ltac:(lia)) as (h & Z & k & c & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + j), c. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [lia|].
  split; [unfold Eh, hv; rewrite A3; cbn [length]; rewrite !p4S; h01 h; lia|]. split; [lia|].
  intros l0 n r. rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (6 * Lp p) with (c + (6 * Lp p - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
End FrzV3.

(* 20 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c3_to_d16_seeds c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d27_to_d36_late
 e0_to_e0_fastphi e101_to_e106_link e131_to_f79_base e136_to_e608_balance e15_to_e17_bval e17_to_e54_endl e19_to_e29_pass e21_to_e196_balance e22_to_e57_ev
 e25_to_e67_next e33_to_e108_tow e35_to_e702_origin e50_to_e54_e3end e50_to_e87_run e51_to_e107_sweep e56_to_e71_step e56_to_e84_odd e61_to_e112_gap
 e63_to_e72_lev e70_to_e84_gen e72_climb_to_climb e72_to_e76_num e74_to_e76_ev e74_to_e96_ind e77_to_e95_spec e77_to_e98_inst e93_to_e191_boundary
 e94_to_e109_gh e98_to_e106_ev e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e109_num.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e101_land.
Import lin3t_round lin3k_phi lin3b1_jump lin3e17_word lin3d18_frame lin3d18_late lin3e9_unit lin3e15_psi lin3s7_blk lin3r20_round lin3r20_jumpc
 lin3e101_hand lin3e16_child lin3e16_turn lin3e65_child.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma land_unique P Lam s1 s2 : s1 <= 2 * Lp P -> s2 <= 2 * Lp P -> 1 <= s1 -> 1 <= s2 ->
  UO P t1 s1 = Lam -> UO P t1 (s1 - 1) = (Lam - 4)%Z -> UO P t1 s2 = Lam -> UO P t1 (s2 - 1) = (Lam - 4)%Z -> s1 = s2.
Proof.
  intros H1 H2 P1 P2 A1 B1 A2 B2.
  destruct (Nat.lt_trichotomy s1 s2) as [H|[H|H]]; [|exact H|].
  - pose proof (lin3d18_late.UO_mono P s1 (s2 - 1) ltac:(lia) ltac:(lia)). lia.
  - pose proof (lin3d18_late.UO_mono P s2 (s1 - 1) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma LandOK_of P Lam s0 : 1 <= s0 <= 2 * Lp P -> UO P t1 s0 = Lam -> UO P t1 (s0 - 1) = (Lam - 4)%Z -> NF (blkS P s0) -> LandOK P Lam.
Proof.
  intros H0 A B HN s' Hs' A' B'. rewrite (land_unique P Lam s' s0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) A' B' A B). exact HN.
Qed.
Lemma UO_word P hb w : okG w -> length w = P -> (1 <= idx w)%N ->
  N.to_nat (stOf P hb (idx w)) <= 2 * Lp P /\ 1 <= N.to_nat (stOf P hb (idx w)) /\
  UO P t1 (N.to_nat (stOf P hb (idx w))) = (Ev w + Kc (FO P t1) (regN hb) + 1 + cO P 0)%Z /\
  blkS P (N.to_nat (stOf P hb (idx w))) = w /\ hbS P (N.to_nat (stOf P hb (idx w))) = hb.
Proof.
  intros HG HL H1. destruct (okG_blk w HG) as (_ & Hlt & Hb). rewrite HL in Hlt, Hb.
  destruct (stOf_spec P hb (idx w) Hlt H1) as (_ & _ & _ & Hm). pose proof (LpN_eq P) as EL.
  assert (Hle : N.to_nat (stOf P hb (idx w)) <= 2 * Lp P) by lia.
  assert (Hrh : hbS P (N.to_nat (stOf P hb (idx w))) = hb /\ rhoS P (N.to_nat (stOf P hb (idx w))) = idx w).
  { unfold rhoS, hbS. rewrite N2Nat.id. unfold stOf, offR. cbn [isOdd levF]. destruct hb; cbn [regN N.eqb Pos.eqb].
    - destruct (N.ltb_spec (LpN P) (idx w + (LpN P + 1))); [split; [reflexivity|lia]|lia].
    - destruct (N.ltb_spec (LpN P) (idx w + 1)); [lia|split; [reflexivity|lia]]. }
  split; [exact Hle|]. split; [unfold stOf; lia|]. split; [|split; [|exact (proj1 Hrh)]].
  - rewrite (UO_psi P _ Hle), N2Nat.id. pose proof (psi_t1 P (stOf P hb (idx w))) as E1.
    pose proof (stOf_psi_G P hb w HG HL H1) as E2. lia.
  - unfold blkS. rewrite (proj2 Hrh). exact Hb.
Qed.
Lemma cost4 P s : 1 <= P -> 1 <= s <= 2 * Lp P -> NF (blkS P s) -> snd (rnd (blkS P s)) = true ->
  UO P t1 (s - 1) = (UO P t1 s - 4)%Z.
Proof.
  intros HP Hs HN He.
  destruct (lin3d18_frame.UO_step P t1 s (or_intror eq_refl) Hs) as (c & Ec & _ & R).
  rewrite (phiO_blkS P s HP ltac:(lia) HN) in R.
  pose proof (bridge [hdd (hbS P s)] (blkS P s) t1 (hdd_le _) (or_intror eq_refl)) as B.
  change (2 :: hdd (hbS P s) :: dg (blkS P s) ++ [0]) with (2 :: [hdd (hbS P s)] ++ dg (blkS P s) ++ [0]) in R.
  rewrite B in R. destruct (rnd (blkS P s)) as [[w' cc] e]. cbn [snd] in He. subst e.
  assert (E4 : c = 4) by congruence. lia.
Qed.
Theorem LandOK_word P hb X Lam : 1 <= P -> okG X -> (1 <= idx X)%N -> NF X -> length X = P -> snd (rnd X) = true ->
  (Ev X + Kc (FO P t1) (regN hb) + 1 + cO P 0)%Z = Lam ->
  LandOK P Lam /\
  forall s', 1 <= s' <= 2 * Lp P -> UO P t1 s' = Lam -> UO P t1 (s' - 1) = (Lam - 4)%Z ->
    s' = N.to_nat (stOf P hb (idx X)) /\ blkS P s' = X /\ hbS P s' = hb.
Proof.
  intros HP HG H1 HN HL He EL.
  destruct (UO_word P hb X HG HL H1) as (Hle & Hge & EU & EB & EH).
  set (s0 := N.to_nat (stOf P hb (idx X))) in *. rewrite EL in EU.
  assert (HN0 : NF (blkS P s0)) by (rewrite EB; exact HN).
  assert (E4 : UO P t1 (s0 - 1) = (Lam - 4)%Z).
  { rewrite (cost4 P s0 HP ltac:(lia) HN0 ltac:(rewrite EB; exact He)). lia. }
  split; [exact (LandOK_of P Lam s0 ltac:(lia) EU E4 HN0)|].
  intros s' Hs' A B. rewrite (land_unique P Lam s' s0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) A B EU E4).
  split; [reflexivity|]. split; [exact EB|exact EH].
Qed.
End lin3e101_land.

Module lin3e122_dig.
Import lin3t_round lin3k_phi lin3b1_jump lin3e17_law lin3e17_any lin3d18_frame lin3e9_unit lin3e15_psi lin3s7_blk lin3r20_round lin3r20_jumpc
 lin3e101_hand lin3e101_land lin3e16_child.
Local Open Scope Z_scope.
Definition pz (d : Z) : ps := if d =? 0 then pD else if d =? 1 then pC else if d =? 2 then pB else pA.
Definition cd (d : Z) : Z := if d =? 0 then 1 else if d =? 1 then 0 else if d =? 2 then 2 else 1.
Definition dgt (N : Z) (j : nat) : Z := (N / 4 ^ Z.of_nat j) mod 4.
Fixpoint wz (h : nat) (N : Z) : list ps := match h with O => [] | S h' => pz (dgt N h') :: wz h' N end.
Fixpoint cds (h : nat) (N : Z) : Z := match h with O => 0 | S h' => cd (dgt N h') + cds h' N end.
Definition DigOK (P : nat) (N : Z) : Prop :=
  forall j, (j < P)%nat -> dgt N j = 3 ->
    4 * (N mod 4 ^ Z.of_nat j) + cds j N + 2 * Z.of_nat j + 7 <= 4 ^ Z.of_nat (S j).
Lemma dgt_range N j : 0 <= dgt N j < 4.
Proof. unfold dgt. apply Z.mod_pos_bound. lia. Qed.
Lemma q4pos (k : nat) : 0 < 4 ^ Z.of_nat k.
Proof. apply Z.pow_pos_nonneg; lia. Qed.
Lemma q4S (k : nat) : 4 ^ Z.of_nat (S k) = 4 * 4 ^ Z.of_nat k.
Proof. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma mod_step N h : N mod 4 ^ Z.of_nat (S h) = dgt N h * 4 ^ Z.of_nat h + N mod 4 ^ Z.of_nat h.
Proof.
  rewrite q4S, (Z.mul_comm 4). pose proof (q4pos h). rewrite Z.rem_mul_r by lia. unfold dgt. ring.
Qed.
Lemma wz_len h N : length (wz h N) = h.
Proof. induction h as [|h IH]; cbn [wz length]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma wz_NF h N : NF (wz h N).
Proof.
  induction h as [|h IH]; [constructor|]. cbn [wz]. constructor; [|exact IH].
  unfold pz. repeat match goal with |- context [Z.eqb ?a ?b] => destruct (Z.eqb a b) end; reflexivity.
Qed.
Lemma edg_pz d : 0 <= d < 4 -> edg (pz d) = d.
Proof.
  intro H. unfold pz. destruct (Z.eqb_spec d 0); [subst; reflexivity|]. destruct (Z.eqb_spec d 1); [subst; reflexivity|].
  destruct (Z.eqb_spec d 2); [subst; reflexivity|]. cbn [edg]. lia.
Qed.
Lemma ccl_pz d : Z.of_N (ccl (pz d)) = cd d.
Proof. unfold pz, cd. repeat match goal with |- context [Z.eqb ?a ?b] => destruct (Z.eqb a b) end; reflexivity. Qed.
Lemma cd_range d : 0 <= cd d <= 2.
Proof. unfold cd. repeat match goal with |- context [Z.eqb ?a ?b] => destruct (Z.eqb a b) end; lia. Qed.
Lemma wz_Ew h N : Ew (wz h N) = 4 * (N mod 4 ^ Z.of_nat h).
Proof.
  induction h as [|h IH]; [cbn [wz Ew]; change (4 ^ Z.of_nat 0) with 1; rewrite Z.mod_1_r; reflexivity|].
  cbn [wz Ew]. rewrite wz_len, IH, (edg_pz _ (dgt_range N h)), mod_step, q4S. ring.
Qed.
Lemma wz_cells h N : Z.of_N (cellsW (wz h N)) = cds h N.
Proof. induction h as [|h IH]; [reflexivity|]. cbn [wz cellsW cds]. rewrite N2Z.inj_add, IH, ccl_pz. reflexivity. Qed.
Lemma cds_range h N : 0 <= cds h N <= 2 * Z.of_nat h.
Proof. induction h as [|h IH]; [cbn; lia|]. cbn [cds]. pose proof (cd_range (dgt N h)). lia. Qed.
Lemma Ew_NF w : NF w -> exists k, Ew w = 4 * k /\ 0 <= k < 4 ^ Z.of_nat (length w).
Proof.
  induction 1 as [|x v Hx _ IH]; [exists 0; cbn; lia|]. destruct IH as (k & E & Hk).
  cbn [Ew length]. rewrite E, !q4S. pose proof (q4pos (length v)).
  exists (edg x * 4 ^ Z.of_nat (length v) + k). split; [ring|].
  destruct x; cbn [nfz] in Hx; try discriminate; cbn [edg]; lia.
Qed.
Lemma NF_uniq w1 : forall w2, NF w1 -> NF w2 -> length w1 = length w2 -> Ew w1 = Ew w2 -> w1 = w2.
Proof.
  induction w1 as [|x v IH]; intros [|y w] H1 H2 L E; try discriminate; [reflexivity|].
  inversion H1 as [|? ? Hx Hv]; subst. inversion H2 as [|? ? Hy Hw]; subst. cbn [length] in L. injection L as L.
  destruct (Ew_NF v Hv) as (k1 & E1 & K1). destruct (Ew_NF w Hw) as (k2 & E2 & K2).
  cbn [Ew] in E. rewrite L, E1, E2, q4S in E. rewrite L in K1. pose proof (q4pos (length w)).
  assert (Ed : edg x = edg y) by nia.
  assert (Ek : Ew v = Ew w) by (rewrite Ed in E; lia).
  f_equal; [|exact (IH w Hv Hw L Ek)].
  destruct x, y; cbn [nfz] in Hx, Hy; try discriminate; cbn [edg] in Ed; try reflexivity; lia.
Qed.
Lemma NF_wz X T : NF X -> Ew X = T -> X = wz (length X) (T / 4).
Proof.
  intros HN E. destruct (Ew_NF X HN) as (k & Ek & Hk).
  apply NF_uniq; [exact HN|apply wz_NF|rewrite wz_len; reflexivity|].
  rewrite wz_Ew, <- E, Ek. replace (4 * k / 4) with k by (rewrite Z.mul_comm, Z.div_mul; lia).
  rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma okW_wz_S h N : okW (wz (S h) N) <->
  okW (wz h N) /\ (dgt N h = 3 -> 4 * (N mod 4 ^ Z.of_nat h) + cds h N + 2 * Z.of_nat h + 7 <= 4 ^ Z.of_nat (S h)).
Proof.
  cbn [wz okW]. pose proof (dgt_range N h) as Hd. set (d := dgt N h) in *. set (v := wz h N).
  assert (EI : (valW v + 2 <= LpN (length v))%N <->
               4 * (N mod 4 ^ Z.of_nat h) + cds h N + 2 * Z.of_nat h + 7 <= 4 ^ Z.of_nat (S h)).
  { pose proof (wz_NF h N) as HN. fold v in HN. pose proof (fex_NF v HN) as Ef.
    pose proof (idx3 v ltac:(lia)) as E3. unfold idx in E3. rewrite Ef, N.sub_0_r in E3.
    rewrite Ew_Ev in E3. unfold v in E3 at 2 3 4. rewrite wz_Ew, wz_cells, wz_len in E3.
    unfold v at 2. rewrite wz_len. pose proof (lin3e17_law.LpN_Z h) as EL. lia. }
  unfold pz. destruct (Z.eqb_spec d 0); [split; [intros [A _]; split; [exact A|lia]|intros [A _]; split; [exact A|exact I]]|].
  destruct (Z.eqb_spec d 1); [split; [intros [A _]; split; [exact A|lia]|intros [A _]; split; [exact A|exact I]]|].
  destruct (Z.eqb_spec d 2); [split; [intros [A _]; split; [exact A|lia]|intros [A _]; split; [exact A|exact I]]|].
  split.
  - intros [A B]. split; [exact A|]. intros _. apply EI. exact B.
  - intros [A B]. split; [exact A|]. apply EI. apply B. lia.
Qed.
Theorem okW_wz P N : okW (wz P N) <-> DigOK P N.
Proof.
  induction P as [|P IH]; [split; [intros _ j Hj; lia|intros _; exact I]|].
  rewrite okW_wz_S, IH. split.
  - intros [A B] j Hj Hd. destruct (Nat.eq_dec j P) as [->|Hne]; [exact (B Hd)|apply A; [lia|exact Hd]].
  - intro A. split; [intros j Hj Hd; apply A; [lia|exact Hd]|intro Hd; apply A; [lia|exact Hd]].
Qed.
Theorem can_dig P T :
  (exists X, okG X /\ NF X /\ length X = P /\ Ew X = T) <->
  (0 <= T < 4 ^ Z.of_nat (S P) /\ T mod 4 = 0 /\ DigOK P (T / 4)).
Proof.
  split.
  - intros (X & HG & HN & HL & E). destruct (Ew_NF X HN) as (k & Ek & Hk). rewrite HL in Hk. rewrite E in Ek.
    split; [rewrite q4S; lia|]. split; [rewrite Ek, Z.mul_comm, Z.mod_mul; lia|].
    apply okW_wz. rewrite <- HL, <- (NF_wz X T HN E). exact (okG_NF_okW X HG HN).
  - intros (HT & HM & HD). exists (wz P (T / 4)).
    split; [apply okW_okG, okW_wz; exact HD|]. split; [apply wz_NF|]. split; [apply wz_len|].
    rewrite wz_Ew. rewrite q4S in HT.
    rewrite Z.mod_small by lia. lia.
Qed.
Theorem DigOK_suff P N :
  (forall j r, (j < P)%nat -> 1 <= r <= Z.of_nat j + 1 -> (N + r) mod 4 ^ Z.of_nat (S j) <> 0) -> DigOK P N.
Proof.
  intros H j Hj Hd. destruct (Z.le_gt_cases (4 * (N mod 4 ^ Z.of_nat j) + cds j N + 2 * Z.of_nat j + 7) (4 ^ Z.of_nat (S j))) as [A|A]; [exact A|].
  exfalso. pose proof (cds_range j N) as HC. pose proof (q4pos j) as Hp.
  rewrite q4S in A.
  set (n := N mod 4 ^ Z.of_nat j) in *.
  apply (H j (4 ^ Z.of_nat j - n) Hj ltac:(lia)).
  pose proof (mod_step N j) as MS. rewrite Hd in MS. fold n in MS.
  replace (N + (4 ^ Z.of_nat j - n)) with ((N / 4 ^ Z.of_nat (S j) + 1) * 4 ^ Z.of_nat (S j)) by (rewrite q4S in *; lia).
  apply Z.mod_mul. pose proof (q4pos (S j)). lia.
Qed.
Lemma mod_pow_le (x : Z) (a b : nat) : (a <= b)%nat -> x mod 4 ^ Z.of_nat b = 0 -> x mod 4 ^ Z.of_nat a = 0.
Proof.
  intros H E. apply Z.mod_divide in E; [|pose proof (q4pos b); lia]. apply Z.mod_divide; [pose proof (q4pos a); lia|].
  apply Z.divide_trans with (4 ^ Z.of_nat b); [|exact E].
  exists (4 ^ Z.of_nat (b - a)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.
Theorem DigOK_cut P K N :
  (forall j r, (j < P)%nat -> (j < K)%nat -> 1 <= r <= Z.of_nat j + 1 -> (N + r) mod 4 ^ Z.of_nat (S j) <> 0) ->
  (forall r, 1 <= r <= Z.of_nat P -> (N + r) mod 4 ^ Z.of_nat K <> 0) -> DigOK P N.
Proof.
  intros H1 H2. apply DigOK_suff. intros j r Hj Hr. destruct (Nat.lt_ge_cases j K) as [Hk|Hk]; [exact (H1 j r Hj Hk Hr)|].
  intro E. apply (H2 r ltac:(lia)). exact (mod_pow_le _ K (S j) ltac:(lia) E).
Qed.
Lemma Kc_hb P hb : Kc (FO P t1) (regN hb) = (if hb then 4 ^ Z.of_nat (S P) else 0) - 4 * Z.of_nat P - 10.
Proof.
  unfold Kc, offR, baseF. cbn [isOdd levF]. pose proof (lin3e17_law.LpN_Z P) as EL.
  destruct hb; cbn [regN N.eqb Pos.eqb tlen tc length]; lia.
Qed.
Lemma rnd_NF X : forall c, NF X -> snd (rndc c X) = true.
Proof.
  induction X as [|x v IH]; intros c H; [reflexivity|]. inversion H as [|? ? Hx Hv]; subst.
  specialize (IH c Hv). cbn [rndc]. destruct (rndc c v) as [[w'' c'] e]. cbn [snd] in IH. subst e.
  destruct x; cbn [nfz] in Hx; try discriminate; reflexivity.
Qed.
Definition TL (P : nat) (hb : bool) (Lam : Z) : Z := Lam - Kc (FO P t1) (regN hb) - 1 - cO P 0.
Definition LandDig (P : nat) (hb : bool) (Lam : Z) : Prop :=
  0 <= TL P hb Lam < 4 ^ Z.of_nat (S P) /\ TL P hb Lam mod 4 = 0 /\ DigOK P (TL P hb Lam / 4).
Theorem LandOK_dig P Lam hb : (1 <= P)%nat -> LandDig P hb Lam ->
  LandOK P Lam /\
  forall s', (1 <= s' <= 2 * Lp P)%nat -> UO P t1 s' = Lam -> UO P t1 (s' - 1) = Lam - 4 ->
    blkS P s' = wz P (TL P hb Lam / 4) /\ hbS P s' = hb /\ NF (blkS P s').
Proof.
  intros HP HD. pose proof (proj2 (can_dig P (TL P hb Lam)) HD) as (X & HG & HN & HL & E).
  assert (Hne : X <> []) by (intro E0; rewrite E0 in HL; cbn in HL; lia).
  assert (H1 : (1 <= idx X)%N).
  { unfold idx. rewrite (fex_NF X HN). pose proof (lin3e19_head.valW_NF_pos X HN Hne). lia. }
  destruct (LandOK_word P hb X Lam HP HG H1 HN HL (rnd_NF X true HN)) as [A B].
  { rewrite Ew_Ev, E. unfold TL. lia. }
  split; [exact A|]. intros s' Hs' U1 U2. destruct (B s' Hs' U1 U2) as (_ & EB & EH).
  split; [|split; [exact EH|rewrite EB; exact HN]].
  rewrite EB. pose proof (NF_wz X _ HN E) as EW. rewrite HL in EW. exact EW.
Qed.
End lin3e122_dig.

Module lin3e116_reach.
Import lin3k_phi lin3b1_jump lin3e15_psi lin3e82_word lin3e9_unit lin3e17_word.
Definition hbOfh (h : nat) : bool := Nat.eqb h 0.
Lemma hdd_hbOfh h : h <= 1 -> hdd (hbOfh h) = h.
Proof. destruct h as [|[|h]]; cbn; intros; lia. Qed.
Lemma regP_phiO q h Z : okG Z -> length Z = q -> (1 <= idx Z)%N -> h <= 1 ->
  regP [h] Z = enc (phiO q (N.to_nat (stOf q (hbOfh h) (idx Z)))) /\ (stOf q (hbOfh h) (idx Z) <= 2 * LpN q)%N.
Proof.
  intros HZ HL H1 Hh. destruct (okG_blk Z HZ) as (_ & Hlt & _). rewrite HL in Hlt.
  destruct (reg_phi q (hbOfh h) Z HZ HL H1) as [E _]. destruct (phiFN_O q (stOf q (hbOfh h) (idx Z))) as [E2 _].
  rewrite E2 in E. split.
  - rewrite E. unfold reg, regP. rewrite (hdd_hbOfh h Hh). reflexivity.
  - exact (proj2 (proj2 (proj2 (stOf_spec q (hbOfh h) (idx Z) Hlt H1)))).
Qed.
End lin3e116_reach.

Module lin3e137_emp.
Import lin3e16_turn lin3e35_wok lin3e26_step Znumtheory Zpow_facts lin3e35_size lin3e33_trunc lin3e94_reg lin3e94_trunc lin3e94_end lin3r_rules
 lin3r_round lin3k_phi lin3b2_rle lin3d31_child lin3e35_kap lin3e35_cst lin3e55_off lin3e72_ind lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK
 lin3e29_chain lin3e21_res lin3e77_end lin3e9_inv lin3e77_real lin3e96_ind lin3e50_sweep.
Local Open Scope Z_scope.
Theorem trs_chr_any ka a n Gx objs R l cf : (3 <= ka)%nat ->
  let i := (i0K ka + (a - 2))%nat in
  TrS ka a n Gx objs R l cf ->
  exists (X0 : N) Ktop r0, (2 <= X0)%N /\
    30 * (Z.of_N X0 - 6) = L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
                             (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (a - 2))) /\
    cf = lin3w_wipe.CHr l Ktop [Tp] r0 /\ Forall (le 2) Ktop /\
    rs (tl0 (lin3w_episodes.fw Ktop [Tp])) r0 =
    [S0]^^(N.to_nat (X0 - 2)) *>
      trailR (map (fun r => (fB (P0K ka) r - 2)%N) (rzT ka i n))
             ([S1]^^6 *> [S0]^^(N.to_nat Gx) *> den (runsT (PK ka) objs R) 0inf).
Proof.
  intros Hk i HI. unfold TrS, InvS in HI. fold i in HI.
  destruct HI as (X0 & HS & HX0 & Hne & (_ & HRg & _) & _ & EL30).
  assert (HXs : Forall (fun X => (2 <= X)%N) (map (fB (P0K ka)) (rzT ka i n))).
  { apply Forall_forall. intros X HX. apply in_map_iff in HX as (r & <- & Hr).
    rewrite Forall_forall in HRg.
    pose proof (fB_big (P0K ka) (hK ka) (clK ka) (hl_K ka Hk) (crK ka) (res_K ka Hk) ltac:(pose proof (P0_ge ka Hk); lia) r (HRg r Hr)) as [H _]. lia. }
  destruct (walk_chr _ _ _ _ _ _ _ HX0 HXs HS) as (Ktop & r0 & E & HK & HZ).
  exists X0, Ktop, r0. split; [exact HX0|]. split; [exact EL30|]. split; [exact E|]. split; [exact HK|].
  rewrite HZ, map_map. reflexivity.
Qed.
Theorem end2_gen PE wJ s K' cnt st c l Ktop W0 r0 Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  stk (dg wJ) = s :: K' -> specSt PE wJ cnt = Some (st, c) ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(N.to_nat c) *> Z ->
  lin3w_wipe.CHr (ls l (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3]) ++ [0; N.to_nat cnt])%nat) Ktop W0 r0 -[tm]->* rden st l Z.
Proof.
  intros HK HW Hs HS HZ.
  rewrite app_assoc, (spec_toks s K' (dg wJ) Hs).
  pose proof (toks_walk l (N.to_nat cnt) (1 :: dg wJ ++ [0; 0])%nat Ktop W0 r0 HK HW ltac:(discriminate)) as R4.
  cbn [inc_head] in R4. rewrite HZ in R4.
  eapply evstep_trans; [exact R4|]. exact (specSt_ok PE wJ cnt st c l Z HS).
Qed.
Theorem end2_odd m0 l Fb0 st cs Ktop W0 r0 Z :
  specO m0 l Fb0 = Some (st, cs) -> Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(N.to_nat cs) *> Z ->
  lin3w_wipe.CHr (LOd m0 l Fb0) Ktop W0 r0 -[tm]->* rden st (LbotO l) Z.
Proof.
  intros HS HK HW HZ. unfold specO in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  match type of HS with specSt ?PE ?wJ ?cnt = _ =>
    destruct (stk (dg wJ)) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|];
    pose proof (end2_gen PE wJ s K' cnt st cs (LbotO l) Ktop W0 r0 Z HK HW Es HS HZ) as X end.
  unfold LOd, LO, firstToks. rewrite Es. rewrite Z_N_nat in X. exact X.
Qed.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3e35_kap.P0K.
Theorem end2_even l Fb st cs Ktop W0 r0 Z :
  specE l Fb = Some (st, cs) -> Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(N.to_nat cs) *> Z ->
  lin3w_wipe.CHr (LE l Fb) Ktop W0 r0 -[tm]->* rden st (LbotE l Fb) Z.
Proof.
  intros HS HK HW HZ. unfold specE in HS.
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  match type of HS with specSt ?PE ?wJ ?cnt = _ =>
    destruct (stk (dg wJ)) as [|s K'] eqn:Es; [exfalso; exact (HD (stk_nil _ Es))|];
    pose proof (end2_gen PE wJ s K' cnt st cs (LbotE l Fb) Ktop W0 r0 Z HK HW Es HS HZ) as X end.
  unfold LE, toksF. rewrite Es. rewrite Z_N_nat in X. exact X.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.of_N lin3e35_kap.P0K.
Definition LbotL (m : nat) (Fb1 : N) : side := if Nat.even m then LbotO (seqL m) else LbotE (seqL m) (FbStop m Fb1).
End lin3e137_emp.

Module lin3e140_dth.
Import Znumtheory Zpow_facts lin3e106_link lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d24_leftend lin3d25_train lin3d38_level0 lin3e23_body
 lin3e56_memo lin3e72_ind lin3e9_unit lin3e95_odd lin3e95_even lin3e95_end lin3c3_marker lin3e17_any lin3e84_seq lin3e91_sweep lin3e96_ind
 lin3e93_sweep lin3e82_word lin3e15_psi lin3e50_sweep lin3b1_jump lin3e107_cfold lin3e137_emp.
Local Open Scope Z_scope.
Lemma spec_cfgK q h Z n l r : okG Z -> length Z = q -> (1 <= idx Z)%N -> (h <= 1)%nat ->
  lin3e50_sweep.rden (FO q tE, lin3e9_unit.stOf q (lin3e116_reach.hbOfh h) (idx Z), n) l r
  = lin3e93_sweep.cfgK lin3e93_sweep.KE [h] Z l (N.to_nat n) r.
Proof.
  intros HZ HL H1 Hh. destruct (lin3e116_reach.regP_phiO q h Z HZ HL H1 Hh) as [E _].
  rewrite lin3e136_gap.cfgK_P by discriminate. cbn [lin3e93_sweep.kT]. rewrite E.
  unfold lin3e50_sweep.rden.
  destruct (lin3e9_unit.phiFN_O q (lin3e9_unit.stOf q (lin3e116_reach.hbOfh h) (idx Z))) as [E2 _].
  change (fst (phiFN (FO q tE) ?s)) with (fst (phiFN (FO q t1) s)).
  rewrite E2. reflexivity.
Qed.
Theorem death_pinch q h Z n G K r : (2 <= q)%nat -> okG Z -> length Z = q -> (1 <= idx Z)%N -> (h <= 1)%nat ->
  Forall (le 2%nat) K ->
  12 * Z.of_nat q <= Ew Z -> (12 * q <= N.to_nat G)%nat ->
  let Iv := Ew Z - Z.of_nat h * lin3e93_sweep.p4 (S q) - Z.of_N G in
  0 <= lin3e136_gap.gdead q Iv ->
  exists X : nat, (2 <= X)%nat /\
    Z.of_nat X = Z.of_nat (N.to_nat n + lin3e107_cfold.cl lin3e93_sweep.KE [h] Z) + Ew Z + (1 - Z.of_nat h) * lin3e93_sweep.p4 (S q)
                 - 4 * Z.of_nat q - 3 /\
    lin3e50_sweep.rden (FO q tE, lin3e9_unit.stOf q (lin3e116_reach.hbOfh h) (idx Z), n) (ls 0inf (K ++ lin3d24_leftend.KA))
      ([S0]^^(N.to_nat G) *> r) -[tm]->+
    Barr0 (retS K ([S0]^^(X - 2) *> mk6 *> [S0]^^(6 * Lp (q - 1)) *>
                   trainR (lin3e51_wake.dts (q - 1)) (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (lin3e136_gap.gdead q Iv)) *> r))).
Proof.
  intros Hq HZ HL H1 Hh HK HV HG Iv Hg.
  assert (HR : lin3e93_sweep.Rep (lin3e93_sweep.KE, [h], q, Iv) Z G).
  { unfold lin3e93_sweep.Rep. split; [intro E0; subst Z; cbn in HL; lia|]. split; [exact HL|].
    split; [cbn [hok]; apply Nat.leb_le; exact Hh|].
    unfold Eh, Iv. rewrite HL, lin3e93_sweep.p4_eq. cbn [hv]. lia. }
  assert (HLv : 12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * lin3e93_sweep.p4 (S q)) by (unfold Iv; lia).
  destruct (lin3e136_gap.death_E h q Iv Z G Hq HR HLv HG Hg (ls 0inf (K ++ lin3d24_leftend.KA)) (N.to_nat n) r) as (X & R1 & EX).
  assert (EX' : Z.of_nat X = Z.of_nat (N.to_nat n + lin3e107_cfold.cl lin3e93_sweep.KE [h] Z) + Ew Z + (1 - Z.of_nat h) * lin3e93_sweep.p4 (S q)
                 - 4 * Z.of_nat q - 3) by (unfold Iv in EX; lia).
  assert (HX2 : (2 <= X)%nat) by (pose proof (lin3e93_sweep.p4_eq (S q)) as EP; assert (HP4 : 0 < 4 ^ Z.of_nat (S q)) by (apply Z.pow_pos_nonneg; lia);
      assert (0 <= (1 - Z.of_nat h) * lin3e93_sweep.p4 (S q)) by (rewrite EP; nia); lia).
  exists X. split; [exact HX2|]. split; [exact EX'|].
  rewrite (spec_cfgK q h Z n _ _ HZ HL H1 Hh).
  eapply evstep_progress_trans; [exact R1|].
  pose proof (lin3e23_body.ret_run ([2%nat; X] ++ K) (repeat Tp (S (6 * Lp (q - 1))))
     (trainR (lin3e51_wake.dts (q - 1)) (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (lin3e136_gap.gdead q Iv)) *> r))
     ltac:(constructor; [lia|constructor; [exact HX2|exact HK]]) eq_refl) as R2.
  rewrite lin3e23_body.rs_tl0_rep, lin3e23_body.retS_app in R2. cbn [retS] in R2.
  unfold lin3w_wipe.CHr in R2.
  replace (([2%nat; X] ++ K) ++ lin3d24_leftend.KA) with ([2%nat; X] ++ (K ++ lin3d24_leftend.KA)) in R2 by (rewrite app_assoc; reflexivity).
  rewrite lin3s3_vdesc.ls_app4 in R2.
  pose proof (rs_repP (S (6 * Lp (q - 1))) [] (trainR (lin3e51_wake.dts (q - 1)) (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (lin3e136_gap.gdead q Iv)) *> r))) as ER.
  rewrite app_nil_r in ER. rewrite ER in R2.
  exact R2.
Qed.
Definition qS (m : nat) : nat := (2 * lp (seqL m) + 5)%nat.
Definition ZL (m : nat) (Fb1 : N) : list ps := if Nat.even m then ZfO (S m) (seqL m) Fb1 else ZfE (seqL m) (FbStop m Fb1).
Definition hL (m : nat) : nat := if Nat.even m then 1%nat else 0%nat.
Definition nsL (m : nat) (Fb1 : N) : N := match specL m Fb1 with Some ((_, _, n), _) => n | None => 0%N end.
Definition a2L (m : nat) (Fb1 : N) : Z :=
  Z.of_N (nsL m Fb1) + Z.of_nat (lin3e107_cfold.cl lin3e93_sweep.KE [hL m] (ZL m Fb1)) + Ew (ZL m Fb1)
  + (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m)) - 4 * Z.of_nat (qS m) - 5.
Definition needL (m : nat) (Fb1 : N) : Z :=
  Ew (ZL m Fb1) + (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m)) + 8 * Z.of_nat (Lp (qS m - 1)) + 8.
Lemma specL_form m Fb1 :
  specL m Fb1 = Some ((FO (qS m) tE, lin3e9_unit.stOf (qS m) (lin3e116_reach.hbOfh (hL m)) (idx (ZL m Fb1)), nsL m Fb1), 4%N) /\
  okG (ZL m Fb1) /\ (1 <= idx (ZL m Fb1))%N /\ length (ZL m Fb1) = qS m.
Proof.
  unfold nsL, ZL, hL, qS, specL. destruct (Nat.even m) eqn:Em.
  - destruct (spec_seq_odd m Em Fb1) as (E & H1 & H2 & H3 & _). rewrite E. cbn [lin3e116_reach.hbOfh Nat.eqb].
    split; [reflexivity|]. split; [exact H1|]. split; [exact H2|exact H3].
  - assert (Ho : Nat.odd m = true) by (unfold Nat.odd; rewrite Em; reflexivity).
    destruct (spec_seq_even m Ho (FbStop m Fb1) (FbStop_real m Fb1 Em)) as (E & H1 & H2 & H3 & _).
    replace (S (S (lp (seqL m))) + lp (seqL m) + 3)%nat with (2 * lp (seqL m) + 5)%nat in E by lia.
    rewrite E. cbn [lin3e116_reach.hbOfh Nat.eqb].
    split; [reflexivity|]. split; [exact H1|]. split; [exact H2|exact H3].
Qed.
Lemma LbotL_pin m Fb1 : LbotL m Fb1 = ls 0inf (map N.to_nat (pinchK m) ++ lin3d24_leftend.KA).
Proof. unfold LbotL. destruct (Nat.even m) eqn:Em; [exact (lin3e91_sweep.leftO m Em)|exact (lin3e91_sweep.leftE m _ Em)]. Qed.
End lin3e140_dth.

Module lin3e196_num.
Import lin3k_phi lin3b1_jump lin3e16_child lin3e65_const lin3e56_memo lin3e67_step lin3e70_step lin3e72_run lin3e72_ind lin3e84_seq lin3e76_num
 lin3e76_stop lin3e95_end lin3e96_ind lin3e106_ev lin3e106_link lin3e136_gap lin3e140_dth lin3e82_step lin3e82_word lin3e93_sweep lin3e17_any
 lin3e72_join.
Local Open Scope Z_scope.
Definition sizeC m := (4 * lp (seqL m) + 11)%nat.
Definition scale m := FF (2 * lp (seqL m) + 4).
Definition landing m b := tAS m - eAz (S (S m)) - a2L m b - 2
                            - 4 ^ Z.of_nat (S (sizeC m)) - 3 * Z.of_nat (sizeC m) - 3.
Lemma scale_square m : 4 ^ Z.of_nat (S (sizeC m)) = scale m ^ 2.
Proof. unfold scale, FF, sizeC. rewrite <- Z.pow_mul_r by lia. f_equal. lia. Qed.
Lemma scale_q m : 4 ^ Z.of_nat (S (qS m)) = scale m.
Proof. unfold scale, FF, qS. f_equal. lia. Qed.
Section Even.
Variables (m : nat) (b : N).
Hypothesis Ho : Nat.odd m = true.
Local Notation l := (seqL m).
Local Notation F := (scale m).
Local Notation Fb := (FbStop m b).
Lemma a2_even_form :
  a2L m b = KspE (S m) l + 2 * Z.of_nat (qS m) + 6 + Ew (ZL m b) + F.
Proof.
  assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (FbStop_real m b E) as HF.
  pose proof (ksp_even (S m) l Hm He (memo_seq_closed m) Fb HF) as EK.
  destruct (spec_seq_even m Ho Fb HF) as (ES & _ & _ & EL & _).
  unfold a2L. rewrite lin3e93_sweep.p4_eq, scale_q.
  unfold ZL, hL, nsL, specL. rewrite E, ES.
  rewrite cl_P by (try discriminate; reflexivity). rewrite EL.
  change (hc [0%nat]) with 3%nat. change (tlen (kT KE)) with 0%nat.
  change (1 - Z.of_nat 0) with 1. rewrite Z.mul_1_l. unfold qS.
  lia.
Qed.
Lemma a2_even_bound : a2L m b <= 3 * F /\ a2L m b mod 4 = 0.
Proof.
  assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  destruct (EV_mod4 (S m) l Hm He HR Fb HF) as [EV _].
  destruct (lin3e76_num.atoms (S m) l Hm He HN HL) as (_ & EQ & _).
  destruct (EV_bds (S m) l Hm He HN HL) as (_ & E1 & _).
  destruct (factsE (S m) l Hm He HN HL) as (P & A & L & _ & _ & Z1 & _ & _ & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ.
  destruct (specL_form m b) as (_ & _ & _ & EL).
  pose proof (Ew_ub (ZL m b)) as V. rewrite EL, scale_q in V.
  destruct (Ew_4 (ZL m b)) as [v Ev].
  rewrite a2_even_form. unfold KspE, qS. split; lia.
Qed.
End Even.
Lemma large_counter (F p z a L V T : Z) :
  21 <= a -> p = 46*a+12 -> 15*p <= L -> 3*L+1 <= F ->
  -61*L-1540*a-480 <= 10*z -> 0 <= V ->
  15*T = 22*F^2 - 120*(2*p+4+3)*(F+1) - 127 - 30*F*(80*a+28-8*p-30)
        + 5*(3*(64*z+416*L+8888*a+2714) + 3*(V-80*a-26) + 2*F+60*p+238)+90 ->
  F^2 + 10*F <= T.
Proof.
  intros. assert (A : 120*(2*p+4+3)*(F+1) <= 6*F*(F+1)).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  assert (C : 500*F <= F*F) by (apply Z.mul_le_mono_nonneg_r; lia).
  replace (6*F*(F+1)) with (6*F^2+6*F) in A by ring.
  replace (F*F) with (F^2) in C by ring. lia.
Qed.
Theorem landing_bound m b : Nat.odd m = true ->
  100 * Z.of_nat (sizeC m) + 100 <= scale m /\
  scale m <= landing m b /\ landing m b mod 4 = 0.
Proof.
  intro Ho. assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  pose proof (tA_even (S m) (seqL m) Hm He HR _ HF) as ET.
  pose proof (tA_mod4 (S m) (seqL m) Hm He HR _ HF) as M.
  destruct (factsE (S m) (seqL m) Hm He HN HL) as (P & A & L & L1 & Z0 & Z1 & V & _ & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ, ET.
  replace (Z.of_nat (2 * lp (seqL m) + 4)) with (2 * Z.of_nat (lp (seqL m)) + 4) in ET by lia.
  assert (LB : scale m ^ 2 + 10 * scale m <= tAzE (seqL m)).
  { eapply large_counter; [exact A|exact P|exact L|lia|exact Z0| |exact ET]. clear - ET FQ M P Q0 V Z0 Z1;lia. }
  destruct (a2_even_bound m b Ho) as [UB R].
  unfold landing. rewrite scale_square, (tAS_oddm m E).
  assert (AM : aL (S (S m)) mod 4 = 1) by (unfold aL; cbn [Lp]; (clear - FQ Q0 Z0 Z1;lia)).
  assert (FM : scale m ^ 2 mod 4 = 0).
  { rewrite FQ. replace ((4096 * 16 ^ Z.of_nat (lp (seqL m))) ^ 2) with
      (4 * (4194304 * (16 ^ Z.of_nat (lp (seqL m))) ^ 2)) by ring. clear;lia. }
  unfold sizeC, eAz. split; [lia|]. split.
  - assert (0 <= aL (S (S m))) by (unfold aL; (clear;lia)). clear - AM FQ H L LB M P Q0 R UB Z0 Z1;lia.
  - clear - M R AM FM. rewrite Nat2Z.inj_add, Nat2Z.inj_mul. lia.
Qed.
End lin3e196_num.

Module lin3e140_val.
Import Znumtheory Zpow_facts lin3e106_link lin3k_phi lin3e65_const lin3e65_lock lin3e69_seq lin3e55_off lin3e56_memo lin3e63_step lin3e72_ind
 lin3e74_cyc lin3e69_stop lin3e76_gap lin3e76_odd lin3e36_res lin3e29_chain lin3e71_step lin3e95_odd lin3e95_even lin3e17_any lin3e98_real
 lin3e72_join lin3e76_stop lin3e76_num lin3e96_ind lin3e93_sweep lin3e140_dth.
Local Open Scope Z_scope.
Lemma odd_vnum (P F a aF PF PaF PP Y GKz p : Z) :
  P = 768 * aF + 256 * F -> PP = 768 * PaF + 256 * PF -> 1 <= F -> 5 <= a -> 0 <= aF -> 0 <= PF -> 0 <= PaF -> 4096 * PF <= PP ->
  1000000 <= P -> 1000000 * P <= PP -> a <= P -> p = 46 * a + 12 -> P <= PF ->
  15 * Y = 47040 * PP - 167040 * (16 * PF) + 390 * P - 1044 * (16 * F) + 1920 * a + 624 ->
  5 * GKz = 160 * (1440 * PaF + 828 * PF) + (1440 * aF + 828 * F) - 160 * P - 2020 * a - 668 ->
  24 * p + 60 <= 2 * (4096 * PP) - 8 - 2 * Y.
Proof. intros. lia. Qed.
Theorem val_odd m0 l Fb0 : (1 <= m0)%nat -> Nat.odd m0 = true -> RealL m0 l ->
  12 * Z.of_nat (2 * lp l + 5) <= Ew (ZfO m0 l Fb0).
Proof.
  intros Hm Ho HR. set (p := lp l). pose proof HR as (_ & HN & HL & _).
  destruct (spec_odd m0 l Hm Ho HR Fb0) as (_ & Hok & H1 & HLn & _ & HEv & _). fold p in HEv, HLn.
  destruct (atomsO m0 l Hm Ho HN HL) as (A1 & A2 & A3 & A4 & A5 & A6).
  pose proof (kOf_ge2 m0 l Hm HN HL) as K2. pose proof (lev_pa m0 l Hm HN HL) as Pa. fold p in Pa.
  pose proof (P4_big m0 l Hm HN HL) as PB.
  pose proof (Yodd_val m0 l Hm Ho HR Fb0) as Y15. fold p in Y15.
  pose proof (GK_val m0 l Hm HN HL (lin3e63_step.kOf l - 1)) as GV.
  assert (EK : 16 ^ Z.of_nat (lin3e63_step.kOf l) = 16 * 16 ^ Z.of_nat (lin3e63_step.kOf l - 1)).
  { replace (Z.of_nat (lin3e63_step.kOf l)) with (Z.of_nat (lin3e63_step.kOf l - 1) + 1) by (clear - K2 Y15 p;lia). rewrite Z.pow_add_r by (clear - A1 A3 A4 K2 PB Pa p;lia). change (16 ^ 1) with 16. ring. }
  rewrite EK in *. fold p in A1, A3, A5, PB, Y15, GV.
  set (Y := YsZ p (KfL p) _ _) in *. set (GKz := Z.of_N (GK (m0 + 2) (lin3e63_step.kOf l - 1))) in *.
  set (F := 16 ^ Z.of_nat (lin3e63_step.kOf l - 1)) in *. set (P := 4 ^ Z.of_nat p) in *. set (a := aL m0) in *.
  assert (F1 : 1 <= F) by (unfold F; apply (Z.pow_le_mono_r 16 0); lia).
  assert (PF0 : 0 <= P * F) by (apply Z.mul_nonneg_nonneg; (clear - F F1 P PB;lia)).
  assert (aF0 : 0 <= a * F) by (apply Z.mul_nonneg_nonneg; (clear - A4 F F1 a;lia)).
  assert (PaF0 : 0 <= P * (a * F)) by (apply Z.mul_nonneg_nonneg; (clear - F P PB a aF0;lia)).
  assert (HP : P = 768 * (a * F) + 256 * F) by lia.
  assert (HPP : P * P = 768 * (P * (a * F)) + 256 * (P * F)).
  { transitivity (P * (768 * (a * F) + 256 * F)); [f_equal; exact HP | ring]. }
  assert (HPF : 4096 * (P * F) <= P * P).
  { replace (4096 * (P * F)) with (P * (4096 * F)) by ring. apply Z.mul_le_mono_nonneg_l; (clear - A3 F P PB;lia). }
  assert (HPb : 1000000 * P <= P * P) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (HPF1 : P <= P * F) by (rewrite <- (Z.mul_1_r P) at 1; apply Z.mul_le_mono_nonneg_l; (clear - F F1 P PB;lia)).
  pose proof (odd_vnum P F a (a * F) (P * F) (P * (a * F)) (P * P) Y GKz (Z.of_nat p) HP HPP F1 A4 aF0 PF0 PaF0 HPF PB HPb A5 Pa HPF1
              ltac:(clear - F K2 P Y Y15 a;lia) ltac:(clear - F GKz GV K2 P a;lia)) as N1.
  destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ). fold P in QQ.
  assert (EvZ : Ew (ZfO m0 l Fb0) = 2 * 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y) by (rewrite <- Ew_Ev, HEv; (clear - Y p;lia)).
  rewrite Q6, QQ in EvZ. rewrite EvZ. lia.
Qed.
Lemma even_vnum (u Fk a aF uF ua uaF uu Y p : Z) :
  u = 768 * aF + 256 * Fk -> uu = 768 * uaF + 256 * uF -> 16384 * uF <= uu -> 50000000 * ua <= uu -> 1000000000 * u <= uu ->
  0 <= uF -> 0 <= ua -> 1000000000 <= u -> 16384 * Fk <= u -> 50000000 * a <= u -> 65536 <= Fk -> 21 <= a -> 0 <= aF -> p = 46 * a + 12 ->
  15 * Y = 61440 * uu - 171048960 * uF - 1382400 * ua - 448800 * u - 1069056 * Fk - 6720 * a - 2184 ->
  24 * p + 60 <= 4096 * (16 * uu) - 8 - 2 * Y.
Proof. intros. lia. Qed.
Theorem val_even m0 l Fb : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> FbReal m0 l Fb ->
  12 * Z.of_nat (2 * lp l + 5) <= Ew (ZfE l Fb).
Proof.
  intros Hm He HR HF. set (p := lp l). pose proof HR as (_ & HN & HL & _).
  destruct (spec_even m0 l Hm He HR Fb HF) as (_ & Hok & H1 & HLn & _ & HEv & _). fold p in HEv, HLn.
  destruct (atoms m0 l Hm He HN HL) as (A1 & _ & _ & A4 & A5 & _ & A7 & A8 & A9 & _).
  destruct (bnds m0 l Hm He HN HL) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  pose proof (Yeven_val m0 l Hm He HR Fb HF) as Y15. fold p in Y15.
  fold p in A1, A5, A9, B1, B2, B3, B4, B5, B6, B7, B8, B9.
  set (Y := YF (S (S p)) p _ _) in *.
  set (Fk := 16 ^ Z.of_nat (lin3e63_step.kOf l - 1)) in *. set (u := 4 ^ Z.of_nat (p - 1)) in *. set (a := aL m0) in *.
  assert (aF0 : 0 <= a * Fk) by (apply Z.mul_nonneg_nonneg; (clear - A7 A8 Fk a;lia)).
  pose proof (even_vnum u Fk a (a * Fk) (u * Fk) (u * a) (u * (a * Fk)) (u * u) Y (Z.of_nat p) A5 ltac:(clear - A5;lia) B1 B2 B3 B4 B5 B6 B8 B9 A7 A8 aF0 A9
              ltac:(clear - Y15;lia)) as N1.
  destruct (pw_split p) as (Q5 & Q6 & Q4 & Q3 & QQ). rewrite A1 in QQ.
  assert (EvZ : Ew (ZfE l Fb) = 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y) by (rewrite <- Ew_Ev, HEv; (clear - Y p;lia)).
  rewrite Q6, QQ in EvZ. rewrite EvZ. clear - N1 Y p u;lia.
Qed.
Theorem valL m Fb1 : 12 * Z.of_nat (qS m) <= Ew (ZL m Fb1).
Proof.
  unfold qS, ZL. destruct (Nat.even m) eqn:Em.
  - exact (val_odd (S m) (seqL m) Fb1 ltac:(lia) ltac:(rewrite Nat.odd_succ; exact Em) (memo_seq_closed m)).
  - assert (Ho : Nat.odd m = true) by (unfold Nat.odd; rewrite Em; reflexivity).
    exact (val_even (S m) (seqL m) (FbStop m Fb1) (proj1 (n_ev m Ho)) (proj2 (n_ev m Ho)) (memo_seq_closed m) (FbStop_real m Fb1 Em)).
Qed.
Theorem needL_ub m Fb1 : needL m Fb1 <= 2 * 4 ^ Z.of_nat (S (qS m)) + 8 * Z.of_nat (Lp (qS m - 1)) + 4.
Proof.
  unfold needL. destruct (specL_form m Fb1) as (_ & _ & _ & HL).
  pose proof (Ew_ub (ZL m Fb1)) as HU. rewrite HL in HU. rewrite lin3e93_sweep.p4_eq.
  assert ((1 - Z.of_nat (hL m)) * 4 ^ Z.of_nat (S (qS m)) <= 4 ^ Z.of_nat (S (qS m))) by nia.
  lia.
Qed.
End lin3e140_val.

Module lin3e196_level.
Import lin3e56_memo lin3e72_ind lin3e72_climb lin3e140_dth lin3e140_val.
Local Open Scope Z_scope.
Lemma head_zero_room m b : Nat.odd m = true ->
  4096 * 16 ^ Z.of_nat (lp (seqL m)) <= a2L m b.
Proof.
  intro H. assert (E : Nat.even m = false) by (unfold Nat.odd in H; now apply negb_true_iff).
  pose proof (valL m b) as V.
  unfold a2L. unfold hL. rewrite E, lin3e93_sweep.p4_eq.
  replace (1 - Z.of_nat 0) with 1 by reflexivity. rewrite Z.mul_1_l.
  unfold qS in *. replace (S (2 * lp (seqL m) + 5)) with (2 * lp (seqL m) + 6)%nat by lia.
  rewrite p16_4, (proj1 (proj2 (lin3e98_real.pw_split _))). lia.
Qed.
End lin3e196_level.

Module lin3e196_root.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d18_frame lin3d24_leftend lin3d38_level0 lin3e16_child lin3e23_body lin3e25_body
 lin3e56_memo lin3e67_step lin3e72_ind lin3e72_climb lin3e84_seq lin3e101_root lin3e196_level lin3e140_dth.
Local Open Scope Z_scope.
Definition ChildAt (m : nat) (b : N) (X : side) (s : Q * tape) :=
  let P := S (lp (seqL (S m))) in
  exists sf nf gf, (sf <= 2 * Lp P)%nat /\
    UO P lin3t_round.t1 sf - Z.of_nat gf = tAS m - eAz (S (S m)) - a2L m b - 2 /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = tAS m /\
    s -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK m) ++ KA)) nf (enc (phiO P sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> X).
Theorem pinch_child m b X : Nat.odd m = true -> Fin X ->
  ChildAt m b X (Barr0 (retS (map N.to_nat (pinchK m))
     ([S0]^^(Z.to_nat (a2L m b)) *> mk6 *> X))).
Proof.
  intros H HX. assert (E : Nat.even m = false) by (unfold Nat.odd in H; now apply negb_true_iff).
  pose proof (head_zero_room m b H) as H0.
  pose proof (Z.pow_pos_nonneg 16 (Z.of_nat (lp (seqL m))) ltac:(lia) ltac:(lia)).
  assert (F : FF (2 * lp (seqL m) + 4) <= Z.of_N (Z.to_N (a2L m b)) + 2).
  { unfold FF. replace (2 * lp (seqL m) + 4 + 2)%nat with (2 * lp (seqL m) + 6)%nat by lia.
    rewrite (proj1 (proj2 (lin3e98_real.pw_split _))), <- p16_4. lia. }
  destruct (child_short m (Z.to_N (a2L m b)) O X E F HX) as (sf & nf & gf & B & C & D & R).
  rewrite Z_N_nat in R. exists sf,nf,gf. split; [exact B|]. split; [lia|]. split; assumption.
Qed.
End lin3e196_root.

Module lin3e196_contact.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d18_frame lin3d24_leftend lin3e16_child lin3s7_blk lin3e15_psi
 lin3e69_seq lin3e56_memo lin3e72_ind lin3e72_join lin3e65_child lin3e84_seq lin3e69_lci lin3e9_unit lin3e17_any lin3e82_word lin3e93_sweep
 lin3e101_land lin3e116_reach lin3e122_dig lin3e136_gap lin3e196_num lin3e196_root.
Local Open Scope Z_scope.
Lemma c_zero m : cO (sizeC m) 0 = 7 * Z.of_nat (sizeC m) + 12.
Proof.
  pose proof (memo_seq_closed m) as (_ & HN & HL & _).
  destruct (stats (S m) _ (lev_p (S m) (seqL m) ltac:(lia) HN HL)) as (_ & _ & _ & EK & _).
  rewrite cO0_k. unfold k1, sizeC. rewrite EK. lia.
Qed.
Lemma upper_region P sf : (sf <= 2 * Lp P)%nat ->
  4 ^ Z.of_nat (S P) + 3 + cO P 0 <= UO P t1 sf ->
  exists W, okG W /\ length W = P /\ (1 <= idx W)%N /\
    N.to_nat (stOf P true (idx W)) = sf.
Proof.
  intros Hs H.
  rewrite UO_psi, psiO_cells in H by exact Hs.
  pose proof (lin3e17_law.LpN_Z P) as L. rewrite LpN_eq in L.
  assert (Hc : 0 <= cO P (N.of_nat sf)) by (unfold cO; lia).
  set (r := (N.of_nat sf - LpN P - 1)%N).
  assert (Hr : (1 <= r < LpN P)%N) by (unfold r; rewrite LpN_eq; lia).
  exists (blkN P r). split; [apply blk_okG; lia|]. split; [apply blkN_length|].
  rewrite idx_blkN by lia. split; [lia|].
  change (N.to_nat (r + (LpN P + 1)) = sf). unfold r.
  rewrite LpN_eq. lia.
Qed.
Definition initialC m b : sst := (K1, [0%nat], sizeC m, landing m b).
Theorem child_rep m b X s : Nat.odd m = true -> ChildAt m b X s ->
  exists W n G, Rep (initialC m b) W G /\ okG W /\
    Z.of_nat n + 3 * Z.of_N (stOf (sizeC m) true (idx W)) + 6 = tAS m /\
    s -[tm]->+ cfgS (initialC m b) W (ls 0inf (map N.to_nat (pinchK m) ++ KA))
        n ([S0]^^(N.to_nat G) *> mk6 *> X).
Proof.
  intros H (sf & nf & gf & S1 & U & C & R).
  assert (EP : S (lp (seqL (S m))) = sizeC m) by (unfold sizeC; rewrite lp_S; lia).
  rewrite EP in S1, U, R.
  destruct (landing_bound m b H) as (F & I & _).
  unfold landing in I. pose proof (c_zero m) as E.
  destruct (upper_region _ sf S1 ltac:(lia)) as (W & HG & HL & HW & ES).
  destruct (UO_word _ true W HG HL HW) as (_ & _ & EU & _). rewrite ES, Kc_hb, E in EU.
  exists W,nf,(N.of_nat gf). split.
  - unfold initialC, Rep. split.
    + intro D. rewrite D in HL. unfold sizeC in HL. cbn [length] in HL. lia.
    + split; [exact HL|]. split; [reflexivity|].
      unfold Eh, landing. cbn [hv]. rewrite <- Ew_Ev, HL. lia.
  - split; [exact HG|]. split; [lia|].
    unfold initialC, cfgS. rewrite cfgK_P by discriminate. cbn [kT].
    destruct (regP_phiO _ 0 _ HG HL HW ltac:(lia)) as [ER _].
    change (hbOfh 0) with true in ER. rewrite ER, ES, Nat2N.id. exact R.
Qed.
End lin3e196_contact.

Module lin3e137_end.
Import Znumtheory Zpow_facts lin3e109_num lin3e72_ind lin3e36_resK lin3e72_join lin3e96_ind.
Local Open Scope Z_scope.
Lemma fitsL m : fitsK (S m + 2) (nnL m) /\ (4 <= nnL m)%nat.
Proof.
  pose proof (memo_seq_closed m) as HR. unfold nnL. destruct (Nat.even m) eqn:E.
  - assert (Ho : Nat.odd (S m) = true) by (rewrite Nat.odd_succ; exact E).
    pose proof (lin3e109_num.ro_basic (S m) (seqL m) ltac:(lia) Ho HR) as B. cbv zeta in B.
    destruct B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H4 & HF & _). split; [exact HF|exact H4].
  - assert (He : Nat.even (S m) = true) by (rewrite Nat.even_succ; unfold Nat.odd; rewrite E; reflexivity).
    assert (Hm : (2 <= S m)%nat) by (destruct m; [discriminate E|lia]).
    pose proof (lin3e109_num.re_basic (S m) (seqL m) Hm He HR) as B. cbv zeta in B.
    destruct B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H4 & HF & _). split; [exact HF|exact H4].
Qed.
End lin3e137_end.

Module lin3e140_gap.
Import lin3e16_turn Znumtheory Zpow_facts lin3k_phi lin3e16_child lin3e35_kap lin3e35_cst lin3e72_ind lin3e76_gap lin3e35_hcr lin3e36_res lin3e36_resK
 lin3e21_res lin3e95_end lin3e72_join lin3e96_ind lin3e93_sweep lin3b1_jump lin3e137_end lin3e140_dth lin3e140_val.
Local Open Scope Z_scope.
Lemma pow2_lin n : (40 <= n)%nat -> 1000000000 * Z.of_nat n <= 2 ^ Z.of_nat n.
Proof.
  induction 1 as [|n Hn IH]; [vm_compute; discriminate|].
  replace (Z.of_nat (S n)) with (Z.succ (Z.of_nat n)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma Ai_le i : (Z.of_N (lin3e36_res.Ai i) + 1 <= 16 ^ Z.of_nat i).
Proof.
  induction i as [|i IH]; [cbn; lia|]. cbn [lin3e36_res.Ai].
  replace (Z.of_nat (S i)) with (Z.succ (Z.of_nat i)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma gap_num (W WW F x g kc kp c1 l P0 Lq A B : Z) :
  F = 4 * WW -> 1000000000 * W <= WW -> 1000000000 * (P0 + 1) <= W -> 487 <= P0 -> P0 = 23 * l + 4 ->
  6 * P0 <= kc -> kc <= 7 * P0 + 15 -> kp = 3 * kc - 12 * (P0 + 1) - 28 ->
  c1 = 20 * W + 1010 * l + 326 - 5 * (2 * P0 + 2 + kc) ->
  3 * x = 2 * g + kc + 2 * P0 + 2 -> 0 <= g -> 16 * g <= WW + W + 976 -> 3 * Lq + 1 = F ->
  A = 44 * F - 2610 * x - 180 * c1 + 60 * kc - 30 * kp - 240 * (P0 + 3) + 140 ->
  B = - 240 * (P0 + 3) - 254 + 30 * kc + 855 * x + 45 * c1 - 30 * kp + 120 * P0 + 700 ->
  1000 <= A <= 50 * F /\ 0 <= B <= 100 * F /\ 1000000 * (P0 + 1) <= F /\ 30 * (2 * (4 * F) + 8 * Lq + 4 + 12 * (P0 + 2)) <= 1000 * F.
Proof. intros. lia. Qed.
(* the size of the final gap; gapL below, lin3e196_room.train_room and lin3e456_cap.gap_cap read it off *)
Theorem gap_form m : let ka := (S m + 2)%nat in let P0 := Z.of_nat (P0K ka) in let Lq := Z.of_nat (Lp (S (P0K ka))) in exists F A B,
  qS m = (P0K ka + 2)%nat /\ L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
      (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) = F * A + B /\
  4 ^ Z.of_nat (S (P0K ka + 2)) = 4 * F /\ 3 * Lq + 1 = F /\
  1000 <= A <= 50 * F /\ 0 <= B <= 100 * F /\ 1000000 * (P0 + 1) <= F /\ 30 * (2 * (4 * F) + 8 * Lq + 4 + 12 * (P0 + 2)) <= 1000 * F.
Proof.
  intros ka.
  assert (Hk : (3 <= ka)%nat) by (unfold ka; lia).
  destruct (fitsL m) as [[_ HF] H4]. fold ka in HF.
  assert (HF1 : fitsK ka (nnL m - 1)) by (split; lia).
  destruct (last_chunk_nums ka (nnL m - 1) Hk HF1) as [E3 _]. cbv zeta in E3.
  set (x := Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) in *.
  set (i := (i0K ka + (nnL m - 1))%nat) in *.
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (lin3e76_gap.P0K_real (S m) (seqL m) ltac:(lia) HN HL) as EP. fold ka in EP.
  assert (Eq : qS m = (P0K ka + 2)%nat) by (unfold qS; lia).
  pose proof (lin3e35_cst.P0_ge ka Hk) as HP0.
  pose proof (lin3e35_hcr.c1Z_K ka Hk (kcK ka)) as Ec1.
  pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)) as ElK.
  pose proof (lin3e35_hcr.pow4_L (S (P0K ka))) as EL4. rewrite LpN_eq, nat_N_Z in EL4.
  set (W := 2 ^ Z.of_nat (PbK ka)) in *.
  assert (EF : FF (P0K ka) = 4 * (W * W)).
  { unfold FF, W, PbK. replace (Z.of_nat (P0K ka + 2)) with (1 + Z.of_nat (S (P0K ka))) by lia.
    rewrite Z.pow_add_r by lia. change (4 ^ 1) with 4. f_equal.
    change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by (first [clear - HP0 ka; lia | clear; lia | lia]). rewrite <- Z.pow_add_r by (clear - HP0 ka; lia). f_equal. lia. }
  assert (EF4 : 4 ^ Z.of_nat (S (S (P0K ka))) = FF (P0K ka)) by (unfold FF; f_equal; lia).
  assert (E4q : 4 ^ Z.of_nat (S (P0K ka + 2)) = 4 * FF (P0K ka)).
  { unfold FF. replace (Z.of_nat (S (P0K ka + 2))) with (Z.succ (Z.of_nat (P0K ka + 2))) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (HW9 : 1000000000 * (Z.of_nat (P0K ka) + 1) <= W).
  { pose proof (pow2_lin (PbK ka) ltac:(unfold PbK; (clear - HP0 ka;lia))) as H. unfold PbK in *. fold W in H. lia. }
  assert (HWW : 1000000000 * W <= W * W) by (apply Z.mul_le_mono_nonneg_r; (clear - EP H4 HP0 HW9 W ka; lia)).
  assert (Hka : Z.of_nat ka < 4 ^ Z.of_nat ka) by (apply Z.pow_gt_lin_r; (first [clear - Hk ka; lia | clear; lia | lia])).
  assert (EP0 : Z.of_nat (P0K ka) = 23 * Z.of_N (lK ka) + 4) by (unfold P0K; (clear - ka; lia)).
  assert (Hkc : 6 * Z.of_nat (P0K ka) <= kcK ka /\ kcK ka <= 7 * Z.of_nat (P0K ka) + 15).
  { unfold kcK. pose proof (Nat.Div0.div_le_upper_bound (ka - 3) 2 ka ltac:(clear - H4 HP0 ka;lia)).
    pose proof (Nat.Div0.div_le_upper_bound ka 2 ka ltac:(lia)). destruct (Nat.odd ka); (first [clear - EP EP0 ElK H H0 H4 HP0 Hka ka; lia | clear - EP EP0 ElK H H4 HP0 Hka ka; lia | clear - EP EP0 ElK H0 H4 HP0 Hka ka; lia | lia]). }
  set (g := Z.of_N (GK ka i)) in *.
  set (cz := Z.of_N (cK ka)). set (S16 := 16 ^ Z.of_nat i).
  assert (HS16 : 0 < S16) by (unfold S16; apply Z.pow_pos_nonneg; (first [clear - i; lia | clear; lia | lia])).
  assert (Hcz : 0 <= cz /\ cz <= 126 * 4 ^ Z.of_nat ka).
  { unfold cz, cK, uK. rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. change (Z.of_N 348) with 348. change (Z.of_N 120) with 120. change (Z.of_N 4) with 4.
    assert (64 <= 4 ^ Z.of_nat ka) by (change 64 with (4 ^ 3); apply Z.pow_le_mono_r; (first [clear - Hk ka; lia | clear; lia | lia])). lia. }
  assert (HWp : 4096 * (4 ^ Z.of_nat ka * S16) <= W).
  { unfold W, S16. apply Z.le_trans with (2 ^ Z.of_nat (4 * (i0K ka + nnL m) + 2 * ka + 8)); [|apply Z.pow_le_mono_r; (first [clear - HF ka; lia | clear; lia | lia])].
    replace (Z.of_nat (4 * (i0K ka + nnL m) + 2 * ka + 8)) with (12 + (2 * Z.of_nat ka + 4 * Z.of_nat i)) by (unfold i; lia).
    rewrite !Z.pow_add_r, !Z.pow_mul_r by (first [clear - H4 HP0 Hk i ka; lia | clear; lia | clear - H4 HP0 i ka; lia | clear - H4 HP0 ka; lia | clear - Hk ka; lia | clear - i; lia | lia]). change (2 ^ 12) with 4096. change (2 ^ 2) with 4. change (2 ^ 4) with 16. lia. }
  assert (HcS : 32 * (cz * S16) <= W).
  { apply Z.le_trans with (32 * (126 * 4 ^ Z.of_nat ka * S16)); [apply Z.mul_le_mono_nonneg_l; [lia|apply Z.mul_le_mono_nonneg_r; (first [clear - HS16 Hcz S16 cz ka; lia | clear - HS16 S16; lia | clear - Hcz cz ka; lia | lia])]|].
    assert (0 <= 4 ^ Z.of_nat ka * S16) by (apply Z.mul_nonneg_nonneg; (first [clear - H4 HP0 HS16 S16 ka; lia | clear - H4 HP0 ka; lia | clear - HS16 S16; lia | lia])). clear - HWp;lia. }
  assert (HcA : Z.of_N (cK ka * lin3e36_res.Ai i) <= cz * S16).
  { rewrite N2Z.inj_mul. fold cz. apply Z.mul_le_mono_nonneg_l; [(clear - Hcz cz ka;lia)|]. pose proof (Ai_le i). fold S16 in H. clear - H S16 i;lia. }
  assert (Hg : 0 <= g /\ g <= 2 * (cz * S16 * W) + cz * S16 + 61).
  { split; [unfold g; lia|]. unfold g, GK.
    assert (E1 : Z.of_N (2 * cK ka * 2 ^ N.of_nat (PbK ka) * 16 ^ N.of_nat i) = 2 * (cz * S16 * W)).
    { rewrite !N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z. change (Z.of_N 2) with 2. change (Z.of_N 16) with 16. unfold cz, W, S16. ring. }
    set (t1 := (2 * cK ka * 2 ^ N.of_nat (PbK ka) * 16 ^ N.of_nat i)%N) in *.
    set (t2 := (cK ka * lin3e36_res.Ai i)%N) in *. (clear - E1 EP EP0 ElK H4 HP0 HS16 HWp HcA Hcz S16 W cz i ka t1 t2; lia). }
  assert (HcSW : 32 * (cz * S16 * W) <= W * W).
  { replace (32 * (cz * S16 * W)) with (32 * (cz * S16) * W) by ring. apply Z.mul_le_mono_nonneg_r; (first [clear - EF EF4 EL4 EP EP0 ElK H4 HP0 HS16 HWW HWp HcS S16 W cz i ka; lia | clear - EF EF4 EL4 EP EP0 ElK H4 HP0 HS16 HWW HWp S16 W i ka; lia | clear - HcS S16 W cz; lia | lia]). }
  assert (Hg16 : 16 * g <= W * W + W + 976) by (clear - EP EP0 ElK H4 HP0 HS16 HWp HcS HcSW Hg S16 W cz g i ka;lia).
  rewrite Ec1. fold W.
  set (F := FF (P0K ka)) in *. set (P0 := Z.of_nat (P0K ka)) in *. set (l := Z.of_N (lK ka)) in *. set (kc := kcK ka) in *.
  set (c1 := 20 * W + 1010 * l + 326 - 5 * (2 * P0 + 2 + kc)) in *.
  set (kp := kpZ (P0K ka) kc) in *.
  set (A := 44 * F - 2610 * x - 180 * c1 + 60 * kc - 30 * kp - 240 * (P0 + 3) + 140).
  set (B := - 240 * (P0 + 3) - 254 + 30 * kc + 855 * x + 45 * c1 - 30 * kp + 120 * P0 + 700).
  assert (ELAB : L30 (P0K ka) c1 kp kc x = F * A + B).
  { unfold L30, PO30, CD15. fold F P0. unfold A, B. ring. }
  assert (Ekp : kp = 3 * kc - 12 * (P0 + 1) - 28) by (unfold kp, kpZ, P0; lia).
  exists F, A, B. split; [exact Eq|]. split; [exact ELAB|]. split; [exact E4q|].
  assert (E3L : 3 * Z.of_nat (Lp (S (P0K ka))) + 1 = F) by (clear - EF4 EL4 F H4 HP0 ka;lia). split; [exact E3L|].
  exact (gap_num W (W * W) F x g kc kp c1 l P0 _ A B EF HWW HW9 ltac:(unfold P0; (clear - HP0 ka;lia)) EP0
              (proj1 Hkc) (proj2 Hkc) Ekp eq_refl ltac:(unfold P0; (clear - E3 H4 HP0 P0 g ka kc x;lia)) (proj1 Hg) Hg16 E3L eq_refl eq_refl).
Qed.
Theorem gapL m Fb1 (X0 : N) :
  let ka := (S m + 2)%nat in
  30 * (Z.of_N X0 - 6) = L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
                           (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) ->
  needL m Fb1 + 12 * Z.of_nat (qS m) <= Z.of_N X0 - 6.
Proof.
  intros ka EL. destruct (gap_form m) as (F & A & B & Eq & E & E4 & E3 & HA & HB & HP & HN). fold ka in Eq, E, E4, E3, HP, HN.
  pose proof (needL_ub m Fb1) as HU. rewrite Eq in *. replace (P0K ka + 2 - 1)%nat with (S (P0K ka)) in HU by lia. rewrite E4 in HU. rewrite E in EL.
  pose proof (Z.mul_le_mono_nonneg_l 1000 A F ltac:(lia) (proj1 HA)). lia.
Qed.
Definition gd2L (m : nat) (Fb1 : N) : Z :=
  let ka := (S m + 2)%nat in
  L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
      (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) / 30 - needL m Fb1.
Theorem a2L_lb m Fb1 : 8 * Z.of_nat (qS m) - 5 <= a2L m Fb1.
Proof.
  unfold a2L. pose proof (valL m Fb1) as HV.
  pose proof (lin3e93_sweep.p4_eq (S (qS m))) as EP.
  assert (Hh : (hL m <= 1)%nat) by (unfold hL; destruct (Nat.even m); lia).
  assert (0 <= (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m))) by (rewrite EP; nia).
  lia.
Qed.
End lin3e140_gap.

Module lin3e456_land.
Import lin3e56_memo lin3e67_step lin3e70_step lin3e72_run lin3e72_ind lin3e76_stop lin3e106_ev lin3e106_link lin3e140_dth lin3e140_gap lin3e72_join
 lin3e196_num lin3e65_const.
Local Open Scope Z_scope.
Lemma sector (F p z a L V T : Z) :
  21 <= a -> p = 46*a+12 -> 15*p <= L -> 4096*(3*L+1) <= F ->
  -61*L-1540*a-480 <= 10*z -> z <= -6*L-154*a-140 -> 0 <= V -> V <= 8*F ->
  15*T = 22*F^2 - 120*(2*p+4+3)*(F+1) - 127 - 30*F*(80*a+28-8*p-30)
        + 5*(3*(64*z+416*L+8888*a+2714) + 3*(V-80*a-26) + 2*F+60*p+238)+90 ->
  4*F^2+100*F <= 3*T <= 5*F^2-100*F.
Proof.
 intros.
 assert (A:120*(2*p+4+3)*(F+1)<=F*(F+1)) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (B:0<=120*(2*p+4+3)*(F+1)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (D:30*F*(-F)<=30*F*(30*(80*a+28-8*p-30))) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (E:1000000*F<=F*F) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (F*(F+1)) with (F^2+F) in A by ring.
 replace (30*F*(-F)) with (-30*F^2) in D by ring.
 replace (30*F*(30*(80*a+28-8*p-30))) with (30*(30*F*(80*a+28-8*p-30))) in D by ring.
 replace (F*F) with (F^2) in E by ring. lia.
Qed.
Theorem landing_sector m b : Nat.odd m=true ->
  scale m^2 <= 3*landing m b <= 2*scale m^2.
Proof.
  intro Ho. assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  pose proof (tA_even (S m) (seqL m) Hm He HR _ HF) as ET.
  destruct (factsE (S m) (seqL m) Hm He HN HL) as (P & A & L & L1 & Z0 & Z1 & V & V1 & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ, ET.
  replace (Z.of_nat (2 * lp (seqL m) + 4)) with (2 * Z.of_nat (lp (seqL m)) + 4) in ET by lia.
  assert (LB:4*scale m^2+100*scale m<=3*tAzE (seqL m)<=5*scale m^2-100*scale m).
  { eapply sector;[exact A|exact P|exact L|lia|exact Z0|exact Z1| | |exact ET];lia. }
  pose proof (a2L_lb m b) as D. destruct (a2_even_bound m b Ho) as [UB R].
  unfold landing. rewrite scale_square, (tAS_oddm m E). unfold eAz,sizeC,qS in *.
  rewrite aL_S. lia.
Qed.
End lin3e456_land.

Module lin3e742_even.
Import lin3e69_seq lin3e56_memo lin3e63_step lin3e67_step lin3e72_ind lin3e69_stop lin3e69_size lin3e65_child lin3e84_seq lin3e69_lci lin3e72_join
 lin3e196_num lin3e69_step.
Local Open Scope Z_scope.
Lemma top_bound F a p L Q G Sv H :
 F=4096*Q -> 2208*a+577<=Q -> 1<=a -> p=46*a+12 ->
 16*p<=L -> 3*L+1<=Q -> G<=24*L -> Sv<=4370*Q -> H<=8*L ->
 3*((22*F^2-120*(2*p+4+3)*(F+1)-127-30*F*(80*a+28-8*p-30)-15*(4-4)
  + 5*(3*(p+2+G+H+12*p+51)+3*(Sv-80*a-22-4)+2*F+24*p+103))/15+6)<=5*F^2.
Proof.
 intros.
 assert (U:120*(2*p+4+3)*(F+1)>=0) by nia.
 assert (F^2>=500000*F) by nia. lia.
Qed.
Lemma upper_even m : Nat.even m=true -> 3*tAS m<=5*scale m^2.
Proof.
 intro O. destruct (memo_seq_closed m) as (_ & HN & HL & _).
 assert (M:(1<=S m)%nat) by lia.
 pose proof (lev_pa (S m) (seqL m) M HN HL) as Pa.
 pose proof (lev_am _ _ M HN HL) as Am.
 pose proof (lev_Lp _ _ M HN HL) as Lp.
 destruct (Q_bd _ _ M HN HL) as (Q1 & Q2 & _).
 pose proof (proj2 (Sv_bd _ _ M HN HL)) as Sv.
 pose proof (proj1 (lin3e69_step.F_Q _ _ M HN HL)) as F.
 pose proof (proj2 (G_val _ _ M HN HL)) as G.
 pose proof (proj1 (z_closed _ _ M HN HL (kOf (seqL m)))) as Z0.
 unfold tAS. rewrite O. unfold tAz,N15f,UcR,scale.
 rewrite (Yg_val _ _ M HN HL),(proj1 (Fb2_val _ _ M HN HL)),(proj2 (EvF_lv _ _ M HN HL)).
 replace (Z.of_nat (2*lp (seqL m)+4)) with (2*Z.of_nat (lp (seqL m))+4) by lia.
 pose proof (qKv_k (lp (seqL m)) ltac:(lia)) as Q.
 rewrite (absQ_k (lp (seqL m)) ltac:(clear - Pa;lia)).
 eapply top_bound;[exact F|exact Q2|lia|exact Pa|exact Lp|exact Q1|lia|exact Sv|lia].
Qed.
End lin3e742_even.

Module lin3e196_room.
Import lin3e35_kap lin3e36_res lin3e140_dth lin3e140_val lin3e16_turn lin3e140_gap.
Local Open Scope Z_scope.
Theorem train_room m b : 128 * Z.of_nat (qS m) + 128 <= gd2L m b.
Proof.
  unfold gd2L. cbv zeta. set (ka := (S m + 2)%nat). destruct (gap_form m) as (F & A & B & Eq & E & E4 & E3 & HA & HB & HP & HN). fold ka in Eq, E, E4, E3, HP, HN.
  pose proof (needL_ub m b) as HU. rewrite Eq in *. replace (P0K ka + 2 - 1)%nat with (S (P0K ka)) in HU by lia. rewrite E4 in HU. rewrite E.
  pose proof (Z.mul_le_mono_nonneg_l 1000 A F ltac:(lia) (proj1 HA)). lia.
Qed.
End lin3e196_room.

Module lin3e196_train.
Import lin3r_rules lin3r_round lin3b1_jump lin3e15_psi lin3e17_any lin3e82_word lin3e51_sweepv lin3e93_sweep lin3e84_seq lin3e107_sweep lin3e107_cfold
 lin3e9_unit lin3e17_val lin3d24_leftend lin3e56_memo lin3e72_ind lin3e116_abs lin3e140_dth lin3e140_gap lin3e196_num lin3e196_room lin3e196_contact.
Local Open Scope Z_scope.
Definition shortP m := (2 * lp (seqL m) + 3)%nat.
Definition dead m b := OT (dtsN (S (S (shortP m)))) (Z.to_N (gd2L m b)).
Definition sweptI m b :=
  64 * trv (S (shortP m)) (I1of (landing m b) (shortP m)) + 152 - gd2L m b.
Definition sweptC m b : sst :=
  (KV, [0%nat], (3 + (S (shortP m) + S (sizeC m)))%nat, sweptI m b).
Lemma train_even m b : Nat.odd m = true ->
  StepOKC (initialC m b) (fun r => objsV [dead m b] r) (olen1 (dead m b)) (sweptC m b).
Proof.
  intro H. destruct (landing_bound m b H) as (M & I & R).
  pose proof (train_room m b) as HG.
  assert (Q : qS m = S (S (shortP m))) by (unfold shortP, qS; lia).
  assert (P : sizeC m = (2*qS m+1)%nat) by (unfold sizeC,qS; lia).
  assert (F : scale m = 4 * 4 ^ Z.of_nat (S (S (shortP m)))).
  { rewrite <- scale_q, <- Q, Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
  assert (D : 4 ^ Z.of_nat (S (S (shortP m))) = 4 * 4 ^ Z.of_nat (S (shortP m))).
  { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
  apply lin3f79_base.vobjXC_ok. unfold initialC, dead, sweptC, sweptI.
  change (vobjX ?s (OT ?a ?b)) with (vobj s (OT a b)).
  pose proof (absorb_T (sizeC m) (landing m b) (landing m b)
    (shortP m) (Z.to_N (gd2L m b))) as A.
  rewrite Z2N.id in A by lia. apply A.
  - assert (B:bres (landing m b)=O)
      by (unfold bres;rewrite Z_mod_zero_opp_full by exact R;reflexivity).
    unfold vmk,lval,I1of. rewrite B,sixLz. cbn [hv].
    match goal with |- context[(?x <=? ?y)%Z] => rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end. f_equal. f_equal. ring.
  - unfold I1of. rewrite p4_eq. lia.
  - lia.
Qed.
Import lin3e67_step lin3e136_gap.
Definition budget m b := eAz (S (S m)) + a2L m b + 7 * Z.of_nat (sizeC m) + 9.
Lemma entry_total m b W n G :
  Rep (initialC m b) W G -> okG W ->
  Z.of_nat n + 3 * Z.of_N (stOf (sizeC m) true (idx W)) + 6 = tAS m ->
  Z.of_nat (n + clS (initialC m b) W + N.to_nat G) = budget m b.
Proof.
  intros (_ & HL & _ & EI) HG E.
  pose proof (idx3 W (proj1 (okG_blk W HG))) as EV.
  rewrite Ew_Ev, HL in EV.
  change (stOf (sizeC m) true (idx W)) with (idx W + (LpN (sizeC m) + 1))%N in E.
  pose proof (lin3e17_law.LpN_Z (sizeC m)) as L.
  unfold initialC, clS. rewrite cl_P by (try discriminate; reflexivity).
  change (hc [0%nat]) with 3%nat. change (tlen (kT K1)) with 1%nat.
  unfold Eh, landing in EI. change (hv [0%nat]) with 0 in EI.
  unfold budget. lia.
Qed.
Definition Swept m b X s := exists W G n, Rep (sweptC m b) W G /\
  Z.of_nat (n + clS (sweptC m b) W + N.to_nat G) =
      budget m b + Z.of_nat (olen1 (dead m b)) /\
  s -[tm]->+ cfgS (sweptC m b) W (ls 0inf (map N.to_nat (pinchK m) ++ KA))
                  n ([S0]^^(N.to_nat G) *> X).
End lin3e196_train.

Module lin3i08_pass.
(* the bound on the cells passed that a pinch state starts with *)
Import lin3e107_cfold lin3e196_train.
Local Open Scope nat_scope.
Definition startMeter m b : Z :=
 (budget m b+Z.of_nat (olen1 (dead m b)))%Z.
End lin3i08_pass.

Module lin3e138_carry.
Import lin3e17_any.
Local Open Scope nat_scope.
Lemma Ew_lb w : (- (4 ^ Z.of_nat (S (length w)) - 4) <= 3 * Ew w)%Z.
Proof.
  induction w as [|x v IH]; [cbn; lia|]. cbn [Ew length]. rewrite (p4S (S (length v))).
  pose proof (p4pos (S (length v))). destruct x; cbn [edg]; lia.
Qed.
End lin3e138_carry.

Module lin3e456_cap.
Import lin3e36_res lin3e140_dth lin3e16_turn lin3e140_gap lin3e196_num lin3e138_carry lin3e93_sweep.
Local Open Scope Z_scope.
Lemma need_floor m b : -scale m <= needL m b.
Proof.
 destruct (specL_form m b) as (_ & _ & _ & E).
 pose proof (Ew_lb (ZL m b)) as D. rewrite E,scale_q in D.
 unfold needL,hL. rewrite p4_eq,scale_q. assert (0<=scale m) by (rewrite <-scale_q;apply Z.pow_nonneg;lia).
 destruct (Nat.even m); lia.
Qed.
Theorem gap_cap m b : gd2L m b <= scale m ^ 2.
Proof.
  unfold gd2L. cbv zeta. set (ka := (S m + 2)%nat). destruct (gap_form m) as (F & A & B & Eq & E & E4 & _ & HA & HB & HP & _). fold ka in Eq, E, E4, HP.
  pose proof (need_floor m b) as D. rewrite <-scale_q,Eq,E4 in *. rewrite E.
  pose proof (Z.mul_le_mono_nonneg_l A (50*F) F ltac:(lia) (proj2 HA)) as HFA. pose proof (Z.mul_le_mono_nonneg_l 1000 F F ltac:(lia) ltac:(lia)) as HFF.
  clear -HFA HFF D HB HP. replace ((4*F)^2) with (16*(F*F)) by ring. replace (F*(50*F)) with (50*(F*F)) in HFA by ring. lia.
Qed.
End lin3e456_cap.

Module lin3i18_meter.
Import lin3e16_child lin3e17_val lin3e65_const lin3e56_memo lin3e67_step lin3e72_ind lin3e107_cfold lin3e140_gap lin3e196_num.
Local Open Scope Z_scope.
Lemma train_length q : Z.of_nat (lin3e107_cfold.tlenN (lin3e17_val.dtsN q)) <= 4 * 4 ^ Z.of_nat q - 4.
Proof.
  induction q as [|q IH]; [cbn; lia|].
  rewrite lin3e116_abs.dtsN_S. cbn [lin3e107_cfold.tlenN].
  rewrite lin3e0_fastphi.LpF_eq. pose proof (lin3e17_law.LpN_Z q) as L.
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in * by lia.
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat q) ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem start_parts m b : Nat.odd m = true -> lin3i08_pass.startMeter m b <= 48 * scale m ^ 3 + 37 * scale m.
Proof.
  intro Ho. destruct (a2_even_bound m b Ho) as [A2 _]. destruct (landing_bound m b Ho) as (S100 & _ & _).
  pose proof (lin3e196_room.train_room m b) as GR.
  pose proof (train_length (S (S (lin3e196_train.shortP m)))) as TL.
  assert (F16 : scale m = 16 * 4 ^ Z.of_nat (S (lin3e196_train.shortP m))).
  { unfold scale, FF, lin3e196_train.shortP.
    replace (Z.of_nat (2 * lp (seqL m) + 4 + 2)) with (2 + Z.of_nat (S (2 * lp (seqL m) + 3))) by (clear;lia).
    rewrite Z.pow_add_r by lia. reflexivity. }
  rewrite (Nat2Z.inj_succ (S _)), Z.pow_succ_r in TL by lia.
  pose proof (lin3e456_cap.gap_cap m b) as GC.
  assert (AP : 0 <= aL (S (S m))) by (unfold aL; lia).
  unfold lin3i08_pass.startMeter, lin3e196_train.budget, lin3e196_train.dead, eAz. cbn [olen1].
  set (g := lin3e140_gap.gd2L m b) in *. set (n := tlenN _) in *. set (F := scale m) in *. set (u := 4 ^ Z.of_nat (S (lin3e196_train.shortP m))) in *.
  assert (UP : 0 < u) by (unfold u; apply Z.pow_pos_nonneg; lia).
  rewrite !Nat2Z.inj_add, N_nat_Z, Z2N.id by (clear - GR; lia). change (Z.of_nat 10) with 10. change (Z.of_nat 14) with 14.
  assert (F2 : F ^ 2 <= F ^ 3) by (apply Z.pow_le_mono_r; clear - F16 UP; lia).
  set (f2 := F ^ 2) in *. set (f3 := F ^ 3) in *. clearbody g n f2 f3 u F. lia.
Qed.
Theorem start_cap m b : Nat.odd m = true ->
  lin3i08_pass.startMeter m b <= 4 ^ (6 * Z.of_nat (lp (seqL m)) + 21).
Proof.
  intro Ho. refine (Z.le_trans _ _ _ (start_parts m b Ho) _).
  destruct (lin3e196_num.landing_bound m b Ho) as (S100 & _ & _).
  assert (E : 4 ^ (6 * Z.of_nat (lp (seqL m)) + 21) = 64 * scale m ^ 3).
  { unfold scale, FF. rewrite <- Z.pow_mul_r by lia. change 64 with (4 ^ 3). rewrite <- Z.pow_add_r by lia.
    f_equal. lia. }
  rewrite E.
  set (F := scale m) in *. clearbody F.
  assert (X : 37 * F <= F * F * F) by nia.
  replace (F ^ 3) with (F * F * F) by ring. lia.
Qed.
End lin3i18_meter.

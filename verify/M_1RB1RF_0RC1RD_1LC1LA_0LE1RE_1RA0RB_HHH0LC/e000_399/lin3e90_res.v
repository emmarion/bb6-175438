From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d28_dd lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endw.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma dn_v1b l K1c : (2 * snd (fin (rev K1c ++ [(l + 2)%nat])) = fst (st (0%nat :: l :: K1c)) - 4)%Z.
Proof.
  unfold fin. rewrite stD_app. assert (E : stD (0, 0)%Z (rev K1c) = st K1c).
  { clear. induction K1c as [|d K IH]; [reflexivity|]. cbn [rev st]. rewrite stD_app, IH. reflexivity. }
  rewrite E. cbn [st stD]. destruct (st K1c) as [s t]. unfold step. cbn [fst snd]. lia.
Qed.
Lemma exs_rev K : K <> [] -> exs K <= potD 1 (rev K).
Proof.
  destruct K as [|f K']; [congruence|]. intros _. rewrite pot_zip1. pose proof (exs_potK K' false). cbn [exs]. nia.
Qed.
Lemma dn_res K P : AK K -> K <> [] -> (0 <= fst (st K))%Z -> (1 <= snd (st K))%Z -> potD 1 (rev K) <= P ->
  Inv (rev K ++ [0; 2; 0]) /\ fs (rev K ++ [0; 2; 0]%nat) = (8 * snd (st K) - 2)%Z /\ potD 1 (rev K ++ [0; 2; 0]) <= 2 * length K * P + 1.
Proof.
  intros HA Hne H1 H2 HP. assert (HJ : J K [0; 2; 0]).
  { split; [exact HA|]. destruct (st K) as [s t]. cbn [AD fst snd] in *. unfold step. change (hf 0) with 0%Z. change (hf 2) with 1%Z.
    cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2. destruct (st K) as [s t]. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. cbn [length Nat.even potD Nat.sub]. rewrite ?Nat.mul_0_r.
    pose proof (potK_exs K false) as Q1. pose proof (exs_rev K Hne) as Q2.
    assert (Q3 : 2 * length K * exs K <= 2 * length K * P) by (apply Nat.mul_le_mono_l; lia). lia.
Qed.
Definition mr (q : nat) : nat := 4 * q * (4 * q * q + 12 * q) + 1.
Theorem endword_V_Dd_g1_law Hd X : hok Hd = true -> X <> [] -> (12 <= Ew X)%Z ->
  (4 * (Z.of_nat (mr (length X)) + 1) + 12 * Z.of_nat (length X) + 48 <= 4 * Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 1) - 28)%Z /\ c <= 4 * (mr (length X) + 1) + 12 * length X + 16 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^1 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc tE *> r).
Proof.
  intros HH HX HE HS. pose proof (hok_le Hd HH) as H0.
  destruct (preVO_law Hd X HH HX ltac:(lia)) as (j & l & K1c & B' & lo' & Ks & Hl & B1 & B2 & B3 & B4 & B5 & HSw & HO & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  assert (EM1 : ocontact (enc (2 :: Hd ++ B')) (tailOf lo') 1 ODd = Some (enc (2 :: Hd ++ rev K1c ++ [l + 2]), t1, 0, 0, Some (ODd1, 0))).
  { change (enc (2 :: Hd ++ B')) with (Tp :: T1 :: enc (Hd ++ B')). cbn [ocontact]. rewrite HSw, HO.
    destruct l as [|[|l]]; [| |lia]; cbn [d11 d011 option_map pushK Nat.add].
    - wp (@nil nat) (K1c ++ rev Hd) 2 (@nil rt) (@nil nat). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wp (@nil nat) (K1c ++ rev Hd) 3 (@nil rt) (@nil nat). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity. }
  destruct (dn_v1 l K1c (length X) Hl B1 ltac:(lia) B5) as (I1 & I2 & I3). pose proof (dn_v1b l K1c) as I4.
  assert (Hm1 : potD 1 (rev K1c ++ [l + 2]) <= 4 * length X * length X + 12 * length X) by nia.
  assert (Hne1 : rev K1c ++ [l + 2] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT Hd _ (rev K1c ++ [l + 2]) Hm1 I1 Hne1) as (j2 & D2 & K & Hj2 & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  assert (E2 : dsc [] (Hd ++ D2) = DEnd (K ++ rev Hd)) by (rewrite (dsc_push Hd H0 [] D2), app_nil_r; exact P5).
  assert (LK : length K = 2 * length X) by (rewrite P8, P3, length_app, length_rev; cbn [length]; lia).
  assert (HKne : K <> []) by (intro E; subst K; cbn in LK; lia).
  assert (EM2 : ocontact (enc (2 :: Hd ++ D2)) t1 0 ODd1 = Some (enc (2 :: Hd ++ rev K ++ [0; 2; 0]), tE, 4, 0, None)).
  { change (enc (2 :: Hd ++ D2)) with (Tp :: T1 :: enc (Hd ++ D2)). cbn [ocontact]. rewrite (sweep_end _ _ E2).
    cbn [oend o1 o1z d1z option_map pushK]. wp [0] (K ++ rev Hd) 2 [T0] [0].
    rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity. }
  rewrite P2 in P7. unfold fs in I2.
  destruct (dn_res K (4 * length X * length X + 12 * length X) P6 HKne ltac:(rewrite P7; lia) ltac:(rewrite P7; lia) ltac:(lia)) as (J1 & J2 & J3).
  assert (Hm2 : potD 1 (rev K ++ [0; 2; 0]) <= mr (length X)) by (unfold mr; rewrite LK in J3; nia).
  destruct (finish tE Hd (rev K ++ [0; 2; 0]) (mr (length X)) (S (length X)) (or_introl eq_refl) HH J1 Hm2
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(rewrite J2, P7; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j2 + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_S Hd X Z A3); rewrite J2, P7 in A4; lia|]. split; [lia|].
  intros l0 n r. eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l0 (3 * j + n) ([S0]^^(4 + cf) *> r) EM1) as RC1. cbn [after] in RC1.
  eapply evstep_trans; [apply progress_evstep; exact RC1|].
  eapply evstep_trans; [exact (tch_P Hd t1 H0 _ _ _ P0 l0 (3 + (3 * j + n)) (ocells ODd1 *> [S0]^^(4 + cf) *> r))|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l0 (3 * j2 + (3 + (3 * j + n))) ([S0]^^cf *> r) EM2) as RC2. cbn [after] in RC2.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC2|].
  replace (3 * (k + 1 + j2 + 1 + j) + n) with (3 * k + (3 + (3 * j2 + (3 + (3 * j + n))))) by lia. apply (R l0 _ r).
Qed.

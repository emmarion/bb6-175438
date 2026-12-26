From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3e90_dig lin3e90_inv lin3e90_run.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive tch (D0 : list nat) : list nat -> list nat -> nat -> Prop :=
| tch0 D : tch D0 D D 0
| tchS D D1 D2 j : dsc (rev D0) D = DTurn (D0 ++ D1) -> length D1 = length D -> tch D0 D1 D2 j -> tch D0 D D2 (S j).
Theorem preT D0 : forall m D, potD 1 D <= m -> Inv D -> D <> [] ->
  exists j D' K1, j <= m /\ tch D0 D D' j /\ Inv D' /\ fin D' = fin D /\ length D' = length D /\ potD 1 D' <= potD 1 D /\
    dsc (rev D0) D' = DEnd (K1 ++ rev D0) /\ AK K1 /\ st K1 = fin D' /\ length K1 = length D' /\ potD 1 (rev K1) <= potD 1 D'.
Proof.
  induction m as [|m IH]; intros D Hm HI Hne;
    pose proof (scan (rev D0) D [] Hne (conj I HI)) as HS; cbn [app rev st length] in HS; fold (fin D) in HS;
    destruct (dsc (rev D0) D) as [Dt|Ke|] eqn:ES; try contradiction.
  - destruct HS as (D1 & E1 & E2 & E3 & E4 & E5). lia.
  - destruct HS as (K1 & E1 & E2 & E3 & E4 & E5 & _). exists 0, D, K1. subst Ke.
    repeat split; try assumption; try lia. constructor.
  - destruct HS as (D1 & E1 & E2 & E3 & E4 & E5). rewrite rev_involutive in E1. subst Dt.
    assert (Hne1 : D1 <> []) by (intro E; subst D1; destruct D; [congruence|discriminate]).
    destruct (IH D1 ltac:(lia) E2 Hne1) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
    exists (S j), D', K1. repeat split; try assumption; try lia; try congruence.
    econstructor; [exact ES|lia|exact P0].
  - destruct HS as (K1 & E1 & E2 & E3 & E4 & E5 & _). exists 0, D, K1. subst Ke.
    repeat split; try assumption; try lia. constructor.
Qed.
Lemma dturn_sound D D' T : dsc [] D = DTurn D' -> roundT (enc (2 :: D)) T = Some (enc (2 :: D'), T, 0).
Proof.
  intro H. pose proof (dsc_sw D []) as HS. rewrite H in HS. destruct HS as (K1 & W & E1 & E2).
  change (enc (2 :: D)) with (Tp :: T1 :: enc D). cbn [roundT]. change (stkL []) with [3] in E1. rewrite E1, E2. reflexivity.
Qed.
Lemma tch_P D0 T : Forall (fun x => x <= 1) D0 -> forall D D' j, tch D0 D D' j -> forall l n r,
  cfgR l n (enc (2 :: D0 ++ D)) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D0 ++ D')) (tc T *> r).
Proof.
  intros H0 D D' j H. induction H as [D|D D1 D2 j E L H IH]; intros l n r; [apply evstep_refl|].
  assert (E' : dsc [] (D0 ++ D) = DTurn (D0 ++ D1)) by (rewrite (dsc_push D0 H0 [] D), app_nil_r; exact E).
  eapply evstep_trans; [apply progress_evstep; exact (roundT_sound _ _ _ _ _ l n r (dturn_sound _ _ T E'))|].
  replace (3 * S j + n) with (3 * j + (3 + n)) by lia. apply IH.
Qed.
Lemma app_split_tail {A} (P : list A) : forall C D E, P ++ D = C ++ E -> length E <= length D -> exists B, D = B ++ E /\ C = P ++ B.
Proof.
  induction P as [|a P IH]; intros C D E H L; [exists C; split; [exact H|reflexivity]|].
  destruct C as [|c C].
  - exfalso. apply (f_equal (@length A)) in H. cbn [app length] in H. rewrite length_app in H. lia.
  - cbn [app] in H. injection H as <- H. destruct (IH C D E H L) as (B & E1 & E2). exists B. split; [exact E1|]. cbn [app]. f_equal. exact E2.
Qed.
Lemma tch_last D0 : forall D D' j, tch D0 D D' j -> forall B, D = B ++ [0] -> exists B', D' = B' ++ [0].
Proof.
  intros D D' j H. induction H as [D|D D1 D2 j E L H IH]; intros B EB; [eauto|]. subst D.
  rewrite dsc_app in E. destruct (dsc (rev D0) B) as [Dt|K2|]; try discriminate. injection E as E.
  destruct (app_split_tail D0 Dt D1 [0] (eq_sym E) ltac:(rewrite L, length_app; cbn [length]; lia)) as (B1 & E1 & _).
  exact (IH B1 E1).
Qed.
Lemma vturn B lo D' : lo <= 2 -> dsc [] (B ++ [lo]) = DTurn D' ->
  exists B' lo', D' = B' ++ [lo'] /\ lo' <= 2 /\ roundT (enc (2 :: B)) (tailOf lo) = Some (enc (2 :: B'), tailOf lo', 0).
Proof.
  intros Hl H. rewrite dsc_app in H. destruct (dsc [] B) as [Dt|K2|] eqn:EB; [| |discriminate].
  - injection H as <-. exists Dt, lo. split; [reflexivity|]. split; [exact Hl|]. apply dturn_sound; exact EB.
  - pose proof (dsc_sw B []) as HS. rewrite EB in HS. change (stkL []) with [3] in HS.
    destruct lo as [|[|[|lo]]]; [discriminate|discriminate| |lia].
    cbn [dsc Nat.leb] in H. destruct K2 as [|p K']; [discriminate|]. destruct p as [|p].
    + cbn [Nat.leb] in H. destruct K'; discriminate.
    + cbn [Nat.leb Nat.sub] in H. rewrite Nat.sub_0_r in H. injection H as <-. exists (rev K' ++ [p]), 0.
      split; [rewrite <- app_assoc; reflexivity|]. split; [lia|].
      change (enc (2 :: B)) with (Tp :: T1 :: enc B). cbn [roundT]. rewrite HS.
      change (stkL (S p :: K')) with (S (S (S p)) :: stkL K'). cbn [endT tailOf Nat.leb Nat.sub]. rewrite Nat.sub_0_r.
      pose proof (walk_turn K' p [] [] eq_refl) as HW. cbn [enc] in HW. rewrite HW. reflexivity.
Qed.
Lemma tch_V D0 : Forall (fun x => x <= 1) D0 -> forall D D' j, tch D0 D D' j -> forall B lo, D = B ++ [lo; 0] -> lo <= 2 ->
  exists B' lo', D' = B' ++ [lo'; 0] /\ lo' <= 2 /\ forall l n r,
    cfgR l n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D0 ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros H0 D D' j H. induction H as [D|D D1 D2 j E L H IH]; intros B lo EB Hl.
  - exists B, lo. split; [exact EB|]. split; [exact Hl|]. intros l n r. apply evstep_refl.
  - subst D. assert (E' : dsc [] (((D0 ++ B) ++ [lo]) ++ [0]) = DTurn (D0 ++ D1)).
    { rewrite <- !app_assoc. cbn [app]. rewrite (dsc_push D0 H0 [] (B ++ [lo; 0])), app_nil_r. exact E. }
    rewrite dsc_app in E'. destruct (dsc [] ((D0 ++ B) ++ [lo])) as [Dv|Kv|] eqn:EV; try discriminate. injection E' as E'.
    destruct (vturn (D0 ++ B) lo Dv Hl EV) as (Bv & lo' & -> & Hl' & HR).
    rewrite <- app_assoc in E'. cbn [app] in E'.
    destruct (app_split_tail D0 Bv D1 [lo'; 0] (eq_sym E') ltac:(rewrite L, length_app; cbn [length]; lia)) as (B1 & E1 & E2).
    subst Bv. destruct (IH B1 lo' E1 Hl') as (B' & lo2 & F1 & F2 & R).
    exists B', lo2. split; [exact F1|]. split; [exact F2|]. intros l n r.
    eapply evstep_trans; [apply progress_evstep; exact (roundT_sound _ _ _ _ _ l n r HR)|].
    replace (3 * S j + n) with (3 * j + (3 + n)) by lia. apply R.
Qed.
Lemma dsc_end0 K B Kf : dsc K (B ++ [0]) = DEnd Kf -> exists K', Kf = 0 :: K'.
Proof. rewrite dsc_app. destruct (dsc K B); try discriminate. cbn. intro H; injection H as <-. eauto. Qed.
Lemma sweep_end D K : dsc [] D = DEnd K -> sweepE [3] (enc D) = End (stkL K).
Proof. intro H. pose proof (dsc_sw D []) as HS. rewrite H in HS. exact HS. Qed.
Lemma vend B lo Kf g : lo <= 2 -> dsc [] (B ++ [lo; 0]) = DEnd Kf ->
  exists l Kc Ks, Kf = 0 :: l :: Kc /\ l <= 1 /\ sweepE [3] (enc B) = End Ks /\
    mend Ks (tailOf lo) g = match v2W (tailOf l) g with Some (W0, T', c) => omap3 (walk (stkL Kc) W0) T' c | None => None end.
Proof.
  intros Hl H. rewrite dsc_app in H. destruct (dsc [] B) as [Dt|Kb|] eqn:EB; try discriminate.
  pose proof (sweep_end B Kb EB) as HS.
  destruct lo as [|[|[|lo]]]; [| | |lia].
  - cbn in H. injection H as <-. exists 0, Kb, (stkL Kb). repeat split; try lia; try assumption.
  - cbn in H. injection H as <-. exists 1, Kb, (stkL Kb). repeat split; try lia; try assumption.
  - cbn [dsc Nat.leb] in H. destruct Kb as [|[|p] K']; try discriminate. destruct K' as [|pp K'']; try discriminate.
    cbn in H. injection H as <-. exists 0, (1 :: S pp :: K''), (stkL (0 :: pp :: K'')). repeat split; try lia; try assumption.
Qed.
Lemma wt Kc p R Dr (T : tailT) (c : nat) : R = enc Dr ->
  omap3 (walk (stkL Kc) (repeat Tp p ++ T1 :: R)) T c = Some (enc (2 :: rev Kc ++ p :: Dr), T, c).
Proof. intro E. rewrite (walk_turn Kc p R Dr E). reflexivity. Qed.
Definition vdg (l g : nat) : list nat := match g with 1 => [l + 2] | 2 => [l + 5; 0] | _ => [l + 6; 0] end.
Definition vT (g : nat) : tailT := match g with 1 => t1 | _ => tE end.
Definition vc (g : nat) : nat := match g with 1 => 0 | _ => 4 end.
Lemma v2W_walk l g Kc : l <= 1 -> 1 <= g <= 3 ->
  match v2W (tailOf l) g with Some (W0, T', c) => omap3 (walk (stkL Kc) W0) T' c | None => None end
  = Some (enc (2 :: rev Kc ++ vdg l g), vT g, vc g).
Proof.
  intros Hl Hg. destruct l as [|[|l]]; [| |lia]; destruct g as [|[|[|[|g]]]]; try lia; cbn [tailOf v2W vdg vT vc Nat.add].
  - exact (wt Kc 2 [] [] t1 0 eq_refl).
  - exact (wt Kc 5 [T0] [0] tE 4 eq_refl).
  - exact (wt Kc 6 [T0] [0] tE 4 eq_refl).
  - exact (wt Kc 3 [] [] t1 0 eq_refl).
  - exact (wt Kc 6 [T0] [0] tE 4 eq_refl).
  - exact (wt Kc 7 [T0] [0] tE 4 eq_refl).
Qed.
Lemma pdig_ab x : exists a b, pdig x = [a; b] /\ a <= 1 /\ b <= 2.
Proof. destruct x; cbn [pdig]; do 2 eexists; (split; [reflexivity|lia]). Qed.
Lemma potD_pair a b R pos : a <= 1 -> b <= 2 -> R <> [] -> Nat.even (length R) = false ->
  potD pos (a :: b :: R) <= 1 + potD (S (S pos)) R.
Proof.
  intros Ha Hb HR HE. rewrite potD_cons by discriminate. rewrite (potD_cons _ b R HR). cbn [length]. rewrite evS, HE. cbn [negb].
  replace (a - 1) with 0 by lia. lia.
Qed.
Lemma potD_dg X : forall pos E, E <> [] -> Nat.even (length E) = false -> potD pos (dg X ++ E) <= length X + potD (pos + 2 * length X) E.
Proof.
  induction X as [|x v IH]; intros pos E HE HV.
  - cbn [dg app length]. replace (pos + 2 * 0) with pos by lia. lia.
  - cbn [dg]. destruct (pdig_ab x) as (a & b & -> & Ha & Hb). cbn [app].
    assert (HR : dg v ++ E <> []) by (intro E0; apply app_eq_nil in E0; tauto).
    assert (HL : Nat.even (length (dg v ++ E)) = false) by (rewrite length_app, dg_len, Nat.add_comm, Nat.even_add_mul_2; exact HV).
    pose proof (potD_pair a b _ pos Ha Hb HR HL) as H1. specialize (IH (S (S pos)) E HE HV). cbn [length].
    replace (pos + 2 * S (length v)) with (S (S pos) + 2 * length v) by lia. lia.
Qed.
Fixpoint exs (K : list nat) : nat := match K with [] => 0 | d :: K' => (d - 1) + exs K' end.
Lemma exs_potK K : forall hi, exs K <= potK hi K.
Proof. induction K as [|d K IH]; intro hi; [cbn; lia|]. cbn [exs potK length]. specialize (IH (negb hi)). destruct hi; nia. Qed.
Lemma potK_exs K : forall hi, potK hi K <= 2 * length K * exs K.
Proof. induction K as [|d K IH]; intro hi; [cbn; lia|]. cbn [exs potK length]. specialize (IH (negb hi)). destruct hi; nia. Qed.
Lemma AD_dg X : forall s t, (0 <= s)%Z -> (0 <= t)%Z -> (0 <= 4 * 4 ^ Z.of_nat (length X) * t + Ew X)%Z -> AD (s, t) (dg X).
Proof.
  induction X as [|x v IH]; intros s t Hs Ht H; [exact I|].
  cbn [Ew length] in H. pose proof (Ew_ub v) as HU. pose proof (p4pos (S (length v))) as HP.
  set (P := (4 ^ Z.of_nat (S (length v)))%Z) in *.
  assert (HT : (0 <= 4 * t + edg x)%Z) by nia.
  cbn [dg]. apply AD_app. split.
  - destruct x; cbn [pdig AD edg] in *; unfold step, hf; cbn [fst snd Nat.div2 Z.of_nat]; repeat split; lia.
  - rewrite stD_pair. apply IH; [destruct x; cbn [edg]; lia|exact HT|].
    unfold P in H. rewrite p4S in H. lia.
Qed.
Lemma fin_dg0 X : (2 * fst (fin (dg X ++ [0%nat])) = Ew X /\ 2 * snd (fin (dg X ++ [0%nat])) = 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z.
Proof.
  unfold fin. rewrite stD_app. destruct (stD_dg X 0 0) as [A B]. destruct (stD (0, 0)%Z (dg X)) as [s t].
  cbn [stD fst snd] in *. unfold step. cbn [fst snd]. lia.
Qed.
Lemma Inv_dg0 X : (0 <= Ew X)%Z -> Inv (dg X ++ [0]).
Proof.
  intro H. unfold Inv. apply AD_app. split; [apply AD_dg; lia|].
  destruct (stD_dg X 0 0) as [A B]. pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (stD (0, 0)%Z (dg X)) as [s t]. cbn [AD fst snd] in *. split; [change (hf 0) with 0%Z; lia|exact I].
Qed.
Lemma potD_dg0 X : potD 1 (dg X ++ [0]) <= length X.
Proof. pose proof (potD_dg X 1 [0] ltac:(discriminate) eq_refl) as H. cbn [potD] in H. lia. Qed.
Theorem finish T Hd Dn m q : T = tE \/ T = t1 -> hok Hd = true -> Inv Dn -> potD 1 Dn <= m -> length Dn = 2 * q + 1 -> 1 <= q ->
  (4 * (Z.of_nat m + 1) + 12 * Z.of_nat q <= 2 * fs Dn)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = q /\ (Ew Z = 2 * fs Dn - Z.of_nat c)%Z /\ c <= 4 * (m + 1) + 12 * q /\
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
  exists Z, (k1 + k), (c1 + ckW W Z). split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros l n r. rewrite zsplit. eapply evstep_trans; [apply progress_evstep; apply R|].
  destruct (norm_run false T Hd W l (3 * k1 + n) r HH HT HWne ltac:(lia)) as (R2 & _). cbn [rin tin] in R2.
  fold k in R2. fold Z in R2. replace (3 * (k1 + k) + n) with (3 * k + (3 * k1 + n)) by lia. exact R2.
Qed.
